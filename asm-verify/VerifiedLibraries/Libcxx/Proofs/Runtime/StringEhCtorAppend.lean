/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringEhCtorAppendAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes
import VerifiedLibraries.Libcxx.Generated.StringCstrCtorEhDecomp
import VerifiedLibraries.Libcxx.Generated.StringAppendStrEhDecomp

/-!
# Canonical ProofLib V5 (`MidProg`) Proofs for LLVM 22 `-fexceptions` `basic_string<char>` Ctor & Append

Placement-generic and allocator-parametric ProofLib V5 Tier 0 (`MidProg`) machine-code proofs
for two LLVM 22 `libc++` `-fexceptions` `std::__1::basic_string<char>` header templates:

1. `basic_string<char>::basic_string(const char*)` (`C2`, `148` B / `37` insns, `48`-byte frame,
   matched via `isStringCstrCtorEhAtom`, live veneers at `+0x1c` `strlen`, `+0x58` `_Znwm`,
   `+0x78` `memmove` with dead `+0x90` `__throw_length_error` unconstrained):
   - Allocator-parametric exact-mode (`LibcxxStringSsoAt` for `s.length ≤ 22`,
     `LibcxxStringLongAt ... (Pure.alignAllocSize s.length)` for `22 < s.length`),
     `LibcxxStringCapAt`, and `LibcxxStringAt` contracts (`AbiCallOk` and `FnSpecAt`).
2. `basic_string<char>::append(const basic_string&)` (`216` B / `54` insns, `48`-byte frame,
   matched via `isStringAppendStrEhAtom`, live relocs `+0x78` `__grow_by_and_replace` and
   `+0xa0` `memmove`):
   - Capacity-exact, allocator-parametric contracts covering all four `(dst SSO/Long) × (src SSO/Long)`
     combinations, preserving `dst`'s exact capacity on the in-place fast path and preserving
     `src` (both owning `LibcxxStringCapAt` at `.full` and fractional read-only
     `LibcxxStringCapRoPtrAt` / `LibcxxStringCapRoAt` at arbitrary `dqSrc : Dfrac`), plus
     unified `LibcxxStringAt` convenience wrappers (`AbiCallOk` and `FnSpecAt`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.StringEh

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx

private theorem ptsTo_va_extract {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ USER_VA_LIMIT → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsTo_va_bound hne))) ?_
  exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem ptsToUninit_va_extract {addr : BitVec 64} {n : Nat} {R Q : SepProp}
    (hpos : 0 < n)
    (h : addr.toNat + n ≤ USER_VA_LIMIT → (ptsToUninit addr n ∗ R) ⊢ Q) :
    (ptsToUninit addr n ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsToUninit_va_bound hpos))) ?_
  exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem ptsTo_join_cstr {p : BitVec 64} {dq : Dfrac} {s pad : List (BitVec 8)} :
    (ptsTo p dq s ∗ ptsTo (p + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad)) ⊢
      ptsTo p dq (s ++ [0#8] ++ pad) := by
  by_cases hnil : s = []
  · subst hnil
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    simp only [List.length_nil, BitVec.add_zero, ptsTo_nil, emp_sepConj, List.nil_append]
    exact Entails.refl _
  · refine ptsTo_va_extract hnil fun hs_va => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (p + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad) ∗ ptsTo p dq s) ?_
    refine ptsTo_va_extract (by simp) fun ht_va => ?_
    have hlen64 : s.length + ([0#8] ++ pad).length ≤ 2 ^ 64 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at ht_va ⊢
      unfold USER_VA_LIMIT at hs_va ht_va; omega
    rw [List.append_assoc, ptsTo_append (addr := p) (dq := dq) (bs1 := s) (bs2 := [0#8] ++ pad) hlen64]
    sep_perm

public section

/-! ## 1. Capacity-Indexed `std::string` Predicates, Live Veneers, & Shared `memmove` Spec -/

/-- Usable payload byte capacity (excluding the trailing NUL) for a capacity-indexed
    `basic_string<char>`: `22` in SSO mode (`cap ≤ 22`), `cap - 1` in Long mode (`22 < cap`). -/
@[expose] def stringEhUsableCap (cap : Nat) : Nat :=
  if cap ≤ 22 then 22 else cap - 1

@[simp] theorem stringEhUsableCap_sso : stringEhUsableCap 22 = 22 := rfl

@[simp] theorem stringEhUsableCap_long {cap : Nat} (h : 24 ≤ cap) :
    stringEhUsableCap cap = cap - 1 := by
  unfold stringEhUsableCap
  split <;> omega

/-- Capacity-exposed owning representation of a `libc++` `std::string` at `strPtr`:
    - `cap = 22`: SSO mode (`LibcxxStringSsoAt`, `0` heap blocks, usable capacity `22`).
    - `24 ≤ cap ∧ cap % 2 = 0`: Long mode (`LibcxxStringLongAt`, `1` heap block of size `cap`,
      usable capacity `cap - 1`). -/
@[expose] def LibcxxStringCapAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  (⌜cap = 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
  (⌜24 ≤ cap ∧ cap % 2 = 0⌝ ∗ ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block strPtr bs cap dataPtr)

instance sepNoStop_libcxxStringCapAt (block : BitVec 64 → Nat → SepProp)
    [∀ p n, SepNoStop (block p n)]
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) :
    SepNoStop (LibcxxStringCapAt block strPtr bs cap) := by
  unfold LibcxxStringCapAt
  infer_instance

theorem libcxxStringCapAt_of_sso (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringCapAt block strPtr bs 22 := by
  unfold LibcxxStringCapAt
  exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (sepOr_intro_left _ _)

theorem libcxxStringCapAt_of_long (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    LibcxxStringLongAt block strPtr bs cap dataPtr ⊢ LibcxxStringCapAt block strPtr bs cap := by
  unfold LibcxxStringCapAt LibcxxStringLongAt
  refine pure_sepConj_elim_left fun ⟨heven, h24, hlt, hne, hva⟩ => ?_
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine pure_sepConj_intro_left ⟨h24, heven⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  exact pure_sepConj_intro_left ⟨heven, h24, hlt, hne, hva⟩ (Entails.refl _)

theorem libcxxStringCapAt_to_stringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) :
    LibcxxStringCapAt block strPtr bs cap ⊢ LibcxxStringAt block strPtr bs := by
  unfold LibcxxStringCapAt
  refine sepOr_elim (pure_sepConj_elim_left fun _ => libcxxStringAt_of_sso block strPtr bs) ?_
  refine pure_sepConj_elim_left fun _ => sepExists_elim fun dataPtr => ?_
  exact libcxxStringAt_of_long block strPtr bs cap dataPtr

theorem libcxxStringAt_to_capAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    LibcxxStringAt block strPtr bs ⊢ ∃ₛ cap : Nat, LibcxxStringCapAt block strPtr bs cap := by
  refine libcxxStringAt_cases
    (Entails.trans (libcxxStringCapAt_of_sso block strPtr bs) (sepExists_intro _ 22))
    (fun cap dataPtr =>
      Entails.trans (libcxxStringCapAt_of_long block strPtr bs cap dataPtr)
        (sepExists_intro _ cap))

/-- Capacity- and pointer-pinned fractional / read-only 24-byte view of a `const std::string&`
    at `strPtr` (`dq : Dfrac`), covering the SSO slack bytes read unconditionally by
    `ldp x12, x11, [x1, #8]` in `basic_string::append(const basic_string&)`. -/
@[expose] def LibcxxStringCapRoPtrAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) : SepProp :=
  (⌜cap = 22⌝ ∗ ∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (⌜24 ≤ cap ∧ cap % 2 = 0⌝ ∗ LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepNoStop_libcxxStringCapRoPtrAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    SepNoStop (LibcxxStringCapRoPtrAt strPtr dq bs cap dataPtr) := by
  unfold LibcxxStringCapRoPtrAt
  infer_instance

instance sepPersistent_libcxxStringCapRoPtrAt (strPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) :
    SepPersistent (LibcxxStringCapRoPtrAt strPtr .discarded bs cap dataPtr) := by
  unfold LibcxxStringCapRoPtrAt
  infer_instance

/-- Capacity-indexed fractional / read-only 24-byte view of a `const std::string&` at `strPtr`
    (`dq : Dfrac`), hiding the heap pointer in Long mode. -/
@[expose] def LibcxxStringCapRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  (⌜cap = 22⌝ ∗ ∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (⌜24 ≤ cap ∧ cap % 2 = 0⌝ ∗ ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepNoStop_libcxxStringCapRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) :
    SepNoStop (LibcxxStringCapRoAt strPtr dq bs cap) := by
  unfold LibcxxStringCapRoAt
  infer_instance

instance sepPersistent_libcxxStringCapRoAt (strPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) :
    SepPersistent (LibcxxStringCapRoAt strPtr .discarded bs cap) := by
  unfold LibcxxStringCapRoAt
  infer_instance

/-- Existential full-24-byte fractional / read-only view of a `const std::string&` at `strPtr`
    (`dq : Dfrac`), covering SSO slack bytes read by `ldp [src, #8]`. -/
@[expose] def LibcxxStringEhRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, LibcxxStringCapRoAt strPtr dq bs cap

instance sepNoStop_libcxxStringEhRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringEhRoAt strPtr dq bs) := by
  unfold LibcxxStringEhRoAt
  infer_instance

instance sepPersistent_libcxxStringEhRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringEhRoAt strPtr .discarded bs) := by
  unfold LibcxxStringEhRoAt
  infer_instance

/-- Persistent bundle asserting that any linker range-extension veneers at the three live sites
    (`0x1c` `strlen`, `0x58` `_Znwm`, `0x78` `memmove`) of an `-fexceptions`
    `basic_string<char>::basic_string(const char*)` atom are 4-byte aligned and loaded in
    executable memory. The dead `__throw_length_error` site (`0x90`) is unconstrained. -/
@[expose] def StringCstrCtorEhLiveVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x1c ∨ r.offset = 0x58 ∨ r.offset = 0x78) ∧
     pl.veneerAt atom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentStringCstrCtorEhLiveVeneersLoaded
    (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (StringCstrCtorEhLiveVeneersLoaded atom pl) := by
  unfold StringCstrCtorEhLiveVeneersLoaded
  infer_instance

theorem StringCstrCtorEhLiveVeneersLoaded.get {atom : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hMem : r ∈ atom.relocs) (hKind : r.kind = .call26 ∨ r.kind = .jump26)
    (hOff : r.offset = 0x1c ∨ r.offset = 0x58 ∨ r.offset = 0x78)
    (hVen : pl.veneerAt atom.id r.offset = some v) :
    StringCstrCtorEhLiveVeneersLoaded atom pl ⊢
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
  unfold StringCstrCtorEhLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hOff, hVen⟩))
      (sepImp_mp _ _))

/-- Discharge `StringCstrCtorEhLiveVeneersLoaded` from `veneerAt = none` at the three live sites
    (`0x1c`, `0x58`, `0x78`), leaving the dead throw site (`0x90`) unconstrained. -/
theorem stringCstrCtorEhLiveVeneersLoaded_of_none {atom : CodeAtom} {pl : LinkPlacement}
    (h1c : pl.veneerAt atom.id 0x1c = none)
    (h58 : pl.veneerAt atom.id 0x58 = none)
    (h78 : pl.veneerAt atom.id 0x78 = none) :
    emp ⊢ StringCstrCtorEhLiveVeneersLoaded atom pl := by
  unfold StringCstrCtorEhLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h1c] at hVen; cases hVen
  · rw [h, h58] at hVen; cases hVen
  · rw [h, h78] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded atom pl` to `StringCstrCtorEhLiveVeneersLoaded atom pl`. -/
theorem stringCstrCtorEhLiveVeneersLoaded_of_atomVeneersLoaded
    {atom : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded atom pl ⊢ StringCstrCtorEhLiveVeneersLoaded atom pl := by
  unfold AtomVeneersLoaded StringCstrCtorEhLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ atom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt atom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt atom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-- Discharge full `AtomVeneersLoaded real pl` for a matched `stringAppendStrEh` atom from
    `veneerAt = none` at its two live call sites (`0x78` `__grow_by_and_replace`, `0xa0` `memmove`). -/
theorem stringAppendStrEhVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStringAppendStrEhAtom real = true)
    (h78 : pl.veneerAt real.id 0x78 = none)
    (hA0 : pl.veneerAt real.id 0xa0 = none) :
    emp ⊢ AtomVeneersLoaded real pl := by
  unfold isStringAppendStrEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  unfold AtomVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hMem, _, hVen⟩ => ?_
  rw [hRels] at hMem
  simp only [stringAppendStrEhCanonAtom, List.map, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · simp [remapReloc0, remapReloc0For, h78] at hVen
  · simp [remapReloc0, remapReloc0For, hA0] at hVen

/-- `memmove(dst, src, n)` into `ptsToUninit` with configurable `stackNeed` (default `0`,
    definitionally equal to `memmoveUninitSpec dq srcBs`). -/
@[expose] def stringEhMemmoveSpec (dq : Dfrac) (srcBs : List (BitVec 8))
    (memmoveStack : Nat := 0) : AbiSpec :=
  { memmoveUninitSpec dq srcBs with stackNeed := memmoveStack }

#derive_abi_frames stringEhMemmoveSpec

/-- Derive `stringEhMemmoveSpec dq srcBs 0` (`memmoveUninitSpec dq srcBs`) from any
    initialized-destination `memmoveSpec` family. -/
theorem stringEhMemmove_of_memmoveSpec {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs)) :
    AbiCallOk onExit entry ctx (stringEhMemmoveSpec dq srcBs 0) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringEhMemmoveSpec, memmoveUninitSpec, memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hlen, hd, hs⟩ => ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdstLen => ?_
  have hCall := hmemmove dstBs rb 0 hsp (Nat.le_refl 0)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
  · dsimp only [memmoveSpec, memcpySpec]
    refine Entails.trans (Q := (ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) (by sep_perm) ?_
    refine Entails.trans (Q := (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) ?_ (by sep_perm)
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hdstLen, hlen, hd, hs⟩ (Entails.refl _))
  · intro pc'
    dsimp only [memmoveSpec, memcpySpec]
    exact Entails.refl _

/-! ## 2. `basic_string<char>::basic_string(const char*)` (`C2`, 37 insns) Specifications -/

/-- Total stack requirement (`48` B frame + maximum callee stack) for
    `basic_string<char>::basic_string(const char*)` (`C2`). -/
@[expose] def stringCstrCtorEhStackNeed (newStack : Nat)
    (strlenStack : Nat := 0) (memmoveStack : Nat := 0) : Nat :=
  48 + Nat.max newStack (Nat.max strlenStack memmoveStack)

@[simp] theorem stringCstrCtorEhStackNeed_zero (newStack : Nat) :
    stringCstrCtorEhStackNeed newStack 0 0 = 48 + newStack := by
  simp [stringCstrCtorEhStackNeed]

/-- Abstract `strlen(s)` contract parameterized over caller-chosen pure precondition `cstrPre`
    and tail separation resource `cstrTail` (covering both `strlenAlignedCallSpec` with arbitrary
    alignment padding `pad` and unpadded `s ++ [0#8]` contracts). -/
@[expose] def stringCstrCtorEhStrlenSpec (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (strlenStack : Nat := 0) : AbiSpec where
  stackNeed := strlenStack
  pre := fun rb =>
    ⌜cstrPre rb.x0⌝ ∗ ptsTo rb.x0 dq s ∗ cstrTail rb.x0
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq s ∗ cstrTail rb.x0

#derive_abi_frames stringCstrCtorEhStrlenSpec

/-- Adapt `MuslRust` `strlenAlignedCallSpec dq s pad` to `stringCstrCtorEhStrlenSpec`. -/
theorem stringCstrCtorEhStrlen_of_aligned {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {s pad : List (BitVec 8)}
    (hstrlen : AbiCallOk onExit entry ctx (strlenAlignedCallSpec dq s pad).toAbiSpec) :
    AbiCallOk onExit entry ctx
      (stringCstrCtorEhStrlenSpec dq s (fun p => strlenAlignedTailOk p s pad)
        (fun p => ptsTo (p + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad)) 0) := by
  refine AbiCallOk.conseq (spec := (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hstrlen
  · dsimp only [stringCstrCtorEhStrlenSpec, strlenAlignedCallSpec, CallSpec.toAbiSpec, CallSpec.fn1]
    refine pure_sepConj_elim_left fun hok => ?_
    refine pure_sepConj_intro_left hok ptsTo_join_cstr
  · dsimp only [stringCstrCtorEhStrlenSpec, strlenAlignedCallSpec, CallSpec.toAbiSpec, CallSpec.fn1]
    change (⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8] ++ pad)) ⊢ _
    refine pure_sepConj_elim_left fun hr => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine ptsTo_va_extract (by simp) fun hva => ?_
    rw [sepConj_emp]
    have hlen64 : s.length + ([0#8] ++ pad).length ≤ 2 ^ 64 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hva ⊢
      unfold USER_VA_LIMIT at hva; omega
    rw [List.append_assoc, ptsTo_append (addr := rb.x0) (dq := dq) (bs1 := s) (bs2 := [0#8] ++ pad) hlen64]
    exact pure_sepConj_intro_left hr (Entails.refl _)

/-- Abstract allocator `_Znwm(cap)` contract parameterized over arbitrary allocator states
    `(allocPre, allocPost)` and ownership predicate `block`. -/
@[expose] def stringCstrCtorEhNewSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 cap⌝ ∗ allocPre
  post := fun _ rb' =>
    let dataPtr := rb'.x0
    ⌜dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit dataPtr cap ∗
    block dataPtr cap ∗
    allocPost

#derive_abi_frames stringCstrCtorEhNewSpec

/-- Allocator-parametric exact-mode AAPCS64 contract for
    `basic_string<char>::basic_string(const char*)` (`C2`, 37 insns): yields
    `LibcxxStringSsoAt` (preserving `allocPre`) when `s.length ≤ 22` and
    `∃ dataPtr, LibcxxStringLongAt block rb.x0 s (Pure.alignAllocSize s.length) dataPtr`
    (advancing `allocPre` to `allocPost`) when `22 < s.length`. -/
@[expose] def stringCstrCtorEhRawExactSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringCstrCtorEhStackNeed newStack strlenStack memmoveStack
  pre := fun rb =>
    ⌜cstrPre rb.x1⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq s ∗
    cstrTail rb.x1 ∗
    allocPre
  post := fun rb _ =>
    (if s.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 s
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 s (Pure.alignAllocSize s.length) dataPtr) ∗
    ptsTo rb.x1 dq s ∗
    cstrTail rb.x1 ∗
    (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringCstrCtorEhRawExactSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `stringCstrCtorEhRawExactSpec`. -/
@[expose] def stringCstrCtorEhRawExactCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (stringCstrCtorEhStackNeed newStack strlenStack memmoveStack) .sysv)
    (stringCstrCtorEhRawExactSpec block allocPre allocPost dq s cstrPre cstrTail
      newStack strlenStack memmoveStack)

/-- Allocator-parametric unified `LibcxxStringAt` AAPCS64 contract for
    `basic_string<char>::basic_string(const char*)` (`C2`). -/
@[expose] def stringCstrCtorEhRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringCstrCtorEhStackNeed newStack strlenStack memmoveStack
  pre := fun rb =>
    ⌜cstrPre rb.x1⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq s ∗
    cstrTail rb.x1 ∗
    allocPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 s ∗
    ptsTo rb.x1 dq s ∗
    cstrTail rb.x1 ∗
    (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringCstrCtorEhRawSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `stringCstrCtorEhRawSpec`. -/
@[expose] def stringCstrCtorEhRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (stringCstrCtorEhStackNeed newStack strlenStack memmoveStack) .sysv)
    (stringCstrCtorEhRawSpec block allocPre allocPost dq s cstrPre cstrTail
      newStack strlenStack memmoveStack)

/-- Capacity-exact `LibcxxStringCapAt` AAPCS64 contract for
    `basic_string<char>::basic_string(const char*)` (`C2`) specialized to `strlenAlignedCallSpec`
    (`s ++ [0#8] ++ pad`), producing capacity `22` when `s.length ≤ 22` and
    `Pure.alignAllocSize s.length` when `22 < s.length`. -/
@[expose] def stringCstrCtorEhCapSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + Nat.max newStack memmoveStack
  pre := fun rb =>
    ⌜strlenAlignedTailOk rb.x1 s pad⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad) ∗
    allocPre
  post := fun rb _ =>
    LibcxxStringCapAt block rb.x0 s
      (if s.length ≤ Pure.SSO_MAX_LEN then 22 else Pure.alignAllocSize s.length) ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad) ∗
    (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringCstrCtorEhCapSpec

/-- V2 `CallSpec` view of `stringCstrCtorEhCapSpec`. -/
@[expose] def stringCstrCtorEhCapCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (48 + Nat.max newStack memmoveStack) .sysv)
    (stringCstrCtorEhCapSpec block allocPre allocPost dq s pad newStack memmoveStack)

/-- Unified `LibcxxStringAt` AAPCS64 contract for
    `basic_string<char>::basic_string(const char*)` (`C2`) specialized to `strlenAlignedCallSpec`
    (`s ++ [0#8] ++ pad`). -/
@[expose] def stringCstrCtorEhAlignedSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + Nat.max newStack memmoveStack
  pre := fun rb =>
    ⌜strlenAlignedTailOk rb.x1 s pad⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad) ∗
    allocPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 s ∗
    ptsTo rb.x1 dq (s ++ [0#8] ++ pad) ∗
    (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringCstrCtorEhAlignedSpec

/-- V2 `CallSpec` view of `stringCstrCtorEhAlignedSpec`. -/
@[expose] def stringCstrCtorEhAlignedCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (48 + Nat.max newStack memmoveStack) .sysv)
    (stringCstrCtorEhAlignedSpec block allocPre allocPost dq s pad newStack memmoveStack)

/-! ## 3. `basic_string<char>::append(const basic_string&)` (54 insns) Specifications -/

/-- Total stack requirement (`48` B frame + maximum callee stack) for
    `basic_string<char>::append(const basic_string&)`. -/
@[expose] def stringAppendStrEhStackNeed (growStack : Nat) (memmoveStack : Nat := 0) : Nat :=
  48 + Nat.max growStack memmoveStack

@[simp] theorem stringAppendStrEhStackNeed_zero (growStack : Nat) :
    stringAppendStrEhStackNeed growStack 0 = 48 + growStack := by
  simp [stringAppendStrEhStackNeed]

/-- Exact `__grow_by_and_replace` contract invoked by `basic_string<char>::append(const basic_string&)`
    on the slow path (`stringEhUsableCap cap < bs.length + srcBs.length`). Parameterized over
    arbitrary `allocPre`, `growPost : BitVec 64 → SepProp` (indexed by `dstPtr`), and `dqSrc`. -/
@[expose] def stringAppendStrEhGrowSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) : AbiSpec where
  stackNeed := growStack
  pre := fun rb =>
    let curCap := stringEhUsableCap cap
    ⌜rb.x1 = BitVec.ofNat 64 curCap ∧
      rb.x2 = BitVec.ofNat 64 (bs.length + srcBs.length - curCap) ∧
      rb.x3 = BitVec.ofNat 64 bs.length ∧
      rb.x4 = BitVec.ofNat 64 bs.length ∧
      rb.x5 = 0#64 ∧
      rb.x6 = BitVec.ofNat 64 srcBs.length ∧
      curCap < bs.length + srcBs.length ∧
      bs.length + srcBs.length < 2 ^ 64⌝ ∗
    LibcxxStringCapAt block rb.x0 bs cap ∗
    ptsTo rb.x7 dqSrc srcBs ∗
    allocPre
  post := fun rb _ =>
    growPost rb.x0 ∗ ptsTo rb.x7 dqSrc srcBs

#derive_abi_frames stringAppendStrEhGrowSpec

/-- Capacity-exact, allocator-parametric AAPCS64 contract for
    `basic_string<char>::append(const basic_string&)` with pointer-pinned fractional read-only
    `src` (`LibcxxStringCapRoPtrAt`, arbitrary `dqSrc : Dfrac`).
    - In-place (`bs.length + srcBs.length ≤ stringEhUsableCap cap`): preserves `dst`'s exact
      capacity `cap` and `allocPre`.
    - Grow (`stringEhUsableCap cap < bs.length + srcBs.length`): delegates to
      `__grow_by_and_replace` and returns `growPost rb.x0`.
    In both cases, `src` is preserved identically and `rb'.x0 = rb.x0`. -/
@[expose] def stringAppendStrEhRawRoPtrSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat) (srcBuf : BitVec 64)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringAppendStrEhStackNeed growStack memmoveStack
  pre := fun rb =>
    LibcxxStringCapAt block rb.x0 bs cap ∗
    LibcxxStringCapRoPtrAt rb.x1 dqSrc srcBs srcCap srcBuf ∗
    allocPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
      LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
    else
      growPost rb.x0) ∗
    LibcxxStringCapRoPtrAt rb.x1 dqSrc srcBs srcCap srcBuf

#derive_abi_frames stringAppendStrEhRawRoPtrSpec

/-- V2 `CallSpec` (2 GPR args, 1 GPR return) view of `stringAppendStrEhRawRoPtrSpec`. -/
@[expose] def stringAppendStrEhRawRoPtrCallSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat) (srcBuf : BitVec 64)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 1 (stringAppendStrEhStackNeed growStack memmoveStack) .sysv)
    (stringAppendStrEhRawRoPtrSpec block dqSrc bs srcBs cap srcCap srcBuf
      allocPre growPost growStack memmoveStack)

/-- Capacity-exact, allocator-parametric AAPCS64 contract for
    `basic_string<char>::append(const basic_string&)` with owning `dst` (`LibcxxStringCapAt`)
    and owning `src` (`LibcxxStringCapAt`, preserving `srcCap` and `src`'s heap block). -/
@[expose] def stringAppendStrEhRawCapSpec
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringAppendStrEhStackNeed growStack memmoveStack
  pre := fun rb =>
    LibcxxStringCapAt block rb.x0 bs cap ∗
    LibcxxStringCapAt block rb.x1 srcBs srcCap ∗
    allocPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
      LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
    else
      growPost rb.x0) ∗
    LibcxxStringCapAt block rb.x1 srcBs srcCap

#derive_abi_frames stringAppendStrEhRawCapSpec

/-- V2 `CallSpec` view of `stringAppendStrEhRawCapSpec`. -/
@[expose] def stringAppendStrEhRawCapCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 1 (stringAppendStrEhStackNeed growStack memmoveStack) .sysv)
    (stringAppendStrEhRawCapSpec block bs srcBs cap srcCap allocPre growPost growStack memmoveStack)

/-- Capacity-exact, allocator-parametric AAPCS64 contract for
    `basic_string<char>::append(const basic_string&)` with owning `dst` (`LibcxxStringCapAt`)
    and fractional read-only `src` (`LibcxxStringCapRoAt`, arbitrary `dqSrc : Dfrac`). -/
@[expose] def stringAppendStrEhRawCapRoSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringAppendStrEhStackNeed growStack memmoveStack
  pre := fun rb =>
    LibcxxStringCapAt block rb.x0 bs cap ∗
    LibcxxStringCapRoAt rb.x1 dqSrc srcBs srcCap ∗
    allocPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
      LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
    else
      growPost rb.x0) ∗
    LibcxxStringCapRoAt rb.x1 dqSrc srcBs srcCap

#derive_abi_frames stringAppendStrEhRawCapRoSpec

/-- V2 `CallSpec` view of `stringAppendStrEhRawCapRoSpec`. -/
@[expose] def stringAppendStrEhRawCapRoCallSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 1 (stringAppendStrEhStackNeed growStack memmoveStack) .sysv)
    (stringAppendStrEhRawCapRoSpec block dqSrc bs srcBs cap srcCap
      allocPre growPost growStack memmoveStack)

/-- Unified `LibcxxStringAt` AAPCS64 contract for
    `basic_string<char>::append(const basic_string&)` over owning `dst` and owning `src`. -/
@[expose] def stringAppendStrEhSpec
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringAppendStrEhStackNeed growStack memmoveStack
  pre := fun rb =>
    LibcxxStringAt block rb.x0 bs ∗
    LibcxxStringAt block rb.x1 srcBs ∗
    allocPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    LibcxxStringAt block rb.x1 srcBs ∗
    allocPost

#derive_abi_frames stringAppendStrEhSpec

/-- V2 `CallSpec` view of `stringAppendStrEhSpec`. -/
@[expose] def stringAppendStrEhCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 1 (stringAppendStrEhStackNeed growStack memmoveStack) .sysv)
    (stringAppendStrEhSpec block bs srcBs allocPre allocPost growStack memmoveStack)

/-- Unified `LibcxxStringAt` AAPCS64 contract for
    `basic_string<char>::append(const basic_string&)` over owning `dst` and fractional
    read-only `src` (`LibcxxStringEhRoAt`, arbitrary `dqSrc : Dfrac`). -/
@[expose] def stringAppendStrEhRoSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringAppendStrEhStackNeed growStack memmoveStack
  pre := fun rb =>
    LibcxxStringAt block rb.x0 bs ∗
    LibcxxStringEhRoAt rb.x1 dqSrc srcBs ∗
    allocPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    LibcxxStringEhRoAt rb.x1 dqSrc srcBs ∗
    allocPost

#derive_abi_frames stringAppendStrEhRoSpec

/-- V2 `CallSpec` view of `stringAppendStrEhRoSpec`. -/
@[expose] def stringAppendStrEhRoCallSpec
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 1 (stringAppendStrEhStackNeed growStack memmoveStack) .sysv)
    (stringAppendStrEhRoSpec block dqSrc bs srcBs allocPre allocPost growStack memmoveStack)

end -- public section

/-! ## 4. Private Arithmetic, Byte-View, & Live-Veneer Helpers -/

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StringCstrCtorEhDecomp
open VerifiedLibraries.Libcxx.Generated.StringAppendStrEhDecomp

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem user_va_lt_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n < 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem alignAllocSize_lt_2_64 {n : Nat} (hsmall : n + 9 < 2 ^ 64) :
    Pure.alignAllocSize n < 2 ^ 64 := by
  unfold Pure.alignAllocSize Pure.alignUp8
  split <;> omega

private theorem sso_lsl1_byte {n : Nat} (_hle : n ≤ 22) :
    (((BitVec.ofNat 64 n).truncate 32) <<< 1).truncate 8 = BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

private theorem bv8_zext32_and1_eq0 (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 1#32) == 0#32) = !b.getLsbD 0 := by
  revert b; decide

private theorem bv8_zext64_and1_eq0 (b : BitVec 8) :
    (b.zeroExtend 64 &&& 1#64 == 0#64) = !b.getLsbD 0 := by
  revert b; decide

private theorem bv8_mul2_lsb0 (n : Nat) : (BitVec.ofNat 8 (n * 2)).getLsbD 0 = false := by
  simp [BitVec.getLsbD, Nat.testBit_zero]

private theorem bv64_ubfx1_7_eq (w : BitVec 64) :
    (w >>> (1 : Nat) &&& 0x7f#64) = (w.extractLsb' 0 8).zeroExtend 64 >>> (1 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.extractLsb',
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (0x7f : Nat) % 2 ^ 64 = 2 ^ 7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem encodeLE_w8_int (b : BitVec 8) : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

private theorem abiCallOk_false_spec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (sn : Nat) :
    AbiCallOk onExit entry ctx { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => emp } := by
  intro rb _ _ _
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
  exact Reaches.pure_left False.elim

private theorem uninit24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  rw [h1, h2]

private theorem uninit24_split_sso_cstr (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) n ∗
       ptsToUninit (p + 1#64 + BitVec.ofNat 64 n) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have s1 := ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have s2 := ptsToUninit_add (addr := p + 1#64) (m := n) (n := 23 - n) (by omega)
  have s3 := ptsToUninit_add (addr := p + 1#64 + BitVec.ofNat 64 n) (m := 1) (n := 22 - n) (by omega)
  have ha2 : p + 1#64 + BitVec.ofNat 64 n + 1#64 = p + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [show 1 + (22 - n) = 23 - n by omega, ha2] at s3
  rw [show n + (23 - n) = 23 by omega] at s2
  rw [s1, s2, s3]

private theorem uninit_cap_split_cstr (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p len ∗
       ptsToUninit (p + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have s1 := ptsToUninit_add (addr := p) (m := len) (n := cap - len) (by omega)
  have s2 := ptsToUninit_add (addr := p + BitVec.ofNat 64 len) (m := 1) (n := cap - (len + 1)) (by omega)
  have ha1 : p + BitVec.ofNat 64 len + 1#64 = p + BitVec.ofNat 64 (len + 1) := by bv_omega
  rw [show len + (cap - len) = cap by omega] at s1
  rw [show 1 + (cap - (len + 1)) = cap - len by omega, ha1] at s2
  rw [s1, s2]

private theorem ptsTo_split_u64_triple (p : BitVec 64) (dq : Dfrac) (raw24 : List (BitVec 8))
    (h24 : raw24.length = 24) :
    ptsTo p dq raw24 =
      (ptsToU64 p dq (Arm64.word64OfBytesLE raw24 0) ∗
       ptsToU64 (p + 8#64) dq (Arm64.word64OfBytesLE raw24 8) ∗
       ptsToU64 (p + 16#64) dq (Arm64.word64OfBytesLE raw24 16)) := by
  have hw0 : leBytes64 (Arm64.word64OfBytesLE raw24 0) = raw24.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw24) (off := 0) (by omega)
  have hw8 : leBytes64 (Arm64.word64OfBytesLE raw24 8) = (raw24.drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw24) (off := 8) (by omega)
  have hw16 : leBytes64 (Arm64.word64OfBytesLE raw24 16) = (raw24.drop 16).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw24) (off := 16) (by omega)
  have hcat : raw24 = leBytes64 (Arm64.word64OfBytesLE raw24 0) ++
      (leBytes64 (Arm64.word64OfBytesLE raw24 8) ++ leBytes64 (Arm64.word64OfBytesLE raw24 16)) := by
    rw [hw0, hw8, hw16]
    have hdrop16 : (raw24.drop 16).take 8 = raw24.drop 16 :=
      List.take_of_length_le (by simp [h24])
    rw [hdrop16, show raw24.drop 16 = (raw24.drop 8).drop 8 by simp [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hcat]
  rw [ptsTo_append (addr := p) (dq := dq) (by simp [leBytes64])]
  simp only [show ∀ v : BitVec 64, (leBytes64 v).length = 8 from fun _ => rfl]
  rw [ptsTo_append (addr := p + 8#64) (dq := dq) (by simp [leBytes64])]
  have ha16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  simp only [show ∀ v : BitVec 64, (leBytes64 v).length = 8 from fun _ => rfl, ha16]
  rfl

private theorem sso_pack24 (p : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8))
    (hle : bs.length ≤ 22) (hpad : pad.length = 22 - bs.length) :
    (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (p + 1#64) dq bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq pad) =
    ptsTo p dq (([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ ([0#8] ++ pad)) := by
  have ha1 : p + 1#64 + BitVec.ofNat 64 bs.length = p + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have ha2 : p + BitVec.ofNat 64 (bs.length + 1) + 1#64 = p + BitVec.ofNat 64 (bs.length + 2) := by bv_omega
  have h1 : ptsTo p dq ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) =
      (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (p + 1#64) dq bs) := by
    rw [ptsTo_append (addr := p) (dq := dq) (by simp; omega)]
    rfl
  have h2 : ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq ([0#8] ++ pad) =
      (ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
       ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq pad) := by
    rw [ptsTo_append (addr := p + BitVec.ofNat 64 (bs.length + 1)) (dq := dq) (by simp [hpad]; omega)]
    simp only [List.length_singleton, ha2]
    rfl
  rw [ptsTo_append (addr := p) (dq := dq) (by simp [hpad]; omega)]
  have hlen1 : ([BitVec.ofNat 8 (bs.length * 2)] ++ bs).length = bs.length + 1 := by simp
  rw [hlen1, h1, h2]
  sep_perm

private theorem libcxxStringSsoAt_of_append {p : BitVec 64} {bs srcBs : List (BitVec 8)}
    (hfit : bs.length + srcBs.length ≤ 22) :
    (ptsToU8 p .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
     ptsTo (p + 1#64) .full bs ∗
     ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) (22 - (bs.length + srcBs.length))) ⊢
      LibcxxStringSsoAt p (bs ++ srcBs) := by
  unfold LibcxxStringSsoAt
  simp only [List.length_append]
  have ha1 : p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) =
      p + BitVec.ofNat 64 (bs.length + srcBs.length + 1) := by bv_omega
  have hjoin : (ptsTo (p + 1#64) .full bs ∗ ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs) =
      ptsTo (p + 1#64) .full (bs ++ srcBs) := by
    rw [ptsTo_append (addr := p + 1#64) (dq := .full) (by simp; omega)]
  rw [ha1, ← hjoin]
  exact pure_sepConj_intro_left hfit (by sep_perm)

private theorem libcxxStringLongAt_of_append {block : BitVec 64 → Nat → SepProp}
    {p dataPtr : BitVec 64} {bs srcBs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (h24 : 24 ≤ cap) (hlt : bs.length + srcBs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
     ptsToU64 (p + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) (cap - (bs.length + srcBs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringLongAt block p (bs ++ srcBs) cap dataPtr := by
  unfold LibcxxStringLongAt
  have hcap64 : cap < 2 ^ 64 := user_va_lt_2_64 (by omega)
  simp only [List.length_append]
  have hjoin : (ptsTo dataPtr .full bs ∗
      ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8) =
      ptsTo dataPtr .full ((bs ++ srcBs) ++ [0#8]) := by
    rw [ptsTo_append (addr := dataPtr) (dq := .full) (by simp; omega),
      ptsTo_append (addr := dataPtr) (dq := .full) (by simp; omega)]
    simp only [List.length_append]
    unfold ptsToU8
    sep_perm
  refine pure_sepConj_intro_left ⟨heven, h24, hlt, hne, hva⟩ ?_
  rw [← hjoin]
  sep_perm

/-! ### Live-Veneer Transport Across Canonical Pullback Placements -/

private theorem stringCstrCtorEh_off90_not_live :
    ¬ isLiveAtomOffset stringCstrCtorEh_hints 0x90 := by
  unfold isLiveAtomOffset
  rintro ⟨b, hbMem, hDead, hLo, hHi⟩
  simp only [stringCstrCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hbMem
  rcases hbMem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem stringCstrCtorEhCanonAtom_relocs_eq :
    stringCstrCtorEhCanonAtom.relocs = [
      { offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 },
      { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x90, kind := .call26, target := .sym stringEhThrowLenSym true, addend := 0 }
    ] := rfl

private theorem stringCstrCtorEh_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStringCstrCtorEhAtom real = true) :
    StringCstrCtorEhLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded stringCstrCtorEhCanonAtom stringCstrCtorEh_hints
        (stringCstrCtorEhPlacement pl real.id (real.relocs.getD 3 stringEhDummyReloc)) := by
  unfold isStringCstrCtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, hR1⟩, hR2⟩, _⟩, _⟩, _⟩ := hMatch
  have hMems :
      ({ offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 } : RelocSite) ∈ real.relocs ∧
      ({ offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 } : RelocSite) ∈ real.relocs ∧
      ({ offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 } : RelocSite) ∈ real.relocs := by
    rcases hRs : real.relocs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
    all_goals try (rw [hRs] at hLen; simp at hLen)
    · rw [hRs] at hR0 hR1 hR2
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2
      subst hR0 hR1 hR2
      exact ⟨by simp, by simp, by simp⟩
  obtain ⟨hMem0, hMem1, hMem2⟩ := hMems
  let r3 := real.relocs.getD 3 stringEhDummyReloc
  let pl' := stringCstrCtorEhPlacement pl real.id r3
  have hidEq : stringCstrCtorEhCanonAtom.id = canonStringCstrCtorEhId := rfl
  unfold StringCstrCtorEhLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, _, hLive, hVen⟩ => ?_
  have hVen' : pl.veneerAt real.id r.offset = some v := by
    rw [hidEq] at hVen
    simpa only [pl', stringCstrCtorEhPlacement_veneerAt] using hVen
  rw [stringCstrCtorEhCanonAtom_relocs_eq] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · have hres : pl'.resolveTarget (.sym "strlen" false) 0 = pl.resolveTarget (.sym "strlen" false) 0 := by
      simp only [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        stringCstrCtorEhPlacement_symAddr_strlen]
    let r0 : RelocSite := { offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 }
    have hp0 : r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
        (r0.offset = 0x1c ∨ r0.offset = 0x58 ∨ r0.offset = 0x78) ∧
        pl.veneerAt real.id r0.offset = some v := ⟨hMem0, Or.inl rfl, Or.inl rfl, hVen'⟩
    refine Entails.trans (sepForall_elim _ r0) ?_
    refine Entails.trans (sepForall_elim _ v) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro hp0)) (Entails.trans (sepImp_mp _ _) ?_)
    change _ ⊢ ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl'.resolveTarget (.sym "strlen" false) 0)
    rw [hres]
    exact Entails.refl _
  · have hres : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.resolveTarget (.sym "_Znwm" false) 0 := by
      simp only [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        stringCstrCtorEhPlacement_symAddr_new]
    let r1 : RelocSite := { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
    have hp1 : r1 ∈ real.relocs ∧ (r1.kind = .call26 ∨ r1.kind = .jump26) ∧
        (r1.offset = 0x1c ∨ r1.offset = 0x58 ∨ r1.offset = 0x78) ∧
        pl.veneerAt real.id r1.offset = some v := ⟨hMem1, Or.inl rfl, Or.inr (Or.inl rfl), hVen'⟩
    refine Entails.trans (sepForall_elim _ r1) ?_
    refine Entails.trans (sepForall_elim _ v) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro hp1)) (Entails.trans (sepImp_mp _ _) ?_)
    change _ ⊢ ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl'.resolveTarget (.sym "_Znwm" false) 0)
    rw [hres]
    exact Entails.refl _
  · have hres : pl'.resolveTarget (.sym "memmove" false) 0 = pl.resolveTarget (.sym "memmove" false) 0 := by
      simp only [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        stringCstrCtorEhPlacement_symAddr_memmove]
    let r2 : RelocSite := { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 }
    have hp2 : r2 ∈ real.relocs ∧ (r2.kind = .call26 ∨ r2.kind = .jump26) ∧
        (r2.offset = 0x1c ∨ r2.offset = 0x58 ∨ r2.offset = 0x78) ∧
        pl.veneerAt real.id r2.offset = some v := ⟨hMem2, Or.inl rfl, Or.inr (Or.inr rfl), hVen'⟩
    refine Entails.trans (sepForall_elim _ r2) ?_
    refine Entails.trans (sepForall_elim _ v) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro hp2)) (Entails.trans (sepImp_mp _ _) ?_)
    change _ ⊢ ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl'.resolveTarget (.sym "memmove" false) 0)
    rw [hres]
    exact Entails.refl _
  · exact absurd hLive stringCstrCtorEh_off90_not_live

private theorem stringAppendStrEh_pull_veneers {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStringAppendStrEhAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stringAppendStrEhCanonAtom
        (pullPlacement0 pl (stringEhIdMap1 canonStringAppendStrEhId real.id) id) := by
  unfold isStringAppendStrEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := stringEhIdMap1 canonStringAppendStrEhId real.id
  let pl' := pullPlacement0 pl idMap id
  have hid : idMap stringAppendStrEhCanonAtom.id = real.id := by
    simp [idMap, stringEhIdMap1, stringAppendStrEhCanonAtom]
  unfold AtomVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hMem, hKind, hVen⟩
  have hmem' : remapReloc0 idMap id r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hkind' : (remapReloc0 idMap id r).kind = .call26 ∨
      (remapReloc0 idMap id r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hven' : pl.veneerAt real.id (remapReloc0 idMap id r).offset = some v := by
    change pl.veneerAt real.id r.offset = some v
    have hVen0 : pl.veneerAt (idMap stringAppendStrEhCanonAtom.id) r.offset = some v := hVen
    rwa [hid] at hVen0
  have hres : pl'.resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap id r).target (remapReloc0 idMap id r).addend := by
    simp [pl', pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm have hAll from hyp hV
  have hstep :
      (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
        ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
         pl.veneerAt real.id r0.offset = some v0⌝ -∗
        (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v (pl.resolveTarget (remapReloc0 idMap id r).target (remapReloc0 idMap id r).addend)) := by
    refine Entails.trans (sepForall_elim _ (remapReloc0 idMap id r)) ?_
    refine Entails.trans (sepForall_elim _ v) ?_
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hmem', hkind', hven'⟩)) (sepImp_mp _ _))
  ipm goal apply by hstep
  ipm goal exact hAll

/-! ## 5. ProofLib V5 Tier-0 (`MidProg`) Machine-Code Proof for `basic_string(const char*)` -/

private def cstrCtorStrlenPreFn (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp) : List (BitVec 64) → SepProp
  | [p] => ⌜cstrPre p⌝ ∗ ptsTo p dq s ∗ cstrTail p
  | _ => ⌜False⌝

private def cstrCtorStrlenPostFn (dq : Dfrac) (s : List (BitVec 8))
    (cstrTail : BitVec 64 → SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [p], [r] => ⌜r = BitVec.ofNat 64 s.length⌝ ∗ ptsTo p dq s ∗ cstrTail p
  | _, _ => ⌜False⌝

private def cstrCtorNewPreFn (allocPre : SepProp) (cap : Nat) : List (BitVec 64) → SepProp
  | [sz] => ⌜sz = BitVec.ofNat 64 cap⌝ ∗ allocPre
  | _ => ⌜False⌝

private def cstrCtorNewPostFn (allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [dataPtr] =>
      ⌜dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit dataPtr cap ∗
      block dataPtr cap ∗
      allocPost
  | _, _ => ⌜False⌝

private def ehMemmovePreFn (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
      ⌜srcBs.length = len.toNat ∧
        dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len.toNat ∗
      ptsTo src dq srcBs
  | _ => ⌜False⌝

private def ehMemmovePostFn (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
  | _, _ => ⌜False⌝

public section

/-- Allocator-parametric exact-mode `AbiCallOk` proof for any matched `-fexceptions`
    `basic_string<char>::basic_string(const char*)` (`C2`, 37 insns) atom under live-only
    veneers (`0x1c`, `0x58`, `0x78`; dead `0x90` unconstrained). -/
theorem string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringCstrCtorEhRawExactSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) := by
  let pl' := stringCstrCtorEhPlacement pl real.id (real.relocs.getD 3 stringEhDummyReloc)
  let cap := Pure.alignAllocSize s.length
  let maxCallee := Nat.max newStack (Nat.max strlenStack memmoveStack)
  let strlenCallee : Arm64ExtCallee onExit ctx stringCstrCtorEh_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "strlen")
      (cstrCtorStrlenPreFn dq s cstrPre cstrTail)
      (cstrCtorStrlenPostFn dq s cstrTail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hstrlen
  let newCallee : Arm64ExtCallee onExit ctx stringCstrCtorEh_ccTable .sysv :=
    if hLong : Pure.SSO_MAX_LEN < s.length then
      Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr "_Znwm")
        (cstrCtorNewPreFn allocPre cap) (cstrCtorNewPostFn allocPost block cap)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hnew hLong)
    else
      Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr "_Znwm")
        (fun _ => ⌜False⌝) (fun _ _ => emp)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (abiCallOk_false_spec newStack)
  let memCallee : Arm64ExtCallee onExit ctx stringCstrCtorEh_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 2 2 3 0 (pl.symAddr "memmove")
      (ehMemmovePreFn dq s) (ehMemmovePostFn dq s)
      (fun _ => Entails.refl _)
      (fun rb rb' => by
        change (ptsTo rb.x0 .full s ∗ ptsTo rb.x1 dq s ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          (ptsTo rb.x0 .full s ∗ ptsTo rb.x1 dq s)
        exact sepConj_mono_right _ (sepConj_elim_left _ _))
      hmemmove
  let callees : List (Arm64ExtCallee onExit ctx stringCstrCtorEh_ccTable .sysv) :=
    [strlenCallee, newCallee, memCallee]
  have hStack0 : Arm64ExtCallee.stackOf 3 (48 + maxCallee) callees 0 ≤ maxCallee := by
    dsimp only [callees, strlenCallee, maxCallee]
    simp only [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringCstrCtorEhStrlenSpec]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hStack1 : Arm64ExtCallee.stackOf 3 (48 + maxCallee) callees 1 ≤ maxCallee := by
    dsimp only [callees, strlenCallee, newCallee, maxCallee]; split <;>
      simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringCstrCtorEhNewSpec,
        Nat.le_max_left]
  have hStack2 : Arm64ExtCallee.stackOf 3 (48 + maxCallee) callees 2 ≤ maxCallee := by
    dsimp only [callees, strlenCallee, newCallee, memCallee, maxCallee]; split <;>
      · simp only [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringEhMemmoveSpec, beq_iff_eq]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hAddr0 : Arm64ExtCallee.symAddrOf 3 (pl.atomAddr real.id) callees (fun _ => 0#64) 0 =
      pl.symAddr "strlen" := by
    simp [callees, strlenCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  have hAddr1 : Arm64ExtCallee.symAddrOf 3 (pl.atomAddr real.id) callees (fun _ => 0#64) 1 =
      pl.symAddr "_Znwm" := by
    dsimp only [callees, strlenCallee, newCallee]; split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  have hAddr2 : Arm64ExtCallee.symAddrOf 3 (pl.atomAddr real.id) callees (fun _ => 0#64) 2 =
      pl.symAddr "memmove" := by
    dsimp only [callees, strlenCallee, newCallee, memCallee]; split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  refine abiCallOk_of_midFn_ext 3 0 2 0 stringCstrCtorEh_l2 callees (48 + maxCallee)
    (fun
      | [dst, src] =>
          ⌜cstrPre src⌝ ∗ ptsToUninit dst 24 ∗ ptsTo src dq s ∗ cstrTail src ∗ allocPre
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src], [] =>
          (if s.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt dst s
           else ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block dst s cap dataPtr) ∗
          ptsTo src dq s ∗ cstrTail src ∗
          (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLo := stringCstrCtorEh_lowerSoundWith_liveVeneers onExit pl' ctx envCtx maxCallee
        (fun d => Arm64ExtCallee.stackOf 3 (48 + maxCallee) callees d.sym)
        (Entails.trans hcode (stringCstrCtorEh_atomCodeLoaded hMatch))
        (Entails.trans hven (stringCstrCtorEh_pull_liveVeneers hMatch))
        (fun d hd => by
          simp only [stringCstrCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · exact hStack0
          · exact hStack1
          · exact hStack2)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun desc hd => by
          simp only [stringCstrCtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · refine ⟨rfl, rfl, ?_⟩
            simp [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase, hAddr0]
          · refine ⟨rfl, rfl, ?_⟩
            simp [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase, hAddr1]
          · refine ⟨rfl, rfl, ?_⟩
            simp [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase, hAddr2]))
      have hCc : stringCstrCtorEh_cc = aapcs64CallConv 2 0 0 0 false := by decide
      have hEnt : pl'.atomAddr stringCstrCtorEhCanonAtom.id = pl.atomAddr real.id :=
        stringCstrCtorEhPlacement_atomAddr pl real.id (real.relocs.getD 3 stringEhDummyReloc)
      simpa [hCc, hEnt, stringCstrCtorEh_hints] using hLo)
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left fun hcpre => ?_
          refine ptsToUninit_va_extract (by omega) fun hdst_va => ?_
          have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
          have hSrcBounds : (ptsTo src dq s ∗ (ptsToUninit dst 24 ∗ cstrTail src ∗ allocPre)) ⊢
              ⌜s.length + 9 < 2 ^ 64 ∧ src.toNat + s.length ≤ 2 ^ 64⌝ ∗
              (ptsTo src dq s ∗ (ptsToUninit dst 24 ∗ cstrTail src ∗ allocPre)) := by
            by_cases hnil : s = []
            · subst hnil
              exact pure_sepConj_intro_left ⟨by decide, by have := src.isLt; simp; omega⟩
                (Entails.refl _)
            · refine ptsTo_va_extract hnil fun hsrc_va => ?_
              have hs64 : src.toNat + s.length ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
              have hsmall : s.length + 9 < 2 ^ 64 := by unfold USER_VA_LIMIT at hsrc_va; omega
              exact pure_sepConj_intro_left ⟨hsmall, hs64⟩ (Entails.refl _)
          refine Entails.trans (by sep_perm) (Entails.trans hSrcBounds ?_)
          refine pure_sepConj_elim_left fun ⟨hsmall, hsrc_64⟩ => ?_
          have hs_lt64 : s.length < 2 ^ 64 := by omega
          have hsrc_mm : src.toNat + (BitVec.ofNat 64 s.length).toNat ≤ 2 ^ 64 := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64]; exact hsrc_64
          prog_inline
          intro ab _
          prog_steps_block
          prog_ext_call! => rLen
          refine Entails.trans (by sep_perm : _ ⊢ ⌜rLen = BitVec.ofNat 64 s.length⌝ ∗ _)
            (pure_sepConj_elim_left fun hrLen => ?_)
          subst hrLen
          prog_steps_block
          prog_branch
          · exfalso
            rename_i hOvf
            simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64,
              Nat.mod_eq_of_lt (show 9 < 2 ^ 64 by decide), decide_eq_true_eq] at hOvf
            omega
          · prog_steps_block
            by_cases hsso : s.length ≤ Pure.SSO_MAX_LEN
            · -- SSO path (`s.length ≤ 22`)
              have hsso22 : s.length ≤ 22 := hsso
              prog_branch
              rw [uninit24_split_sso_cstr dst hsso22]
              prog_steps_block
              have hHdrByte : (((BitVec.ofNat 64 s.length).truncate 32) <<< 1).truncate 8 =
                  BitVec.ofNat 8 (s.length * 2) := sso_lsl1_byte hsso22
              have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hDstMm : (dst + 1#64).toNat + (BitVec.ofNat 64 s.length).toNat ≤ 2 ^ 64 := by
                rw [hDst1Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64]; omega
              rw [hHdrByte, encodeLE_w8_int]
              prog_steps_block
              have hLenToNat : (BitVec.ofNat 64 s.length).toNat = s.length := by
                simp [Nat.mod_eq_of_lt hs_lt64]
              have hUninitLen : ptsToUninit (dst + 1#64) s.length =
                  ptsToUninit (dst + 1#64) (BitVec.ofNat 64 s.length).toNat := by
                rw [hLenToNat]
              rw [hUninitLen]
              prog_ext_call! => _
              prog_steps_block
              dsimp only [matchGprList]
              rw [encodeLE_w8_int]
              simp only [hsso, ↓reduceIte]
              have ha1 : dst + 1#64 + BitVec.ofNat 64 s.length =
                  dst + BitVec.ofNat 64 (s.length + 1) := by bv_omega
              rw [ha1]
              unfold LibcxxStringSsoAt ptsToU8
              exact Entails.trans (pure_sepConj_intro_left hsso22 (Entails.refl _)) (by sep_perm)
            · -- Long path (`22 < s.length`)
              have hgt : Pure.SSO_MAX_LEN < s.length := by omega
              have hgt22 : 22 < s.length := hgt
              have hcap_ge : s.length + 1 ≤ cap := Pure.alignAllocSize_ge s.length
              have hcap_even : cap % 2 = 0 := Pure.alignAllocSize_even s.length
              have hcap_gt24 : 24 < cap := Pure.alignAllocSize_gt_24 hgt
              have hcap_lt64 : cap < 2 ^ 64 := alignAllocSize_lt_2_64 hsmall
              prog_branch
              prog_steps_block
              have hCapEq :
                  (if ((BitVec.ofNat 64 s.length &&& 0xfffffffffffffff8#64) + 8#64 == 24#64) = true
                    then 26#64
                    else (BitVec.ofNat 64 s.length &&& 0xfffffffffffffff8#64) + 8#64) =
                    BitVec.ofNat 64 cap := by
                have h := Pure.alignAllocSize_bv64 (n := BitVec.ofNat 64 s.length)
                  (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64]; omega)
                simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64] using h
              rw [hCapEq]
              dsimp only [callees, newCallee]
              rw [dite_eq_left hgt]
              prog_ext_call! => dataPtr
              refine Entails.trans (by sep_perm : _ ⊢
                  ⌜dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _)
                (pure_sepConj_elim_left fun ⟨hdNe, hdVa⟩ => ?_)
              have hd64 : dataPtr.toNat + cap ≤ 2 ^ 64 := user_va_le_2_64 hdVa
              rw [uninit24_split_8_8_8 dst,
                uninit_cap_split_cstr dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
              prog_steps_block
              prog_steps_block
              have hLenToNat : (BitVec.ofNat 64 s.length).toNat = s.length := by
                simp [Nat.mod_eq_of_lt hs_lt64]
              have hDstMm : dataPtr.toNat + (BitVec.ofNat 64 s.length).toNat ≤ 2 ^ 64 := by
                rw [hLenToNat]; omega
              have hUninitLen : ptsToUninit dataPtr s.length =
                  ptsToUninit dataPtr (BitVec.ofNat 64 s.length).toNat := by
                rw [hLenToNat]
              rw [hUninitLen]
              prog_ext_call! => _
              prog_steps_block
              dsimp only [matchGprList]
              rw [encodeLE_w8_int]
              simp only [hsso, ↓reduceIte]
              have hLong := libcxxStringLongAt_of_alloc (block := block) (strPtr := dst)
                (bs := s) (cap := cap) (dataPtr := dataPtr)
                hcap_even (by omega) (by omega) hdNe hdVa
              have hJoin : (ptsTo dataPtr .full s ∗ ptsTo (dataPtr + BitVec.ofNat 64 s.length) .full [0#8]) =
                  ptsTo dataPtr .full (s ++ [0#8]) := by
                rw [ptsTo_append (addr := dataPtr) (dq := .full) (by simp; omega)]
              refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 cap ||| 1#64) ∗
                  ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 s.length) ∗
                  ptsToU64 (dst + 16#64) .full dataPtr ∗
                  ptsTo dataPtr .full (s ++ [0#8]) ∗
                  ptsToUninit (dataPtr + BitVec.ofNat 64 (s.length + 1)) (cap - (s.length + 1)) ∗
                  block dataPtr cap) ∗
                  (ptsTo src dq s ∗ cstrTail src ∗ allocPost))
                (by rw [← hJoin]; simp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm) ?_
              exact Entails.trans
                (sepConj_mono_left _ (Entails.trans hLong (sepExists_intro _ dataPtr)))
                (by sep_perm))
    (hStack := Nat.le_refl _)
    (hNodup := by
      dsimp only [callees, List.map, strlenCallee, newCallee, memCallee]
      split <;> simp [Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by
      dsimp only [callees, List.map, strlenCallee, newCallee, memCallee]
      split <;> simp [Arm64ExtCallee.ofAbiCallOk])

/-- V2 `FnSpecAt` twin of `string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok`. -/
theorem string_cstr_ctor_eh_raw_exact_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringCstrCtorEhRawExactCallSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok block allocPre allocPost dq s
      cstrPre cstrTail newStack strlenStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

/-- Full-veneer `AbiCallOk` twin of `string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok`. -/
theorem string_cstr_ctor_eh_raw_exact_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringCstrCtorEhRawExactSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) :=
  string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok block allocPre allocPost dq s cstrPre cstrTail
    newStack strlenStack memmoveStack hMatch hcode
    (Entails.trans hven stringCstrCtorEhLiveVeneersLoaded_of_atomVeneersLoaded)
    hstrlen hnew hmemmove

/-- Full-veneer `FnSpecAt` twin of `string_cstr_ctor_eh_raw_exact_liveVeneers_fnSpecAt`. -/
theorem string_cstr_ctor_eh_raw_exact_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringCstrCtorEhRawExactCallSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (string_cstr_ctor_eh_raw_exact_abi_ok block allocPre allocPost dq s cstrPre cstrTail
      newStack strlenStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

/-- Unified `LibcxxStringAt` `AbiCallOk` export for `basic_string(const char*)` (`C2`). -/
theorem string_cstr_ctor_eh_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringCstrCtorEhRawSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) := by
  refine AbiCallOk.conseq
    (spec := stringCstrCtorEhRawExactSpec block allocPre allocPost dq s cstrPre cstrTail
      newStack strlenStack memmoveStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb _ => ?_)
    (string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok block allocPre allocPost dq s
      cstrPre cstrTail newStack strlenStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)
  dsimp only [stringCstrCtorEhRawExactSpec, stringCstrCtorEhRawSpec]
  refine sepConj_mono_left _ ?_
  split
  · exact libcxxStringAt_of_sso block rb.x0 s
  · exact sepExists_elim fun dataPtr =>
      libcxxStringAt_of_long block rb.x0 s (Pure.alignAllocSize s.length) dataPtr

/-- Unified `LibcxxStringAt` `FnSpecAt` export for `basic_string(const char*)` (`C2`). -/
theorem string_cstr_ctor_eh_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s : List (BitVec 8))
    (cstrPre : BitVec 64 → Prop) (cstrTail : BitVec 64 → SepProp)
    (newStack : Nat) (strlenStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (stringCstrCtorEhStrlenSpec dq s cstrPre cstrTail strlenStack))
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringCstrCtorEhRawCallSpec block allocPre allocPost dq s cstrPre cstrTail
        newStack strlenStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (string_cstr_ctor_eh_raw_liveVeneers_abi_ok block allocPre allocPost dq s cstrPre cstrTail
      newStack strlenStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

/-- Capacity-exact `LibcxxStringCapAt` `AbiCallOk` export for `basic_string(const char*)` (`C2`)
    specialized to `strlenAlignedCallSpec dq s pad` and `stringEhMemmoveSpec dq s memmoveStack`. -/
theorem string_cstr_ctor_eh_cap_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringCstrCtorEhCapSpec block allocPre allocPost dq s pad newStack memmoveStack) := by
  refine AbiCallOk.conseq
    (spec := stringCstrCtorEhRawExactSpec block allocPre allocPost dq s
      (fun p => strlenAlignedTailOk p s pad)
      (fun p => ptsTo (p + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad))
      newStack 0 memmoveStack)
    (by simp only [stringCstrCtorEhRawExactSpec, stringCstrCtorEhCapSpec,
      stringCstrCtorEhStackNeed, Nat.zero_max]; exact Nat.le_refl _)
    (fun rb => ?_) (fun rb _ => ?_)
    (string_cstr_ctor_eh_raw_exact_liveVeneers_abi_ok block allocPre allocPost dq s
      (fun p => strlenAlignedTailOk p s pad)
      (fun p => ptsTo (p + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad))
      newStack 0 memmoveStack hMatch hcode hven
      (stringCstrCtorEhStrlen_of_aligned hstrlen) hnew hmemmove)
  · dsimp only [stringCstrCtorEhRawExactSpec, stringCstrCtorEhCapSpec]
    refine pure_sepConj_elim_left fun hok => ?_
    have hsp : ptsTo rb.x1 dq (s ++ [0#8] ++ pad) =
        (ptsTo rb.x1 dq s ∗ ptsTo (rb.x1 + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad)) := by
      rw [List.append_assoc]
      exact ptsTo_append (addr := rb.x1) (dq := dq) (bs1 := s) (bs2 := [0#8] ++ pad)
        (by have := hok.2.1; simp; omega)
    rw [hsp]
    exact pure_sepConj_intro_left hok (by sep_perm)
  · dsimp only [stringCstrCtorEhRawExactSpec, stringCstrCtorEhCapSpec]
    have hStr :
        (if s.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 s
         else ∃ₛ dataPtr : BitVec 64,
           LibcxxStringLongAt block rb.x0 s (Pure.alignAllocSize s.length) dataPtr) ⊢
        LibcxxStringCapAt block rb.x0 s
          (if s.length ≤ Pure.SSO_MAX_LEN then 22 else Pure.alignAllocSize s.length) := by
      split
      · exact libcxxStringCapAt_of_sso block rb.x0 s
      · exact sepExists_elim fun dataPtr =>
          libcxxStringCapAt_of_long block rb.x0 s (Pure.alignAllocSize s.length) dataPtr
    refine Entails.trans (by sep_perm :
        _ ⊢ (if s.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 s
             else ∃ₛ dataPtr : BitVec 64,
               LibcxxStringLongAt block rb.x0 s (Pure.alignAllocSize s.length) dataPtr) ∗
            (ptsTo rb.x1 dq s ∗ ptsTo (rb.x1 + BitVec.ofNat 64 s.length) dq ([0#8] ++ pad)) ∗
            (if s.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)) ?_
    exact sepConj_mono hStr (sepConj_mono ptsTo_join_cstr (Entails.refl _))

/-- V2 `FnSpecAt` twin of `string_cstr_ctor_eh_cap_liveVeneers_abi_ok`. -/
theorem string_cstr_ctor_eh_cap_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringCstrCtorEhCapCallSpec block allocPre allocPost dq s pad newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (string_cstr_ctor_eh_cap_liveVeneers_abi_ok block allocPre allocPost dq s pad
      newStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

/-- Unified `LibcxxStringAt` `AbiCallOk` export for `basic_string(const char*)` (`C2`)
    specialized to `strlenAlignedCallSpec dq s pad`. -/
theorem string_cstr_ctor_eh_aligned_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringCstrCtorEhAlignedSpec block allocPre allocPost dq s pad newStack memmoveStack) :=
  AbiCallOk.conseq
    (spec := stringCstrCtorEhCapSpec block allocPre allocPost dq s pad newStack memmoveStack)
    (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun rb _ => sepConj_mono_left _ (libcxxStringCapAt_to_stringAt block rb.x0 s _))
    (string_cstr_ctor_eh_cap_liveVeneers_abi_ok block allocPre allocPost dq s pad
      newStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

/-- Unified `LibcxxStringAt` `FnSpecAt` export for `basic_string(const char*)` (`C2`)
    specialized to `strlenAlignedCallSpec dq s pad`. -/
theorem string_cstr_ctor_eh_aligned_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0)
    (hMatch : isStringCstrCtorEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ StringCstrCtorEhLiveVeneersLoaded real pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec)
    (hnew : Pure.SSO_MAX_LEN < s.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringCstrCtorEhNewSpec allocPre allocPost block (Pure.alignAllocSize s.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringEhMemmoveSpec dq s memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringCstrCtorEhAlignedCallSpec block allocPre allocPost dq s pad newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (string_cstr_ctor_eh_aligned_liveVeneers_abi_ok block allocPre allocPost dq s pad
      newStack memmoveStack hMatch hcode hven hstrlen hnew hmemmove)

end -- public section

/-! ## 6. ProofLib V5 Tier-0 (`MidProg`) Machine-Code Proof for `basic_string::append(const basic_string&)` -/

/-- Unified 3×`u64` header view of an owning `LibcxxStringCapAt block p bs cap` (both SSO & Long)
    for direct V5 `MidProg` loads and in-place append updates. -/
private structure Dst24View (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) where
  isSso : Bool
  b0 : BitVec 8
  w0 : BitVec 64
  w8 : BitVec 64
  w16 : BitVec 64
  dataPtr : BitVec 64
  rest : SepProp
  hBsLt64 : bs.length < 2 ^ 64
  hBsLeVa : bs.length ≤ USER_VA_LIMIT
  hUcapLt64 : stringEhUsableCap cap < 2 ^ 64
  hUcapGe22 : 22 ≤ stringEhUsableCap cap
  hBsLeUcap : bs.length ≤ stringEhUsableCap cap
  hDataVaCap : dataPtr.toNat + stringEhUsableCap cap ≤ 2 ^ 64
  hW0B0 : BitVec.truncate 8 w0 = b0
  hB0Lsb : b0.getLsbD 0 = !isSso
  hW0And1 : (w0 &&& 1#64 == 0#64) = isSso
  hLenW0 : (if isSso then (w0 >>> (1 : Nat) &&& 0x7f#64) else w8) = BitVec.ofNat 64 bs.length
  hUcap : (if isSso then 22#64 else (w0 &&& 0xfffffffffffffffe#64) - 1#64) =
    BitVec.ofNat 64 (stringEhUsableCap cap)
  hPtr : (if !isSso then w16 else p + 1#64) = dataPtr
  hClose : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗ rest) ⊢
    |==> LibcxxStringCapAt block p bs cap
  hAppendPrep : ∀ (srcBs : List (BitVec 8)), 1 ≤ srcBs.length → bs.length + srcBs.length ≤ stringEhUsableCap cap →
    ∃ Fapp : SepProp,
      ((ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗ rest) ⊢
        ((|==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) srcBs.length) ∗
         ptsToU8 p .full b0 ∗
         (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1) ∗ Fapp)) ∧
      (isSso = true →
        (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
         ptsToU8 p .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
         ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗ Fapp) ⊢
        |==> LibcxxStringCapAt block p (bs ++ srcBs) cap) ∧
      (isSso = false →
        ∃ FappL : SepProp,
          Fapp = (ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ FappL) ∧
          ((ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
            ptsToU8 p .full b0 ∗
            ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
            ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗ FappL) ⊢
           LibcxxStringCapAt block p (bs ++ srcBs) cap))

/-- Unified 3×`u64` header view of a fractional read-only `LibcxxStringCapRoPtrAt p dq bs cap buf`
    (both SSO & Long) for direct V5 `MidProg` loads without modifying `src`. -/
private structure Src24View (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (buf : BitVec 64) where
  isSso : Bool
  b0 : BitVec 8
  w0 : BitVec 64
  w8 : BitVec 64
  w16 : BitVec 64
  dataPtr : BitVec 64
  rest : SepProp
  restData : SepProp
  hBsLt64 : bs.length < 2 ^ 64
  hBsLeVa : bs.length ≤ USER_VA_LIMIT
  hDataVa : dataPtr.toNat + bs.length ≤ 2 ^ 64
  hW0B0 : BitVec.truncate 8 w0 = b0
  hB0Lsb : b0.getLsbD 0 = !isSso
  hLenB0 : (if isSso then b0.zeroExtend 64 >>> (1 : Nat) else w8) = BitVec.ofNat 64 bs.length
  hPtr : (if !isSso then w16 else p + 1#64) = dataPtr
  hClose : (ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w8 ∗ ptsToU64 (p + 16#64) dq w16 ∗ rest) ⊢
    LibcxxStringCapRoPtrAt p dq bs cap buf
  hToData : (ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w8 ∗ ptsToU64 (p + 16#64) dq w16 ∗ rest) ⊢
    ptsTo dataPtr dq bs ∗ restData
  hCloseData : (ptsTo dataPtr dq bs ∗ restData) ⊢ LibcxxStringCapRoPtrAt p dq bs cap buf

private theorem dst24_open_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → SepProp}
    {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    {F : SepProp}
    (hk : ∀ v : Dst24View block p bs cap,
      (ptsToU64 p .full v.w0 ∗ ptsToU64 (p + 8#64) .full v.w8 ∗
       ptsToU64 (p + 16#64) .full v.w16 ∗ v.rest ∗ F) ⊢
      wpProgCall arm64V4Arch .erased P ext cfg onExit sym cc args k) :
    (LibcxxStringCapAt block p bs cap ∗ F) ⊢
      wpProgCall arm64V4Arch .erased P ext cfg onExit sym cc args k := by
  unfold LibcxxStringCapAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · -- SSO (`cap = 22`)
    unfold LibcxxStringSsoAt
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜cap = 22⌝ ∗ ⌜bs.length ≤ 22⌝ ∗
          ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsToUninit (p + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          ptsTo (p + 1#64) .full bs ∗
          ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ F) ?_
    refine pure_sepConj_elim_left fun hcap22 => pure_sepConj_elim_left fun hle => ?_
    subst hcap22
    refine ptsTo_va_extract (List.cons_ne_nil _ _) fun hp_va => ?_
    have hp64 : p.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hp_va; simp at hp_va; omega
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (p + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (p + 1#64) .full bs ∗
           ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ F)) ?_
    refine wpProgCall_materialize_uninit arm64V4Arch .erased P ext cfg onExit sym cc args k
      (p + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) _ fun pad hpad => ?_
    have hpack := sso_pack24 p .full bs pad hle hpad
    let raw24 := ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ ([0#8] ++ pad)
    have h24 : raw24.length = 24 := by simp [raw24, hpad]; omega
    let b0 := BitVec.ofNat 8 (bs.length * 2)
    let w0 := Arm64.word64OfBytesLE raw24 0
    let w8 := Arm64.word64OfBytesLE raw24 8
    let w16 := Arm64.word64OfBytesLE raw24 16
    have htriple := ptsTo_split_u64_triple p .full raw24 h24
    have hw0_b : leBytes64 w0 = raw24.take 8 := by
      simpa [w0] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw24) (off := 0) (by omega)
    have hw0_b0 : w0.extractLsb' 0 8 = b0 := by
      have hhd := congrArg List.head? hw0_b
      have hcons : raw24 = b0 :: (bs ++ [0#8] ++ pad) := by simp [raw24, b0, List.append_assoc]
      rw [hcons] at hhd
      simpa [leBytes64] using hhd
    have hb0_lsb : b0.getLsbD 0 = false := bv8_mul2_lsb0 bs.length
    have hw0_lsb : w0.getLsbD 0 = false := by
      have : w0.getLsbD 0 = (w0.extractLsb' 0 8).getLsbD 0 := by simp
      rw [this, hw0_b0]; exact hb0_lsb
    have hClose : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗ emp) ⊢
        |==> LibcxxStringCapAt block p bs 22 := by
      rw [sepConj_emp, ← htriple, ← hpack]
      refine Entails.trans ?_ (bupd_mono (libcxxStringCapAt_of_sso block p bs))
      unfold LibcxxStringSsoAt
      have hr : ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad ⊢
          |==> ptsToUninit (p + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
        simpa [hpad] using ptsTo_uninit_of_full (p + BitVec.ofNat 64 (bs.length + 2)) pad
      refine Entails.trans (Q := (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full bs ∗
          ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) ∗
          ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ hr) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono (pure_intro hle) (by sep_perm))
    let view : Dst24View block p bs 22 :=
      { isSso := true, b0, w0, w8, w16, dataPtr := p + 1#64, rest := emp
        hBsLt64 := by omega
        hBsLeVa := by unfold USER_VA_LIMIT; omega
        hUcapLt64 := by simp [stringEhUsableCap]
        hUcapGe22 := by simp [stringEhUsableCap]
        hBsLeUcap := by simpa [stringEhUsableCap] using hle
        hDataVaCap := by
          have : (p + 1#64).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          simp [stringEhUsableCap]; omega
        hW0B0 := by simpa [BitVec.extractLsb'] using hw0_b0
        hB0Lsb := hb0_lsb
        hW0And1 := by
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hw0_lsb
          rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
          rw [show 1 % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod, show 0 % 2 ^ 64 = 0 by decide]; omega
        hLenW0 := by
          simp only [↓reduceIte, bv64_ubfx1_7_eq, hw0_b0, b0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        hUcap := rfl
        hPtr := rfl
        hClose := hClose
        hAppendPrep := fun srcBs hne1 hfit => by
          have hfit22 : bs.length + srcBs.length ≤ 22 := by simpa using hfit
          let tail := [0#8] ++ pad
          let seg_src := tail.take srcBs.length
          let seg_nul := (tail.drop srcBs.length).take 1
          let seg_pad := tail.drop (srcBs.length + 1)
          have htail_len : tail.length = 23 - bs.length := by simp [tail, hpad]; omega
          have hseg_src : seg_src.length = srcBs.length := by simp [seg_src, htail_len]; omega
          have hseg_nul : seg_nul.length = 1 := by simp [seg_nul, htail_len]; omega
          have hseg_pad : seg_pad.length = 22 - (bs.length + srcBs.length) := by simp [seg_pad, htail_len]; omega
          refine ⟨ptsTo (p + 1#64) .full bs ∗
            ptsTo (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full seg_pad, ?_, ?_, fun h => by cases h⟩
          · rw [sepConj_emp, ← htriple, ← hpack]
            have ha1 : p + 1#64 + BitVec.ofNat 64 bs.length = p + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
            have ha2 : p + BitVec.ofNat 64 (bs.length + 1) + 1#64 = p + BitVec.ofNat 64 (bs.length + 2) := by bv_omega
            have hcat : (ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad) =
                (ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full seg_src ∗
                 ptsTo (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full seg_nul ∗
                 ptsTo (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full seg_pad) := by
              have hl : (ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                  ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad) =
                  ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full tail := by
                rw [ha1]; unfold ptsToU8
                rw [ptsTo_append (addr := p + BitVec.ofNat 64 (bs.length + 1)) (dq := .full) (by simp [hpad]; omega)]
                simp only [List.length_singleton, ha2]
              have hlist : tail = seg_src ++ (seg_nul ++ seg_pad) := by
                have h1 : seg_nul ++ seg_pad = tail.drop srcBs.length := by
                  simpa [seg_nul, seg_pad, List.drop_drop] using List.take_append_drop 1 (tail.drop srcBs.length)
                rw [h1, List.take_append_drop]
              have ha_s : p + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
                  p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
              have ha_n : p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) + 1#64 =
                  p + BitVec.ofNat 64 (bs.length + srcBs.length + 2) := by bv_omega
              rw [hl, hlist]
              rw [ptsTo_append (addr := p + 1#64 + BitVec.ofNat 64 bs.length) (dq := .full)
                  (by simp [hseg_src, hseg_nul, hseg_pad]; omega), hseg_src, ha_s]
              rw [ptsTo_append (addr := p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) (dq := .full)
                  (by simp [hseg_nul, hseg_pad]; omega), hseg_nul, ha_n]
            refine Entails.trans (Q := (ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad) ∗
                (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full bs)) (by sep_perm) ?_
            rw [hcat]
            have hu1 : ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full seg_src ⊢
                |==> ptsToUninit (p + 1#64 + BitVec.ofNat 64 bs.length) srcBs.length := by
              rw [← hseg_src]; exact ptsTo_uninit_of_full _ _
            have hu2 : ptsTo (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full seg_nul ⊢
                |==> ptsToUninit (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 := by
              rw [← hseg_nul]; exact ptsTo_uninit_of_full _ _
            refine Entails.trans (Q := ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full seg_src ∗
                (ptsToU8 p .full b0 ∗ (ptsTo (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full seg_nul ∗
                 (ptsTo (p + 1#64) .full bs ∗ ptsTo (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full seg_pad))))
              (by sep_perm) ?_
            exact sepConj_mono hu1 (sepConj_mono_right _ (sepConj_mono_left _ hu2))
          · intro _
            refine Entails.trans ?_ (bupd_mono (libcxxStringCapAt_of_sso block p (bs ++ srcBs)))
            have hup : ptsTo (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full seg_pad ⊢
                |==> ptsToUninit (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) (22 - (bs.length + srcBs.length)) := by
              rw [← hseg_pad]; exact ptsTo_uninit_of_full _ _
            refine Entails.trans (Q := ptsTo (p + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full seg_pad ∗
                (ptsTo (p + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
                 ptsToU8 p .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
                 ptsToU8 (p + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
                 ptsTo (p + 1#64) .full bs)) (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hup) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            exact Entails.trans (by sep_perm) (libcxxStringSsoAt_of_append hfit22) }
    refine Entails.trans ?_ (hk view)
    dsimp only [view]
    change (ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full pad ∗
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full bs ∗
       ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ F)) ⊢ _
    refine Entails.trans (Q := ptsTo p .full raw24 ∗ (emp ∗ F)) (by rw [← hpack]; sep_perm) ?_
    rw [htriple]; sep_perm
  · -- Long (`24 ≤ cap ∧ cap % 2 = 0`)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun ⟨h24, heven⟩ => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr => ?_
    unfold LibcxxStringLongAt
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
          (ptsToU64 p .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (p + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap ∗ F)) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, hlt, hne, hva⟩ => ?_
    have h64_u : USER_VA_LIMIT < 2 ^ 64 := by decide
    let capW := BitVec.ofNat 64 cap ||| 1#64
    let rest := ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗ block dataPtr cap
    have hdata_sp : ptsTo dataPtr .full (bs ++ [0#8]) =
        (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
      ptsTo_append (addr := dataPtr) (dq := .full) (by simp; omega)
    have hClose : (ptsToU64 p .full capW ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (p + 16#64) .full dataPtr ∗ rest) ⊢ |==> LibcxxStringCapAt block p bs cap := by
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (libcxxStringCapAt_of_long block p bs cap dataPtr)
      unfold LibcxxStringLongAt
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono (pure_intro ⟨heven, h24, hlt, hne, hva⟩) (by dsimp only [rest]; sep_perm))
    let view : Dst24View block p bs cap :=
      { isSso := false, b0 := capW.extractLsb' 0 8, w0 := capW,
        w8 := BitVec.ofNat 64 bs.length, w16 := dataPtr, dataPtr, rest
        hBsLt64 := by omega
        hBsLeVa := by omega
        hUcapLt64 := by rw [stringEhUsableCap_long h24]; omega
        hUcapGe22 := by rw [stringEhUsableCap_long h24]; omega
        hBsLeUcap := by rw [stringEhUsableCap_long h24]; omega
        hDataVaCap := by rw [stringEhUsableCap_long h24]; omega
        hW0B0 := by apply BitVec.eq_of_toNat_eq; simp [capW, BitVec.extractLsb', BitVec.truncate]
        hB0Lsb := by simp [capW]
        hW0And1 := by
          rw [beq_eq_false_iff_ne]; intro h
          have := congrArg (fun x : BitVec 64 => x.getLsbD 0) h; simp [capW] at this
        hLenW0 := rfl
        hUcap := by
          simp only [Bool.false_eq_true, ↓reduceIte, stringEhUsableCap_long h24, capW]
          have h1 : (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 := by decide
          rw [h1, long_capWord_mask heven]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
        hPtr := rfl
        hClose := hClose
        hAppendPrep := fun srcBs hne1 hfit => by
          have hfitL : bs.length + srcBs.length ≤ cap - 1 := by rwa [stringEhUsableCap_long h24] at hfit
          let FappL := ptsTo (p + 1#64) .full (leBytes64 capW).tail ∗
            ptsToU64 (p + 16#64) .full dataPtr ∗ ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) (cap - (bs.length + srcBs.length + 1)) ∗
            block dataPtr cap
          refine ⟨ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ FappL, ?_, (fun h => by cases h),
            fun _ => ⟨FappL, rfl, ?_⟩⟩
          · have hsp_u : ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
                (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
                 ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
                 ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) (cap - (bs.length + srcBs.length + 1))) := by
              have s1 := ptsToUninit_split (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)
                (cap - (bs.length + srcBs.length)) (by omega)
              have s2 := ptsToUninit_split (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1
                (cap - (bs.length + srcBs.length + 1)) (by omega)
              have ha_s : dataPtr + BitVec.ofNat 64 (bs.length + 1) + BitVec.ofNat 64 (srcBs.length - 1) =
                  dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
              have ha_n : dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length) + 1#64 =
                  dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1) := by bv_omega
              rw [show (srcBs.length - 1) + (cap - (bs.length + srcBs.length)) = cap - (bs.length + 1) by omega, ha_s] at s1
              rw [show 1 + (cap - (bs.length + srcBs.length + 1)) = cap - (bs.length + srcBs.length) by omega, ha_n] at s2
              rw [s1, s2]
            have hsrc_u : (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)) ⊢
                |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) srcBs.length := by
              have hnul := ptsTo_uninit_of_full (dataPtr + BitVec.ofNat 64 bs.length) [0#8]
              have hjoin := ptsToUninit_split (dataPtr + BitVec.ofNat 64 bs.length) 1 (srcBs.length - 1) (by omega)
              have ha1 : dataPtr + BitVec.ofNat 64 bs.length + 1#64 = dataPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
              rw [ha1, show 1 + (srcBs.length - 1) = srcBs.length by omega] at hjoin
              refine Entails.trans (sepConj_mono_left _ hnul) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
              simp only [List.length_singleton]; rw [← hjoin]; exact Entails.refl _
            rw [ptsToU64_split_byte0 p .full capW]
            dsimp only [rest, FappL]; rw [hdata_sp, hsp_u]
            refine Entails.trans (Q :=
                (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
                 ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)) ∗
                (ptsToU8 p .full (capW.extractLsb' 0 8) ∗
                 (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
                  (ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                   ptsTo (p + 1#64) .full (leBytes64 capW).tail ∗
                   ptsToU64 (p + 16#64) .full dataPtr ∗ ptsTo dataPtr .full bs ∗
                   ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) (cap - (bs.length + srcBs.length + 1)) ∗
                   block dataPtr cap)))) (by sep_perm) ?_
            exact sepConj_mono hsrc_u (sepConj_mono_right _ (sepConj_mono_left _ (bupd_intro _)))
          · refine Entails.trans ?_ (libcxxStringCapAt_of_long block p (bs ++ srcBs) cap dataPtr)
            refine Entails.trans ?_ (libcxxStringLongAt_of_append heven h24 (by omega) hne hva)
            dsimp only [FappL]
            have hcapW : (ptsToU8 p .full (capW.extractLsb' 0 8) ∗ ptsTo (p + 1#64) .full (leBytes64 capW).tail) ⊢
                ptsToU64 p .full capW := by rw [ptsToU64_split_byte0]; exact Entails.refl _
            refine Entails.trans (Q := (ptsToU8 p .full (capW.extractLsb' 0 8) ∗ ptsTo (p + 1#64) .full (leBytes64 capW).tail) ∗ _)
              (by sep_perm) (Entails.trans (sepConj_mono_left _ hcapW) (by sep_perm)) }
    refine Entails.trans ?_ (hk view)
    dsimp only [view, rest]; sep_perm

private theorem src24_open {Q : SepProp}
    {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {cap : Nat} {buf : BitVec 64} {F : SepProp}
    (hk : ∀ v : Src24View p dq bs cap buf,
      (ptsToU64 p dq v.w0 ∗ ptsToU64 (p + 8#64) dq v.w8 ∗
       ptsToU64 (p + 16#64) dq v.w16 ∗ v.rest ∗ F) ⊢ Q) :
    (LibcxxStringCapRoPtrAt p dq bs cap buf ∗ F) ⊢ Q := by
  unfold LibcxxStringCapRoPtrAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · -- SSO (`cap = 22`)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun hcap22 => ?_
    subst hcap22
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun pad => ?_
    unfold LibcxxStringSsoRoAt
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜pad.length = 22 - bs.length⌝ ∗ ⌜bs.length ≤ 22⌝ ∗
          ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (p + 1#64) dq bs ∗
          ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
          ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq pad ∗ F) ?_
    refine pure_sepConj_elim_left fun hpad => pure_sepConj_elim_left fun hle => ?_
    refine ptsTo_va_extract (List.cons_ne_nil _ _) fun hp_va => ?_
    have hp64 : p.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hp_va; simp at hp_va; omega
    have hpack := sso_pack24 p dq bs pad hle hpad
    let raw24 := ([BitVec.ofNat 8 (bs.length * 2)] ++ bs) ++ ([0#8] ++ pad)
    have h24 : raw24.length = 24 := by simp [raw24, hpad]; omega
    let b0 := BitVec.ofNat 8 (bs.length * 2)
    let w0 := Arm64.word64OfBytesLE raw24 0
    let w8 := Arm64.word64OfBytesLE raw24 8
    let w16 := Arm64.word64OfBytesLE raw24 16
    have htriple := ptsTo_split_u64_triple p dq raw24 h24
    have hw0_b : leBytes64 w0 = raw24.take 8 := by
      simpa [w0] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw24) (off := 0) (by omega)
    have hw0_b0 : w0.extractLsb' 0 8 = b0 := by
      have hhd := congrArg List.head? hw0_b
      have hcons : raw24 = b0 :: (bs ++ [0#8] ++ pad) := by simp [raw24, b0, List.append_assoc]
      rw [hcons] at hhd
      simpa [leBytes64] using hhd
    have hb0_lsb : b0.getLsbD 0 = false := bv8_mul2_lsb0 bs.length
    have hClose : (ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w8 ∗ ptsToU64 (p + 16#64) dq w16 ∗ emp) ⊢
        LibcxxStringCapRoPtrAt p dq bs 22 buf := by
      rw [sepConj_emp, ← htriple, ← hpack]
      unfold LibcxxStringCapRoPtrAt LibcxxStringSsoRoAt
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left hpad ?_
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU8 p dq b0 ∗ ptsTo (p + 1#64) dq bs ∗
          ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8) ∗
          ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq pad)
        (sepConj_mono_left _ (pure_sepConj_intro_left hle (Entails.refl _)))
    let restData := ptsToU8 p dq b0 ∗ ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
      ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq pad
    let view : Src24View p dq bs 22 buf :=
      { isSso := true, b0, w0, w8, w16, dataPtr := p + 1#64, rest := emp, restData
        hBsLt64 := by omega
        hBsLeVa := by unfold USER_VA_LIMIT; omega
        hDataVa := by
          have : (p + 1#64).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          omega
        hW0B0 := by simpa [BitVec.extractLsb'] using hw0_b0
        hB0Lsb := hb0_lsb
        hLenB0 := by
          simp only [↓reduceIte, b0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        hPtr := rfl
        hClose := hClose
        hToData := by rw [sepConj_emp, ← htriple, ← hpack]; dsimp only [restData]; sep_perm
        hCloseData := by
          refine Entails.trans (Q := ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w8 ∗
              ptsToU64 (p + 16#64) dq w16 ∗ emp) ?_ hClose
          rw [sepConj_emp, ← htriple, ← hpack]; dsimp only [restData]; sep_perm }
    refine Entails.trans ?_ (hk view)
    dsimp only [view]
    refine Entails.trans (Q := ptsTo p dq raw24 ∗ (emp ∗ F)) (by rw [← hpack]; sep_perm) ?_
    rw [htriple]; sep_perm
  · -- Long (`24 ≤ cap ∧ cap % 2 = 0`)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun ⟨h24, heven⟩ => ?_
    unfold LibcxxStringLongRoAt
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
          (ptsToU64 p dq (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (p + 16#64) dq buf ∗
           ptsTo buf dq (bs ++ [0#8]) ∗ F)) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, hlt, hne, hva⟩ => ?_
    have h64_u : USER_VA_LIMIT < 2 ^ 64 := by decide
    let capW := BitVec.ofNat 64 cap ||| 1#64
    let rest := ptsTo buf dq (bs ++ [0#8])
    have hdata_sp : ptsTo buf dq (bs ++ [0#8]) =
        (ptsTo buf dq bs ∗ ptsTo (buf + BitVec.ofNat 64 bs.length) dq [0#8]) :=
      ptsTo_append (addr := buf) (dq := dq) (by simp; omega)
    let restData := ptsToU64 p dq capW ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (p + 16#64) dq buf ∗ ptsTo (buf + BitVec.ofNat 64 bs.length) dq [0#8]
    have hClose : (ptsToU64 p dq capW ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (p + 16#64) dq buf ∗ rest) ⊢ LibcxxStringCapRoPtrAt p dq bs cap buf := by
      unfold LibcxxStringCapRoPtrAt LibcxxStringLongRoAt
      refine Entails.trans ?_ (sepOr_intro_right _ _)
      refine pure_sepConj_intro_left ⟨h24, heven⟩ ?_
      exact pure_sepConj_intro_left ⟨heven, h24, hlt, hne, hva⟩ (by dsimp only [rest]; sep_perm)
    let view : Src24View p dq bs cap buf :=
      { isSso := false, b0 := capW.extractLsb' 0 8, w0 := capW,
        w8 := BitVec.ofNat 64 bs.length, w16 := buf, dataPtr := buf, rest, restData
        hBsLt64 := by omega
        hBsLeVa := by omega
        hDataVa := by omega
        hW0B0 := by apply BitVec.eq_of_toNat_eq; simp [capW, BitVec.extractLsb', BitVec.truncate]
        hB0Lsb := by simp [capW]
        hLenB0 := rfl
        hPtr := rfl
        hClose := hClose
        hToData := by dsimp only [rest, restData]; rw [hdata_sp]; sep_perm
        hCloseData := by
          refine Entails.trans (Q := ptsToU64 p dq capW ∗ ptsToU64 (p + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (p + 16#64) dq buf ∗ rest) ?_ hClose
          dsimp only [rest, restData]; rw [hdata_sp]; sep_perm }
    refine Entails.trans ?_ (hk view)
    dsimp only [view, rest]; sep_perm

private def appendStrGrowPreFn (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap : Nat) (allocPre : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
      let curCap := stringEhUsableCap cap
      ⌜x1 = BitVec.ofNat 64 curCap ∧
        x2 = BitVec.ofNat 64 (bs.length + srcBs.length - curCap) ∧
        x3 = BitVec.ofNat 64 bs.length ∧
        x4 = BitVec.ofNat 64 bs.length ∧
        x5 = 0#64 ∧
        x6 = BitVec.ofNat 64 srcBs.length ∧
        curCap < bs.length + srcBs.length ∧
        bs.length + srcBs.length < 2 ^ 64⌝ ∗
      LibcxxStringCapAt block x0 bs cap ∗
      ptsTo x7 dqSrc srcBs ∗
      allocPre
  | _ => ⌜False⌝

private def appendStrGrowPostFn (dqSrc : Dfrac) (srcBs : List (BitVec 8))
    (growPost : BitVec 64 → SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _, _, _, _, _, _, x7], [_] => growPost x0 ∗ ptsTo x7 dqSrc srcBs
  | _, _ => ⌜False⌝

private theorem wpProgOps_store_bupd
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {Pre F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hBupd : Pre ⊢ |==> (ptsToUninit a w.bytes ∗ F))
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_bupd_erased
    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hAddr hBupd hCont

private theorem appendStr_wp_body
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat) (srcBuf : BitVec 64)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (dstPtr srcPtr : BitVec 64)
    (hExtGrow : stringEhUsableCap cap < bs.length + srcBs.length →
      ext.calls 0 1 (mkV4GprSpec 1 8 1
        (appendStrGrowPreFn block dqSrc bs srcBs cap allocPre)
        (appendStrGrowPostFn dqSrc srcBs growPost)))
    (hExtMem : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      ext.calls 1 2 (mkV4GprSpec 2 3 0
        (ehMemmovePreFn dqSrc srcBs) (ehMemmovePostFn dqSrc srcBs))) :
    (LibcxxStringCapAt block dstPtr bs cap ∗
      LibcxxStringCapRoPtrAt srcPtr dqSrc srcBs srcCap srcBuf ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 2 0 stringAppendStrEh_l2
          (FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .saved]))
        ext {} (fun o _ => onExit o) 2 0 [Val.int .w64 dstPtr, Val.int .w64 srcPtr]
        (fun rets => matchGprList 1 rets fun rets =>
          match [dstPtr, srcPtr], rets with
          | [dstPtr, srcPtr], [ret0] =>
            |==> (⌜ret0 = dstPtr⌝ ∗
              (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
                LibcxxStringCapAt block dstPtr (bs ++ srcBs) cap ∗ allocPre
              else growPost dstPtr) ∗
              LibcxxStringCapRoPtrAt srcPtr dqSrc srcBs srcCap srcBuf)
          | _, _ => ⌜False⌝) := by
  refine dst24_open_wp fun vd => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ LibcxxStringCapRoPtrAt srcPtr dqSrc srcBs srcCap srcBuf ∗
        (ptsToU64 dstPtr .full vd.w0 ∗ ptsToU64 (dstPtr + 8#64) .full vd.w8 ∗
         ptsToU64 (dstPtr + 16#64) .full vd.w16 ∗ vd.rest ∗ allocPre)) ?_
  refine src24_open fun vs => ?_
  have hlen64 : bs.length + srcBs.length < 2 ^ 64 := by
    have := vd.hBsLeVa; have := vs.hBsLeVa; unfold USER_VA_LIMIT at *; omega
  have hSrcEv : (vs.b0.zeroExtend 32 &&& 1#32 == 0#32) = vs.isSso := by
    rw [bv8_zext32_and1_eq0, vs.hB0Lsb, Bool.not_not]
  have hDstEv : (vd.b0.zeroExtend 32 &&& 1#32 == 0#32) = vd.isSso := by
    rw [bv8_zext32_and1_eq0, vd.hB0Lsb, Bool.not_not]
  have hUcapLt := vd.hUcapLt64
  have hBsLe := vd.hBsLeUcap
  have hUcapSub : BitVec.ofNat 64 (stringEhUsableCap cap) - BitVec.ofNat 64 bs.length =
      BitVec.ofNat 64 (stringEhUsableCap cap - bs.length) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  prog_inline
  intro ab _
  prog_steps_block
  simp only [bne, vd.hW0B0, vs.hW0B0, hSrcEv, hDstEv, vd.hW0And1, vs.hLenB0, vd.hLenW0,
    vd.hUcap, vs.hPtr, hUcapSub]
  by_cases hfit : bs.length + srcBs.length ≤ stringEhUsableCap cap
  · -- In-place append → Block 2
    have hLe : (BitVec.ofNat 64 srcBs.length).ule (BitVec.ofNat 64 (stringEhUsableCap cap - bs.length)) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show stringEhUsableCap cap - bs.length < 2 ^ 64 by omega),
        decide_eq_true_eq]; omega
    simp only [hLe, ↓reduceIte]
    prog_steps_block
    by_cases hs0 : srcBs.length = 0
    · -- Empty `srcBs = []` → Block 7 directly
      have hs_nil : srcBs = [] := List.eq_nil_of_length_eq_zero hs0
      subst hs_nil
      prog_branch
      prog_steps_block
      dsimp only [matchGprList]
      simp only [List.append_nil, hfit, ↓reduceIte]
      refine Entails.trans (Q :=
          (ptsToU64 dstPtr .full vd.w0 ∗ ptsToU64 (dstPtr + 8#64) .full vd.w8 ∗
           ptsToU64 (dstPtr + 16#64) .full vd.w16 ∗ vd.rest) ∗
          (ptsToU64 srcPtr dqSrc vs.w0 ∗ ptsToU64 (srcPtr + 8#64) dqSrc vs.w8 ∗
           ptsToU64 (srcPtr + 16#64) dqSrc vs.w16 ∗ vs.rest) ∗ allocPre) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono vd.hClose (sepConj_mono vs.hClose (Entails.refl _))) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono (pure_intro trivial) (by sep_perm))
    · -- Non-empty in-place append → Block 3 → `memmove` → Block 4/5 → Block 6 → Block 7
      have hs_ne : srcBs ≠ [] := fun h => hs0 (by simp [h])
      prog_branch
      prog_steps_block
      simp only [bne, vd.hW0And1, vd.hPtr]
      obtain ⟨Fapp, hPrep, hFinSso, hFinLong⟩ := vd.hAppendPrep srcBs (by omega) hfit
      have hdst_mm : (vd.dataPtr + BitVec.ofNat 64 bs.length).toNat +
          (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
        have hda : (vd.dataPtr + BitVec.ofNat 64 bs.length).toNat = vd.dataPtr.toNat + bs.length := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := vd.hDataVaCap; omega
        simp only [BitVec.toNat_ofNat]; have := vd.hDataVaCap; omega
      have hsrc_mm : vs.dataPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_ofNat]; have := vs.hDataVa; omega
      have hSumBv : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
          BitVec.ofNat 64 (bs.length + srcBs.length) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have hSrcLenTn : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
        simp [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega)]
      refine wpProgOps_call_ext_gpr0_bupd
        (xs := [vd.dataPtr + BitVec.ofNat 64 bs.length, vs.dataPtr, BitVec.ofNat 64 srcBs.length])
        (F := ptsToU8 dstPtr .full vd.b0 ∗
          (|==> ptsToUninit (vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1) ∗
          Fapp ∗ vs.restData ∗ allocPre)
        (by simp [Arm64ExtCallee.progOf, MidProg.add, MidProg.empty])
        (hExtMem hfit hs_ne)
        rfl rfl
        (by
          dsimp only [ehMemmovePreFn]
          rw [hSrcLenTn]
          refine Entails.trans (Q :=
              (ptsToU64 dstPtr .full vd.w0 ∗ ptsToU64 (dstPtr + 8#64) .full vd.w8 ∗
               ptsToU64 (dstPtr + 16#64) .full vd.w16 ∗ vd.rest) ∗
              (ptsToU64 srcPtr dqSrc vs.w0 ∗ ptsToU64 (srcPtr + 8#64) dqSrc vs.w8 ∗
               ptsToU64 (srcPtr + 16#64) dqSrc vs.w16 ∗ vs.rest) ∗ allocPre) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono hPrep (sepConj_mono vs.hToData (Entails.refl _))) ?_
          refine Entails.trans (Q := ((|==> ptsToUninit (vd.dataPtr + BitVec.ofNat 64 bs.length) srcBs.length) ∗
              ptsTo vs.dataPtr dqSrc srcBs) ∗ _) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (bupd_frame_r _ _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (vd.dataPtr + BitVec.ofNat 64 bs.length) srcBs.length ∗
                   ptsTo vs.dataPtr dqSrc srcBs) ∗ _) ?_
          exact sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, by simpa [hSrcLenTn] using hdst_mm,
              by simpa [hSrcLenTn] using hsrc_mm⟩ (Entails.refl _)))
        ?_
      dsimp only [ehMemmovePostFn]
      prog_steps_block
      have hB0Odd : (!(vd.b0.zeroExtend 64 &&& 1#64 == 0#64)) = !vd.isSso := by
        rw [bv8_zext64_and1_eq0, vd.hB0Lsb, Bool.not_not]
      cases hSso : vd.isSso
      · -- Long `dst` → Block 5 → Block 6 → Block 7
        obtain ⟨FappL, hFappEq, hFinL⟩ := hFinLong hSso
        subst hFappEq
        prog_branch
        prog_steps_block
        rw [hSumBv]
        prog_enter
        prog_pure
        prog_pure
        refine wpProgOps_store_bupd
          (a := vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
          (F := ptsTo (vd.dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
            ptsToU8 dstPtr .full vd.b0 ∗
            ptsToU64 (dstPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
            FappL ∗ (ptsTo vs.dataPtr dqSrc srcBs ∗ vs.restData) ∗ allocPre)
          ?_ ?_ ?_
        · rfl
        · refine Entails.trans ?_ (bupd_frame_r _ _)
          unfold ptsToU64; simp only [Val.encodeLE, Val.as64]; sep_perm
        prog_steps_block
        dsimp only [matchGprList]
        simp only [hfit, ↓reduceIte]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (Q :=
            (ptsTo (vd.dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
             ptsToU8 dstPtr .full vd.b0 ∗
             ptsToU64 (dstPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
             ptsToU8 (vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗ FappL) ∗
            (ptsTo vs.dataPtr dqSrc srcBs ∗ vs.restData) ∗ allocPre)
          (by unfold ptsToU8; change (ptsTo (vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full [0#8] ∗ _) ⊢ _; sep_perm) ?_
        refine Entails.trans (sepConj_mono hFinL (sepConj_mono vs.hCloseData (Entails.refl _))) ?_
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
          (sepConj_mono (pure_intro trivial) (by sep_perm))
      · -- SSO `dst` → Block 4 → Block 6 → Block 7
        prog_branch
        prog_steps_block
        have h22 : bs.length + srcBs.length ≤ 22 := by
          have := vd.hUcap; simp only [hSso, ↓reduceIte] at this
          have := congrArg BitVec.toNat this
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hUcapLt] at this; omega
        have hLenByte :
            BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) <<< 1) =
            BitVec.ofNat 8 ((bs.length + srcBs.length) * 2) := by
          rw [hSumBv]; exact sso_lsl1_byte h22
        rw [hLenByte, hSumBv, encodeLE_w8_int]
        prog_enter
        prog_pure
        prog_pure
        refine wpProgOps_store_bupd
          (a := vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length))
          (F := ptsTo (vd.dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
            ptsToU8 dstPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
            Fapp ∗ (ptsTo vs.dataPtr dqSrc srcBs ∗ vs.restData) ∗ allocPre)
          ?_ ?_ ?_
        · rfl
        · refine Entails.trans ?_ (bupd_frame_r _ _)
          unfold ptsToU8; sep_perm
        prog_steps_block
        dsimp only [matchGprList]
        simp only [hfit, ↓reduceIte]
        refine Entails.trans (Q :=
            (ptsTo (vd.dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
             ptsToU8 dstPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
             ptsToU8 (vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗ Fapp) ∗
            (ptsTo vs.dataPtr dqSrc srcBs ∗ vs.restData) ∗ allocPre)
          (by unfold ptsToU8; change (ptsTo (vd.dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full [0#8] ∗ _) ⊢ _; sep_perm) ?_
        refine Entails.trans (sepConj_mono (hFinSso hSso) (sepConj_mono vs.hCloseData (Entails.refl _))) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
          (sepConj_mono (pure_intro trivial) (by sep_perm))
  · -- Grow path (unified for SSO & Long!) → Block 1 → `__grow_by_and_replace` → Block 7
    have hGt : stringEhUsableCap cap < bs.length + srcBs.length := by omega
    have hLe : ¬((BitVec.ofNat 64 srcBs.length).ule (BitVec.ofNat 64 (stringEhUsableCap cap - bs.length)) = true) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show stringEhUsableCap cap - bs.length < 2 ^ 64 by omega),
        decide_eq_true_eq]; omega
    simp only [hLe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hx2_eq : (BitVec.ofNat 64 srcBs.length - BitVec.ofNat 64 (stringEhUsableCap cap)) +
        BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (bs.length + srcBs.length - stringEhUsableCap cap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show srcBs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt hUcapLt,
          Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show bs.length + srcBs.length - stringEhUsableCap cap < 2 ^ 64 by omega)]
      omega
    refine wpProgOps_call_ext_gpr1_bupd
      (xs := [dstPtr, BitVec.ofNat 64 (stringEhUsableCap cap),
        BitVec.ofNat 64 (bs.length + srcBs.length - stringEhUsableCap cap),
        BitVec.ofNat 64 bs.length, BitVec.ofNat 64 bs.length, 0#64,
        BitVec.ofNat 64 srcBs.length, vs.dataPtr])
      (F := vs.restData)
      (by simp [Arm64ExtCallee.progOf, MidProg.add, MidProg.empty])
      (hExtGrow hGt)
      (by simp [envGetList, envGet, hx2_eq]) rfl
      (by
        dsimp only [appendStrGrowPreFn]
        refine Entails.trans (Q :=
            (ptsToU64 dstPtr .full vd.w0 ∗ ptsToU64 (dstPtr + 8#64) .full vd.w8 ∗
             ptsToU64 (dstPtr + 16#64) .full vd.w16 ∗ vd.rest) ∗
            (ptsToU64 srcPtr dqSrc vs.w0 ∗ ptsToU64 (srcPtr + 8#64) dqSrc vs.w8 ∗
             ptsToU64 (srcPtr + 16#64) dqSrc vs.w16 ∗ vs.rest) ∗ allocPre) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono vd.hClose (sepConj_mono vs.hToData (Entails.refl _))) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        refine Entails.trans (by sep_perm :
            _ ⊢ (LibcxxStringCapAt block dstPtr bs cap ∗ ptsTo vs.dataPtr dqSrc srcBs ∗ allocPre) ∗
              vs.restData) ?_
        exact sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, hGt, hlen64⟩ (Entails.refl _)))
      (fun _r0 => ?_)
    dsimp only [appendStrGrowPostFn]
    prog_steps_block
    dsimp only [matchGprList]
    simp only [hfit, ↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Q := growPost dstPtr ∗ (ptsTo vs.dataPtr dqSrc srcBs ∗ vs.restData))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ vs.hCloseData) ?_
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro trivial) (by sep_perm))

public section

/-- Capacity-exact, allocator-parametric `AbiCallOk` proof for any matched `-fexceptions`
    `basic_string<char>::append(const basic_string&)` (54 insns) atom, with pointer-pinned
    fractional read-only `src` (`LibcxxStringCapRoPtrAt`, arbitrary `dqSrc : Dfrac`). -/
theorem string_append_str_eh_raw_roPtr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat) (srcBuf : BitVec 64)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringAppendStrEhRawRoPtrSpec block dqSrc bs srcBs cap srcCap srcBuf
        allocPre growPost growStack memmoveStack) := by
  let idMap := stringEhIdMap1 canonStringAppendStrEhId real.id
  let pl' := pullPlacement0 pl idMap id
  let maxCallee := Nat.max growStack memmoveStack
  let growCallee : Arm64ExtCallee onExit ctx stringAppendStrEh_ccTable .sysv :=
    if hGrow : stringEhUsableCap cap < bs.length + srcBs.length then
      Arm64ExtCallee.ofAbiCallOk 0 1 8 1 (pl.symAddr stringGrowByAndReplaceSym)
        (appendStrGrowPreFn block dqSrc bs srcBs cap allocPre)
        (appendStrGrowPostFn dqSrc srcBs growPost)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hgrow hGrow)
    else
      Arm64ExtCallee.ofAbiCallOk 0 1 8 1 (pl.symAddr stringGrowByAndReplaceSym)
        (fun _ => ⌜False⌝) (fun _ _ => emp)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (abiCallOk_false_spec growStack)
  let memCallee : Arm64ExtCallee onExit ctx stringAppendStrEh_ccTable .sysv :=
    if hMm : bs.length + srcBs.length ≤ stringEhUsableCap cap ∧ srcBs ≠ [] then
      Arm64ExtCallee.ofAbiCallOk 1 2 3 0 (pl.symAddr "memmove")
        (ehMemmovePreFn dqSrc srcBs) (ehMemmovePostFn dqSrc srcBs)
        (fun _ => Entails.refl _)
        (fun rb rb' => by
          change (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dqSrc srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dqSrc srcBs)
          exact sepConj_mono_right _ (sepConj_elim_left _ _))
        (hmemmove hMm.1 hMm.2)
    else
      Arm64ExtCallee.ofAbiCallOk 1 2 3 0 (pl.symAddr "memmove")
        (fun _ => ⌜False⌝) (fun _ _ => emp)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (abiCallOk_false_spec memmoveStack)
  let callees : List (Arm64ExtCallee onExit ctx stringAppendStrEh_ccTable .sysv) :=
    [growCallee, memCallee]
  have hStack0 : Arm64ExtCallee.stackOf 2 (48 + maxCallee) callees 0 ≤ maxCallee := by
    dsimp only [callees, growCallee, maxCallee]; split <;>
      simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringAppendStrEhGrowSpec,
        Nat.le_max_left]
  have hStack1 : Arm64ExtCallee.stackOf 2 (48 + maxCallee) callees 1 ≤ maxCallee := by
    dsimp only [callees, growCallee, memCallee, maxCallee]; split <;> split <;>
      simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringEhMemmoveSpec,
        Nat.le_max_right]
  have hAddr0 : Arm64ExtCallee.symAddrOf 2 (pl.atomAddr real.id) callees (fun _ => 0#64) 0 =
      pl.symAddr stringGrowByAndReplaceSym := by
    dsimp only [callees, growCallee]; split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  have hAddr1 : Arm64ExtCallee.symAddrOf 2 (pl.atomAddr real.id) callees (fun _ => 0#64) 1 =
      pl.symAddr "memmove" := by
    dsimp only [callees, growCallee, memCallee]; split <;> split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  refine AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext 2 0 2 1 stringAppendStrEh_l2 callees (48 + maxCallee)
    (fun
      | [dstPtr, srcPtr] =>
          LibcxxStringCapAt block dstPtr bs cap ∗
          LibcxxStringCapRoPtrAt srcPtr dqSrc srcBs srcCap srcBuf ∗
          allocPre
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dstPtr, srcPtr], [ret0] =>
          |==> (⌜ret0 = dstPtr⌝ ∗
            (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
              LibcxxStringCapAt block dstPtr (bs ++ srcBs) cap ∗ allocPre
            else
              growPost dstPtr) ∗
            LibcxxStringCapRoPtrAt srcPtr dqSrc srcBs srcCap srcBuf)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLo := stringAppendStrEh_lowerSoundWith onExit pl' ctx envCtx maxCallee
        (fun d => Arm64ExtCallee.stackOf 2 (48 + maxCallee) callees d.sym)
        (Entails.trans hcode (stringAppendStrEh_atomCodeLoaded hMatch))
        (Entails.trans hven (stringAppendStrEh_pull_veneers hMatch))
        (fun d hd => by
          simp only [stringAppendStrEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hStack0
          · exact hStack1)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun desc hd => by
          simp only [stringAppendStrEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, rfl, ?_⟩
            simp [pl', idMap, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              pullPlacement0, stringGrowByAndReplaceSym, hAddr0]
          · refine ⟨rfl, rfl, ?_⟩
            simp [pl', idMap, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              pullPlacement0, hAddr1]))
      have hCc : stringAppendStrEh_cc = aapcs64CallConv 2 1 0 0 false := by decide
      have hEnt : pl'.atomAddr stringAppendStrEhCanonAtom.id = pl.atomAddr real.id := by
        simp [pl', idMap, pullPlacement0, stringEhIdMap1, stringAppendStrEhCanonAtom]
      simpa [hCc, hEnt, stringAppendStrEh_hints] using hLo)
    (fun xs hLen => by
      match xs, hLen with
      | [dstPtr, srcPtr], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          exact appendStr_wp_body (ext := Arm64ExtCallee.envCtxOf 2 (pl.atomAddr real.id) callees)
            block dqSrc bs srcBs cap srcCap srcBuf allocPre growPost dstPtr srcPtr
            (fun hGt => by
              dsimp only [callees, growCallee]
              rw [dite_eq_left hGt]
              dsimp only [Arm64ExtCallee.envCtxOf, Arm64ExtCallee.ofAbiCallOk]
              exact Or.inl ⟨rfl, rfl, rfl⟩)
            (fun hfit hs_ne => by
              dsimp only [callees, memCallee]
              rw [dite_eq_left (And.intro hfit hs_ne)]
              dsimp only [Arm64ExtCallee.envCtxOf, Arm64ExtCallee.ofAbiCallOk]
              exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    (hStack := Nat.le_refl _)
    (hNodup := by
      dsimp only [callees, List.map, growCallee, memCallee]
      split <;> split <;> simp [Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by
      dsimp only [callees, List.map, growCallee, memCallee]
      split <;> split <;> simp [Arm64ExtCallee.ofAbiCallOk])

/-- V2 `FnSpecAt` twin of `string_append_str_eh_raw_roPtr_abi_ok`. -/
theorem string_append_str_eh_raw_roPtr_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat) (srcBuf : BitVec 64)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringAppendStrEhRawRoPtrCallSpec block dqSrc bs srcBs cap srcCap srcBuf
        allocPre growPost growStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_str_eh_raw_roPtr_abi_ok block dqSrc bs srcBs cap srcCap srcBuf
      allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove)

/-- Capacity-exact, allocator-parametric `AbiCallOk` proof for any matched `-fexceptions`
    `basic_string<char>::append(const basic_string&)` (54 insns) atom with owning `dst`
    (`LibcxxStringCapAt`) and owning `src` (`LibcxxStringCapAt`, preserving `srcCap` and `src`'s
    heap block). -/
theorem string_append_str_eh_raw_cap_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block .full bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec .full srcBs memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringAppendStrEhRawCapSpec block bs srcBs cap srcCap allocPre growPost growStack memmoveStack) := by
  intro rb stkCap hsp hstk
  dsimp only [stringAppendStrEhRawCapSpec]
  refine Reaches.conseq (by sep_perm :
      _ ⊢ LibcxxStringCapAt block rb.x1 srcBs srcCap ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ LibcxxStringCapAt block rb.x0 bs cap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  have hOpenSrc : LibcxxStringCapAt block rb.x1 srcBs srcCap ⊢
      (⌜srcCap = 22⌝ ∗ LibcxxStringSsoAt rb.x1 srcBs) ∨ₛ
      (⌜24 ≤ srcCap ∧ srcCap % 2 = 0⌝ ∗ ∃ₛ dataPtr, LibcxxStringLongAt block rb.x1 srcBs srcCap dataPtr) :=
    Entails.refl _
  refine Reaches.conseq (sepConj_mono_left _ hOpenSrc) (fun _ => Entails.refl _) ?_
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · -- `src` SSO (`srcCap = 22`)
    have hOpenSso : (⌜srcCap = 22⌝ ∗ LibcxxStringSsoAt rb.x1 srcBs) ⊢
        ⌜srcCap = 22⌝ ∗ ⌜srcBs.length ≤ 22⌝ ∗
          ptsToU8 rb.x1 .full (BitVec.ofNat 8 (srcBs.length * 2)) ∗
          ptsTo (rb.x1 + 1#64) .full srcBs ∗
          ptsToU8 (rb.x1 + BitVec.ofNat 64 (srcBs.length + 1)) .full 0#8 ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) (22 - srcBs.length) :=
      Entails.refl _
    refine Reaches.conseq (sepConj_mono_left _ hOpenSso) (fun _ => Entails.refl _) ?_
    refine Reaches.conseq (by sep_perm :
        _ ⊢ ⌜srcCap = 22⌝ ∗ ⌜srcBs.length ≤ 22⌝ ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) (22 - srcBs.length) ∗
          (ptsToU8 rb.x1 .full (BitVec.ofNat 8 (srcBs.length * 2)) ∗
           ptsTo (rb.x1 + 1#64) .full srcBs ∗
           ptsToU8 (rb.x1 + BitVec.ofNat 64 (srcBs.length + 1)) .full 0#8 ∗
           ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗
           LibcxxStringCapAt block rb.x0 bs cap ∗ allocPre))
      (fun _ => Entails.refl _) ?_
    refine Reaches.pure_left fun hsrc22 => Reaches.pure_left fun hsle => ?_
    subst hsrc22
    refine Reaches.materialize_uninit (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) (22 - srcBs.length)
      fun slack hslack => ?_
    have hCall := string_append_str_eh_raw_roPtr_abi_ok block .full bs srcBs cap 22 0#64
      allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove rb stkCap hsp hstk
    refine Reaches.bupd_post (Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall))
    · dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hRo : (ptsToU8 rb.x1 .full (BitVec.ofNat 8 (srcBs.length * 2)) ∗
          ptsTo (rb.x1 + 1#64) .full srcBs ∗
          ptsToU8 (rb.x1 + BitVec.ofNat 64 (srcBs.length + 1)) .full 0#8 ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) .full slack) ⊢
          LibcxxStringCapRoPtrAt rb.x1 .full srcBs 22 0#64 := by
        unfold LibcxxStringCapRoPtrAt LibcxxStringSsoRoAt
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _ slack)
        refine pure_sepConj_intro_left hslack ?_
        exact Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 rb.x1 .full (BitVec.ofNat 8 (srcBs.length * 2)) ∗
                 ptsTo (rb.x1 + 1#64) .full srcBs ∗
                 ptsToU8 (rb.x1 + BitVec.ofNat 64 (srcBs.length + 1)) .full 0#8) ∗
                ptsTo (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) .full slack)
          (sepConj_mono_left _ (pure_sepConj_intro_left hsle (Entails.refl _)))
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU8 rb.x1 .full (BitVec.ofNat 8 (srcBs.length * 2)) ∗
               ptsTo (rb.x1 + 1#64) .full srcBs ∗
               ptsToU8 (rb.x1 + BitVec.ofNat 64 (srcBs.length + 1)) .full 0#8 ∗
               ptsTo (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) .full slack) ∗
              (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ LibcxxStringCapAt block rb.x0 bs cap ∗ allocPre)) ?_
      exact Entails.trans (sepConj_mono_left _ hRo) (by sep_perm)
    · intro pc'
      dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hBack : LibcxxStringCapRoPtrAt rb.x1 .full srcBs 22 0#64 ⊢
          |==> LibcxxStringCapAt block rb.x1 srcBs 22 := by
        unfold LibcxxStringCapRoPtrAt
        refine sepOr_elim ?_ (pure_sepConj_elim_left fun h => by omega)
        refine pure_sepConj_elim_left fun _ => sepExists_elim fun slack' => ?_
        refine pure_sepConj_elim_left fun hsl' => ?_
        unfold LibcxxStringSsoRoAt
        refine Entails.trans ?_ (bupd_mono (libcxxStringCapAt_of_sso block rb.x1 srcBs))
        unfold LibcxxStringSsoAt
        have hu : ptsTo (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) .full slack' ⊢
            |==> ptsToUninit (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) (22 - srcBs.length) := by
          simpa [hsl'] using ptsTo_uninit_of_full (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) slack'
        refine Entails.trans (sepConj_mono_right _ hu) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
        sep_perm
      refine Entails.trans (sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) (bupd_frame_l _ _)
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ hBack))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_frame_l _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      exact bupd_mono (sepExists_intro
        (fun rb'' => ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗ StackBelow rb.sp stkCap ∗
          ⌜rb''.x0 = rb.x0⌝ ∗
          (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
            LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
          else growPost rb.x0) ∗
          LibcxxStringCapAt block rb.x1 srcBs 22) rb')
  · -- `src` Long (`24 ≤ srcCap ∧ srcCap % 2 = 0`)
    refine Reaches.conseq (Entails.of_eq (sepConj_assoc _ _ _)) (fun _ => Entails.refl _) ?_
    refine Reaches.pure_left fun ⟨h24, heven⟩ => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun srcBuf => ?_
    let Fsrc := ptsToUninit (srcBuf + BitVec.ofNat 64 (srcBs.length + 1)) (srcCap - (srcBs.length + 1)) ∗
      block srcBuf srcCap
    have hCall := Reaches.frame Fsrc
      (string_append_str_eh_raw_roPtr_abi_ok block .full bs srcBs cap srcCap srcBuf
        allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove rb stkCap hsp hstk)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
    · dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hSplit : LibcxxStringLongAt block rb.x1 srcBs srcCap srcBuf ⊢
          LibcxxStringCapRoPtrAt rb.x1 .full srcBs srcCap srcBuf ∗ Fsrc := by
        unfold LibcxxStringLongAt LibcxxStringCapRoPtrAt LibcxxStringLongRoAt
        refine pure_sepConj_elim_left fun hf => ?_
        refine Entails.trans (by dsimp only [Fsrc]; sep_perm :
            _ ⊢ (ptsToU64 rb.x1 .full (BitVec.ofNat 64 srcCap ||| 1#64) ∗
                 ptsToU64 (rb.x1 + 8#64) .full (BitVec.ofNat 64 srcBs.length) ∗
                 ptsToU64 (rb.x1 + 16#64) .full srcBuf ∗
                 ptsTo srcBuf .full (srcBs ++ [0#8])) ∗ Fsrc) ?_
        refine sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_right _ _))
        exact pure_sepConj_intro_left ⟨h24, heven⟩ (pure_sepConj_intro_left hf (Entails.refl _))
      exact Entails.trans (sepConj_mono_left _ hSplit) (by sep_perm)
    · intro pc'
      dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hJoin : (LibcxxStringCapRoPtrAt rb.x1 .full srcBs srcCap srcBuf ∗ Fsrc) ⊢
          LibcxxStringCapAt block rb.x1 srcBs srcCap := by
        unfold LibcxxStringCapRoPtrAt
        rw [sepOr_sepConj_left]
        refine sepOr_elim (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
            (pure_sepConj_elim_left fun h => by omega)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        refine Entails.trans ?_ (libcxxStringCapAt_of_long block rb.x1 srcBs srcCap srcBuf)
        unfold LibcxxStringLongRoAt LibcxxStringLongAt
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hf => ?_)
        exact pure_sepConj_intro_left hf (by dsimp only [Fsrc]; sep_perm)
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stkCap ∗
            (⌜rb'.x0 = rb.x0⌝ ∗
             (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
               LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
              else growPost rb.x0) ∗
             LibcxxStringCapRoPtrAt rb.x1 .full srcBs srcCap srcBuf)) ∗ Fsrc) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun rb' => ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stkCap ∗
            (⌜rb'.x0 = rb.x0⌝ ∗
             (if bs.length + srcBs.length ≤ stringEhUsableCap cap then
               LibcxxStringCapAt block rb.x0 (bs ++ srcBs) cap ∗ allocPre
              else growPost rb.x0) ∗
             (LibcxxStringCapRoPtrAt rb.x1 .full srcBs srcCap srcBuf ∗ Fsrc))) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ hJoin))))

/-- V2 `FnSpecAt` twin of `string_append_str_eh_raw_cap_abi_ok`. -/
theorem string_append_str_eh_raw_cap_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block .full bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec .full srcBs memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringAppendStrEhRawCapCallSpec block bs srcBs cap srcCap allocPre growPost growStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_str_eh_raw_cap_abi_ok block bs srcBs cap srcCap allocPre growPost growStack memmoveStack
      hMatch hcode hven hgrow hmemmove)

/-- Capacity-exact, allocator-parametric `AbiCallOk` proof for any matched `-fexceptions`
    `basic_string<char>::append(const basic_string&)` (54 insns) atom with owning `dst`
    (`LibcxxStringCapAt`) and fractional read-only `src` (`LibcxxStringCapRoAt`, arbitrary `dqSrc`). -/
theorem string_append_str_eh_raw_cap_ro_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringAppendStrEhRawCapRoSpec block dqSrc bs srcBs cap srcCap
        allocPre growPost growStack memmoveStack) := by
  intro rb stkCap hsp hstk
  dsimp only [stringAppendStrEhRawCapRoSpec]
  have hLift : ∀ (srcBuf : BitVec 64),
      LibcxxStringCapRoPtrAt rb.x1 dqSrc srcBs srcCap srcBuf ⊢
        LibcxxStringCapRoAt rb.x1 dqSrc srcBs srcCap := by
    intro srcBuf
    unfold LibcxxStringCapRoPtrAt LibcxxStringCapRoAt
    refine sepOr_elim (sepOr_intro_left _ _) ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    exact sepConj_mono_right _ (sepExists_intro _ srcBuf)
  refine Reaches.conseq (by sep_perm :
      _ ⊢ LibcxxStringCapRoAt rb.x1 dqSrc srcBs srcCap ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ LibcxxStringCapAt block rb.x0 bs cap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  unfold LibcxxStringCapRoAt
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · have hCall := string_append_str_eh_raw_roPtr_abi_ok block dqSrc bs srcBs cap srcCap 0#64
      allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove rb stkCap hsp hstk
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
    · dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hInSso : (⌜srcCap = 22⌝ ∗ ∃ₛ slack, ⌜slack.length = 22 - srcBs.length⌝ ∗
          LibcxxStringSsoRoAt rb.x1 dqSrc srcBs ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 (srcBs.length + 2)) dqSrc slack) ⊢
          LibcxxStringCapRoPtrAt rb.x1 dqSrc srcBs srcCap 0#64 := sepOr_intro_left _ _
      exact Entails.trans (sepConj_mono_left _ hInSso) (by sep_perm)
    · intro pc'
      dsimp only [stringAppendStrEhRawRoPtrSpec]
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (hLift 0#64))))))
  · refine Reaches.conseq (Entails.of_eq (sepConj_assoc _ _ _)) (fun _ => Entails.refl _) ?_
    refine Reaches.pure_left fun hc => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun srcBuf => ?_
    have hCall := string_append_str_eh_raw_roPtr_abi_ok block dqSrc bs srcBs cap srcCap srcBuf
      allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove rb stkCap hsp hstk
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
    · dsimp only [stringAppendStrEhRawRoPtrSpec]
      have hIn : LibcxxStringLongRoAt rb.x1 dqSrc srcBs srcCap srcBuf ⊢
          LibcxxStringCapRoPtrAt rb.x1 dqSrc srcBs srcCap srcBuf := by
        unfold LibcxxStringCapRoPtrAt
        exact Entails.trans (pure_sepConj_intro_left hc (Entails.refl _)) (sepOr_intro_right _ _)
      exact Entails.trans (sepConj_mono_left _ hIn) (by sep_perm)
    · intro pc'
      dsimp only [stringAppendStrEhRawRoPtrSpec]
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (hLift srcBuf))))))

/-- V2 `FnSpecAt` twin of `string_append_str_eh_raw_cap_ro_abi_ok`. -/
theorem string_append_str_eh_raw_cap_ro_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (cap srcCap : Nat)
    (allocPre : SepProp) (growPost : BitVec 64 → SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre growPost growStack))
    (hmemmove : bs.length + srcBs.length ≤ stringEhUsableCap cap → srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringAppendStrEhRawCapRoCallSpec block dqSrc bs srcBs cap srcCap
        allocPre growPost growStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_str_eh_raw_cap_ro_abi_ok block dqSrc bs srcBs cap srcCap
      allocPre growPost growStack memmoveStack hMatch hcode hven hgrow hmemmove)

/-- Unified `LibcxxStringAt` `AbiCallOk` convenience wrapper for
    `basic_string<char>::append(const basic_string&)` over owning `dst` and owning `src`. -/
theorem string_append_str_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : ∀ cap : Nat, stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block .full bs srcBs cap allocPre
          (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack))
    (hmemmove : srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec .full srcBs memmoveStack))
    (hAlloc : allocPre ⊢ allocPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringAppendStrEhSpec block bs srcBs allocPre allocPost growStack memmoveStack) := by
  intro rb stkCap hsp hstk
  dsimp only [stringAppendStrEhSpec]
  refine Reaches.conseq (by sep_perm :
      _ ⊢ LibcxxStringAt block rb.x0 bs ∗ LibcxxStringAt block rb.x1 srcBs ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  refine Reaches.conseq
    (sepConj_mono (libcxxStringAt_to_capAt block rb.x0 bs)
      (sepConj_mono (libcxxStringAt_to_capAt block rb.x1 srcBs) (Entails.refl _)))
    (fun _ => Entails.refl _) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  refine Reaches.conseq (by sep_perm :
      _ ⊢ (∃ₛ srcCap, LibcxxStringCapAt block rb.x1 srcBs srcCap) ∗
        (LibcxxStringCapAt block rb.x0 bs cap ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun srcCap => ?_
  have hCall := string_append_str_eh_raw_cap_abi_ok block bs srcBs cap srcCap allocPre
    (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack memmoveStack
    hMatch hcode hven (hgrow cap) (fun _ hne => hmemmove hne) rb stkCap hsp hstk
  refine Reaches.mono_pre (by dsimp only [stringAppendStrEhRawCapSpec]; sep_perm)
    (Reaches.mono_post ?_ hCall)
  intro pc'
  dsimp only [stringAppendStrEhRawCapSpec]
  refine sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ ?_))))
  refine Entails.trans
    (Q := (LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗ allocPost) ∗ LibcxxStringAt block rb.x1 srcBs)
    (sepConj_mono ?_ (libcxxStringCapAt_to_stringAt block rb.x1 srcBs srcCap)) (by sep_perm)
  split
  · exact sepConj_mono (libcxxStringCapAt_to_stringAt block rb.x0 (bs ++ srcBs) cap) hAlloc
  · exact Entails.refl _

/-- V2 `FnSpecAt` twin of `string_append_str_eh_abi_ok`. -/
theorem string_append_str_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : ∀ cap : Nat, stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block .full bs srcBs cap allocPre
          (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack))
    (hmemmove : srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec .full srcBs memmoveStack))
    (hAlloc : allocPre ⊢ allocPost := by exact Entails.refl _) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringAppendStrEhCallSpec block bs srcBs allocPre allocPost growStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_str_eh_abi_ok block bs srcBs allocPre allocPost growStack memmoveStack
      hMatch hcode hven hgrow hmemmove hAlloc)

/-- Unified `LibcxxStringAt` `AbiCallOk` convenience wrapper for
    `basic_string<char>::append(const basic_string&)` over owning `dst` and fractional
    read-only `src` (`LibcxxStringEhRoAt`, arbitrary `dqSrc : Dfrac`). -/
theorem string_append_str_eh_ro_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : ∀ cap : Nat, stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre
          (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack))
    (hmemmove : srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack))
    (hAlloc : allocPre ⊢ allocPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringAppendStrEhRoSpec block dqSrc bs srcBs allocPre allocPost growStack memmoveStack) := by
  intro rb stkCap hsp hstk
  dsimp only [stringAppendStrEhRoSpec]
  refine Reaches.conseq (by sep_perm :
      _ ⊢ LibcxxStringAt block rb.x0 bs ∗ LibcxxStringEhRoAt rb.x1 dqSrc srcBs ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  refine Reaches.conseq
    (sepConj_mono (libcxxStringAt_to_capAt block rb.x0 bs) (Entails.refl _))
    (fun _ => Entails.refl _) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  refine Reaches.conseq (by unfold LibcxxStringEhRoAt; sep_perm :
      _ ⊢ (∃ₛ srcCap, LibcxxStringCapRoAt rb.x1 dqSrc srcBs srcCap) ∗
        (LibcxxStringCapAt block rb.x0 bs cap ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp stkCap ∗ allocPre))
    (fun _ => Entails.refl _) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun srcCap => ?_
  have hCall := string_append_str_eh_raw_cap_ro_abi_ok block dqSrc bs srcBs cap srcCap allocPre
    (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack memmoveStack
    hMatch hcode hven (hgrow cap) (fun _ hne => hmemmove hne) rb stkCap hsp hstk
  refine Reaches.mono_pre (by dsimp only [stringAppendStrEhRawCapRoSpec]; sep_perm)
    (Reaches.mono_post ?_ hCall)
  intro pc'
  dsimp only [stringAppendStrEhRawCapRoSpec]
  refine sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ ?_))))
  refine Entails.trans
    (Q := (LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗ allocPost) ∗ LibcxxStringEhRoAt rb.x1 dqSrc srcBs)
    (sepConj_mono ?_ (sepExists_intro (fun c => LibcxxStringCapRoAt rb.x1 dqSrc srcBs c) srcCap))
    (by sep_perm)
  split
  · exact sepConj_mono (libcxxStringCapAt_to_stringAt block rb.x0 (bs ++ srcBs) cap) hAlloc
  · exact Entails.refl _

/-- V2 `FnSpecAt` twin of `string_append_str_eh_ro_abi_ok`. -/
theorem string_append_str_eh_ro_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (bs srcBs : List (BitVec 8)) (allocPre allocPost : SepProp)
    (growStack : Nat := 0) (memmoveStack : Nat := 0)
    (hMatch : isStringAppendStrEhAtom real = true)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hgrow : ∀ cap : Nat, stringEhUsableCap cap < bs.length + srcBs.length →
      AbiCallOk onExit (pl.symAddr stringGrowByAndReplaceSym) ctx
        (stringAppendStrEhGrowSpec block dqSrc bs srcBs cap allocPre
          (fun dstPtr => LibcxxStringAt block dstPtr (bs ++ srcBs) ∗ allocPost) growStack))
    (hmemmove : srcBs ≠ [] →
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (stringEhMemmoveSpec dqSrc srcBs memmoveStack))
    (hAlloc : allocPre ⊢ allocPost := by exact Entails.refl _) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringAppendStrEhRoCallSpec block dqSrc bs srcBs allocPre allocPost growStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_str_eh_ro_abi_ok block dqSrc bs srcBs allocPre allocPost growStack memmoveStack
      hMatch hcode hven hgrow hmemmove hAlloc)

end -- public section

end VerifiedLibraries.Libcxx.StringEh
