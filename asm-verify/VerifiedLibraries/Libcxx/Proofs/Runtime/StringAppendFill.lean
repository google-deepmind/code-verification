/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringAppendFillDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp
import VerifiedLibraries.Libcxx.Proofs.V4.StringAppendFillWp

/-!
# LLVM `libc++` `std::__1::basic_string<char>::append(size_t count, char c)` Proof

Machine-code `AbiCallOk` proof over abstract `pl : LinkPlacement` for
`std_1_basic_string_appendAtom` (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`,
87 insns), proved end-to-end via ProofLib V5 Tier 0 (`MidProg`, `StringAppendFillDecomp` +
`StringAppendFillWp` + `stringAppendFill_lowerSoundWith_liveVeneers` +
`abiCallOk_of_singleMidFn_noTpidr`), covering all paths:
- `count = 0` immediate no-op return (`this`);
- SSO in-place fill (`bs.length + count ≤ 22`) via `memset`;
- Long in-place fill (`bs.length + count < cap`) via `memset`;
- SSO-to-Long growth (`_Znwm` → conditional `memmove` → Long header → `memset`);
- Long-to-Long growth (`_Znwm` → conditional `memmove` → `_ZdlPvm` → Long header → `memset`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open Generated.StringAppendFillDecomp

private theorem appendFill_cc0 :
    stringAppendFill_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem appendFill_cc1 :
    stringAppendFill_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem appendFill_cc2 :
    stringAppendFill_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem appendFill_cc3 :
    stringAppendFill_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem appendFill_live_relocs :
    ∀ r ∈ std_1_basic_string_appendAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset stringAppendFill_hints r.offset →
      r.offset = 0xb4 ∨ r.offset = 0xd4 ∨ r.offset = 0xe4 ∨ r.offset = 0x118 := by
  unfold isLiveAtomOffset
  decide

private theorem reaches_materialize_libcxxStringAt {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc (LibcxxStringMatAt block strPtr bs ∗ R) Q) :
    Reaches onExit pc (LibcxxStringAt block strPtr bs ∗ R) Q := by
  dsimp only [LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt strPtr bs ∗ R) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block strPtr bs cap dataPtr) ∗ R))
    (by rw [← sepOr_sepConj_left]; exact Entails.refl _) (Reaches.or_left ?_ ?_)
  · dsimp only [LibcxxStringSsoAt]
    refine Reaches.mono_pre (P' := ⌜bs.length ≤ 22⌝ ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗ R))
      (by sep_perm) (Reaches.pure_left fun hlen => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    refine Reaches.mono_pre ?_ h
    refine Entails.trans (Q := (∃ₛ s : List (BitVec 8), LibcxxStringSsoMatAt strPtr bs s) ∗ R) ?_
      (sepConj_mono (sepOr_intro_left _ _) (Entails.refl R))
    refine Entails.trans ?_
      (sepConj_mono (sepExists_intro (fun s => LibcxxStringSsoMatAt strPtr bs s) slack) (Entails.refl R))
    dsimp only [LibcxxStringSsoMatAt]
    sep_frame
  · exact Reaches.mono_pre (sepConj_mono (sepOr_intro_right _ _) (Entails.refl R)) h

public section

/-! ## 1. Growth Budget Guard & Return-Value Specification -/

/-- Sufficient heap-budget guard for `std::__1::basic_string<char>::append(count, c)` that works
    uniformly across SSO and Long strings without exposing internal capacity `cap`:
    - `count = 0` or `bsLen + count ≤ 22` never allocates;
    - otherwise, any grown capacity `c ≤ alignAllocSize (2 * (bsLen + count))` (covering both
      `bsLen + count` and doubled Long capacity `2 * (cap - 1) < 2 * (bsLen + count)`) fits within
      `MAX_MALLOC_REQ` and the available physical-memory and VA-slot budgets. -/
@[expose] def libcxxStringAppendFillGuard (bsLen physAvail slotsAvail : Nat)
    (count : Nat) : Prop :=
  count = 0 ∨
  bsLen + count ≤ 22 ∨
  (Pure.alignAllocSize (2 * (bsLen + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
   ∀ c, c ≤ Pure.alignAllocSize (2 * (bsLen + count)) →
     Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
     Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)

/-- Stronger AAPCS64 contract for `std::__1::basic_string<char>::append(size_t count, char c)`
    that also records the returned `this` pointer (`rb'.x0 = rb.x0`). -/
@[expose] def libcxxStringAppendFillRetSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜countGuard rb.x1.toNat⌝ ∗ LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗
    heapPost

#derive_abi_frames libcxxStringAppendFillRetSpec

/-! ## 2. Main `AbiCallOk` Proofs (End-to-End via ProofLib V5) -/

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom`
    (`std::__1::basic_string<char>::append(size_t count, char c)`, 87 insns),
    recording the returned `this` pointer (`rb'.x0 = rb.x0`), proved end-to-end via ProofLib V5. -/
theorem libcxx_string_append_fill_ret_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "_Znwm"
    else if s == 1 then pl.symAddr "memmove"
    else if s == 2 then pl.symAddr "_ZdlPvm"
    else if s == 3 then pl.symAddr "memset"
    else pl.atomAddr std_1_basic_string_appendAtom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then newStack
    else if s == 1 then 0
    else if s == 2 then deleteStack
    else if s == 3 then 0
    else 96 + Nat.max newStack deleteStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ spec = cxxNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = memcpyV4Spec .full bs) ∨
        (sym = 2 ∧ ccId = 3 ∧ ∃ ptr cap physAfter slotsAfter,
          spec = freeBlockV4Spec heap block ptr cap physAfter slotsAfter) ∨
        (sym = 3 ∧ ccId = 2 ∧ spec = memsetV4Spec)
      callsInd := fun _ _ _ => False
      callConvs := stringAppendFill_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hcc := Option.some.inj (hLk.symm.trans appendFill_cc1); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (stackOf 0) .sysv =
          some (CallSig.c 1 1 newStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_cxxNewV4 heap block physAvail slotsAvail newStack hnew
    · have hcc := Option.some.inj (hLk.symm.trans appendFill_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_memcpyV4 .full bs hmemmove
    · have hcc := Option.some.inj (hLk.symm.trans appendFill_cc3); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 2) .sysv =
          some (CallSig.c 2 0 deleteStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_freeBlockV4 heap block ptr cap physAfter slotsAfter deleteStack
        (hdel ptr cap physAfter slotsAfter)
    · have hcc := Option.some.inj (hLk.symm.trans appendFill_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 3) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_memsetV4 hmemset
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_appendAtom
      stringAppendFill_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases appendFill_live_relocs r hr hkind hlive with h | h | h | h <;> rw [h]
    · exact hven_new
    · exact hven_memmove
    · exact hven_del
    · exact hven_memset
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 4) .sysv stringAppendFill_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hStackLe : ∀ d ∈ stringAppendFill_hints.callees,
        stackOf d.sym ≤ Nat.max newStack deleteStack := by
      intro d hd
      simp only [stringAppendFill_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
      · exact Nat.zero_le _
    have hLo := stringAppendFill_lowerSoundWith_liveVeneers onExit pl ctx envCtx
      (Nat.max newStack deleteStack) (fun d => stackOf d.sym) hcode hVenLive hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringAppendFill_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 3 2 calleeCc sig spec hLk hSig hCall)
    have hEntryEq : pl.atomAddr std_1_basic_string_appendAtom.id = ext.symAddr 4 := rfl
    have hCcEq : stringAppendFill_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stringAppendFill_hints.frameSize + Nat.max newStack deleteStack = stackOf 4 := by
      simp [stringAppendFill_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1
      (fun
        | [strPtr, countBv, _] =>
            ⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail countBv.toNat⌝ ∗
            LibcxxStringMatAt block strPtr bs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun args rets =>
        match args with
        | [strPtr, countBv, cBv] =>
            match rets with
            | [rv] =>
                ⌜rv = strPtr⌝ ∗
                LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
                (∃ₛ phys' slots', heap phys' slots')
            | _ => ⌜False⌝
        | _ => ⌜False⌝)
  have hMat : AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 3 1 0 0 false) (stackOf 4) v4Spec) := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 4) (ccId := 0)
      (cc := aapcs64CallConv 3 1 0 0 false) (sig := CallSig.c 3 1 (stackOf 4) .sysv)
      (fn := stringAppendFill_l2) (spec := v4Spec)
      hExt appendFill_cc0 (by simp [callConvToCallSig?_aapcs64C]) hLower ?_
    intro args
    dsimp only [v4Spec, mkV4GprSpec]
    refine matchGprList_elim 3 args _
      (fun a => wpProgCall arm64V4Arch .erased appendFillProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 4 0 a (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets fun rs =>
          match xs with
          | [strPtr, countBv, cBv] =>
              match rs with
              | [rv] =>
                  ⌜rv = strPtr⌝ ∗
                  LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
                  (∃ₛ phys' slots', heap phys' slots')
              | _ => ⌜False⌝
          | _ => ⌜False⌝))
      fun xs hxs => ?_
    rcases xs with _ | ⟨strPtr, _ | ⟨countBv, _ | ⟨cBv, _ | _⟩⟩⟩ <;> try simp at hxs
    dsimp only [List.map, matchGprList]
    refine pure_sepConj_elim_left fun hguard => ?_
    exact stringAppendFill_wpProgCall (onExit := fun o _ => onExit o)
      (ext := ext) (cfg := { tlsBase := 0#64 })
      heap block bs physAvail slotsAvail strPtr countBv cBv hguard
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (fun ptr cap physAfter slotsAfter =>
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩)))
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringAppendFillRetSpec]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_materialize_libcxxStringAt
      (block := block) (strPtr := rb0.x0) (bs := bs)
      (R := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        ⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb0.x1.toNat⌝ ∗
        heap physAvail slotsAvail) ?_)
  have hRun := hMat rb0 stackCap hsp
    (by simpa [V4CallSpec.toAbiSpec, stackOf, libcxxStringAppendFillRetSpec] using hcap)
  refine Reaches.mono_pre ?_ hRun
  change _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
    (⌜libcxxStringAppendFillGuard bs.length physAvail slotsAvail rb0.x1.toNat⌝ ∗
     LibcxxStringMatAt block rb0.x0 bs ∗ heap physAvail slotsAvail)
  sep_perm

/-- Symbol-addressed `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc`
    recording the returned `this` pointer (`rb'.x0 = rb.x0`). -/
theorem libcxx_string_append_fill_ret_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillRetSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

/-- Full `AbiCallOk` proof for `std_1_basic_string_appendAtom` directly targeting
    `libcxxStringAppendFillSpec` (plugs directly into `libcxx_string_resize_atom_ok`). -/
theorem libcxx_string_append_fill_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_appendAtom.id) ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) := by
  refine AbiCallOk.conseq
    (spec := libcxxStringAppendFillRetSpec
      (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
      block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
      (96 + Nat.max newStack deleteStack))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
    (libcxx_string_append_fill_ret_atom_ok heap block bs physAvail slotsAvail newStack
      deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset)
  dsimp only [libcxxStringAppendFillRetSpec, libcxxStringAppendFillSpec]
  sep_frame

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::append(size_t count, char c)`
    directly targeting `libcxxStringAppendFillSpec` (plugs directly into
    `libcxx_string_resize_sym_ok`). -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc"]
theorem libcxx_string_append_fill_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
      pl.atomAddr std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none)
    (hven_del : pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none)
    (hven_memset : pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs))
    (hdel : ∀ (ptr : BitVec 64) (oldCap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr oldCap physAfter slotsAfter deleteStack))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillSpec
        (heap physAvail slotsAvail) (∃ₛ phys' slots', heap phys' slots')
        block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_append_fill_atom_ok heap block bs physAvail slotsAvail newStack
    deleteStack hcode hven_new hven_memmove hven_del hven_memset hnew hmemmove hdel hmemset

end -- public section

end VerifiedLibraries.Libcxx
