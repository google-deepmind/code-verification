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
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod16

import ProofLib.Arm64.V5
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Arm64
import VerifiedLibraries.Libcxx.Generated.VecPod16InsertWithSizeDecomp

/-!
# LLVM 22 `libc++` 16-Byte POD `std::__1::vector<T>::__insert_with_size` Proofs

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt` and `AbiCallOk`)
for LLVM 22 `libc++` `-fno-exceptions` 16-byte trivially-copyable POD
`std::__1::vector<T>::__insert_with_size` (`vecPod16InsertWithSizeCanonAtom`, `540` B, `135` insns,
`96`-byte stack frame, `7` live `.call26` relocations plus `2` dead throw sites).

Covers all control-flow paths for arbitrary `posIdx ≤ xs.length` and polymorphic 16-byte POD
element types `{α : Type}` with `(elemRep, elemBytes)`:
- Empty insert (`ys.length = 0`): early exit returning `posPtr = bufPtr + 16 * posIdx`.
- In-place append (`posIdx = xs.length`, `xs.length + ys.length ≤ cap`): copies `ys` via
  `memmove` (`0xc0`) into uninitialized tail space and updates `__end_`.
- In-place mid-insert (`posIdx < xs.length`, `xs.length + ys.length ≤ cap`): handles both
  `xs.length - posIdx < ys.length` (`memmove` `0xc0` + `q0` shift loop `0xfc` + zero-len `0x160` +
  `memmove` `0x170`) and `ys.length ≤ xs.length - posIdx` (`q0` tail extension loop `0x144` +
  overlapping in-buffer `memmove` `0x160` + `memmove` `0x170`).
- Reallocating insert (`cap < xs.length + ys.length`): allocates `16 * vecPod16RecommendCap` bytes
  via `_Znwm` (`0x88`), copies `ys` via `q0` loop (`0x190`), copies suffix (`0x1b4`) and prefix
  (`0x1d4`) via `memcpy`, frees the old buffer via `_ZdlPvm` (`0x1ec`) when `cap ≠ 0`, updates
  `{__begin_, __end_, __cap_}`, and returns `newBuf + 16 * posIdx`.

Exports allocator-parametric general contracts, a `pos = end()` append specialization over
`CxxElemsAt`, live-veneer and full-veneer variants, and budgeted `CxxAbiIface` wrappers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.VecPod16InsertWithSizeDecomp

/-! ## 1. Public Specifications & Live-Veneer Predicate -/

public section

/-- Reallocated element capacity computed by LLVM 22 `libc++` 16-byte POD
    `std::__1::vector<T>::__recommend(len + n)`:
    `max (len + n) (2 * cap)` when `cap < 2 ^ 59 - 1`, else `2 ^ 60 - 1`. -/
@[expose] def vecPod16RecommendCap (len cap n : Nat) : Nat :=
  if cap < 2 ^ 59 - 1 then Nat.max (len + n) (2 * cap) else 2 ^ 60 - 1

/-- Post-insert element capacity for 16-byte POD `std::__1::vector<T>::__insert_with_size`. -/
@[expose] def vecPod16InsertCap (len cap n : Nat) : Nat :=
  if len + n ≤ cap then cap else vecPod16RecommendCap len cap n

/-- The `7` live `.call26` relocation offsets in `vecPod16InsertWithSizeCanonAtom`
    (`0x88` `_Znwm`, `0xc0`/`0x160`/`0x170` `memmove`, `0x1b4`/`0x1d4` `memcpy`, `0x1ec` `_ZdlPvm`),
    omitting the `2` dead throw sites (`0x214`, `0x218`). -/
@[expose] def vecPod16InsertLiveRelocOffsets : List Nat :=
  [0x88, 0xc0, 0x160, 0x170, 0x1b4, 0x1d4, 0x1ec]

/-- Persistent predicate asserting that every live `.call26` relocation in
    `vecPod16InsertWithSizeCanonAtom` (`vecPod16InsertLiveRelocOffsets`, excluding dead throw sites
    `0x214` and `0x218`) has a valid loaded veneer whenever `pl.veneerAt` is `some`. -/
@[expose] def VecPod16InsertLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset ∈ vecPod16InsertLiveRelocOffsets ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod16InsertLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod16InsertLiveVeneersLoaded real pl) := by
  unfold VecPod16InsertLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod16InsertLiveVeneersLoaded` from `veneerAt = none` on all `7` live sites. -/
theorem vecPod16InsertLiveVeneersLoaded_of_noVeneers {real : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off ∈ vecPod16InsertLiveRelocOffsets, pl.veneerAt real.id off = none) :
    emp ⊢ VecPod16InsertLiveVeneersLoaded real pl := by
  unfold VecPod16InsertLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rw [hno r.offset hOff] at hVen
  cases hVen

/-- Discharge `VecPod16InsertLiveVeneersLoaded` from explicit `veneerAt = none` hypotheses at the
    `7` live call offsets (`0x88`, `0xc0`, `0x160`, `0x170`, `0x1b4`, `0x1d4`, `0x1ec`). -/
theorem vecPod16InsertLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h88 : pl.veneerAt real.id 0x88 = none)
    (hc0 : pl.veneerAt real.id 0xc0 = none)
    (h160 : pl.veneerAt real.id 0x160 = none)
    (h170 : pl.veneerAt real.id 0x170 = none)
    (h1b4 : pl.veneerAt real.id 0x1b4 = none)
    (h1d4 : pl.veneerAt real.id 0x1d4 = none)
    (h1ec : pl.veneerAt real.id 0x1ec = none) :
    emp ⊢ VecPod16InsertLiveVeneersLoaded real pl := by
  refine vecPod16InsertLiveVeneersLoaded_of_noVeneers fun off hoff => ?_
  simp only [vecPod16InsertLiveRelocOffsets, List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod16InsertLiveVeneersLoaded real pl`. -/
theorem vecPod16InsertLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod16InsertLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod16InsertLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt real.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-- Single-buffer `memmove(base + dstOff, base + srcOff, n)` contract (`stackNeed := 0`,
    definitionally equal to `VerifiedLibraries.MuslRust.memmoveInBufSpec`) used for the
    overlapping in-place shift at `+0x160`. -/
@[expose] def vecPod16MemmoveInBufSpec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo base .full bufBs
  post := fun rb rb' =>
    ptsTo base .full
      (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames vecPod16MemmoveInBufSpec

/-- Allocator-parametric ProofLib V2 `CallSpec` for LLVM 22 `libc++` 16-byte POD
    `std::__1::vector<T>::__insert_with_size(vec, pos, first, last, n)`:
    `x0 = vecPtr`, `x1 = bufPtr + 16 * posIdx`, `x2 = firstPtr`,
    `x3 = firstPtr + 16 * ys.length`, `x4 = ys.length`; returns `newBuf + 16 * posIdx` in `x0`. -/
@[expose] def vecPod16InsertWithSizeCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (stackNeed : Nat) : CallSpec :=
  .fn5 (stackNeed := stackNeed)
    (pre := fun vecPtr posPtr firstPtr lastPtr nBV =>
      ⌜posIdx ≤ xs.length ∧
        posPtr = bufPtr + BitVec.ofNat 64 (16 * posIdx) ∧
        lastPtr = firstPtr + BitVec.ofNat 64 (16 * ys.length) ∧
        nBV = BitVec.ofNat 64 ys.length ∧
        firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64 ∧
        xs.length + ys.length < 2 ^ 60⌝ ∗
      CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr xs ∗
      ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
      allocPre)
    (post := fun vecPtr _ firstPtr _ _ ret =>
      ∃ₛ newBuf : BitVec 64,
        ⌜ret = newBuf + BitVec.ofNat 64 (16 * posIdx)⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr
          (vecPod16InsertCap xs.length cap ys.length) newBuf
          (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
        ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
        allocPost)

/-- Allocator-parametric `AbiSpec` corresponding to `vecPod16InsertWithSizeCallSpec`. -/
@[expose] def vecPod16InsertWithSizeSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (stackNeed : Nat) : AbiSpec :=
  (vecPod16InsertWithSizeCallSpec elemRep elemBytes block allocPre allocPost bufPtr cap posIdx xs
    dqSrc ys stackNeed).toAbiSpec

/-- Allocator-parametric ProofLib V2 `CallSpec` for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` specialized to append at `pos = end()`
    (`CxxElemsAt 16 elemRep` source slice, returning `newBuf + 16 * xs.length`). -/
@[expose] def vecPod16InsertEndCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α)
    (stackNeed : Nat) : CallSpec :=
  .fn5 (stackNeed := stackNeed)
    (pre := fun vecPtr posPtr firstPtr lastPtr nBV =>
      ⌜posPtr = bufPtr + BitVec.ofNat 64 (16 * xs.length) ∧
        lastPtr = firstPtr + BitVec.ofNat 64 (16 * ys.length) ∧
        nBV = BitVec.ofNat 64 ys.length ∧
        firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64 ∧
        xs.length + ys.length < 2 ^ 60⌝ ∗
      CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr xs ∗
      CxxElemsAt 16 elemRep firstPtr ys ∗
      allocPre)
    (post := fun vecPtr _ firstPtr _ _ ret =>
      ∃ₛ newBuf : BitVec 64,
        ⌜ret = newBuf + BitVec.ofNat 64 (16 * xs.length)⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr
          (vecPod16InsertCap xs.length cap ys.length) newBuf (xs ++ ys) ∗
        CxxElemsAt 16 elemRep firstPtr ys ∗
        allocPost)

/-- Allocator-parametric `AbiSpec` corresponding to `vecPod16InsertEndCallSpec`. -/
@[expose] def vecPod16InsertEndSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α)
    (stackNeed : Nat) : AbiSpec :=
  (vecPod16InsertEndCallSpec elemRep block allocPre allocPost bufPtr cap xs ys stackNeed).toAbiSpec

end -- public section

/-! ## 2. Private Arithmetic, Byte-Slice, & Live-Veneer Helpers -/

private theorem bv64_asr_mul_pow2 {n k : Nat} (h : n * 2 ^ k < 2 ^ 63) :
    BitVec.sshiftRight (BitVec.ofNat 64 (n * 2 ^ k)) k = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have h1 : (BitVec.ofNat 64 (n * 2 ^ k)).toInt = ((n * 2 ^ k : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 2 ^ k < 2 ^ 64),
      show 2 * (n * 2 ^ k) < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    have hn : n < 2 ^ 63 := by
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * 2 ^ k := Nat.mul_le_mul_left n hk
        _ < 2 ^ 63 := h
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      show 2 * n < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]
  have hpow : ((n * 2 ^ k : Nat) : Int) = (n : Int) * (2 ^ k : Int) := by push_cast; rfl
  have hne : ((2 ^ k : Nat) : Int) ≠ 0 := by
    have : 0 < 2 ^ k := Nat.pos_of_ne_zero (Nat.ne_of_gt Nat.one_le_two_pow)
    omega
  rw [hpow, Int.shiftRight_eq_div_pow]
  have hcast : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [hcast, Int.mul_ediv_cancel _ hne]

private theorem bv64_mul16_sub_asr4 {a : BitVec 64} {m n : Nat}
    (hle : m ≤ n) (hbd : 16 * n < 2 ^ 63) :
    BitVec.sshiftRight ((a + BitVec.ofNat 64 (16 * n)) - (a + BitVec.ofNat 64 (16 * m))) 4 =
      BitVec.ofNat 64 (n - m) := by
  have hsub : (a + BitVec.ofNat 64 (16 * n)) - (a + BitVec.ofNat 64 (16 * m)) =
      BitVec.ofNat 64 ((n - m) * 2 ^ 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (n - m) * 2 ^ 4 = 16 * n - 16 * m := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * m < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * n - 16 * m < 2 ^ 64)]
    omega
  rw [hsub]
  exact bv64_asr_mul_pow2 (by omega)

private theorem bv64_mul16_sub_asr3 {a : BitVec 64} {cap : Nat} (hbd : 16 * cap < 2 ^ 63) :
    BitVec.sshiftRight ((a + BitVec.ofNat 64 (16 * cap)) - a) 3 = BitVec.ofNat 64 (2 * cap) := by
  have hsub : (a + BitVec.ofNat 64 (16 * cap)) - a = BitVec.ofNat 64 ((2 * cap) * 2 ^ 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hsub]
  exact bv64_asr_mul_pow2 (by omega)

private theorem bv64_toInt_ofNat_lt {a : Nat} (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    show 2 * a < 2 ^ 64 by omega, ↓reduceIte]

private theorem bv64_sle_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.sle (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle, bv64_toInt_ofNat_lt ha, bv64_toInt_ofNat_lt hb]; simp

private theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt, bv64_toInt_ofNat_lt ha, bv64_toInt_ofNat_lt hb]; simp

private theorem bv64_ushiftRight_zero_of_lt {n k : Nat} (hn : n < 2 ^ k) (hk : k ≤ 64) :
    (BitVec.ofNat 64 n) >>> k = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
    omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]

private theorem bv64_lsl4_ofNat (n : Nat) :
    (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]
  have h16 : 2 ^ 4 = 16 := rfl
  rw [h16, Nat.mul_comm (n % 2 ^ 64) 16, Nat.mul_mod_mod]

private theorem bv64_add_mul16 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (16 * m) + BitVec.ofNat 64 (16 * n) =
      a + BitVec.ofNat 64 (16 * (m + n)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem bv64_add_mul16_step (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (16 * m) + 16#64 = a + BitVec.ofNat 64 (16 * (m + 1)) := by
  have h := bv64_add_mul16 a m 1
  simpa using h

private theorem leBytes128_pod16_eq {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 16) (a : α) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE (elemBytes a) 0) = elemBytes a := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := elemBytes a) (off := 0)
    (by rw [hLen]; omega)
  rw [List.drop_zero, List.take_of_length_le (by rw [hLen]; exact Nat.le_refl 16)] at h
  exact h

private theorem leBytes128_encode_pod16 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 16) (a : α) :
    Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE (elemBytes a) 0)) = elemBytes a :=
  leBytes128_pod16_eq hLen a

private theorem deadThrowSpec_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] (addr : BitVec 64) (sn : Nat := 0) :
    AbiCallOk onExit addr ctx
      { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } .sysv := by
  rw [AbiCallOk.def_iff]
  intro rb capS _ _
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
  exact Reaches.pure_left False.elim

private theorem vecPod16InsertWithSize_liveOffsets_check :
    ∀ r ∈ vecPod16InsertWithSizeCanonAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset vecPod16InsertWithSize_hints r.offset →
      r.offset ∈ vecPod16InsertLiveRelocOffsets := by
  intro r hMem _ hLive
  change r ∈ [
    { offset := 0x88, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc0, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x160, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x170, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x1b4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x1d4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x1ec, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x214, kind := .call26, target := .sym vecPod16ThrowLengthErrorSym true, addend := 0 },
    { offset := 0x218, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exfalso
    have hDead : ¬ isLiveAtomOffset vecPod16InsertWithSize_hints 0x214 := by
      unfold isLiveAtomOffset
      intro ⟨b, hb, hlive, hrange⟩
      have hmem : ∀ b ∈ vecPod16InsertWithSize_hints.blocks,
          b.dead = false → ¬ (b.off ≤ 0x214 ∧ 0x214 < b.off + b.insnsLen * 4) := by decide
      exact hmem b hb hlive hrange
    exact hDead hLive
  · exfalso
    have hDead : ¬ isLiveAtomOffset vecPod16InsertWithSize_hints 0x218 := by
      unfold isLiveAtomOffset
      intro ⟨b, hb, hlive, hrange⟩
      have hmem : ∀ b ∈ vecPod16InsertWithSize_hints.blocks,
          b.dead = false → ¬ (b.off ≤ 0x218 ∧ 0x218 < b.off + b.insnsLen * 4) := by decide
      exact hmem b hb hlive hrange
    exact hDead hLive

private theorem vecPod16InsertWithSize_liveVeneers_transport
    {real : CodeAtom} {pl : LinkPlacement} {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true) :
    VecPod16InsertLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod16InsertWithSizeCanonAtom vecPod16InsertWithSize_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16InsertWithSizeId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16InsertWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod16InsertWithSizeId real.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  have hid : idMap vecPod16InsertWithSizeCanonAtom.id = real.id := by
    change vectorIdMap1 canonVecPod16InsertWithSizeId real.id canonVecPod16InsertWithSizeId = real.id
    simp [vectorIdMap1]
  unfold VecPod16InsertLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hOffLive : r.offset ∈ vecPod16InsertLiveRelocOffsets :=
    vecPod16InsertWithSize_liveOffsets_check r hMem hKind hLive
  let r' := remapReloc0 idMap symMap r
  have hMem' : r' ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : r'.kind = .call26 ∨ r'.kind = .jump26 := hKind
  have hOff' : r'.offset ∈ vecPod16InsertLiveRelocOffsets := hOffLive
  have hVen' : pl.veneerAt real.id r'.offset = some v := by
    change pl.veneerAt (idMap vecPod16InsertWithSizeCanonAtom.id) r.offset = some v at hVen
    rw [hid] at hVen
    exact hVen
  have hTgt : pl.resolveTarget r'.target r'.addend =
      (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend := by
    cases h : r.target <;>
      simp [r', remapReloc0, remapTarget, pullPlacement0, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, h]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       r0.offset ∈ vecPod16InsertLiveRelocOffsets ∧ pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r' ∈ real.relocs ∧ (r'.kind = .call26 ∨ r'.kind = .jump26) ∧
       r'.offset ∈ vecPod16InsertLiveRelocOffsets ∧ pl.veneerAt real.id r'.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r'.target r'.addend))) :=
    Entails.trans (sepForall_elim _ r') (sepForall_elim _ v)
  rw [← hTgt]
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩)) (sepImp_mp _ _)))

private theorem vecPod16_memmoveInit_of_uninit
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {dstBs srcBs : List (BitVec 8)}
    (hUninit : AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs)) :
    AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs) := by
  have hBupd := abiCallOk_bupd_pre hUninit
  rw [AbiCallOk.def_iff] at hBupd ⊢
  intro rb capS hsp hcap
  refine Reaches.mono_pre ?_ (hBupd rb capS hsp hcap)
  dsimp only [memmoveSpec, memcpySpec, memmoveUninitSpec, memcpyUninitSpec]
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine pure_sepConj_elim_left fun ⟨hdLen, hsLen, hdBd, hsBd⟩ => ?_
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full rb.x0 dstBs) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [hdLen]
  exact pure_sepConj_intro_left ⟨hsLen, hdBd, hsBd⟩ Entails.rfl

private theorem vecPod16_writeSlice_shiftRight {α : Type}
    {elemBytes : α → List (BitVec 8)} (hLen : ∀ a, (elemBytes a).length = 16)
    (tail : List α) {n : Nat} (hn : n ≤ tail.length) :
    let buf := tail.flatMap elemBytes
    AtomSep.Pure.writeSlice buf (16 * n) (AtomSep.Pure.readSlice buf 0 (16 * (tail.length - n))) =
      buf.take (16 * n) ++ (tail.take (tail.length - n)).flatMap elemBytes := by
  intro buf
  have hBufLen : buf.length = 16 * tail.length := flatMap_length_pod16 hLen tail
  have hDecomp : buf = (tail.take (tail.length - n)).flatMap elemBytes ++
      (tail.drop (tail.length - n)).flatMap elemBytes := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hMidLen : ((tail.take (tail.length - n)).flatMap elemBytes).length = 16 * (tail.length - n) := by
    rw [flatMap_length_pod16 hLen, List.length_take, Nat.min_eq_left (by omega)]
  have hRead : AtomSep.Pure.readSlice buf 0 (16 * (tail.length - n)) =
      (tail.take (tail.length - n)).flatMap elemBytes := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero, hDecomp, List.take_append, hMidLen, Nat.sub_self, List.take_zero,
      List.append_nil, List.take_of_length_le (by omega)]
  rw [hRead]
  unfold AtomSep.Pure.writeSlice
  rw [hMidLen, show 16 * n + 16 * (tail.length - n) = 16 * tail.length by omega,
    List.drop_of_length_le (by omega), List.append_nil]

/-! ## 3. Shared V5 Tier-0 (`MidProg`) Environment & Per-Branch Proofs -/

private def insertProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := vecPod16InsertWithSize_l2, cc := 0 }

private def insertSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_Znwm"
  | 1 => pl.symAddr "memmove"
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_ZdlPvm"
  | 4 => pl.atomAddr vecPod16InsertWithSizeCanonAtom.id
  | _ => 0#64

private def insertStackOf (newStack deleteStack : Nat) : SymId → Nat
  | 0 => newStack
  | 1 => 0
  | 2 => 0
  | 3 => deleteStack
  | 4 => 96 + Nat.max newStack deleteStack
  | _ => 0

private def insertNewV4Spec (block : BitVec 64 → Nat → SepProp) (allocPre allocMid : SepProp)
    (len cap n : Nat) : V4CallSpec SepProp :=
  let newCap := vecPod16RecommendCap len cap n
  mkV4GprSpec 1 1 1
    (fun xs' => match xs' with
      | [req] => ⌜cap < len + n ∧ req = BitVec.ofNat 64 (16 * newCap)⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets => match rets with
      | [p] =>
        ⌜p ≠ 0#64 ∧ p.toNat + 16 * newCap < 2 ^ 63⌝ ∗
        ptsToUninit p (16 * newCap) ∗ block p (16 * newCap) ∗ allocMid
      | _ => ⌜False⌝)

private def insertMemmoveUninitV4 (p : Dfrac × List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs' => match xs' with
      | [dst, src, n] =>
        ⌜p.2.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src p.1 p.2
      | _ => ⌜False⌝)
    (fun xs' rets => match xs', rets with
      | [dst, src, _], [r] =>
        ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜r = dst⌝
      | _, _ => ⌜False⌝)

private def insertMemmoveInitV4 (p : Dfrac × List (BitVec 8) × List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs' => match xs' with
      | [dst, src, n] =>
        ⌜p.2.1.length = n.toNat ∧ p.2.2.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full p.2.1 ∗ ptsTo src p.1 p.2.2
      | _ => ⌜False⌝)
    (fun xs' rets => match xs', rets with
      | [dst, src, _], [r] =>
        ptsTo dst .full p.2.2 ∗ ptsTo src p.1 p.2.2 ∗ ⌜r = dst⌝
      | _, _ => ⌜False⌝)

private def insertMemmoveInBufV4 (posIdx len : Nat)
    (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs' => match xs' with
      | [dst, src, n] =>
        ⌜posIdx < len ∧
          dst = p.1 + BitVec.ofNat 64 p.2.2.1 ∧
          src = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
          p.2.2.1 + n.toNat ≤ p.2.1.length ∧
          p.2.2.2 + n.toNat ≤ p.2.1.length ∧
          n.toNat < 2 ^ 63 ∧
          p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗
        ptsTo p.1 .full p.2.1
      | _ => ⌜False⌝)
    (fun xs' rets => match xs', rets with
      | [dst, _, n], [r] =>
        ptsTo p.1 .full
          (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
            (AtomSep.Pure.readSlice p.2.1 p.2.2.2 n.toNat)) ∗
        ⌜r = dst⌝
      | _, _ => ⌜False⌝)

private def insertMemcpyV4 (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs' => match xs' with
      | [dst, src, n] =>
        ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src .full bs
      | _ => ⌜False⌝)
    (fun xs' rets => match xs', rets with
      | [dst, src, _], [r] =>
        ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜r = dst⌝
      | _, _ => ⌜False⌝)

private def insertDelV4Spec {α : Type} (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs : List α) (n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun xs' => match xs' with
      | [p, sz] =>
        ⌜cap < xs.length + n ∧ cap ≠ 0 ∧ p = bufPtr ∧
          sz = BitVec.ofNat 64 (16 * cap) ∧ bufPtr ≠ 0#64 ∧
          xs.length ≤ cap ∧ bufPtr.toNat + 16 * cap ≤ 2 ^ 64⌝ ∗
        ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
        block bufPtr (16 * cap) ∗ allocMid
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def insertExt {α : Type} (pl : LinkPlacement) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α) (n : Nat) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (insertSymAddr pl) vecPod16InsertWithSize_ccTable).withCall 0 1
        (insertNewV4Spec block allocPre allocMid xs.length cap n)).withCallFam 1 2
      insertMemmoveUninitV4).withCallFam 1 2
    insertMemmoveInitV4).withCallFam 1 2
  (insertMemmoveInBufV4 posIdx xs.length)).withCallFam 2 2
    insertMemcpyV4 |>.withCall 3 3 (insertDelV4Spec elemBytes block allocMid allocPost bufPtr cap xs n)

private theorem insertExt_calls_new {α : Type} (pl : LinkPlacement) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α) (n : Nat) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 0 1
      (insertNewV4Spec block allocPre allocMid xs.length cap n) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial, trivial⟩)))))

private theorem insertExt_calls_memmoveUninit {α : Type} (pl : LinkPlacement)
    (elemBytes : α → List (BitVec 8)) (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp) (bufPtr : BitVec 64) (cap posIdx : Nat)
    (xs : List α) (n : Nat) (p : Dfrac × List (BitVec 8)) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 1 2
      (insertMemmoveUninitV4 p) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial, p, rfl⟩))))

private theorem insertExt_calls_memmoveInit {α : Type} (pl : LinkPlacement)
    (elemBytes : α → List (BitVec 8)) (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp) (bufPtr : BitVec 64) (cap posIdx : Nat)
    (xs : List α) (n : Nat) (p : Dfrac × List (BitVec 8) × List (BitVec 8)) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 1 2
      (insertMemmoveInitV4 p) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial, p, rfl⟩)))

private theorem insertExt_calls_memmoveInBuf {α : Type} (pl : LinkPlacement)
    (elemBytes : α → List (BitVec 8)) (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp) (bufPtr : BitVec 64) (cap posIdx : Nat)
    (xs : List α) (n : Nat) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 1 2
      (insertMemmoveInBufV4 posIdx xs.length p) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inr (Or.inr (Or.inl ⟨trivial, trivial, p, rfl⟩))

private theorem insertExt_calls_memcpy {α : Type} (pl : LinkPlacement)
    (elemBytes : α → List (BitVec 8)) (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp) (bufPtr : BitVec 64) (cap posIdx : Nat)
    (xs : List α) (n : Nat) (bs : List (BitVec 8)) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 2 2
      (insertMemcpyV4 bs) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inr (Or.inl ⟨trivial, trivial, bs, rfl⟩)

private theorem insertExt_calls_del {α : Type} (pl : LinkPlacement)
    (elemBytes : α → List (BitVec 8)) (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp) (bufPtr : BitVec 64) (cap posIdx : Nat)
    (xs : List α) (n : Nat) :
    (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs n).calls 3 3
      (insertDelV4Spec elemBytes block allocMid allocPost bufPtr cap xs n) := by
  unfold insertExt
  simp only [Arm64EnvCtx.withCall_calls, Arm64EnvCtx.withCallFam]
  exact Or.inl ⟨trivial, trivial, trivial⟩

private def insertPostFn {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPost : SepProp)
    (vecPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) : List Val → SepProp :=
  fun rets =>
    matchGprList 1 rets fun rets =>
      match rets with
      | [ret] =>
        ∃ₛ newBuf : BitVec 64,
          ⌜ret = newBuf + BitVec.ofNat 64 (16 * posIdx)⌝ ∗
          CxxVecAtPtr block 16 elemRep vecPtr
            (vecPod16InsertCap xs.length cap ys.length) newBuf
            (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
          ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
          allocPost
      | _ => ⌜False⌝

private def insertWpBlk {onExit : ProcessOutcome → Prop} {α : Type}
    (pl : LinkPlacement)
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (blkId : BlockId) (args : List Val) : SepProp :=
  let ext := insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs ys.length
  let postFn := insertPostFn elemRep elemBytes block allocPost vecPtr firstPtr cap posIdx xs dqSrc ys
  wpBlockTerm (progArch arm64V4Arch .erased insertProg ext ({} : Arm64CallCfg) (fun o _ => onExit o))
    .erased ext ({} : Arm64CallCfg) vecPod16InsertWithSize_l2 ab postFn postFn
    (fun o _ => onExit o) blkId args

/-- Subcase 2B (`1 ≤ ys.length ≤ xs.length - posIdx`, `xs.length + ys.length ≤ cap`):
    block 14 (`0x144` tail-extension `q0` loop) -> block 15 (`0x154`) -> `0x160` in-buf `memmove`
    -> `0x170` `memmove` -> return. -/
private theorem vecPod16_branch_inPlace_leTail
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCapPos : cap ≠ 0)
    (hneB : bufPtr ≠ 0#64) (hbdB : bufPtr.toNat + 16 * cap < 2 ^ 63)
    (hYsPos : 1 ≤ ys.length) (hFits : ys.length ≤ cap - xs.length)
    (hLeTail : ys.length ≤ xs.length - posIdx) :
    ((CxxElemsAt 16 elemRep bufPtr xs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
      block bufPtr (16 * cap)) ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
     allocPre) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 14
      [Val.int .w64 (BitVec.ofNat 64 (16 * (xs.length - posIdx - ys.length))),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 firstPtr,
       Val.int .w64 vecPtr,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
       Val.int .w64 (BitVec.ofNat 64 (16 * ys.length)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length))] := by
  have hPosLtXs : posIdx < xs.length := by omega
  let tail := xs.drop posIdx
  let midLen := xs.length - posIdx - ys.length
  let mid := tail.take midLen
  let hi := xs.drop (xs.length - ys.length)
  have hHiEq : hi = tail.drop midLen := by
    dsimp only [hi, tail, midLen]; rw [List.drop_drop]; congr 1; omega
  have hHiLen : hi.length = ys.length := by dsimp only [hi]; rw [List.length_drop]; omega
  have hTailLen : tail.length = xs.length - posIdx := by dsimp only [tail]; rw [List.length_drop]
  have hMidLen : mid.length = midLen := by
    dsimp only [mid]; rw [List.length_take, hTailLen, Nat.min_eq_left (by omega)]
  have hPost14 :
      (CxxElemsAt 16 elemRep bufPtr xs ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (hi.flatMap elemBytes) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
       block bufPtr (16 * cap) ∗
       ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
       allocPre) ⊢
      insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
        vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 15
        [Val.int .w64 (BitVec.ofNat 64 (16 * midLen)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 firstPtr,
         Val.int .w64 vecPtr,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
         Val.int .w64 (BitVec.ofNat 64 (16 * ys.length)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length)))] := by
    unfold insertWpBlk
    prog_steps_block
    have hSpXs : CxxElemsAt 16 elemRep bufPtr xs ⊢
        CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (tail.flatMap elemBytes) := by
      rw [cxxElemsAt_split_at 16 elemRep bufPtr xs posIdx hPosLe]
      refine sepConj_mono Entails.rfl (cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo _ tail ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64), hTailLen]
      omega
    refine Entails.trans (by sep_perm : _ ⊢ CxxElemsAt 16 elemRep bufPtr xs ∗ _) ?_
    refine Entails.trans (sepConj_mono hSpXs Entails.rfl) ?_
    have hDst160 : bufPtr + BitVec.ofNat 64 (16 * xs.length) - BitVec.ofNat 64 (16 * midLen) =
        (bufPtr + BitVec.ofNat 64 (16 * posIdx)) + BitVec.ofNat 64 (16 * ys.length) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * midLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * ys.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
      omega
    rw [hDst160]
    prog_steps_block
    have hMidToNat : (BitVec.ofNat 64 (16 * midLen)).toNat = 16 * midLen := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    prog_ext_call! (insertExt_calls_memmoveInBuf pl elemBytes block allocPre allocMid allocPost
      bufPtr cap posIdx xs ys.length
      (bufPtr + BitVec.ofNat 64 (16 * posIdx), tail.flatMap elemBytes, 16 * ys.length, 0)) => r0
    · refine ⟨hPosLtXs, rfl, by simp, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [flatMap_length_pod16 hElemLen, hTailLen, hMidToNat]; omega
      · dsimp only; rw [flatMap_length_pod16 hElemLen, hTailLen, hMidToNat]; omega
      · rw [hMidToNat]; omega
      · dsimp only; rw [flatMap_length_pod16 hElemLen, hTailLen, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
        omega
    rw [hMidToNat]
    have hShift := vecPod16_writeSlice_shiftRight hElemLen tail (n := ys.length) (by omega)
    dsimp only at hShift
    have hSubLen : tail.length - ys.length = midLen := by omega
    rw [hSubLen] at hShift
    rw [hShift]
    let stale := (tail.flatMap elemBytes).take (16 * ys.length)
    have hStaleLen : stale.length = 16 * ys.length := by
      dsimp only [stale]; rw [List.length_take, flatMap_length_pod16 hElemLen, hTailLen,
        Nat.min_eq_left (by omega)]
    have hSpShift :
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full
          (stale ++ (tail.take midLen).flatMap elemBytes) ⊢
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full stale ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (mid.flatMap elemBytes) := by
      have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * posIdx)) (dq := .full)
        (bs1 := stale) (bs2 := mid.flatMap elemBytes)
        (by rw [hStaleLen, flatMap_length_pod16 hElemLen, hMidLen]; omega)
      rw [hStaleLen, bv64_add_mul16] at ha; exact Entails.of_eq ha
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full
        (stale ++ (tail.take midLen).flatMap elemBytes) ∗ _) ?_
    refine Entails.trans (sepConj_mono hSpShift Entails.rfl) ?_
    prog_steps_block
    have hYs16ToNat : (BitVec.ofNat 64 (16 * ys.length)).toNat = 16 * ys.length := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    prog_ext_call! (insertExt_calls_memmoveInit pl elemBytes block allocPre allocMid allocPost
      bufPtr cap posIdx xs ys.length (dqSrc, stale, ys.flatMap elemBytes)) => r1
    · refine ⟨by rw [hStaleLen, hYs16ToNat],
        by rw [flatMap_length_pod16 hElemLen, hYs16ToNat], ?_, ?_⟩
      · rw [hYs16ToNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
        omega
      · rw [hYs16ToNat]; omega
    prog_steps_block
    dsimp only [insertPostFn, matchGprList]
    have hCapEq : vecPod16InsertCap xs.length cap ys.length = cap := by
      unfold vecPod16InsertCap; simp [show xs.length + ys.length ≤ cap by omega]
    rw [hCapEq]
    have hJoinElems :
        (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (mid.flatMap elemBytes) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (hi.flatMap elemBytes)) ⊢
        CxxElemsAt 16 elemRep bufPtr (xs.take posIdx ++ ys ++ xs.drop posIdx) := by
      have hMidHi :
          (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (mid.flatMap elemBytes) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (hi.flatMap elemBytes)) ⊢
          ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes) := by
        have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length)))
          (dq := .full) (bs1 := mid.flatMap elemBytes) (bs2 := hi.flatMap elemBytes)
          (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen, hMidLen, hHiLen]; omega)
        rw [flatMap_length_pod16 hElemLen, hMidLen, bv64_add_mul16,
          show posIdx + ys.length + midLen = xs.length by omega] at ha
        refine Entails.trans (Entails.of_eq ha.symm) ?_
        rw [← List.flatMap_append, hHiEq, List.take_append_drop]; exact Entails.rfl
      have hYsTail :
          (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes)) ⊢
          CxxElemsAt 16 elemRep (bufPtr + BitVec.ofNat 64 (16 * posIdx)) (ys ++ xs.drop posIdx) := by
        have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * posIdx))
          (dq := .full) (bs1 := ys.flatMap elemBytes) (bs2 := (xs.drop posIdx).flatMap elemBytes)
          (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen, List.length_drop]; omega)
        rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
        refine Entails.trans (Entails.of_eq ha.symm) ?_
        rw [← List.flatMap_append]
        refine ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom _ _ ?_
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64),
          List.length_append, List.length_drop]
        omega
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hMidHi)) ?_
      refine Entails.trans (sepConj_mono Entails.rfl hYsTail) ?_
      rw [List.append_assoc]
      rw [cxxElemsAt_append 16 elemRep bufPtr (xs.take posIdx) (ys ++ xs.drop posIdx),
        List.length_take, Nat.min_eq_left hPosLe]
      exact Entails.rfl
    have hLenRes : (xs.take posIdx ++ ys ++ xs.drop posIdx).length = xs.length + ys.length := by
      simp [List.length_take, List.length_drop, Nat.min_eq_left hPosLe]; omega
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left rfl ?_
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [hCapPos, ↓reduceIte, hLenRes]
    refine Entails.trans (by sep_perm : _ ⊢
      (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (mid.flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (hi.flatMap elemBytes)) ∗
      allocPre ∗ _) ?_
    refine Entails.trans (sepConj_mono hJoinElems (sepConj_mono (hNoGrow (by omega)) Entails.rfl)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
        block bufPtr (16 * cap))) ∗
      ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗ allocPost) ?_
    refine sepConj_mono ?_ Entails.rfl
    refine pure_sepConj_intro_left hVecMeta ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    exact pure_sepConj_intro_left ⟨by omega, hneB, hbdB⟩ Entails.rfl
  have hLoop14 : ∀ (k : Nat) (done rem : List α),
      done ++ rem = hi → rem.length = k → 1 ≤ k →
      (CxxElemsAt 16 elemRep bufPtr (xs.take (xs.length - ys.length)) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (done.flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full (rem.flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (done.flatMap elemBytes) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) (16 * rem.length) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
       block bufPtr (16 * cap) ∗
       ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
       allocPre) ⊢
      insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
        vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 14
        [Val.int .w64 (BitVec.ofNat 64 (16 * midLen)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 firstPtr,
         Val.int .w64 vecPtr,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
         Val.int .w64 (BitVec.ofNat 64 (16 * ys.length)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length)))] := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ m ih =>
      intro done rem hApp hRemLen _
      cases rem with
      | nil => simp at hRemLen
      | cons r rest =>
        simp only [List.length_cons] at hRemLen
        have hRestLen : rest.length = m := by omega
        have hTotHi : done.length + 1 + rest.length = ys.length := by
          have := congrArg List.length hApp; simp [hHiLen] at this; omega
        unfold insertWpBlk
        have hSpRem :
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full
              ((r :: rest).flatMap elemBytes) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full (elemBytes r) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + (done.length + 1)))) .full (rest.flatMap elemBytes) := by
          simp only [List.flatMap_cons]
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length)))
            (dq := .full) (bs1 := elemBytes r) (bs2 := rest.flatMap elemBytes)
            (by rw [hElemLen r, flatMap_length_pod16 hElemLen]; omega)
          rw [hElemLen r, show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step] at ha
          rw [show xs.length - ys.length + done.length + 1 = xs.length - ys.length + (done.length + 1) by omega] at ha
          exact Entails.of_eq ha
        have hSpDst :
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) (16 * (rest.length + 1)) ⊢
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) 16 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + (done.length + 1)))) (16 * rest.length) := by
          have hs := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length)))
            16 (16 * rest.length) (by omega)
          rw [show 16 + 16 * rest.length = 16 * (rest.length + 1) by omega,
            show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step,
            show xs.length + done.length + 1 = xs.length + (done.length + 1) by omega] at hs
          exact Entails.of_eq hs
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full ((r :: rest).flatMap elemBytes) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) (16 * (r :: rest).length) ∗ _) ?_
        simp only [List.length_cons]
        refine Entails.trans (sepConj_mono hSpRem (sepConj_mono hSpDst Entails.rfl)) ?_
        rw [← leBytes128_encode_pod16 hElemLen r]
        prog_steps_block
        rw [leBytes128_encode_pod16 hElemLen r, leBytes128_pod16_eq hElemLen r,
          bv64_add_mul16_step, bv64_add_mul16_step,
          show xs.length - ys.length + done.length + 1 = xs.length - ys.length + (done.length + 1) by omega,
          show xs.length + done.length + 1 = xs.length + (done.length + 1) by omega]
        have hAppSrc :
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full (elemBytes r)) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length)))
            (dq := .full) (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        have hAppDst :
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) .full (elemBytes r)) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * xs.length))
            (dq := .full) (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        cases rest with
        | nil =>
          simp only [List.length_nil] at hTotHi ⊢
          have hDoneHi : done ++ [r] = hi := by simpa using hApp
          have hEqEnd : xs.length - ys.length + (done.length + 1) = xs.length := by omega
          have hEqDst : xs.length + (done.length + 1) = xs.length + ys.length := by omega
          rw [hEqEnd, hEqDst, show (bufPtr + BitVec.ofNat 64 (16 * xs.length)).ult
              (bufPtr + BitVec.ofNat 64 (16 * xs.length)) = false by simp [BitVec.ult]]
          prog_branch
          refine Entails.trans ?_ hPost14
          have hJoinXs :
              (CxxElemsAt 16 elemRep bufPtr (xs.take (xs.length - ys.length)) ∗
               ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (hi.flatMap elemBytes)) ⊢
              CxxElemsAt 16 elemRep bufPtr xs := by
            refine Entails.trans (sepConj_mono Entails.rfl (ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom _ hi ?_)) ?_
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 16 * (xs.length - ys.length) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * (xs.length - ys.length) < 2 ^ 64), hHiLen]
              omega
            · rw [show hi = xs.drop (xs.length - ys.length) from rfl,
                ← cxxElemsAt_split_at 16 elemRep bufPtr xs (xs.length - ys.length) (by omega)]
              exact Entails.rfl
          have hZeroRem : ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (([] : List α).flatMap elemBytes) ⊢ emp := by
            simp [ptsTo_nil]; exact Entails.rfl
          have hZeroUn : ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) 0 ⊢ emp := by
            simp [ptsToUninit_zero]; exact Entails.rfl
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full (elemBytes r)) ∗
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) .full (elemBytes r)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (([] : List α).flatMap elemBytes) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) 0 ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst
            (sepConj_mono hZeroRem (sepConj_mono hZeroUn Entails.rfl)))) ?_
          rw [hDoneHi]
          refine Entails.trans (by sep_perm : _ ⊢
            (CxxElemsAt 16 elemRep bufPtr (xs.take (xs.length - ys.length)) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (hi.flatMap elemBytes)) ∗ _) ?_
          refine Entails.trans (sepConj_mono hJoinXs Entails.rfl) ?_
          sep_perm
        | cons r2 rest2 =>
          have hUltTrue : (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + (done.length + 1)))).ult
              (bufPtr + BitVec.ofNat 64 (16 * xs.length)) = true := by
            simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
            simp only [List.length_cons] at hTotHi
            rw [Nat.mod_eq_of_lt (by omega : 16 * (xs.length - ys.length + (done.length + 1)) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * (xs.length - ys.length + (done.length + 1)) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64)]
            omega
          rw [hUltTrue]
          simp only [↓reduceIte]
          have hNext := ih (done ++ [r]) (r2 :: rest2)
            (by simpa [List.append_assoc] using hApp) hRestLen (by simp at hRestLen; omega)
          simp only [List.length_append, List.length_singleton] at hNext
          refine Entails.trans ?_ hNext
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length + done.length))) .full (elemBytes r)) ∗
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length + done.length))) .full (elemBytes r)) ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst Entails.rfl)) ?_
          simp only [List.length_cons]
          sep_perm
  have hSpXsInit : CxxElemsAt 16 elemRep bufPtr xs ⊢
      CxxElemsAt 16 elemRep bufPtr (xs.take (xs.length - ys.length)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) .full (hi.flatMap elemBytes) := by
    rw [cxxElemsAt_split_at 16 elemRep bufPtr xs (xs.length - ys.length) (by omega)]
    refine sepConj_mono Entails.rfl (cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo _ hi ?_)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * (xs.length - ys.length) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * (xs.length - ys.length) < 2 ^ 64), hHiLen]
    omega
  have hSpUnInit : ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * ys.length) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) := by
    have hs := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (16 * xs.length))
      (16 * ys.length) (16 * (cap - (xs.length + ys.length))) (by omega)
    rw [show 16 * ys.length + 16 * (cap - (xs.length + ys.length)) = 16 * (cap - xs.length) by omega,
      bv64_add_mul16] at hs
    exact Entails.of_eq hs
  have hInit14 := hLoop14 ys.length [] hi rfl hHiLen hYsPos
  simp only [List.length_nil, Nat.add_zero, List.flatMap_nil, ptsTo_nil, hHiLen] at hInit14
  refine Entails.trans (by sep_perm : _ ⊢
    CxxElemsAt 16 elemRep bufPtr xs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSpXsInit (sepConj_mono hSpUnInit Entails.rfl)) ?_
  refine Entails.trans ?_ hInit14
  sep_perm

/-- Helper for Subcase 2A-mid post-loop continuation (block 11 `0x118` -> `0x160` -> `0x170` -> return). -/
private theorem vecPod16_branch_inPlace_gtTail_post10
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCapPos : cap ≠ 0)
    (hneB : bufPtr ≠ 0#64) (hbdB : bufPtr.toNat + 16 * cap < 2 ^ 63)
    (hFits : ys.length ≤ cap - xs.length)
    (_hTailPos : 1 ≤ xs.length - posIdx) (hTailLt : xs.length - posIdx < ys.length) :
    let tailLen := xs.length - posIdx
    let tail := xs.drop posIdx
    (ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
     ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (tail.flatMap elemBytes) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
     ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
     CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (tail.flatMap elemBytes) ∗
     block bufPtr (16 * cap) ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     allocPre) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 11
      [Val.int .w64 0#64,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 firstPtr,
       Val.int .w64 vecPtr,
       Val.int .w64 (BitVec.ofNat 64 (16 * tailLen)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
       Val.int .w64 (firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))))] := by
  intro tailLen tail
  have hTailLen : tail.length = tailLen := by dsimp only [tail, tailLen]; rw [List.length_drop]
  unfold insertWpBlk
  prog_steps_block
  prog_steps_block
  prog_steps_block
  have hSubFirst : firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) - firstPtr =
      bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length)) := by
    rw [BitVec.add_comm firstPtr, BitVec.add_sub_cancel]
  rw [hSubFirst]
  have hEmpty0 : emp ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (0#64).toNat ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ([] : List (BitVec 8)) := by
    simp [ptsToUninit_zero, ptsTo_nil]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
  refine Entails.trans (sepConj_mono hEmpty0 Entails.rfl) ?_
  prog_ext_call! (insertExt_calls_memmoveUninit pl elemBytes block allocPre allocMid allocPost
    bufPtr cap posIdx xs ys.length (.full, [])) => r0
  · simp; omega
  prog_steps_block
  have hTail16ToNat : (BitVec.ofNat 64 (16 * tailLen)).toNat = 16 * tailLen := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  prog_ext_call! (insertExt_calls_memmoveInit pl elemBytes block allocPre allocMid allocPost
    bufPtr cap posIdx xs ys.length
    (dqSrc, tail.flatMap elemBytes, (ys.take tailLen).flatMap elemBytes)) => r1
  · refine ⟨by rw [flatMap_length_pod16 hElemLen, hTailLen, hTail16ToNat],
      by rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left (by omega), hTail16ToNat], ?_, ?_⟩
    · rw [hTail16ToNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
      omega
    · rw [hTail16ToNat]; omega
  prog_steps_block
  dsimp only [insertPostFn, matchGprList]
  have hCapEq : vecPod16InsertCap xs.length cap ys.length = cap := by
    unfold vecPod16InsertCap; simp [show xs.length + ys.length ≤ cap by omega]
  rw [hCapEq]
  have hDrop0 :
      (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ([] : List (BitVec 8)) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ([] : List (BitVec 8))) ⊢ emp := by
    simp [ptsTo_nil]; exact Entails.rfl
  have hJoinSrc :
      (ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
       ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes)) ⊢
      ptsTo firstPtr dqSrc (ys.flatMap elemBytes) := by
    have ha := ptsTo_append (addr := firstPtr) (dq := dqSrc)
      (bs1 := (ys.take tailLen).flatMap elemBytes) (bs2 := (ys.drop tailLen).flatMap elemBytes)
      (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
        List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; omega)
    rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left (by omega)] at ha
    refine Entails.trans (Entails.of_eq ha.symm) ?_
    rw [← List.flatMap_append, List.take_append_drop]; exact Entails.rfl
  have hJoinElems :
      (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((ys.take tailLen).flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (tail.flatMap elemBytes)) ⊢
      CxxElemsAt 16 elemRep bufPtr (xs.take posIdx ++ ys ++ xs.drop posIdx) := by
    have hYsJoin :
        (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((ys.take tailLen).flatMap elemBytes) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes)) ⊢
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) := by
      have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * posIdx)) (dq := .full)
        (bs1 := (ys.take tailLen).flatMap elemBytes) (bs2 := (ys.drop tailLen).flatMap elemBytes)
        (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
          List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; omega)
      rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left (by omega),
        bv64_add_mul16, show posIdx + tailLen = xs.length by omega] at ha
      refine Entails.trans (Entails.of_eq ha.symm) ?_
      rw [← List.flatMap_append, List.take_append_drop]; exact Entails.rfl
    have hYsTail :
        (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (tail.flatMap elemBytes)) ⊢
        CxxElemsAt 16 elemRep (bufPtr + BitVec.ofNat 64 (16 * posIdx)) (ys ++ xs.drop posIdx) := by
      have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * posIdx)) (dq := .full)
        (bs1 := ys.flatMap elemBytes) (bs2 := tail.flatMap elemBytes)
        (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen, hTailLen]; omega)
      rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
      refine Entails.trans (Entails.of_eq ha.symm) ?_
      rw [← List.flatMap_append]
      refine ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom _ _ ?_
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64),
        List.length_append, List.length_drop]
      omega
    refine Entails.trans (by sep_perm : _ ⊢
      CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
      ((ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((ys.take tailLen).flatMap elemBytes) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes)) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (tail.flatMap elemBytes))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hYsJoin Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono Entails.rfl hYsTail) ?_
    rw [List.append_assoc]
    rw [cxxElemsAt_append 16 elemRep bufPtr (xs.take posIdx) (ys ++ xs.drop posIdx),
      List.length_take, Nat.min_eq_left hPosLe]
    exact Entails.rfl
  have hLenRes : (xs.take posIdx ++ ys ++ xs.drop posIdx).length = xs.length + ys.length := by
    simp [List.length_take, List.length_drop, Nat.min_eq_left hPosLe]; omega
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left rfl ?_
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hCapPos, ↓reduceIte, hLenRes]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ([] : List (BitVec 8)) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ([] : List (BitVec 8))) ∗
    (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((ys.take tailLen).flatMap elemBytes) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (tail.flatMap elemBytes)) ∗
    (ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
     ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes)) ∗
    allocPre ∗ _) ?_
  refine Entails.trans (sepConj_mono hDrop0 (sepConj_mono hJoinElems
    (sepConj_mono hJoinSrc (sepConj_mono (hNoGrow (by omega)) Entails.rfl)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     (CxxElemsAt 16 elemRep bufPtr (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
      block bufPtr (16 * cap))) ∗
    ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗ allocPost) ?_
  refine sepConj_mono ?_ Entails.rfl
  refine pure_sepConj_intro_left hVecMeta ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  exact pure_sepConj_intro_left ⟨by omega, hneB, hbdB⟩ Entails.rfl

/-- Subcase 2A-mid (`1 ≤ xs.length - posIdx < ys.length`, `xs.length + ys.length ≤ cap`):
    block 9 (`0xf0`) -> `0xfc` shift loop -> `0x118..0x124` -> `0x160` zero-len `memmove`
    -> `0x170` `memmove` -> return. -/
private theorem vecPod16_branch_inPlace_gtTail_mid
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCapPos : cap ≠ 0)
    (hneB : bufPtr ≠ 0#64) (hbdB : bufPtr.toNat + 16 * cap < 2 ^ 63)
    (hFits : ys.length ≤ cap - xs.length)
    (hTailPos : 1 ≤ xs.length - posIdx) (hTailLt : xs.length - posIdx < ys.length) :
    let tailLen := xs.length - posIdx
    (ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
     ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (cap - (posIdx + ys.length))) ∗
     ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
     CxxElemsAt 16 elemRep bufPtr xs ∗
     block bufPtr (16 * cap) ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     allocPre) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 9
      [Val.int .w64 0#64,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 firstPtr,
       Val.int .w64 vecPtr,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
       Val.int .w64 (BitVec.ofNat 64 (16 * tailLen)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
       Val.int .w64 (firstPtr + BitVec.ofNat 64 (16 * ys.length)),
       Val.int .w64 (BitVec.ofNat 64 ys.length)] := by
  intro tailLen
  let tail := xs.drop posIdx
  have hTailLen : tail.length = tailLen := by dsimp only [tail, tailLen]; rw [List.length_drop]
  have hPost10 := vecPod16_branch_inPlace_gtTail_post10 (onExit := onExit) (pl := pl)
    elemRep elemBytes hElemLen hElemFrom block allocPre allocMid allocPost
    vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab
    hNoGrow hPosLe hSrcBd hVecMeta hXsLeCap hCapPos hneB hbdB hFits hTailPos hTailLt
  -- 128-bit shift loop at block 10 (`0xfc`): induction on `rem.length`
  have hLoop10 : ∀ (k : Nat) (done rem : List α),
      done ++ rem = tail → rem.length = k → 1 ≤ k →
      (ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
       ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (done.flatMap elemBytes) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) (16 * rem.length) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
       ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
       CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
       ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (rem.flatMap elemBytes) ∗
       block bufPtr (16 * cap) ∗
       ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       allocPre) ⊢
      insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
        vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 10
        [Val.int .w64 0#64,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 firstPtr,
         Val.int .w64 vecPtr,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
         Val.int .w64 (BitVec.ofNat 64 (16 * tailLen)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
         Val.int .w64 (firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length)))),
         Val.int .w64 (firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length)))),
         Val.int .w64 (0#64 - firstPtr)] := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ m ih =>
      intro done rem hApp hRemLen _
      cases rem with
      | nil => simp at hRemLen
      | cons r rest =>
        simp only [List.length_cons] at hRemLen
        have hRestLen : rest.length = m := by omega
        have hTotTail : done.length + 1 + rest.length = tailLen := by
          have := congrArg List.length hApp; simp [hTailLen] at this; omega
        unfold insertWpBlk
        have hSpRem :
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full
              ((r :: rest).flatMap elemBytes) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) .full (rest.flatMap elemBytes) := by
          simp only [List.flatMap_cons]
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length)))
            (dq := .full) (bs1 := elemBytes r) (bs2 := rest.flatMap elemBytes)
            (by rw [hElemLen r, flatMap_length_pod16 hElemLen]; omega)
          rw [hElemLen r, show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step,
            show posIdx + done.length + 1 = posIdx + (done.length + 1) by omega] at ha
          exact Entails.of_eq ha
        have hSpDst :
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) (16 * (rest.length + 1)) ⊢
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) 16 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + (done.length + 1)))) (16 * rest.length) := by
          have hs := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length)))
            16 (16 * rest.length) (by omega)
          rw [show 16 + 16 * rest.length = 16 * (rest.length + 1) by omega,
            show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step,
            show posIdx + ys.length + done.length + 1 = posIdx + ys.length + (done.length + 1) by omega] at hs
          exact Entails.of_eq hs
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full ((r :: rest).flatMap elemBytes) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) (16 * (r :: rest).length) ∗ _) ?_
        simp only [List.length_cons]
        refine Entails.trans (sepConj_mono hSpRem (sepConj_mono hSpDst Entails.rfl)) ?_
        have hCancel : ∀ x : BitVec 64, firstPtr + x + (0#64 - firstPtr) = x := by
          intro x; bv_omega
        have hStepF : ∀ (a : BitVec 64) (idx : Nat),
            firstPtr + (a + BitVec.ofNat 64 (16 * idx)) + 16#64 =
            firstPtr + (a + BitVec.ofNat 64 (16 * (idx + 1))) := by
          intro a idx; rw [BitVec.add_assoc, bv64_add_mul16_step]
        prog_steps 2
        rw [hCancel]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r) ∗
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) 16 ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) .full (rest.flatMap elemBytes) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + (done.length + 1)))) (16 * rest.length) ∗
           ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full ((ys.drop tailLen).flatMap elemBytes) ∗
           ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (done.flatMap elemBytes) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
           ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
           CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
           block bufPtr (16 * cap) ∗
           ptsToU64 vecPtr .full bufPtr ∗
           ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
           allocPre)) ?_
        refine wpOps_load_ptsTo_pulled_erased
          (A := progArch arm64V4Arch .erased insertProg
            (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs ys.length)
            ({} : Arm64CallCfg) (fun o _ => onExit o))
          (w := .w128) rfl rfl (hElemLen r) ?_
        prog_steps 4
        rw [hStepF, hStepF, hCancel,
          show Val.encodeLE .w128 (Val.decodeLE .w128 (elemBytes r)) = elemBytes r from leBytes128_pod16_eq hElemLen r,
          show posIdx + done.length + 1 = posIdx + (done.length + 1) by omega,
          show posIdx + ys.length + done.length + 1 = posIdx + ys.length + (done.length + 1) by omega]
        have hAppSrc :
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * posIdx))
            (dq := .full) (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        have hAppDst :
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) .full (elemBytes r)) ⊢
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length)))
            (dq := .full) (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        cases rest with
        | nil =>
          simp only [List.length_nil] at hTotTail ⊢
          have hDoneTail : done ++ [r] = tail := by simpa using hApp
          have hEqEnd : posIdx + (done.length + 1) = xs.length := by omega
          have hEqDst : posIdx + ys.length + (done.length + 1) = xs.length + ys.length := by omega
          rw [hEqEnd, hEqDst, show (bufPtr + BitVec.ofNat 64 (16 * xs.length)).ult
              (bufPtr + BitVec.ofNat 64 (16 * xs.length)) = false by simp [BitVec.ult]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ hPost10
          have hZeroRem : ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (([] : List α).flatMap elemBytes) ⊢ emp := by
            simp [ptsTo_nil]; exact Entails.rfl
          have hZeroUn : ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) 0 ⊢ emp := by
            simp [ptsToUninit_zero]; exact Entails.rfl
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ∗
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) .full (elemBytes r)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (([] : List α).flatMap elemBytes) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) 0 ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst
            (sepConj_mono hZeroRem (sepConj_mono hZeroUn Entails.rfl)))) ?_
          rw [hDoneTail]
          sep_perm
        | cons r2 rest2 =>
          have hUltTrue : (bufPtr + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))).ult
              (bufPtr + BitVec.ofNat 64 (16 * xs.length)) = true := by
            simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
            simp only [List.length_cons] at hTotTail
            rw [Nat.mod_eq_of_lt (by omega : 16 * (posIdx + (done.length + 1)) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * (posIdx + (done.length + 1)) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64)]
            omega
          rw [hUltTrue]
          simp only [↓reduceIte]
          have hNext := ih (done ++ [r]) (r2 :: rest2)
            (by simpa [List.append_assoc] using hApp) hRestLen (by simp at hRestLen; omega)
          simp only [List.length_append, List.length_singleton] at hNext
          refine Entails.trans ?_ hNext
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ∗
            (ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full (done.flatMap elemBytes) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length + done.length))) .full (elemBytes r)) ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst Entails.rfl)) ?_
          simp only [List.length_cons]
          sep_perm
  -- Enter block 9 (`0xf0`) -> block 10 (`0xfc` loop)
  unfold insertWpBlk
  prog_steps_block
  have hArg7 : firstPtr + BitVec.ofNat 64 (16 * ys.length) + (bufPtr + BitVec.ofNat 64 (16 * posIdx)) =
      firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * ys.length)),
      bv64_add_mul16]
  have hArg8 : firstPtr + (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) -
      (BitVec.ofNat 64 ys.length <<< 4) =
      firstPtr + (bufPtr + BitVec.ofNat 64 (16 * posIdx)) := by
    rw [bv64_lsl4_ofNat, ← bv64_add_mul16, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [hArg7, hArg8]
  have hSpXsInit : CxxElemsAt 16 elemRep bufPtr xs ⊢
      CxxElemsAt 16 elemRep bufPtr (xs.take posIdx) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full (tail.flatMap elemBytes) := by
    rw [cxxElemsAt_split_at 16 elemRep bufPtr xs posIdx hPosLe]
    refine sepConj_mono Entails.rfl (cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo _ tail ?_)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64), hTailLen]
    omega
  have hSpUnInit : ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (cap - (posIdx + ys.length))) ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * tailLen) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) := by
    have hs := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length)))
      (16 * tailLen) (16 * (cap - (xs.length + ys.length))) (by omega)
    rw [show 16 * tailLen + 16 * (cap - (xs.length + ys.length)) = 16 * (cap - (posIdx + ys.length)) by omega,
      bv64_add_mul16, show posIdx + ys.length + tailLen = xs.length + ys.length by omega] at hs
    exact Entails.of_eq hs
  have hInit10 := hLoop10 tailLen [] tail rfl hTailLen hTailPos
  simp only [List.length_nil, Nat.add_zero, List.flatMap_nil, ptsTo_nil, hTailLen] at hInit10
  refine Entails.trans (by sep_perm : _ ⊢
    CxxElemsAt 16 elemRep bufPtr xs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (cap - (posIdx + ys.length))) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSpXsInit (sepConj_mono hSpUnInit Entails.rfl)) ?_
  refine Entails.trans ?_ hInit10
  sep_perm

/-- Helper for Case 3 post-loop continuation (block 20, `0x1a0`). -/
private theorem vecPod16_branch_realloc_post19
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr newBuf : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hTot60 : xs.length + ys.length < 2 ^ 60)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCap16Lt63 : 16 * cap < 2 ^ 63)
    (hYsPos : 1 ≤ ys.length) (hGrow : cap < xs.length + ys.length)
    (hneN : newBuf ≠ 0#64)
    (hNbd63 : newBuf.toNat + 16 * vecPod16RecommendCap xs.length cap ys.length < 2 ^ 63) :
    let newCap := vecPod16RecommendCap xs.length cap ys.length
    (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
     ptsToUninit newBuf (16 * posIdx) ∗
     ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
     block newBuf (16 * newCap) ∗
     allocMid) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 20
      [Val.int .w64 newBuf,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 vecPtr,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * cap)),
       Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
       Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 (BitVec.ofNat 64 newCap)] := by
  intro newCap
  have hNewCapPos : 1 ≤ newCap := by
    unfold newCap vecPod16RecommendCap; split
    · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
    · omega
  have hNewCapGe : xs.length + ys.length ≤ newCap := by
    unfold newCap vecPod16RecommendCap; split
    · exact Nat.le_max_left _ _
    · omega
  have hPosSub : (bufPtr + BitVec.ofNat 64 (16 * posIdx)) - bufPtr = BitVec.ofNat 64 (16 * posIdx) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hSubCap : (bufPtr + BitVec.ofNat 64 (16 * cap)) - bufPtr = BitVec.ofNat 64 (16 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- keep body below
  have hPost19 :
      (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
       ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
       ptsToUninit newBuf (16 * posIdx) ∗
       ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
       block newBuf (16 * newCap) ∗
       allocMid) ⊢
      insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
        vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 20
        [Val.int .w64 newBuf,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 vecPtr,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * cap)),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 (BitVec.ofNat 64 newCap)] := by
    unfold insertWpBlk
    prog_steps_block
    have hTailSub : (bufPtr + BitVec.ofNat 64 (16 * xs.length)) - (bufPtr + BitVec.ofNat 64 (16 * posIdx)) =
        BitVec.ofNat 64 (16 * (xs.length - posIdx)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * (xs.length - posIdx) < 2 ^ 64)]
      omega
    rw [hTailSub, bv64_lsl4_ofNat newCap]
    have hPackNewVec :
        (ptsToU64 vecPtr .full newBuf ∗
         ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
         ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
         ptsTo newBuf .full ((xs.take posIdx).flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes) ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
         block newBuf (16 * newCap)) ⊢
        CxxVecAtPtr block 16 elemRep vecPtr
          (vecPod16InsertCap xs.length cap ys.length) newBuf
          (xs.take posIdx ++ ys ++ xs.drop posIdx) := by
      have hCapEq : vecPod16InsertCap xs.length cap ys.length = newCap := by
        unfold vecPod16InsertCap newCap; simp [show ¬ xs.length + ys.length ≤ cap by omega]
      have hLenRes : (xs.take posIdx ++ ys ++ xs.drop posIdx).length = xs.length + ys.length := by
        simp [List.length_take, List.length_drop, Nat.min_eq_left hPosLe]; omega
      have hJoinAll :
          (ptsTo newBuf .full ((xs.take posIdx).flatMap elemBytes) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes)) ⊢
          CxxElemsAt 16 elemRep newBuf (xs.take posIdx ++ ys ++ xs.drop posIdx) := by
        have ha1 := ptsTo_append (addr := newBuf) (dq := .full)
          (bs1 := (xs.take posIdx).flatMap elemBytes) (bs2 := ys.flatMap elemBytes)
          (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
            List.length_take, Nat.min_eq_left hPosLe]; omega)
        rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left hPosLe] at ha1
        have ha2 := ptsTo_append (addr := newBuf) (dq := .full)
          (bs1 := (xs.take posIdx).flatMap elemBytes ++ ys.flatMap elemBytes)
          (bs2 := (xs.drop posIdx).flatMap elemBytes)
          (by rw [List.length_append, flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
            flatMap_length_pod16 hElemLen, List.length_take, List.length_drop, Nat.min_eq_left hPosLe]; omega)
        rw [List.length_append, flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
          List.length_take, Nat.min_eq_left hPosLe, show 16 * posIdx + 16 * ys.length = 16 * (posIdx + ys.length) by omega] at ha2
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo newBuf .full ((xs.take posIdx).flatMap elemBytes) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes)) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes)) ?_
        refine Entails.trans (sepConj_mono (Entails.of_eq ha1.symm) Entails.rfl) ?_
        refine Entails.trans (Entails.of_eq ha2.symm) ?_
        rw [← List.flatMap_append, ← List.flatMap_append]
        exact ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom newBuf _ (by rw [hLenRes]; omega)
      rw [hCapEq]
      unfold CxxVecAtPtr CxxVecBufOwn
      simp only [show newCap ≠ 0 by omega, ↓reduceIte, hLenRes]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo newBuf .full ((xs.take posIdx).flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hJoinAll Entails.rfl) ?_
      refine pure_sepConj_intro_left hVecMeta ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 vecPtr .full newBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
        (CxxElemsAt 16 elemRep newBuf (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
         block newBuf (16 * newCap))) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨hNewCapGe, hneN, hNbd63⟩ Entails.rfl
    -- Case split `cap = 0` vs `cap ≠ 0`
    by_cases hCap0 : cap = 0
    · subst hCap0
      refine Entails.trans (by sep_perm : _ ⊢ CxxVecBufOwn block 16 elemRep 0 bufPtr xs ∗ _) ?_
      refine Entails.trans (sepConj_mono (by unfold CxxVecBufOwn; simp only [↓reduceIte]; exact Entails.rfl) Entails.rfl) ?_
      refine pure_sepConj_elim_left fun ⟨hxs0, hbuf0⟩ => ?_
      subst hxs0; subst hbuf0
      have hPos0 : posIdx = 0 := by simp at hPosLe; omega
      subst hPos0
      have hEm1 : emp ⊢ ptsTo (0#64 + BitVec.ofNat 64 (16 * 0)) .full ([] : List (BitVec 8)) := by
        simp [ptsTo_nil]; exact Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
      refine Entails.trans (sepConj_mono hEm1 Entails.rfl) ?_
      rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (0 + ys.length))) (16 * (([] : List α).length - 0)) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (0 + ys.length))) (BitVec.ofNat 64 (16 * (([] : List α).length - 0))).toNat from rfl]
      prog_ext_call! (insertExt_calls_memcpy pl elemBytes block allocPre allocMid allocPost
        0#64 0 0 [] ys.length []) => r0
      · simp; omega
      prog_steps_block
      have hEm2 : emp ⊢ ptsTo 0#64 .full ([] : List (BitVec 8)) := by
        simp [ptsTo_nil]; exact Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
      refine Entails.trans (sepConj_mono hEm2 Entails.rfl) ?_
      rw [show newBuf + BitVec.ofNat 64 (16 * 0) - (0#64 + BitVec.ofNat 64 (16 * 0)) = newBuf by simp,
        show (0#64 : BitVec 64) + BitVec.ofNat 64 (16 * 0) = 0#64 by simp,
        show ptsToUninit newBuf (16 * 0) = ptsToUninit newBuf (0#64).toNat from rfl]
      prog_ext_call! (insertExt_calls_memcpy pl elemBytes block allocPre allocMid allocPost
        0#64 0 0 [] ys.length []) => r1
      · simp; omega
      prog_steps_block
      prog_steps_block
      prog_steps_block
      dsimp only [insertPostFn, matchGprList]
      simp only [List.length_nil, Nat.zero_add, Nat.mul_zero, BitVec.add_zero]
      have hDrop0 :
          (ptsTo 0#64 .full ([] : List (BitVec 8)) ∗ ptsTo 0#64 .full ([] : List (BitVec 8))) ⊢ emp := by
        simp [ptsTo_nil]; exact Entails.rfl
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine pure_sepConj_intro_left (by simp) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo 0#64 .full ([] : List (BitVec 8)) ∗ ptsTo 0#64 .full ([] : List (BitVec 8))) ∗
        (ptsToU64 vecPtr .full newBuf ∗
         ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * ys.length)) ∗
         ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
         ptsTo newBuf .full ([] : List (BitVec 8)) ∗
         ptsTo newBuf .full (ys.flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * ys.length)) .full ([] : List (BitVec 8)) ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (16 * ys.length)) (16 * (newCap - ys.length)) ∗
         block newBuf (16 * newCap)) ∗
        allocMid ∗
        ptsTo firstPtr dqSrc (ys.flatMap elemBytes)) ?_
      have hP' :
          (ptsToU64 vecPtr .full newBuf ∗
           ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * ys.length)) ∗
           ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
           ptsTo newBuf .full ([] : List (BitVec 8)) ∗
           ptsTo newBuf .full (ys.flatMap elemBytes) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (16 * ys.length)) .full ([] : List (BitVec 8)) ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (16 * ys.length)) (16 * (newCap - ys.length)) ∗
           block newBuf (16 * newCap)) ⊢
          CxxVecAtPtr block 16 elemRep vecPtr
            (vecPod16InsertCap ([] : List α).length 0 ys.length) newBuf
            (([] : List α).take 0 ++ ys ++ ([] : List α).drop 0) := by
        simp only [List.length_nil, List.take_zero, List.drop_zero, List.flatMap_nil,
          Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at hPackNewVec
        exact hPackNewVec
      refine Entails.trans (sepConj_mono hDrop0 (sepConj_mono hP'
        (sepConj_mono (hZeroCap hGrow rfl) Entails.rfl))) ?_
      sep_perm
    · -- `cap ≠ 0`
      refine Entails.trans (by sep_perm : _ ⊢ CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗ _) ?_
      refine Entails.trans (sepConj_mono (by unfold CxxVecBufOwn; simp only [hCap0, ↓reduceIte]; exact Entails.rfl) Entails.rfl) ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hneB, hbdB⟩ => ?_
      have hSpXs : CxxElemsAt 16 elemRep bufPtr xs ⊢
          ptsTo bufPtr .full ((xs.take posIdx).flatMap elemBytes) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((xs.drop posIdx).flatMap elemBytes) := by
        refine Entails.trans (cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo bufPtr xs (by omega)) ?_
        have hEq : xs.flatMap elemBytes =
            (xs.take posIdx).flatMap elemBytes ++ (xs.drop posIdx).flatMap elemBytes := by
          rw [← List.flatMap_append, List.take_append_drop]
        have hLen1 : ((xs.take posIdx).flatMap elemBytes).length = 16 * posIdx := by
          rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left hPosLe]
        rw [hEq, ptsTo_append (by rw [hLen1, flatMap_length_pod16 hElemLen, List.length_drop]; omega), hLen1]
        exact Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢ CxxElemsAt 16 elemRep bufPtr xs ∗ _) ?_
      refine Entails.trans (sepConj_mono hSpXs Entails.rfl) ?_
      have hTailToNat : (BitVec.ofNat 64 (16 * (xs.length - posIdx))).toNat = 16 * (xs.length - posIdx) := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length)))
            (BitVec.ofNat 64 (16 * (xs.length - posIdx))).toNat by rw [hTailToNat]]
      prog_ext_call! (insertExt_calls_memcpy pl elemBytes block allocPre allocMid allocPost
        bufPtr cap posIdx xs ys.length ((xs.drop posIdx).flatMap elemBytes)) => r0
      · refine ⟨by rw [flatMap_length_pod16 hElemLen, List.length_drop, hTailToNat], ?_, ?_⟩
        · rw [hTailToNat, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * (posIdx + ys.length) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : newBuf.toNat + 16 * (posIdx + ys.length) < 2 ^ 64)]
          omega
        · rw [hTailToNat, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
          omega
      prog_steps_block
      rw [hPosSub, BitVec.add_sub_cancel, bv64_add_mul16,
        show posIdx + ys.length + (xs.length - posIdx) = xs.length + ys.length by omega]
      have hPosToNat : (BitVec.ofNat 64 (16 * posIdx)).toNat = 16 * posIdx := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [show ptsToUninit newBuf (16 * posIdx) =
          ptsToUninit newBuf (BitVec.ofNat 64 (16 * posIdx)).toNat by rw [hPosToNat]]
      prog_ext_call! (insertExt_calls_memcpy pl elemBytes block allocPre allocMid allocPost
        bufPtr cap posIdx xs ys.length ((xs.take posIdx).flatMap elemBytes)) => r1
      · refine ⟨by rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left hPosLe, hPosToNat],
          by rw [hPosToNat]; omega, by rw [hPosToNat]; omega⟩
      prog_steps_block
      rw [show (bufPtr == 0#64) = false from beq_false_of_ne hneB]
      prog_branch
      prog_steps_block
      rw [hSubCap]
      -- Rejoin `bufPtr` old elements before `_ZdlPvm`
      have hRejoinOld :
          (ptsTo bufPtr .full ((xs.take posIdx).flatMap elemBytes) ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((xs.drop posIdx).flatMap elemBytes)) ⊢
          ptsTo bufPtr .full (xs.flatMap elemBytes) := by
        have ha := ptsTo_append (addr := bufPtr) (dq := .full)
          (bs1 := (xs.take posIdx).flatMap elemBytes) (bs2 := (xs.drop posIdx).flatMap elemBytes)
          (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
            List.length_take, List.length_drop, Nat.min_eq_left hPosLe]; omega)
        rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left hPosLe] at ha
        refine Entails.trans (Entails.of_eq ha.symm) ?_
        rw [← List.flatMap_append, List.take_append_drop]; exact Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufPtr .full ((xs.take posIdx).flatMap elemBytes) ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (16 * posIdx)) .full ((xs.drop posIdx).flatMap elemBytes)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hRejoinOld Entails.rfl) ?_
      prog_ext_call! (insertExt_calls_del pl elemBytes block allocPre allocMid allocPost
        bufPtr cap posIdx xs ys.length) => _
      · exact ⟨hGrow, hCap0, rfl, rfl, hneB, hXsLeCap, by omega⟩
      prog_steps_block
      prog_steps_block
      dsimp only [insertPostFn, matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 vecPtr .full newBuf ∗
         ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
         ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
         ptsTo newBuf .full ((xs.take posIdx).flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (ys.flatMap elemBytes) ∗
         ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) .full ((xs.drop posIdx).flatMap elemBytes) ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
         block newBuf (16 * newCap)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackNewVec Entails.rfl) ?_
      sep_perm
  exact hPost19

/-- Helper for Case 3 `0x190` 128-bit copy loop (block 19 -> block 20). -/
private theorem vecPod16_branch_realloc_loop19
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr newBuf : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hTot60 : xs.length + ys.length < 2 ^ 60)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCap16Lt63 : 16 * cap < 2 ^ 63)
    (hYsPos : 1 ≤ ys.length) (hGrow : cap < xs.length + ys.length)
    (hneN : newBuf ≠ 0#64)
    (hNbd63 : newBuf.toNat + 16 * vecPod16RecommendCap xs.length cap ys.length < 2 ^ 63) :
    let newCap := vecPod16RecommendCap xs.length cap ys.length
    (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
     ptsToUninit newBuf (16 * posIdx) ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (16 * posIdx)) (16 * ys.length) ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
     ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
     block newBuf (16 * newCap) ∗
     allocMid) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 19
      [Val.int .w64 newBuf,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 firstPtr,
       Val.int .w64 vecPtr,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * cap)),
       Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
       Val.int .w64 (BitVec.ofNat 64 (16 * ys.length)),
       Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 (BitVec.ofNat 64 newCap)] := by
  intro newCap
  have hPost19 := vecPod16_branch_realloc_post19 (onExit := onExit) (pl := pl)
    elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost vecPtr bufPtr firstPtr newBuf cap posIdx xs dqSrc ys ab
    hZeroCap hPosLe hSrcBd hTot60 hVecMeta hXsLeCap hCap16Lt63 hYsPos hGrow hneN hNbd63
  -- 128-bit copy loop at block 19 (`0x190`): induction on `rem.length`
  have hLoop19 : ∀ (k : Nat) (done rem : List α),
      done ++ rem = ys → rem.length = k → 1 ≤ k →
      (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
       ptsToU64 vecPtr .full bufPtr ∗
       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
       ptsTo firstPtr dqSrc (done.flatMap elemBytes) ∗
       ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (rem.flatMap elemBytes) ∗
       ptsToUninit newBuf (16 * posIdx) ∗
       ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) (16 * rem.length) ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
       block newBuf (16 * newCap) ∗
       allocMid) ⊢
      insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
        vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 19
        [Val.int .w64 newBuf,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 (firstPtr + BitVec.ofNat 64 (16 * done.length)),
         Val.int .w64 vecPtr,
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
         Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * cap)),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))),
         Val.int .w64 (BitVec.ofNat 64 (16 * rem.length)),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * posIdx)),
         Val.int .w64 (BitVec.ofNat 64 newCap)] := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ m ih =>
      intro done rem hApp hRemLen _
      cases rem with
      | nil => simp at hRemLen
      | cons r rest =>
        simp only [List.length_cons] at hRemLen
        have hRestLen : rest.length = m := by omega
        have hYsLen : done.length + 1 + rest.length = ys.length := by
          have := congrArg List.length hApp; simp at this; omega
        unfold insertWpBlk
        have hSpSrc :
            ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc ((r :: rest).flatMap elemBytes) ⊢
            ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (elemBytes r) ∗
            ptsTo (firstPtr + BitVec.ofNat 64 (16 * (done.length + 1))) dqSrc (rest.flatMap elemBytes) := by
          simp only [List.flatMap_cons]
          have ha := ptsTo_append (addr := firstPtr + BitVec.ofNat 64 (16 * done.length)) (dq := dqSrc)
            (bs1 := elemBytes r) (bs2 := rest.flatMap elemBytes)
            (by rw [hElemLen r, flatMap_length_pod16 hElemLen]; omega)
          rw [hElemLen r, show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step] at ha
          exact Entails.of_eq ha
        have hSpDst :
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) (16 * (rest.length + 1)) ⊢
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) 16 ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) (16 * rest.length) := by
          have hs := ptsToUninit_split (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length)))
            16 (16 * rest.length) (by omega)
          rw [show 16 + 16 * rest.length = 16 * (rest.length + 1) by omega,
            show BitVec.ofNat 64 16 = 16#64 from rfl, bv64_add_mul16_step,
            show posIdx + done.length + 1 = posIdx + (done.length + 1) by omega] at hs
          exact Entails.of_eq hs
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc ((r :: rest).flatMap elemBytes) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) (16 * (r :: rest).length) ∗ _) ?_
        simp only [List.length_cons]
        refine Entails.trans (sepConj_mono hSpSrc (sepConj_mono hSpDst Entails.rfl)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (elemBytes r) ∗
          (ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) 16 ∗
           ptsTo (firstPtr + BitVec.ofNat 64 (16 * (done.length + 1))) dqSrc (rest.flatMap elemBytes) ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) (16 * rest.length) ∗
           CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
           ptsToU64 vecPtr .full bufPtr ∗
           ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
           ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
           ptsTo firstPtr dqSrc (done.flatMap elemBytes) ∗
           ptsToUninit newBuf (16 * posIdx) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
           ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) ∗
           block newBuf (16 * newCap) ∗
           allocMid)) ?_
        prog_steps 1
        refine wpOps_load_ptsTo_pulled_erased
          (A := progArch arm64V4Arch .erased insertProg
            (insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs ys.length)
            ({} : Arm64CallCfg) (fun o _ => onExit o))
          (w := .w128) rfl rfl (hElemLen r) ?_
        prog_steps_block
        dsimp only [evalCorePureOp, evalBinOp, envGetList, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Val.as64, Val.asInt, argAt, List.map,
          Option.getD]
        simp only [↓reduceDIte]
        rw [show Val.encodeLE .w128 (Val.decodeLE .w128 (elemBytes r)) = elemBytes r from leBytes128_pod16_eq hElemLen r,
          bv64_add_mul16_step, bv64_add_mul16_step,
          show posIdx + done.length + 1 = posIdx + (done.length + 1) by omega]
        have hSub16 : BitVec.ofNat 64 (16 * (rest.length + 1)) - 16#64 = BitVec.ofNat 64 (16 * rest.length) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 16 * (rest.length + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 16 * rest.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64)]
          omega
        rw [hSub16]
        have hAppSrc :
            (ptsTo firstPtr dqSrc (done.flatMap elemBytes) ∗
             ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (elemBytes r)) ⊢
            ptsTo firstPtr dqSrc ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := firstPtr) (dq := dqSrc)
            (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        have hAppDst :
            (ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ⊢
            ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full ((done ++ [r]).flatMap elemBytes) := by
          have ha := ptsTo_append (addr := newBuf + BitVec.ofNat 64 (16 * posIdx)) (dq := .full)
            (bs1 := done.flatMap elemBytes) (bs2 := elemBytes r)
            (by rw [flatMap_length_pod16 hElemLen, hElemLen r]; omega)
          rw [flatMap_length_pod16 hElemLen, bv64_add_mul16] at ha
          rw [show (done ++ [r]).flatMap elemBytes = done.flatMap elemBytes ++ elemBytes r by simp]
          exact Entails.of_eq ha.symm
        cases rest with
        | nil =>
          simp only [List.length_nil] at hYsLen ⊢
          have hDoneYs : done ++ [r] = ys := by simpa using hApp
          rw [show (BitVec.ofNat 64 (16 * (0 + 1)) != 16#64) = false by decide]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ hPost19
          have hZeroSrc : ptsTo (firstPtr + BitVec.ofNat 64 (16 * (done.length + 1))) dqSrc (([] : List α).flatMap elemBytes) ⊢ emp := by
            simp [ptsTo_nil]; exact Entails.rfl
          have hZeroUn : ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) 0 ⊢ emp := by
            simp [ptsToUninit_zero]; exact Entails.rfl
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo firstPtr dqSrc (done.flatMap elemBytes) ∗
             ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (elemBytes r)) ∗
            (ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ∗
            ptsTo (firstPtr + BitVec.ofNat 64 (16 * (done.length + 1))) dqSrc (([] : List α).flatMap elemBytes) ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + (done.length + 1)))) 0 ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst
            (sepConj_mono hZeroSrc (sepConj_mono hZeroUn Entails.rfl)))) ?_
          rw [hDoneYs]
          sep_perm
        | cons r2 rest2 =>
          have hNe0 : (BitVec.ofNat 64 (16 * ((r2 :: rest2).length + 1)) != 16#64) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hEq; have := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat, List.length_cons] at this
            simp only [List.length_cons] at hYsLen
            rw [Nat.mod_eq_of_lt (by omega : 16 * (rest2.length + 1 + 1) < 2 ^ 64)] at this
            omega
          rw [hNe0]
          simp only [↓reduceIte]
          have hNext := ih (done ++ [r]) (r2 :: rest2)
            (by simpa [List.append_assoc] using hApp) hRestLen (by simp at hRestLen; omega)
          simp only [List.length_append, List.length_singleton] at hNext
          refine Entails.trans ?_ hNext
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo firstPtr dqSrc (done.flatMap elemBytes) ∗
             ptsTo (firstPtr + BitVec.ofNat 64 (16 * done.length)) dqSrc (elemBytes r)) ∗
            (ptsTo (newBuf + BitVec.ofNat 64 (16 * posIdx)) .full (done.flatMap elemBytes) ∗
             ptsTo (newBuf + BitVec.ofNat 64 (16 * (posIdx + done.length))) .full (elemBytes r)) ∗ _) ?_
          refine Entails.trans (sepConj_mono hAppSrc (sepConj_mono hAppDst Entails.rfl)) ?_
          simp only [List.length_cons]
          sep_perm
  have hInit19 := hLoop19 ys.length [] ys rfl rfl hYsPos
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, BitVec.add_zero, List.flatMap_nil,
    ptsTo_nil] at hInit19
  refine Entails.trans ?_ hInit19
  sep_perm

/-- Case 3 (`cap < xs.length + ys.length`, `1 ≤ ys.length`): reallocating insert (`0x40..0x90`,
    `0x17c..0x1f4`). -/
private theorem vecPod16_branch_realloc
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr bufPtr firstPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (ab : AllocaId → BitVec 64)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hPosLe : posIdx ≤ xs.length) (hSrcBd : firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64)
    (hTot60 : xs.length + ys.length < 2 ^ 60)
    (hVecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hXsLeCap : xs.length ≤ cap) (hCap16Lt63 : 16 * cap < 2 ^ 63)
    (hYsPos : 1 ≤ ys.length) (hGrow : cap < xs.length + ys.length) :
    (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
     ptsToU64 vecPtr .full bufPtr ∗
     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap)) ∗
     ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
     allocPre) ⊢
    insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
      vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 2
      [Val.int .w64 (BitVec.ofNat 64 ys.length),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
       Val.int .w64 firstPtr,
       Val.int .w64 vecPtr,
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * xs.length)),
       Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * cap))] := by
  let newCap := vecPod16RecommendCap xs.length cap ys.length
  have hNewCapPos : 1 ≤ newCap := by
    unfold newCap vecPod16RecommendCap
    split
    · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
    · omega
  have hNewCapLt60 : newCap < 2 ^ 60 := by
    unfold newCap vecPod16RecommendCap
    split
    · exact Nat.max_lt.mpr ⟨hTot60, by omega⟩
    · omega
  unfold insertWpBlk
  prog_steps_block
  rw [show BitVec.sshiftRight ((bufPtr + BitVec.ofNat 64 (16 * xs.length)) - bufPtr) 4 =
      BitVec.ofNat 64 xs.length by
    have h := bv64_mul16_sub_asr4 (a := bufPtr) (m := 0) (n := xs.length) (by omega) (by omega)
    simpa using h]
  rw [show BitVec.ofNat 64 ys.length + BitVec.ofNat 64 xs.length =
      BitVec.ofNat 64 (xs.length + ys.length) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  rw [bv64_ushiftRight_zero_of_lt (n := xs.length + ys.length) (k := 60) hTot60 (by omega)]
  prog_branch
  prog_steps_block
  rw [bv64_mul16_sub_asr3 hCap16Lt63]
  have hCsel1 :
      (if BitVec.ult (BitVec.ofNat 64 (xs.length + ys.length)) (BitVec.ofNat 64 (2 * cap)) = true
       then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (xs.length + ys.length)) =
      BitVec.ofNat 64 (Nat.max (xs.length + ys.length) (2 * cap)) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      Nat.mod_eq_of_lt (by omega : xs.length + ys.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64)]
    by_cases hlt : xs.length + ys.length < 2 * cap
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      congr 1; exact (Nat.max_eq_right (by omega)).symm
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
      congr 1; exact (Nat.max_eq_left (by omega)).symm
  rw [hCsel1]
  have hSubCap : (bufPtr + BitVec.ofNat 64 (16 * cap)) - bufPtr = BitVec.ofNat 64 (16 * cap) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hSubCap]
  have hCsel2 :
      (if BitVec.ult (BitVec.ofNat 64 (16 * cap)) 0x7ffffffffffffff0#64 = true
       then BitVec.ofNat 64 (Nat.max (xs.length + ys.length) (2 * cap))
       else 0xfffffffffffffff#64) = BitVec.ofNat 64 newCap := by
    unfold newCap vecPod16RecommendCap
    have h1 : (0x7ffffffffffffff0#64 : BitVec 64).toNat = 16 * (2 ^ 59 - 1) := by decide
    have h2 : (0xfffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 60 - 1) := by decide
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      Nat.mod_eq_of_lt (by omega : 16 * cap < 2 ^ 64), h1, h2]
    by_cases hlt : cap < 2 ^ 59 - 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
        ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    · rw [ite_eq_right_iff.mpr (fun h => by omega),
        ite_eq_right_iff.mpr (fun h => absurd h hlt)]
  rw [hCsel2]
  have hNewCapNe0 : (BitVec.ofNat 64 newCap == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro hEq
    have := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)] at this
    omega
  rw [hNewCapNe0]
  prog_branch
  prog_steps_block
  rw [bv64_ushiftRight_zero_of_lt (n := newCap) (k := 60) hNewCapLt60 (by omega)]
  prog_branch
  prog_steps_block
  rw [bv64_lsl4_ofNat newCap]
  prog_ext_call! (insertExt_calls_new pl elemBytes block allocPre allocMid allocPost
    bufPtr cap posIdx xs ys.length) => newBuf
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hneN, hNbd63⟩ => ?_
  have hNewCapGe : xs.length + ys.length ≤ newCap := by
    unfold newCap vecPod16RecommendCap
    split
    · exact Nat.le_max_left _ _
    · omega
  have hSpN : ptsToUninit newBuf (16 * newCap) ⊢
      ptsToUninit newBuf (16 * posIdx) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (16 * posIdx)) (16 * ys.length) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (xs.length - posIdx)) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (newCap - (xs.length + ys.length))) := by
    have hs1 := ptsToUninit_split newBuf (16 * posIdx) (16 * (newCap - posIdx)) (by omega)
    rw [show 16 * posIdx + 16 * (newCap - posIdx) = 16 * newCap by omega] at hs1
    have hs2 := ptsToUninit_split (newBuf + BitVec.ofNat 64 (16 * posIdx))
      (16 * ys.length) (16 * (newCap - (posIdx + ys.length))) (by omega)
    rw [show 16 * ys.length + 16 * (newCap - (posIdx + ys.length)) = 16 * (newCap - posIdx) by omega,
      bv64_add_mul16] at hs2
    have hs3 := ptsToUninit_split (newBuf + BitVec.ofNat 64 (16 * (posIdx + ys.length)))
      (16 * (xs.length - posIdx)) (16 * (newCap - (xs.length + ys.length))) (by omega)
    rw [show 16 * (xs.length - posIdx) + 16 * (newCap - (xs.length + ys.length)) =
        16 * (newCap - (posIdx + ys.length)) by omega,
      bv64_add_mul16, show posIdx + ys.length + (xs.length - posIdx) = xs.length + ys.length by omega] at hs3
    rw [hs1, hs2, hs3]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit newBuf (16 * newCap) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSpN Entails.rfl) ?_
  prog_steps_block
  prog_steps_block
  have hPosSub : (bufPtr + BitVec.ofNat 64 (16 * posIdx)) - bufPtr = BitVec.ofNat 64 (16 * posIdx) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hPosSub, bv64_lsl4_ofNat ys.length, bv64_add_mul16]
  refine Entails.trans ?_ (vecPod16_branch_realloc_loop19 (onExit := onExit) (pl := pl)
    elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost vecPtr bufPtr firstPtr newBuf cap posIdx xs dqSrc ys ab
    hZeroCap hPosLe hSrcBd hTot60 hVecMeta hXsLeCap hCap16Lt63 hYsPos hGrow hneN hNbd63)
  sep_perm

private theorem abiCallOk_of_pure_cond {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {P : Prop} {spec : AbiSpec}
    (h : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ⌜P⌝ ∗ spec.pre rb
        post := spec.post } := by
  rw [AbiCallOk.def_iff]
  intro rb capS hsp hcap
  dsimp only
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜P⌝ ∗ _) ?_
  exact Reaches.pure_left fun hp =>
    Reaches.mono_pre (by sep_perm) ((AbiCallOk.def_iff.mp (h hp)) rb capS hsp hcap)

private theorem sep_pull_pure3 {A B C D : SepProp} {P : Prop} :
    (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D)) ⊢ (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D)) := by sep_perm

private theorem vecPod16_delSpec_of_elems {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {α : Type} {elemBytes : α → List (BitVec 8)}
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    {block : BitVec 64 → Nat → SepProp} {allocMid allocPost : SepProp}
    {bufPtr : BitVec 64} {cap : Nat} {xs : List α} {n deleteStack : Nat}
    (hDel : cap < xs.length + n → cap ≠ 0 →
      AbiCallOk onExit entry ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    AbiCallOk onExit entry ctx
      { stackNeed := deleteStack
        pre := fun rb =>
          ⌜cap < xs.length + n ∧ cap ≠ 0 ∧ rb.x0 = bufPtr ∧
            rb.x1 = BitVec.ofNat 64 (16 * cap) ∧ bufPtr ≠ 0#64 ∧
            xs.length ≤ cap ∧ bufPtr.toNat + 16 * cap ≤ 2 ^ 64⌝ ∗
          ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
          block bufPtr (16 * cap) ∗ allocMid
        post := fun _ _ => allocPost } := by
  rw [AbiCallOk.def_iff]
  intro rb capS hsp hcap
  dsimp only
  refine Reaches.mono_pre sep_pull_pure3 ?_
  refine Reaches.pure_left fun ⟨hG, hCap0, hp, hsz, hne, hle, hbd⟩ => ?_
  have hBupd := (AbiCallOk.def_iff.mp (abiCallOk_bupd_pre (hDel hG hCap0))) rb capS hsp hcap
  refine Reaches.mono_pre ?_ hBupd
  dsimp only [vecPod16DeleteSpec]
  have hUn : (ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length))) ⊢
      bupd (ptsToUninit bufPtr (16 * cap)) := by
    have h1 := ptsTo_uninit_of_full bufPtr (xs.flatMap elemBytes)
    rw [flatMap_length_pod16 hElemLen] at h1
    refine Entails.trans (sepConj_mono h1 Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hm := ptsToUninit_split bufPtr (16 * xs.length) (16 * (cap - xs.length)) (by omega)
    rw [show 16 * xs.length + 16 * (cap - xs.length) = 16 * cap by omega] at hm
    exact Entails.of_eq hm.symm
  refine Entails.trans (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp capS ∗
    ((ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length))) ∗
     (block bufPtr (16 * cap) ∗ allocMid))) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine Entails.trans (sepConj_mono hUn Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine pure_sepConj_intro_left ⟨hp, hsz, hne⟩ ?_
  sep_perm

/-- Canonical-atom ProofLib V5 proof for `vecPod16InsertWithSizeCanonAtom`, covering all paths
    (`n = 0`, in-place append, in-place mid-insert for both `ys.length ≤ tailLen` and
    `tailLen < ys.length`, and reallocation with optional `_ZdlPvm`). -/
private theorem vecPod16_canon_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded vecPod16InsertWithSizeCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded vecPod16InsertWithSizeCanonAtom
      vecPod16InsertWithSize_hints pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr vecPod16InsertWithSizeCanonAtom.id)
      (vecPod16InsertWithSizeCallSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) := by
  let ext := insertExt pl elemBytes block allocPre allocMid allocPost bufPtr cap posIdx xs ys.length
  let stackOf := insertStackOf newStack deleteStack
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    have h0 : Arm64ExtSound onExit ctx
        (Arm64EnvCtx.empty (insertSymAddr pl) vecPod16InsertWithSize_ccTable) stackOf .sysv :=
      arm64ExtSound_empty _ _ _
    have h1 := arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 1) h0
      (sym := 0) (ccId := 1) rfl (by simp [stackOf, insertStackOf, vecPod16NewSpec])
      (preFn := fun xs' => match xs' with
        | [req] => ⌜cap < xs.length + ys.length ∧
            req = BitVec.ofNat 64 (16 * vecPod16RecommendCap xs.length cap ys.length)⌝ ∗ allocPre
        | _ => ⌜False⌝)
      (postFn := fun _ rets => match rets with
        | [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat + 16 * vecPod16RecommendCap xs.length cap ys.length < 2 ^ 63⌝ ∗
          ptsToUninit p (16 * vecPod16RecommendCap xs.length cap ys.length) ∗
          block p (16 * vecPod16RecommendCap xs.length cap ys.length) ∗ allocMid
        | _ => ⌜False⌝)
      (hPre := fun rb => by
        dsimp only [aapcs64GprVals, vecPod16NewSpec]
        refine pure_sepConj_elim_left fun ⟨hG, hReq⟩ => ?_
        exact pure_sepConj_intro_left hG (pure_sepConj_intro_left hReq Entails.rfl))
      (hPost := fun _ rb' => by
        dsimp only [aapcs64GprVals, vecPod16NewSpec]
        exact Entails.rfl)
      (abiCallOk_of_pure_cond hNew) (by omega) (by omega)
    have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1) h1
      (sym := 1) (ccId := 2) rfl (fun _ => by simp [stackOf, insertStackOf, memmoveUninitSpec, memcpyUninitSpec])
      (abiSpec := fun (p : Dfrac × List (BitVec 8)) => memmoveUninitSpec p.1 p.2)
      (preFn := fun p xs' => match xs' with
        | [dst, src, n] =>
          ⌜p.2.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src p.1 p.2
        | _ => ⌜False⌝)
      (postFn := fun p xs' rets => match xs', rets with
        | [dst, src, _], [r] => ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜r = dst⌝
        | _, _ => ⌜False⌝)
      (fun _ _ => by dsimp only [aapcs64GprVals, memmoveUninitSpec, memcpyUninitSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [aapcs64GprVals, memmoveUninitSpec, memcpyUninitSpec]; exact Entails.rfl)
      (fun p => hMemmoveUninit p.1 p.2) (by omega) (by omega)
    have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1) h2
      (sym := 1) (ccId := 2) rfl (fun _ => by simp [stackOf, insertStackOf, memmoveSpec, memcpySpec])
      (abiSpec := fun (p : Dfrac × List (BitVec 8) × List (BitVec 8)) => memmoveSpec p.1 p.2.1 p.2.2)
      (preFn := fun p xs' => match xs' with
        | [dst, src, n] =>
          ⌜p.2.1.length = n.toNat ∧ p.2.2.length = n.toNat ∧
            dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full p.2.1 ∗ ptsTo src p.1 p.2.2
        | _ => ⌜False⌝)
      (postFn := fun p xs' rets => match xs', rets with
        | [dst, src, _], [r] => ptsTo dst .full p.2.2 ∗ ptsTo src p.1 p.2.2 ∗ ⌜r = dst⌝
        | _, _ => ⌜False⌝)
      (fun _ _ => by dsimp only [aapcs64GprVals, memmoveSpec, memcpySpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [aapcs64GprVals, memmoveSpec, memcpySpec]; exact Entails.rfl)
      (fun p => vecPod16_memmoveInit_of_uninit (hMemmoveUninit p.1 p.2.2)) (by omega) (by omega)
    have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1) h3
      (sym := 1) (ccId := 2) rfl (fun _ => by simp [stackOf, insertStackOf])
      (abiSpec := fun (p : BitVec 64 × List (BitVec 8) × Nat × Nat) =>
        { stackNeed := 0
          pre := fun rb => ⌜posIdx < xs.length⌝ ∗ (vecPod16MemmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2).pre rb
          post := (vecPod16MemmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2).post })
      (preFn := fun p xs' => match xs' with
        | [dst, src, n] =>
          ⌜posIdx < xs.length ∧
            dst = p.1 + BitVec.ofNat 64 p.2.2.1 ∧
            src = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
            p.2.2.1 + n.toNat ≤ p.2.1.length ∧
            p.2.2.2 + n.toNat ≤ p.2.1.length ∧
            n.toNat < 2 ^ 63 ∧
            p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗
          ptsTo p.1 .full p.2.1
        | _ => ⌜False⌝)
      (postFn := fun p xs' rets => match xs', rets with
        | [dst, _, n], [r] =>
          ptsTo p.1 .full
            (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
              (AtomSep.Pure.readSlice p.2.1 p.2.2.2 n.toNat)) ∗
          ⌜r = dst⌝
        | _, _ => ⌜False⌝)
      (fun _ rb => by
        dsimp only [aapcs64GprVals, vecPod16MemmoveInBufSpec]
        refine pure_sepConj_elim_left fun ⟨hLt, hRest⟩ => ?_
        exact pure_sepConj_intro_left hLt (pure_sepConj_intro_left hRest Entails.rfl))
      (fun _ _ _ => by dsimp only [aapcs64GprVals, vecPod16MemmoveInBufSpec]; exact Entails.rfl)
      (fun p => abiCallOk_of_pure_cond fun hLt => hMemmoveInBuf hLt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (by omega) (by omega)
    have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1) h4
      (sym := 2) (ccId := 2) rfl (fun _ => by simp [stackOf, insertStackOf, memcpyUninitSpec])
      (abiSpec := fun (bs : List (BitVec 8)) => memcpyUninitSpec .full bs)
      (preFn := fun bs xs' => match xs' with
        | [dst, src, n] =>
          ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src .full bs
        | _ => ⌜False⌝)
      (postFn := fun bs xs' rets => match xs', rets with
        | [dst, src, _], [r] => ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜r = dst⌝
        | _, _ => ⌜False⌝)
      (fun _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (fun bs => hMemcpy bs) (by omega) (by omega)
    have h6 := arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 0) h5
      (sym := 3) (ccId := 3) rfl (by simp [stackOf, insertStackOf])
      (preFn := fun xs' => match xs' with
        | [p, sz] =>
          ⌜cap < xs.length + ys.length ∧ cap ≠ 0 ∧ p = bufPtr ∧
            sz = BitVec.ofNat 64 (16 * cap) ∧ bufPtr ≠ 0#64 ∧
            xs.length ≤ cap ∧ bufPtr.toNat + 16 * cap ≤ 2 ^ 64⌝ ∗
          ptsTo bufPtr .full (xs.flatMap elemBytes) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
          block bufPtr (16 * cap) ∗ allocMid
        | _ => ⌜False⌝)
      (postFn := fun _ _ => allocPost)
      (hPre := fun _ => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      (hPost := fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      (vecPod16_delSpec_of_elems hElemLen hDel)
      (by omega) (by omega)
    exact h6
  have hLinked : Arm64ProgLinked onExit ctx insertProg ext stackOf .sysv :=
    arm64ProgLinked_single hExtSound rfl fun envCtx _hSym _hInd _hCC hCalls => by
      have hSub := vecPod16InsertWithSize_lowerSoundWith_liveVeneers
        onExit pl ctx envCtx (Nat.max newStack deleteStack) (fun d => stackOf d.sym) hCode hVen
        (by
          intro d hd
          simp only [vecPod16InsertWithSize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · exact Nat.le_max_left _ _
          · exact Nat.zero_le _
          · exact Nat.zero_le _
          · exact Nat.le_max_right _ _)
        (by
          intro desc calleeCc sig spec hMem hLook hSig hCall
          simp only [vecPod16InsertWithSize_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by
              simpa [ext, insertExt, Arm64EnvCtx.empty, Arm64EnvCtx.withCall_symAddr,
                Arm64EnvCtx.withCallFam_symAddr, insertSymAddr, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, BitVec.add_zero] using
                hCalls _ _ _ _ _ hLook hSig hCall⟩)
      exact hSub.forget
  -- Lift `wpProgCall` to `AbiCallOk` and then `FnSpecAt`
  have hAbi : AbiCallOk onExit (pl.atomAddr vecPod16InsertWithSizeCanonAtom.id) ctx
      (vecPod16InsertWithSizeSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) .sysv := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 5) (nRets := 1)
      hLinked rfl (by simp [stackOf, insertStackOf, vecPod16InsertWithSizeSpec,
        vecPod16InsertWithSizeCallSpec, CallSpec.toAbiSpec, CallSpec.fn5, CallSig.c])
      (preFn := fun args => match args with
        | [vecPtr, posPtr, firstPtr, lastPtr, nBV] =>
          ⌜posIdx ≤ xs.length ∧
            posPtr = bufPtr + BitVec.ofNat 64 (16 * posIdx) ∧
            lastPtr = firstPtr + BitVec.ofNat 64 (16 * ys.length) ∧
            nBV = BitVec.ofNat 64 ys.length ∧
            firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64 ∧
            xs.length + ys.length < 2 ^ 60⌝ ∗
          CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr xs ∗
          ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
          allocPre
        | _ => ⌜False⌝)
      (postFn := fun args rets => match args with
        | [vecPtr, _, firstPtr, _, _] =>
          match rets with
          | [ret] =>
            ∃ₛ newBuf : BitVec 64,
              ⌜ret = newBuf + BitVec.ofNat 64 (16 * posIdx)⌝ ∗
              CxxVecAtPtr block 16 elemRep vecPtr
                (vecPod16InsertCap xs.length cap ys.length) newBuf
                (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
              ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
              allocPost
          | _ => ⌜False⌝
        | _ => ⌜False⌝)
      (hPre := fun rb => by
        dsimp only [aapcs64GprVals, vecPod16InsertWithSizeSpec, vecPod16InsertWithSizeCallSpec,
          CallSpec.toAbiSpec, CallSpec.fn5]
        exact Entails.rfl)
      (hPost := fun rb rb' => by
        dsimp only [aapcs64GprVals, vecPod16InsertWithSizeSpec, vecPod16InsertWithSizeCallSpec,
          CallSpec.toAbiSpec, CallSpec.fn5]
        exact Entails.rfl)
      (hWp := fun args hArgsLen => by
        match args, hArgsLen with
        | [vecPtr, posPtr, firstPtr, lastPtr, nBV], _ =>
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine pure_sepConj_elim_left fun ⟨hPosLe, hPosEq, hLastEq, hNEq, hSrcBd, hTot60⟩ => ?_
          subst hPosEq hLastEq hNEq
          -- Unpack `CxxVecAtPtr` and extract `(hXsLeCap, hCap16Lt63)` from `CxxVecBufOwn`
          refine Entails.trans (by sep_perm : _ ⊢ CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr xs ∗ _) ?_
          refine Entails.trans (sepConj_mono (by unfold CxxVecAtPtr; exact Entails.rfl) Entails.rfl) ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hVecMeta => ?_
          have hBufBounds : CxxVecBufOwn block 16 elemRep cap bufPtr xs ⊢
              ⌜xs.length ≤ cap ∧ 16 * cap < 2 ^ 63⌝ ∗ CxxVecBufOwn block 16 elemRep cap bufPtr xs := by
            unfold CxxVecBufOwn
            by_cases hCap0 : cap = 0
            · simp only [hCap0, ↓reduceIte]
              refine pure_elim fun ⟨hXs0, hBuf0⟩ => ?_
              exact pure_sepConj_intro_left ⟨by simp [hXs0], by omega⟩ (pure_intro ⟨hXs0, hBuf0⟩)
            · simp only [hCap0, ↓reduceIte]
              refine pure_sepConj_elim_left fun ⟨hLe, hne, hbd⟩ => ?_
              refine pure_sepConj_intro_left ⟨hLe, by omega⟩ ?_
              exact pure_sepConj_intro_left ⟨hLe, hne, hbd⟩ Entails.rfl
          refine Entails.trans (by sep_perm : _ ⊢ CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗ _) ?_
          refine Entails.trans (sepConj_mono hBufBounds Entails.rfl) ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hXsLeCap, hCap16Lt63⟩ => ?_
          -- Enter `wpProgCall` -> `wpFnTerm` -> entry block 0 (`0x00`)
          refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (lm := .erased) (P := insertProg)
            (sym := 4) (cc := 0) (mf := { fn := vecPod16InsertWithSize_l2, cc := 0 })
            rfl rfl rfl fun ab _ => ?_
          dsimp only [wpFnTerm, List.map]
          have hEntry : vecPod16InsertWithSize_l2.entry = 0 := rfl
          rw [hEntry]
          change _ ⊢ insertWpBlk (onExit := onExit) pl elemRep elemBytes block allocPre allocMid allocPost
            vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab 0
            [Val.int .w64 vecPtr,
             Val.int .w64 (bufPtr + BitVec.ofNat 64 (16 * posIdx)),
             Val.int .w64 firstPtr,
             Val.int .w64 (firstPtr + BitVec.ofNat 64 (16 * ys.length)),
             Val.int .w64 (BitVec.ofNat 64 ys.length)]
          unfold insertWpBlk
          prog_steps_block
          by_cases hYs0 : ys.length = 0
          · -- Case 1: `ys.length = 0` (`cbz x4, 0x1f4`)
            have hYsNil : ys = [] := List.eq_nil_of_length_eq_zero hYs0
            subst hYsNil
            simp only [List.length_nil] at hTot60 ⊢
            prog_branch
            prog_steps_block
            dsimp only [insertPostFn, matchGprList]
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            refine pure_sepConj_intro_left rfl ?_
            have hInsCap : vecPod16InsertCap xs.length cap ([] : List α).length = cap := by
              unfold vecPod16InsertCap; simp [hXsLeCap]
            have hListEq : xs.take posIdx ++ [] ++ xs.drop posIdx = xs := by
              simp [List.take_append_drop]
            rw [hInsCap, hListEq]
            have hPackOld :
                (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
                 ptsToU64 vecPtr .full bufPtr ∗
                 ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
                 ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap))) ⊢
                CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr xs := by
              unfold CxxVecAtPtr
              refine pure_sepConj_intro_left hVecMeta ?_
              sep_perm
            refine Entails.trans (by sep_perm : _ ⊢
              (CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗
               ptsToU64 vecPtr .full bufPtr ∗
               ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ∗
               ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap))) ∗
              allocPre ∗ ptsTo firstPtr dqSrc (([] : List α).flatMap elemBytes)) ?_
            refine Entails.trans (sepConj_mono hPackOld (sepConj_mono (hNoGrow (by omega)) Entails.rfl)) ?_
            sep_perm
          · -- `1 ≤ ys.length`
            have hYsPos : 1 ≤ ys.length := by omega
            have hYsSlt1 : (BitVec.ofNat 64 ys.length).slt 1#64 = false := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_slt_ofNat (by omega) (by omega)]
              exact decide_eq_false (by omega)
            rw [hYsSlt1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            rw [bv64_mul16_sub_asr4 hXsLeCap hCap16Lt63]
            by_cases hFits : ys.length ≤ cap - xs.length
            · -- Case 2: in-place (`ys.length ≤ cap - xs.length`)
              have hSleTrue : (BitVec.ofNat 64 ys.length).sle (BitVec.ofNat 64 (cap - xs.length)) = true := by
                rw [bv64_sle_ofNat (by omega) (by omega)]; exact decide_eq_true hFits
              rw [hSleTrue]; simp only [↓reduceIte]
              -- Since `1 ≤ ys.length ≤ cap - xs.length`, `cap ≠ 0`
              have hCapPos : cap ≠ 0 := by omega
              refine Entails.trans (by sep_perm : _ ⊢ CxxVecBufOwn block 16 elemRep cap bufPtr xs ∗ _) ?_
              refine Entails.trans (sepConj_mono (by unfold CxxVecBufOwn; simp only [hCapPos, ↓reduceIte]; exact Entails.rfl) Entails.rfl) ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hneB, hbdB⟩ => ?_
              prog_steps_block
              rw [bv64_mul16_sub_asr4 hPosLe (by omega)]
              by_cases hLeTail : ys.length ≤ xs.length - posIdx
              · -- Subcase 2B: `ys.length ≤ xs.length - posIdx`
                have hSleTrue : (BitVec.ofNat 64 ys.length).sle (BitVec.ofNat 64 (xs.length - posIdx)) = true := by
                  rw [bv64_sle_ofNat (by omega) (by omega)]; exact decide_eq_true hLeTail
                rw [hSleTrue]; prog_branch
                prog_steps_block
                have hSubN : (bufPtr + BitVec.ofNat 64 (16 * xs.length)) -
                    (BitVec.ofNat 64 ys.length <<< 4) =
                    bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length)) := by
                  rw [bv64_lsl4_ofNat]
                  have h1 : bufPtr + BitVec.ofNat 64 (16 * xs.length) =
                      (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) +
                      BitVec.ofNat 64 (16 * ys.length) := by
                    rw [bv64_add_mul16]; congr 2; omega
                  rw [h1, BitVec.add_sub_cancel]
                have hUleFalse : (bufPtr + BitVec.ofNat 64 (16 * xs.length)).ule
                    (bufPtr + BitVec.ofNat 64 (16 * (xs.length - ys.length))) = false := by
                  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
                  rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 16 * (xs.length - ys.length) < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * (xs.length - ys.length) < 2 ^ 64)]
                  omega
                rw [hSubN, hUleFalse]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [bv64_lsl4_ofNat ys.length, bv64_add_mul16]
                have hSubMid : (bufPtr + BitVec.ofNat 64 (16 * xs.length)) -
                    (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) =
                    BitVec.ofNat 64 (16 * (xs.length - posIdx - ys.length)) := by
                  have h1 : bufPtr + BitVec.ofNat 64 (16 * xs.length) =
                      (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) +
                      BitVec.ofNat 64 (16 * (xs.length - posIdx - ys.length)) := by
                    rw [bv64_add_mul16]; congr 2; omega
                  rw [h1, BitVec.add_comm (bufPtr + _), BitVec.add_sub_cancel]
                rw [hSubMid]
                refine Entails.trans ?_ (vecPod16_branch_inPlace_leTail (onExit := onExit) (pl := pl)
                  elemRep elemBytes hElemLen hElemTo hElemFrom
                  block allocPre allocMid allocPost vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab
                  hNoGrow hPosLe hSrcBd hVecMeta hXsLeCap hCapPos hneB hbdB hYsPos hFits hLeTail)
                sep_perm
              · -- Subcase 2A: `xs.length - posIdx < ys.length`
                have hTailLt : xs.length - posIdx < ys.length := by omega
                have hSleFalse : (BitVec.ofNat 64 ys.length).sle (BitVec.ofNat 64 (xs.length - posIdx)) = false := by
                  rw [bv64_sle_ofNat (by omega) (by omega)]; exact decide_eq_false (by omega)
                rw [hSleFalse]; prog_branch
                prog_steps_block
                let tailLen := xs.length - posIdx
                have hSubPos : (bufPtr + BitVec.ofNat 64 (16 * xs.length)) -
                    (bufPtr + BitVec.ofNat 64 (16 * posIdx)) = BitVec.ofNat 64 (16 * tailLen) := by
                  have h1 : bufPtr + BitVec.ofNat 64 (16 * xs.length) =
                      (bufPtr + BitVec.ofNat 64 (16 * posIdx)) + BitVec.ofNat 64 (16 * tailLen) := by
                    rw [bv64_add_mul16]; congr 2; omega
                  rw [h1, BitVec.add_comm (bufPtr + _), BitVec.add_sub_cancel]
                have hSubRem : (firstPtr + BitVec.ofNat 64 (16 * ys.length)) -
                    (firstPtr + BitVec.ofNat 64 (16 * tailLen)) =
                    BitVec.ofNat 64 (16 * (ys.length - tailLen)) := by
                  have h1 : firstPtr + BitVec.ofNat 64 (16 * ys.length) =
                      (firstPtr + BitVec.ofNat 64 (16 * tailLen)) +
                      BitVec.ofNat 64 (16 * (ys.length - tailLen)) := by
                    rw [bv64_add_mul16]; congr 2; omega
                  rw [h1, BitVec.add_comm (firstPtr + _), BitVec.add_sub_cancel]
                rw [hSubPos, hSubRem]
                -- Split `ys` into `ys.take tailLen` and `ys.drop tailLen`, and uninit tail at `xs.length`
                have hSpYs : ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ⊢
                    ptsTo firstPtr dqSrc ((ys.take tailLen).flatMap elemBytes) ∗
                    ptsTo (firstPtr + BitVec.ofNat 64 (16 * tailLen)) dqSrc ((ys.drop tailLen).flatMap elemBytes) := by
                  have hYsSplit : ys = ys.take tailLen ++ ys.drop tailLen := (List.take_append_drop tailLen ys).symm
                  have ha := ptsTo_append (addr := firstPtr) (dq := dqSrc)
                    (bs1 := (ys.take tailLen).flatMap elemBytes)
                    (bs2 := (ys.drop tailLen).flatMap elemBytes)
                    (by rw [flatMap_length_pod16 hElemLen, flatMap_length_pod16 hElemLen,
                          List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; omega)
                  rw [flatMap_length_pod16 hElemLen, List.length_take, Nat.min_eq_left (by omega)] at ha
                  rw [← List.flatMap_append, List.take_append_drop] at ha
                  exact Entails.of_eq ha
                have hSpUn : ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ⊢
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (ys.length - tailLen)) ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) (16 * (cap - (posIdx + ys.length))) := by
                  have hs := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (16 * xs.length))
                    (16 * (ys.length - tailLen)) (16 * (cap - (posIdx + ys.length))) (by omega)
                  rw [show 16 * (ys.length - tailLen) + 16 * (cap - (posIdx + ys.length)) =
                      16 * (cap - xs.length) by omega,
                    bv64_add_mul16, show xs.length + (ys.length - tailLen) = posIdx + ys.length by omega] at hs
                  exact Entails.of_eq hs
                have hRem16ToNat : (BitVec.ofNat 64 (16 * (ys.length - tailLen))).toNat = 16 * (ys.length - tailLen) := by
                  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                rw [← hRem16ToNat] at hSpUn
                refine Entails.trans (by sep_perm : _ ⊢
                  ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗ _) ?_
                refine Entails.trans (sepConj_mono hSpYs (sepConj_mono hSpUn Entails.rfl)) ?_
                prog_ext_call! (insertExt_calls_memmoveUninit pl elemBytes block allocPre allocMid allocPost
                  bufPtr cap posIdx xs ys.length (dqSrc, (ys.drop tailLen).flatMap elemBytes)) => r0
                · refine ⟨by rw [flatMap_length_pod16 hElemLen, List.length_drop, hRem16ToNat], ?_, ?_⟩
                  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, hRem16ToNat,
                      Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64)]
                    omega
                  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, hRem16ToNat,
                      Nat.mod_eq_of_lt (by omega : 16 * tailLen < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : firstPtr.toNat + 16 * tailLen < 2 ^ 64)]
                    omega
                prog_steps_block
                rw [bv64_add_mul16, show xs.length + (ys.length - tailLen) = posIdx + ys.length by omega]
                by_cases hTail0 : tailLen = 0
                · -- Subcase 2A-end (`posIdx = xs.length`, `tailLen = 0`): straight to epilogue!
                  have hPosEqXs : posIdx = xs.length := by omega
                  subst hPosEqXs
                  have hTailLen0 : tailLen = 0 := hTail0
                  simp only [hTailLen0, Nat.mul_zero, BitVec.add_zero, List.drop_zero,
                    List.take_zero, List.flatMap_nil]
                  rw [show (BitVec.ofNat 64 (xs.length - xs.length)).slt 1#64 = true by
                    rw [Nat.sub_self]; decide]
                  simp only [↓reduceIte]
                  prog_steps_block
                  dsimp only [insertPostFn, matchGprList]
                  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
                  refine pure_sepConj_intro_left rfl ?_
                  have hInsCap : vecPod16InsertCap xs.length cap ys.length = cap := by
                    unfold vecPod16InsertCap; simp [show xs.length + ys.length ≤ cap by omega]
                  have hListEq : xs.take xs.length ++ ys ++ xs.drop xs.length = xs ++ ys := by simp
                  rw [hInsCap, hListEq]
                  have hYsElems : ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (ys.flatMap elemBytes) ⊢
                      CxxElemsAt 16 elemRep (bufPtr + BitVec.ofNat 64 (16 * xs.length)) ys := by
                    refine ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom _ ys ?_
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64)]
                    omega
                  have hPackNew :
                      (CxxElemsAt 16 elemRep bufPtr xs ∗
                       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (ys.flatMap elemBytes) ∗
                       ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
                       block bufPtr (16 * cap) ∗
                       ptsToU64 vecPtr .full bufPtr ∗
                       ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
                       ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap))) ⊢
                      CxxVecAtPtr block 16 elemRep vecPtr cap bufPtr (xs ++ ys) := by
                    unfold CxxVecAtPtr CxxVecBufOwn
                    simp only [List.length_append, hCapPos, ↓reduceIte]
                    refine pure_sepConj_intro_left hVecMeta ?_
                    refine Entails.trans (by sep_perm : _ ⊢
                      (CxxElemsAt 16 elemRep bufPtr xs ∗
                       ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (ys.flatMap elemBytes)) ∗ _) ?_
                    refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl hYsElems) Entails.rfl) ?_
                    have hApp := cxxElemsAt_append 16 elemRep bufPtr xs ys
                    refine Entails.trans (sepConj_mono (Entails.of_eq hApp.symm) Entails.rfl) ?_
                    refine Entails.trans (by sep_perm)
                      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                        (pure_sepConj_intro_left ⟨by omega, hneB, hbdB⟩ Entails.rfl))))
                  have hDropNil : ptsTo firstPtr dqSrc ([] : List (BitVec 8)) ⊢ emp := by
                    simp [ptsTo_nil]; exact Entails.rfl
                  refine Entails.trans (by sep_perm : _ ⊢
                    (CxxElemsAt 16 elemRep bufPtr xs ∗
                     ptsTo (bufPtr + BitVec.ofNat 64 (16 * xs.length)) .full (ys.flatMap elemBytes) ∗
                     ptsToUninit (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) (16 * (cap - (xs.length + ys.length))) ∗
                     block bufPtr (16 * cap) ∗
                     ptsToU64 vecPtr .full bufPtr ∗
                     ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (16 * (xs.length + ys.length))) ∗
                     ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (16 * cap))) ∗
                    ptsTo firstPtr dqSrc ([] : List (BitVec 8)) ∗
                    allocPre ∗
                    ptsTo firstPtr dqSrc (ys.flatMap elemBytes)) ?_
                  refine Entails.trans (sepConj_mono hPackNew (sepConj_mono hDropNil
                    (sepConj_mono (hNoGrow (by omega)) Entails.rfl))) ?_
                  sep_perm
                · -- Subcase 2A-mid (`1 ≤ tailLen < ys.length`)
                  have hTailPos : 1 ≤ tailLen := by omega
                  have hTailSlt1 : (BitVec.ofNat 64 (xs.length - posIdx)).slt 1#64 = false := by
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                      bv64_slt_ofNat (by omega) (by omega)]
                    exact decide_eq_false (by omega)
                  rw [hTailSlt1]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  rw [bv64_lsl4_ofNat ys.length, bv64_add_mul16, BitVec.sub_self]
                  have hSubY : (bufPtr + BitVec.ofNat 64 (16 * (posIdx + ys.length))) -
                      BitVec.ofNat 64 (16 * ys.length) = bufPtr + BitVec.ofNat 64 (16 * posIdx) := by
                    rw [← bv64_add_mul16, BitVec.add_sub_cancel]
                  rw [hSubY]
                  have hUleFalse : (bufPtr + BitVec.ofNat 64 (16 * xs.length)).ule
                      (bufPtr + BitVec.ofNat 64 (16 * posIdx)) = false := by
                    simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
                    rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 16 * posIdx < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * xs.length < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + 16 * posIdx < 2 ^ 64)]
                    omega
                  rw [hUleFalse]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = bufPtr + BitVec.ofNat 64 (16 * xs.length)⌝ ∗ _) ?_
                  refine pure_sepConj_elim_left fun _ => ?_
                  refine Entails.trans ?_ (vecPod16_branch_inPlace_gtTail_mid (onExit := onExit) (pl := pl)
                    elemRep elemBytes hElemLen hElemTo hElemFrom
                    block allocPre allocMid allocPost vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab
                    hNoGrow hPosLe hSrcBd hVecMeta hXsLeCap hCapPos hneB hbdB hFits hTailPos hTailLt)
                  sep_perm
            · -- Case 3: reallocation (`cap < xs.length + ys.length`)
              have hGrow : cap < xs.length + ys.length := by omega
              have hSleFalse : (BitVec.ofNat 64 ys.length).sle (BitVec.ofNat 64 (cap - xs.length)) = false := by
                rw [bv64_sle_ofNat (by omega) (by omega)]; exact decide_eq_false (by omega)
              rw [hSleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans ?_ (vecPod16_branch_realloc (onExit := onExit) (pl := pl)
                elemRep elemBytes hElemLen hElemTo hElemFrom
                block allocPre allocMid allocPost vecPtr bufPtr firstPtr cap posIdx xs dqSrc ys ab
                hZeroCap hPosLe hSrcBd hTot60 hVecMeta hXsLeCap hCap16Lt63 hYsPos hGrow)
              sep_perm)
  exact fnSpecAt_of_abiCallOk
    (spec := vecPod16InsertWithSizeCallSpec elemRep elemBytes block allocPre allocPost
      bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) hAbi

/-! ## 4. Public Placement-Generic Theorems (General & `pos = end()` Specialization) -/

public section

/-- Placement-generic ProofLib V2 `FnSpecAt` theorem for LLVM 22 `libc++` 16-byte POD
    `std::__1::vector<T>::__insert_with_size(vec, pos, first, last, n)` for any
    `posIdx ≤ xs.length`, requiring only the 7 live-site veneers (dead throw sites
    `0x214` and `0x218` unconstrained). -/
theorem libcxx_vecPod16_insert_with_size_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertWithSizeCallSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) := by
  let idMap := vectorIdMap1 canonVecPod16InsertWithSizeId real.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hAddr : pl'.atomAddr vecPod16InsertWithSizeCanonAtom.id = pl.atomAddr real.id := by
    change pl.atomAddr (vectorIdMap1 canonVecPod16InsertWithSizeId real.id canonVecPod16InsertWithSizeId) =
      pl.atomAddr real.id
    simp [vectorIdMap1]
  have hNewSym : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, symMap, vecPod16EmplaceBackSymMap,
      vecPod16ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]
  have hMemmoveSym : pl'.symAddr "memmove" = pl.symAddr "memmove" := by
    simp [pl', pullPlacement0, symMap, vecPod16EmplaceBackSymMap,
      vecPod16ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]
  have hMemcpySym : pl'.symAddr "memcpy" = pl.symAddr "memcpy" := by
    simp [pl', pullPlacement0, symMap, vecPod16EmplaceBackSymMap,
      vecPod16ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]
  have hDelSym : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
    simp [pl', pullPlacement0, symMap, vecPod16EmplaceBackSymMap,
      vecPod16ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod16InsertWithSizeCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod16InsertWithSize_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod16InsertWithSizeCanonAtom
      vecPod16InsertWithSize_hints pl' :=
    Entails.trans hVen (vecPod16InsertWithSize_liveVeneers_transport hMatch)
  rw [← hAddr]
  exact vecPod16_canon_fnSpecAt (pl := pl') elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost bufPtr cap posIdx xs dqSrc ys newStack deleteStack
    hCode' hVen' hNoGrow hZeroCap
    (by rw [hNewSym]; exact hNew)
    (by rw [hMemmoveSym]; exact hMemmoveUninit)
    (by rw [hMemmoveSym]; exact hMemmoveInBuf)
    (by rw [hMemcpySym]; exact hMemcpy)
    (by rw [hDelSym]; exact hDel)

/-- Placement-generic `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` using live veneers. -/
theorem libcxx_vecPod16_insert_with_size_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertWithSizeSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo
      hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap posIdx xs dqSrc ys
      newStack deleteStack hCode hVen hNoGrow hZeroCap hNew hMemmoveUninit hMemmoveInBuf
      hMemcpy hDel)

/-- Placement-generic `FnSpecAt` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` taking full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_with_size_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertWithSizeCallSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod16_insert_with_size_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo
    hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap posIdx xs dqSrc ys
    newStack deleteStack hCode (Entails.trans hVen vecPod16InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hNoGrow hZeroCap hNew hMemmoveUninit hMemmoveInBuf hMemcpy hDel

/-- Placement-generic `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` taking full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_with_size_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertWithSizeSpec elemRep elemBytes block allocPre allocPost
        bufPtr cap posIdx xs dqSrc ys (96 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_fnSpecAt elemRep elemBytes hElemLen hElemTo
      hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap posIdx xs dqSrc ys
      newStack deleteStack hCode hVen hNoGrow hZeroCap hNew hMemmoveUninit hMemmoveInBuf
      hMemcpy hDel)

/-- Placement-generic `FnSpecAt` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` specialized to `pos = end()` over
    `CxxElemsAt 16 elemRep` (does not require overlapping `memmoveInBufSpec`), using live veneers. -/
theorem libcxx_vecPod16_insert_end_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertEndCallSpec elemRep block allocPre allocPost
        bufPtr cap xs ys (96 + Nat.max newStack deleteStack)) := by
  have hBase := abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_liveVeneers_fnSpecAt elemRep elemBytes hElemLen
      hElemTo hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap xs.length xs .full ys
      newStack deleteStack hCode hVen hNoGrow hZeroCap hNew hMemmoveUninit
      (fun h => absurd h (Nat.lt_irrefl _)) hMemcpy hDel)
  refine fnSpecAt_of_abiCallOk (spec := vecPod16InsertEndCallSpec elemRep block allocPre allocPost
    bufPtr cap xs ys (96 + Nat.max newStack deleteStack)) (by
    rw [AbiCallOk.def_iff] at hBase ⊢
    intro rb capS hsp hcap
    dsimp only [vecPod16InsertEndCallSpec, CallSpec.toAbiSpec, CallSpec.fn5,
      CallSig.c, CallSig.readArgs, CallSig.readRets, CallSpec.a64, CallSpec.listGetD,
      RegLoc.gprs, RegLoc.read, AbiVal.as64, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Reaches.mono_pre sep_pull_pure3 ?_
    refine Reaches.pure_left fun ⟨hPos, hLast, hN, hSrcBd, hTot60⟩ => ?_
    have hRun := hBase rb capS hsp hcap
    dsimp only [vecPod16InsertWithSizeCallSpec, CallSpec.toAbiSpec, CallSpec.fn5,
      CallSig.c, CallSig.readArgs, CallSig.readRets, CallSpec.a64, CallSpec.listGetD,
      RegLoc.gprs, RegLoc.read, AbiVal.as64, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD] at hRun
    refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hRun)
    · refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp capS ∗
        (CxxVecAtPtr block 16 elemRep rb.x0 cap bufPtr xs ∗
         CxxElemsAt 16 elemRep rb.x2 ys ∗ allocPre)) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, hPos, hLast, hN, hSrcBd, hTot60⟩ ?_
      exact sepConj_mono Entails.rfl (sepConj_mono
        (cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo rb.x2 ys hSrcBd) Entails.rfl)
    · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
        sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepExists_mono fun newBuf => ?_))))
      have hListEq : xs.take xs.length ++ ys ++ xs.drop xs.length = xs ++ ys := by simp
      rw [hListEq]
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom rb.x2 ys hSrcBd) Entails.rfl)))

/-- Placement-generic `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` specialized to `pos = end()` using live veneers. -/
theorem libcxx_vecPod16_insert_end_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertEndSpec elemRep block allocPre allocPost
        bufPtr cap xs ys (96 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_end_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo
      hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap xs ys
      newStack deleteStack hCode hVen hNoGrow hZeroCap hNew hMemmoveUninit hMemcpy hDel)

/-- Placement-generic `FnSpecAt` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` specialized to `pos = end()` taking
    full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_end_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertEndCallSpec elemRep block allocPre allocPost
        bufPtr cap xs ys (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod16_insert_end_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo
    hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap xs ys
    newStack deleteStack hCode (Entails.trans hVen vecPod16InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hNoGrow hZeroCap hNew hMemmoveUninit hMemcpy hDel

/-- Placement-generic `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` specialized to `pos = end()` taking
    full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_end_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (newStack deleteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNoGrow : xs.length + ys.length ≤ cap → allocPre ⊢ allocPost)
    (hZeroCap : cap < xs.length + ys.length → cap = 0 → allocMid ⊢ allocPost)
    (hNew : cap < xs.length + ys.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (vecPod16NewSpec allocPre allocMid block
          (16 * vecPod16RecommendCap xs.length cap ys.length) newStack))
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs))
    (hDel : cap < xs.length + ys.length → cap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block bufPtr (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertEndSpec elemRep block allocPre allocPost
        bufPtr cap xs ys (96 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_end_fnSpecAt elemRep elemBytes hElemLen hElemTo
      hElemFrom hMatch block allocPre allocMid allocPost bufPtr cap xs ys
      newStack deleteStack hCode hVen hNoGrow hZeroCap hNew hMemmoveUninit hMemcpy hDel)

end -- public section

/-! ## 5. Budgeted `CxxAbiIface` Specializations -/

public section

/-- Remaining physical-memory budget after 16-byte POD
    `std::__1::vector<T>::__insert_with_size` under `CxxAbiIface`.
    Unchanged on the in-place path; deducts `mallocPhysCost (16 * newCap)` and
    (when `cap ≠ 0`) refunds `freePhysRefund (16 * cap)` on reallocation. -/
@[expose] def vecPod16InsertCxxAbiPhysOut (len cap n physAvail : Nat) : Nat :=
  if len + n ≤ cap then physAvail
  else
    let newBytes := 16 * vecPod16RecommendCap len cap n
    let afterNew := physAvail - Pure.mallocPhysCost newBytes
    if cap = 0 then afterNew else afterNew + Pure.freePhysRefund (16 * cap)

/-- Remaining VA-slot budget after 16-byte POD
    `std::__1::vector<T>::__insert_with_size` under `CxxAbiIface`.
    Unchanged on the in-place path; deducts `mallocSlotsCost (16 * newCap)` on reallocation. -/
@[expose] def vecPod16InsertCxxAbiSlotsOut (len cap n slotsAvail : Nat) : Nat :=
  if len + n ≤ cap then slotsAvail
  else slotsAvail - Pure.mallocSlotsCost (16 * vecPod16RecommendCap len cap n)

/-- Allocation budget precondition for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` under `CxxAbiIface`
    (vacuously true when `len + n ≤ cap`). -/
@[expose] def VecPod16InsertCxxAbiFits (len cap n physAvail slotsAvail : Nat) : Prop :=
  cap < len + n →
    let newBytes := 16 * vecPod16RecommendCap len cap n
    newBytes ≤ Pure.MAX_MALLOC_REQ ∧
    Pure.mallocPhysCost newBytes ≤ physAvail ∧
    Pure.mallocSlotsCost newBytes ≤ slotsAvail

/-- `CxxAbiIface`-specialized `CallSpec` exposing the exact post-insert capacity
    `vecPod16InsertCap xs.length cap ys.length` and buffer pointer `newBuf`. -/
@[expose] def vecPod16InsertWithSizeCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  vecPod16InsertWithSizeCallSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (vecPod16InsertCxxAbiPhysOut xs.length cap ys.length physAvail)
              (vecPod16InsertCxxAbiSlotsOut xs.length cap ys.length slotsAvail))
    bufPtr cap posIdx xs dqSrc ys
    (96 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)

/-- `CxxAbiIface`-specialized `AbiSpec` corresponding to `vecPod16InsertWithSizeCxxAbiCallSpec`. -/
@[expose] def vecPod16InsertWithSizeCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (vecPod16InsertWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap posIdx xs
    dqSrc ys physAvail slotsAvail).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` packing the post-insert vector directly into
    `CxxVecAt cxx.Block 16 elemRep vecPtr (xs.take posIdx ++ ys ++ xs.drop posIdx)`. -/
@[expose] def vecPod16InsertWithSizeCxxAbiVecAtCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  .fn5 (stackNeed := 96 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    (pre := fun vecPtr posPtr firstPtr lastPtr nBV =>
      ⌜posIdx ≤ xs.length ∧
        posPtr = bufPtr + BitVec.ofNat 64 (16 * posIdx) ∧
        lastPtr = firstPtr + BitVec.ofNat 64 (16 * ys.length) ∧
        nBV = BitVec.ofNat 64 ys.length ∧
        firstPtr.toNat + 16 * ys.length ≤ 2 ^ 64 ∧
        xs.length + ys.length < 2 ^ 60⌝ ∗
      CxxVecAtPtr cxx.Block 16 elemRep vecPtr cap bufPtr xs ∗
      ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
      cxx.Heap physAvail slotsAvail)
    (post := fun vecPtr _ firstPtr _ _ _ =>
      CxxVecAt cxx.Block 16 elemRep vecPtr (xs.take posIdx ++ ys ++ xs.drop posIdx) ∗
      ptsTo firstPtr dqSrc (ys.flatMap elemBytes) ∗
      cxx.Heap (vecPod16InsertCxxAbiPhysOut xs.length cap ys.length physAvail)
               (vecPod16InsertCxxAbiSlotsOut xs.length cap ys.length slotsAvail))

/-- `CxxAbiIface`-specialized `AbiSpec` corresponding to
    `vecPod16InsertWithSizeCxxAbiVecAtCallSpec`. -/
@[expose] def vecPod16InsertWithSizeCxxAbiVecAtSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (vecPod16InsertWithSizeCxxAbiVecAtCallSpec cxx elemRep elemBytes bufPtr cap posIdx xs
    dqSrc ys physAvail slotsAvail).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for `pos = end()` append over `CxxElemsAt`. -/
@[expose] def vecPod16InsertEndCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  vecPod16InsertEndCallSpec elemRep cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (vecPod16InsertCxxAbiPhysOut xs.length cap ys.length physAvail)
              (vecPod16InsertCxxAbiSlotsOut xs.length cap ys.length slotsAvail))
    bufPtr cap xs ys
    (96 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)

/-- `CxxAbiIface`-specialized `AbiSpec` corresponding to `vecPod16InsertEndCxxAbiCallSpec`. -/
@[expose] def vecPod16InsertEndCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (vecPod16InsertEndCxxAbiCallSpec cxx elemRep bufPtr cap xs ys physAvail slotsAvail).toAbiSpec

end -- public section

private theorem userVaLimit_lt_2_63_pod16 : USER_VA_LIMIT < 2 ^ 63 := by
  decide

private theorem maxMallocReq_lt_2_64_pod16 : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  decide

private theorem cxxAbi_vecPod16InsertNew_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {reqBytes physAvail slotsAvail : Nat}
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Pure.MAX_MALLOC_REQ)
    (hPhys : Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Pure.mallocPhysCost reqBytes)
                  (slotsAvail - Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hBase := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  rw [AbiCallOk.def_iff] at hBase ⊢
  intro rb capS hsp hcap
  dsimp only [vecPod16NewSpec]
  refine Reaches.mono_pre sep_pull_pure3 ?_
  refine Reaches.pure_left fun hX0 => ?_
  have hReqLt64 : reqBytes < 2 ^ 64 := Nat.lt_of_le_of_lt hMax maxMallocReq_lt_2_64_pod16
  have hMaxReq : max rb.x0.toNat 1 = reqBytes := by
    rw [hX0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReqLt64]
    exact Nat.max_eq_left hPos
  have hRun := hBase rb capS hsp hcap
  dsimp only [cxxNewNonOomSpec] at hRun
  rw [hMaxReq] at hRun
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hRun)
  · refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp capS ∗ cxx.Heap physAvail slotsAvail) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ Entails.rfl
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    have h63 : rb'.x0.toNat + reqBytes < 2 ^ 63 :=
      Nat.lt_of_le_of_lt hva userVaLimit_lt_2_63_pod16
    exact pure_sepConj_intro_left ⟨hne, h63⟩ Entails.rfl

private theorem cxxAbi_vecPod16InsertDelete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (ptr : BitVec 64) (oldBytes physAfter slotsAfter : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec
        (cxx.Heap physAfter slotsAfter)
        (cxx.Heap (physAfter + Pure.freePhysRefund oldBytes) slotsAfter)
        cxx.Block ptr oldBytes cxx.deleteStackNeed) := by
  have hBase := AbiCallOk.mono_ctx hCxx
    (cxx.delete_sized_block_ok ptr oldBytes physAfter slotsAfter)
  rw [AbiCallOk.def_iff] at hBase ⊢
  intro rb capS hsp hcap
  dsimp only [vecPod16DeleteSpec]
  refine Reaches.mono_pre sep_pull_pure3 ?_
  refine Reaches.pure_left fun ⟨hx0, _, hne⟩ => ?_
  have hRun := hBase rb capS hsp hcap
  dsimp only [freeBlockBudgetSpec] at hRun
  refine Reaches.mono_pre ?_ hRun
  refine Entails.trans (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp capS ∗
    (ptsToUninit ptr oldBytes ∗ cxx.Block ptr oldBytes ∗ cxx.Heap physAfter slotsAfter)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  exact pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl

public section

/-- `CxxAbiIface`-specialized `FnSpecAt` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` using live veneers. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) := by
  let newBytes := 16 * vecPod16RecommendCap xs.length cap ys.length
  let physMid := physAvail - Pure.mallocPhysCost newBytes
  let slotsMid := slotsAvail - Pure.mallocSlotsCost newBytes
  exact libcxx_vecPod16_insert_with_size_liveVeneers_fnSpecAt elemRep elemBytes hElemLen
    hElemTo hElemFrom hMatch cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (vecPod16InsertCxxAbiPhysOut xs.length cap ys.length physAvail)
              (vecPod16InsertCxxAbiSlotsOut xs.length cap ys.length slotsAvail))
    bufPtr cap posIdx xs dqSrc ys cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen
    (fun hLe => by
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hLe, ↓reduceIte]
      exact Entails.rfl)
    (fun hGrow hCap0 => by
      subst hCap0
      have hNotLe : ¬(xs.length + ys.length ≤ 0) := by omega
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hNotLe, ↓reduceIte]
      exact Entails.rfl)
    (fun hGrow => by
      obtain ⟨hMax, hPhys, hSlots⟩ := hFits hGrow
      have hNewBytesPos : 1 ≤ newBytes := by
        dsimp only [newBytes, vecPod16RecommendCap]
        split
        · have : 1 ≤ Nat.max (xs.length + ys.length) (2 * cap) :=
            Nat.le_trans (by omega) (Nat.le_max_left _ _)
          omega
        · omega
      exact cxxAbi_vecPod16InsertNew_ok cxx hCxx hNewBytesPos hMax hPhys hSlots)
    hMemmoveUninit hMemmoveInBuf hMemcpy
    (fun hGrow hCap0 => by
      have hNotLe : ¬(xs.length + ys.length ≤ cap) := by omega
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hNotLe, hCap0,
        ↓reduceIte]
      exact cxxAbi_vecPod16InsertDelete_ok cxx hCxx bufPtr (16 * cap) physMid slotsMid)

/-- `CxxAbiIface`-specialized `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` using live veneers. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertWithSizeCxxAbiSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes hElemLen
      hElemTo hElemFrom hMatch bufPtr cap posIdx xs dqSrc ys physAvail slotsAvail
      hCode hVen hCxx hFits hMemmoveUninit hMemmoveInBuf hMemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` taking full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertWithSizeCxxAbiCallSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) :=
  libcxx_vecPod16_insert_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes hElemLen
    hElemTo hElemFrom hMatch bufPtr cap posIdx xs dqSrc ys physAvail slotsAvail
    hCode (Entails.trans hVen vecPod16InsertLiveVeneersLoaded_of_atomVeneersLoaded)
    hCxx hFits hMemmoveUninit hMemmoveInBuf hMemcpy

/-- `CxxAbiIface`-specialized `AbiCallOk` theorem for 16-byte POD
    `std::__1::vector<T>::__insert_with_size` taking full `AtomVeneersLoaded`. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertWithSizeCxxAbiSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_cxxAbi_fnSpecAt cxx elemRep elemBytes hElemLen
      hElemTo hElemFrom hMatch bufPtr cap posIdx xs dqSrc ys physAvail slotsAvail
      hCode hVen hCxx hFits hMemmoveUninit hMemmoveInBuf hMemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` theorem packing the post-insert vector directly into
    `CxxVecAt`, using live veneers. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_vecAt_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertWithSizeCxxAbiVecAtCallSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) := by
  have hBase := libcxx_vecPod16_insert_with_size_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes
    hElemLen hElemTo hElemFrom hMatch bufPtr cap posIdx xs dqSrc ys physAvail slotsAvail
    hCode hVen hCxx hFits hMemmoveUninit hMemmoveInBuf hMemcpy
  refine Entails.trans hBase (fnSpecAt_mono (fun _ => Entails.rfl) (fun args rets => ?_)
    (Nat.le_refl _) rfl rfl rfl)
  dsimp only [vecPod16InsertWithSizeCxxAbiCallSpec, vecPod16InsertWithSizeCallSpec,
    vecPod16InsertWithSizeCxxAbiVecAtCallSpec, CallSpec.fn5]
  refine sepExists_elim fun newBuf => pure_sepConj_elim_left fun _ => ?_
  refine sepConj_mono ?_ Entails.rfl
  unfold CxxVecAt
  refine Entails.trans ?_
    (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr cxx.Block 16 elemRep (CallSpec.a64 args 0) c b
      (xs.take posIdx ++ ys ++ xs.drop posIdx)) (vecPod16InsertCap xs.length cap ys.length))
  exact sepExists_intro (fun b => CxxVecAtPtr cxx.Block 16 elemRep (CallSpec.a64 args 0)
    (vecPod16InsertCap xs.length cap ys.length) b (xs.take posIdx ++ ys ++ xs.drop posIdx)) newBuf

/-- `CxxAbiIface`-specialized `AbiCallOk` theorem packing the post-insert vector into `CxxVecAt`,
    using live veneers. -/
theorem libcxx_vecPod16_insert_with_size_cxxAbi_vecAt_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap posIdx : Nat) (xs : List α)
    (dqSrc : Dfrac) (ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemmoveInBuf : posIdx < xs.length →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (vecPod16MemmoveInBufSpec base bufBs dstOff srcOff))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertWithSizeCxxAbiVecAtSpec cxx elemRep elemBytes bufPtr cap posIdx xs
        dqSrc ys physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_with_size_cxxAbi_vecAt_liveVeneers_fnSpecAt cxx elemRep elemBytes
      hElemLen hElemTo hElemFrom hMatch bufPtr cap posIdx xs dqSrc ys physAvail slotsAvail
      hCode hVen hCxx hFits hMemmoveUninit hMemmoveInBuf hMemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` theorem for `pos = end()` append over `CxxElemsAt`,
    using live veneers. -/
theorem libcxx_vecPod16_insert_end_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16InsertEndCxxAbiCallSpec cxx elemRep bufPtr cap xs ys physAvail slotsAvail) := by
  let newBytes := 16 * vecPod16RecommendCap xs.length cap ys.length
  let physMid := physAvail - Pure.mallocPhysCost newBytes
  let slotsMid := slotsAvail - Pure.mallocSlotsCost newBytes
  exact libcxx_vecPod16_insert_end_liveVeneers_fnSpecAt elemRep elemBytes hElemLen
    hElemTo hElemFrom hMatch cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (vecPod16InsertCxxAbiPhysOut xs.length cap ys.length physAvail)
              (vecPod16InsertCxxAbiSlotsOut xs.length cap ys.length slotsAvail))
    bufPtr cap xs ys cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen
    (fun hLe => by
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hLe, ↓reduceIte]
      exact Entails.rfl)
    (fun hGrow hCap0 => by
      subst hCap0
      have hNotLe : ¬(xs.length + ys.length ≤ 0) := by omega
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hNotLe, ↓reduceIte]
      exact Entails.rfl)
    (fun hGrow => by
      obtain ⟨hMax, hPhys, hSlots⟩ := hFits hGrow
      have hNewBytesPos : 1 ≤ newBytes := by
        dsimp only [newBytes, vecPod16RecommendCap]
        split
        · have : 1 ≤ Nat.max (xs.length + ys.length) (2 * cap) :=
            Nat.le_trans (by omega) (Nat.le_max_left _ _)
          omega
        · omega
      exact cxxAbi_vecPod16InsertNew_ok cxx hCxx hNewBytesPos hMax hPhys hSlots)
    hMemmoveUninit hMemcpy
    (fun hGrow hCap0 => by
      have hNotLe : ¬(xs.length + ys.length ≤ cap) := by omega
      simp only [vecPod16InsertCxxAbiPhysOut, vecPod16InsertCxxAbiSlotsOut, hNotLe, hCap0,
        ↓reduceIte]
      exact cxxAbi_vecPod16InsertDelete_ok cxx hCxx bufPtr (16 * cap) physMid slotsMid)

/-- `CxxAbiIface`-specialized `AbiCallOk` theorem for `pos = end()` append over `CxxElemsAt`,
    using live veneers. -/
theorem libcxx_vecPod16_insert_end_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl)
    {real : CodeAtom} {throwLenSym throwBadArraySym : String} {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true)
    (bufPtr : BitVec 64) (cap : Nat) (xs ys : List α) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecPod16InsertLiveVeneersLoaded real pl)
    (hCxx : ctx ⊢ cxx.Ctx)
    (hFits : VecPod16InsertCxxAbiFits xs.length cap ys.length physAvail slotsAvail)
    (hMemmoveUninit : ∀ (dq : Dfrac) (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq mSrcBs))
    (hMemcpy : ∀ (mSrcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full mSrcBs)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16InsertEndCxxAbiSpec cxx elemRep bufPtr cap xs ys physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt
    (libcxx_vecPod16_insert_end_cxxAbi_liveVeneers_fnSpecAt cxx elemRep elemBytes hElemLen
      hElemTo hElemFrom hMatch bufPtr cap xs ys physAvail slotsAvail
      hCode hVen hCxx hFits hMemmoveUninit hMemcpy)

end -- public section

end VerifiedLibraries.Libcxx.Vector
