/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Defs

import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap512x4096Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap256x4096Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap170x4080Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap128x4096Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap102x4080Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap85x4080Decomp
import VerifiedLibraries.Libcxx.Generated.DequeAddBackCap64x4096Decomp

/-!
# Parametric ProofLib V5 Machine-Code Proof for `std::__1::deque<T>::__add_back_capacity()`

Verifies LLVM 22 `libc++` `std::__1::deque<T>::__add_back_capacity()` with a **single parametric
ProofLib V5 Tier-0 (`MidProg`) proof** (`deque_add_back_capacity_of_lower`) over arbitrary
`(elemSize, dequeBlockCap elemSize, dequeBlockBytes elemSize)` and instantiates it across all 7
canonical element sizes (`8B`/`512×4096`, `16B`/`256×4096`, `24B`/`170×4080`, `32B`/`128×4096`,
`40B`/`102×4080`, `48B`/`85×4080`, `64B`/`64×4096`), plus a unified standard-size dispatch theorem
and a `CxxAbiIface` specialization.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure VerifiedLibraries.CxxAbi
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap512x4096Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap256x4096Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap170x4080Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap128x4096Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap102x4080Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap85x4080Decomp
open VerifiedLibraries.Libcxx.Generated.DequeAddBackCap64x4096Decomp

/-! ## 1. Parametric L2 Template Patching & Block-Entry Helpers -/

private def patchAddBackCapOp (blockCap blockBytes : Nat) : Op → Op
  | .pure (.const .w64 v) [] =>
      if v == 512#64 then .pure (.const .w64 (BitVec.ofNat 64 blockCap)) []
      else if v == 4096#64 then .pure (.const .w64 (BitVec.ofNat 64 blockBytes)) []
      else .pure (.const .w64 v) []
  | .pure (.const .w32 v) [] =>
      if v == 4096#32 then .pure (.const .w32 (BitVec.ofNat 32 blockBytes)) []
      else .pure (.const .w32 v) []
  | op => op

private def patchAddBackCapBlock (blockCap blockBytes : Nat) (blk : V4Block) : V4Block :=
  { blk with ops := blk.ops.map (patchAddBackCapOp blockCap blockBytes) }

/-- Immediate-parametric L2 `V4Fn` for `std::__1::deque<T>::__add_back_capacity()` obtained by
    substituting the three per-element-size immediates (`512 ↦ blockCap`, `4096 ↦ blockBytes`) in
    the generated `512×4096` L2 IR. -/
public def patchDequeAddBackCapL2 (blockCap blockBytes : Nat) : V4Fn :=
  { cc := dequeAddBackCap512x4096_l1.cc
    entry := dequeAddBackCap512x4096_l1.entry
    allocas := dequeAddBackCap512x4096_l1.allocas
    blocks := dequeAddBackCap512x4096_l2.blocks.map (patchAddBackCapBlock blockCap blockBytes) }

/-- Minimal stack-slot predicate required by the parametric `MidProg` proof of
    `__add_back_capacity`: the 32-byte local `__buf` slot `ab 0` is non-null and 8-byte aligned. -/
public abbrev addBackCapAbPred (ab : AllocaId → BitVec 64) : Prop :=
  ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0

/-- Canonical symbol-address mapping for `deque_add_back_capacity_of_lower`. -/
public def dequeAddBackCapSymAddr (entryAddr ebLvalAddr ebRvalAddr efLvalAddr efRvalAddr
    newAddr delAddr : BitVec 64) : SymId → BitVec 64
  | 0 => ebLvalAddr
  | 1 => newAddr
  | 2 => ebRvalAddr
  | 3 => efLvalAddr
  | 4 => delAddr
  | 5 => efRvalAddr
  | _ => entryAddr

/-- Callee stack-need table for `deque_add_back_capacity_of_lower`. -/
public def dequeAddBackCapStackOf (memmoveStack newStack delStack : Nat) : SymId → Nat
  | 0 => 80 + memmoveStack
  | 1 => newStack
  | 2 => 80
  | 3 => 80
  | 4 => delStack
  | 5 => 80
  | _ => 112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack)

/-- Canonical calling-convention table shared by all `__add_back_capacity` instantiations. -/
public def dequeAddBackCapCcTable : CallConvTable Arm64Loc :=
  dequeAddBackCap512x4096_ccTable

private theorem l2_eq_512x4096 : dequeAddBackCap512x4096_l2 = patchDequeAddBackCapL2 512 4096 := by decide
private theorem l2_eq_256x4096 : dequeAddBackCap256x4096_l2 = patchDequeAddBackCapL2 256 4096 := by decide
private theorem l2_eq_170x4080 : dequeAddBackCap170x4080_l2 = patchDequeAddBackCapL2 170 4080 := by decide
private theorem l2_eq_128x4096 : dequeAddBackCap128x4096_l2 = patchDequeAddBackCapL2 128 4096 := by decide
private theorem l2_eq_102x4080 : dequeAddBackCap102x4080_l2 = patchDequeAddBackCapL2 102 4080 := by decide
private theorem l2_eq_85x4080 : dequeAddBackCap85x4080_l2 = patchDequeAddBackCapL2 85 4080 := by decide
private theorem l2_eq_64x4096 : dequeAddBackCap64x4096_l2 = patchDequeAddBackCapL2 64 4096 := by decide

private theorem hints_eq_256x4096 : dequeAddBackCap256x4096_hints = dequeAddBackCap512x4096_hints := by decide
private theorem hints_eq_170x4080 : dequeAddBackCap170x4080_hints = dequeAddBackCap512x4096_hints := by decide
private theorem hints_eq_128x4096 : dequeAddBackCap128x4096_hints = dequeAddBackCap512x4096_hints := by decide
private theorem hints_eq_102x4080 : dequeAddBackCap102x4080_hints = dequeAddBackCap512x4096_hints := by decide
private theorem hints_eq_85x4080 : dequeAddBackCap85x4080_hints = dequeAddBackCap512x4096_hints := by decide
private theorem hints_eq_64x4096 : dequeAddBackCap64x4096_hints = dequeAddBackCap512x4096_hints := by decide

private theorem ccTable_eq_256x4096 : dequeAddBackCap256x4096_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap256x4096_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap256x4096_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]
private theorem ccTable_eq_170x4080 : dequeAddBackCap170x4080_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap170x4080_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap170x4080_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]
private theorem ccTable_eq_128x4096 : dequeAddBackCap128x4096_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap128x4096_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap128x4096_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]
private theorem ccTable_eq_102x4080 : dequeAddBackCap102x4080_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap102x4080_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap102x4080_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]
private theorem ccTable_eq_85x4080 : dequeAddBackCap85x4080_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap85x4080_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap85x4080_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]
private theorem ccTable_eq_64x4096 : dequeAddBackCap64x4096_ccTable = dequeAddBackCap512x4096_ccTable := by
  unfold dequeAddBackCap64x4096_ccTable dequeAddBackCap512x4096_ccTable
  have h : dequeAddBackCap64x4096_ccEntries = dequeAddBackCap512x4096_ccEntries := by decide
  rw [h]

private theorem addBackCap_cc0 :
    dequeAddBackCapCcTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
private theorem addBackCap_cc1 :
    dequeAddBackCapCcTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem addBackCap_cc2 :
    dequeAddBackCapCcTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem addBackCap_cc_eq :
    dequeAddBackCap512x4096_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem addBackCapAbPred_of_layoutMin {maxCalleeStack : Nat} (hpos : 0 < maxCalleeStack)
    (hle : 112 + maxCalleeStack ≤ 0xfffffffffffffff0) {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayoutMin (112 + maxCalleeStack) 112
      dequeAddBackCap512x4096_hints.chunks ab) :
    addBackCapAbPred ab := by
  have hOff : frameChunkAllocaOff 112 dequeAddBackCap512x4096_hints.chunks 0 = -112 := by decide
  refine ⟨hLay.ab_ne_zero hOff (by omega) hle, ?_⟩
  rcases hLay with ⟨sp0, hMod, hMin, rfl⟩
  have hSp : 112 + maxCalleeStack ≤ sp0.toNat := hMin hle
  have hVal : frameChunksAb sp0 112 dequeAddBackCap512x4096_hints.chunks 0 = sp0 - 112#64 := by
    unfold frameChunksAb
    change sp0 + L1.intToBv64 (frameChunkAllocaOff 112 dequeAddBackCap512x4096_hints.chunks 0) =
      sp0 - 112#64
    rw [hOff]
    have hNeg : L1.intToBv64 (-112) = -112#64 := by decide
    rw [hNeg, ← BitVec.sub_eq_add_neg]
  rw [hVal, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

private theorem patchDequeAddBackCapL2_getElem? (bc bb k : Nat) (b : V4Block)
    (h : dequeAddBackCap512x4096_l2.blocks[k]? = some b) :
    (patchDequeAddBackCapL2 bc bb).blocks[k]? = some (patchAddBackCapBlock bc bb b) := by
  simp [patchDequeAddBackCapL2, h]

private theorem patchDequeAddBackCapL2_entry_getElem? (bc bb : Nat) (b : V4Block)
    (h : dequeAddBackCap512x4096_l2.blocks[dequeAddBackCap512x4096_l2.entry]? = some b) :
    (patchDequeAddBackCapL2 bc bb).blocks[(patchDequeAddBackCapL2 bc bb).entry]? =
      some (patchAddBackCapBlock bc bb b) :=
  patchDequeAddBackCapL2_getElem? bc bb _ b h

private theorem patch_enter_blk {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bc bb : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {b : V4Block} {Pre : SepProp}
    (hBlk : dequeAddBackCap512x4096_l2.blocks[blkId]? = some b)
    (hNext : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (patchAddBackCapBlock bc bb b).ops args.reverse
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          (patchDequeAddBackCapL2 bc bb) ab post tailPost onExit)
        post tailPost (patchAddBackCapBlock bc bb b).term env')) :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      (patchDequeAddBackCapL2 bc bb) ab post tailPost onExit blkId args :=
  wpBlockTerm_enter_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (patchDequeAddBackCapL2_getElem? bc bb blkId b hBlk) rfl hNext

private theorem patch_enter_fn {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bc bb : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {args : List Val} {b : V4Block} {Pre : SepProp}
    (hBlk : dequeAddBackCap512x4096_l2.blocks[dequeAddBackCap512x4096_l2.entry]? = some b)
    (hNext : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (patchAddBackCapBlock bc bb b).ops args.reverse
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext
        (patchDequeAddBackCapL2 bc bb).entry
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          (patchDequeAddBackCapL2 bc bb) ab post tailPost onExit)
        post tailPost (patchAddBackCapBlock bc bb b).term env')) :
    Pre ⊢ wpFnTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      (patchDequeAddBackCapL2 bc bb) ab post tailPost onExit args :=
  wpFnTerm_enter_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (patchDequeAddBackCapL2_entry_getElem? bc bb b hBlk) rfl hNext

local macro "patch_enter_fn!" : tactic =>
  `(tactic| (
    apply patch_enter_fn
    · v4_reduce_l2_block
    dsimp only [patchAddBackCapBlock, patchAddBackCapOp, List.map, List.reverse, List.reverseAux]
    try simp only [BEq.beq, instBEqOfDecidableEq, BitVec.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]))

local macro "patch_enter_blk!" : tactic =>
  `(tactic| (
    apply patch_enter_blk
    · v4_reduce_l2_block
    dsimp only [patchAddBackCapBlock, patchAddBackCapOp, List.map, List.reverse, List.reverseAux]
    try simp only [BEq.beq, instBEqOfDecidableEq, BitVec.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]))

/-! ## 2. Pure Bit-Vector, Separation-Logic, & Callee-Spec Helpers -/

private theorem bv64_sub_ofNat_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

private theorem bv64_ptr_add_8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (8 * k)) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_ptr_sub_8 (base : BitVec 64) {k : Nat} (hk : 0 < k) :
    (base + BitVec.ofNat 64 (8 * k)) - 8#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have h1 := bv64_ptr_add_8 base (k - 1)
  rw [Nat.sub_add_cancel hk] at h1; rw [← h1]; bv_omega

private theorem bv64_ptr_diff (base : BitVec 64) {a b : Nat} (hle : a ≤ b) :
    (base + BitVec.ofNat 64 (8 * b)) - (base + BitVec.ofNat 64 (8 * a)) =
      BitVec.ofNat 64 (8 * (b - a)) := by
  have h : base + BitVec.ofNat 64 (8 * b) =
      (base + BitVec.ofNat 64 (8 * a)) + BitVec.ofNat 64 (8 * (b - a)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h]; bv_omega

private theorem bv64_grow_asr2 {mapCap : Nat} (hCap : mapCap < 2 ^ 59) :
    BitVec.sshiftRight (BitVec.ofNat 64 (8 * mapCap)) 2 = BitVec.ofNat 64 (2 * mapCap) := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (BitVec.ofNat 64 (8 * mapCap)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega

private theorem bv64_grow_lsr61 {mapCap : Nat} (hCap : mapCap < 2 ^ 59) :
    BitVec.ofNat 64 (splitBufGrowCap mapCap) >>> 61 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, splitBufGrowCap]; split <;> omega

private theorem bv64_grow_lsl3 {mapCap : Nat} :
    BitVec.ofNat 64 (splitBufGrowCap mapCap) <<< 3 = BitVec.ofNat 64 (8 * splitBufGrowCap mapCap) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, splitBufGrowCap]; split <;> omega

private theorem list_cons_drop_pred {α : Type} :
    ∀ (xs : List α) {k : Nat} (hk : 0 < k) (hle : k ≤ xs.length),
      xs[k - 1]'(by omega) :: xs.drop k = xs.drop (k - 1)
  | [], _, _, hle => by simp at hle; omega
  | _ :: _, 1, _, _ => by simp
  | _ :: _, _ + 2, _, _ => by simp

private theorem bv64_add_ofNat_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := by bv_omega

private theorem entails_exists {α : Type} {P : SepProp} {Φ : α → SepProp} (x : α)
    (h : P ⊢ Φ x) : P ⊢ ∃ₛ y, Φ y :=
  Entails.trans h (sepExists_intro Φ x)

private theorem elim_bupd_left {P R Q : SepProp}
    [hE : @AtomSep.IPM.ElimBupd SepProp AtomSep.IPM.instIpmLogicAtomSep Q]
    (h : (P ∗ R) ⊢ Q) : ((|==> P) ∗ R) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r P R) (Entails.trans (bupd_mono h) hE.elim_bupd)

private theorem ptsTo_encodeLE_w64 (p v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem cxxSplitBufferAt_pack {block : BitVec 64 → Nat → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hWf : ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full mapFirst ∗
      ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
      ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
      ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks) ⊢
      CxxSplitBufferAt block ptr mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferAt; exact pure_sepConj_intro_left hWf (by sep_perm)

private theorem cxxSplitBufferAt_unpack {block : BitVec 64 → Nat → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)} :
    CxxSplitBufferAt block ptr mapFirst mapCap frontSpare blocks ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr .full mapFirst ∗
      ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
      ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
      ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferAt; exact Entails.rfl

private theorem cxxSplitBufferAt_pack_pop_front {block : BitVec 64 → Nat → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare : Nat} {b0 : BitVec 64} {rest : List (BitVec 64)}
    (hWf : ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full mapFirst ∗
      ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + 1))) ∗
      ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + 1 + rest.length))) ∗
      ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (b0 :: rest)) ⊢
      |==> CxxSplitBufferAt block ptr mapFirst mapCap (frontSpare + 1) rest := by
  ipm enter as [hF, hB, hE, hEc, hP]
  ipm update hP' consuming hP by cxxSplitBufferPtrsAt_pop_front_block
  ipm exit
  refine Entails.trans ?_ (Entails.trans (cxxSplitBufferAt_pack hWf) (bupd_intro _))
  rw [pers_emp, emp_sepConj]; sep_perm

private theorem pack_deque_append_block {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPost : SepProp}
    {deqPtr mapFirst bNew : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α}
    (hBnd : deqPtr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64)
    (hPos : 0 < elemSize) (hXsLen : xs.length < 2 ^ 64)
    (hNewBnd : bNew.toNat + dequeBlockBytes elemSize ≤ 2 ^ 64)
    (hWf' : DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare (blocks ++ [bNew]).length
      startIdx xs.length) :
    (CxxSplitBufferAt block deqPtr mapFirst mapCap frontSpare (blocks ++ [bNew]) ∗
      ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
      ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
      ptsToUninit bNew (dequeBlockBytes elemSize) ∗
      block bNew (dequeBlockBytes elemSize) ∗
      allocPost) ⊢
      CxxDequeAtRaw block elemSize elemRep deqPtr mapFirst mapCap frontSpare startIdx
        (blocks ++ [bNew]) xs ∗ allocPost := by
  have hNewSlot : (block bNew (dequeBlockBytes elemSize) ∗
      ptsToUninit bNew (dequeBlockBytes elemSize)) ⊢
      CxxDequeBlockSlotAt block elemSize elemRep bNew 0 ([] : List α) :=
    cxxDequeBlockSlotAt_empty_intro hPos (Nat.zero_le _) hNewBnd
  have hAppBlks : (CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
      CxxDequeBlockSlotAt block elemSize elemRep bNew 0 ([] : List α)) ⊢
      CxxDequeBlocksAt block elemSize elemRep startIdx (blocks ++ [bNew]) xs :=
    cxxDequeBlocksAt_append_empty startIdx blocks xs
  ipm enter as [hSb, hSt, hSz, hBlks, hUn, hBlk, hAlloc]
  ipm have hSlot consuming [hBlk, hUn] by hNewSlot
  ipm have hBlks' consuming [hBlks, hSlot] by hAppBlks
  ipm have hDeq consuming [hSb, hSt, hSz, hBlks'] by
    cxxDequeAtRaw_of_split_map hBnd hPos hXsLen hWf'
  ipm exit; rw [pers_emp, emp_sepConj]; sep_perm

private theorem fn2_void_v4Spec_eq (ccId sn : Nat)
    (preFn postFn : BitVec 64 → BitVec 64 → SepProp) :
    mkV4GprSpec ccId 2 0
      (fun | [a0, a1] => preFn a0 a1 | _ => ⌜False⌝)
      (fun args _ => match args with | [a0, a1] => postFn a0 a1 | _ => ⌜False⌝) =
      V4CallSpec.ofCallSpecExact ccId 2 0 (CallSpec.fn2_void sn .sysv preFn postFn) := by
  unfold V4CallSpec.ofCallSpecExact CallSpec.fn2_void mkV4GprSpec
  congr 1
  · funext args
    cases args with
    | nil => rfl
    | cons a0 tl =>
      cases a0 <;> try rfl
      rename_i w0 v0; cases w0 <;> try rfl
      cases tl with
      | nil => rfl
      | cons a1 tl2 =>
        cases a1 <;> try rfl
        rename_i w1 v1; cases w1 <;> try rfl
        cases tl2 <;> simp [matchGprList, CallSpec.a64, CallSpec.listGetD]
  · funext args rets
    cases args with
    | nil => simp [matchGprList]
    | cons a0 tl =>
      cases a0 <;> try simp [matchGprList]
      rename_i w0 v0; cases w0 <;> try simp [matchGprList]
      cases tl with
      | nil => simp [matchGprList]
      | cons a1 tl2 =>
        cases a1 <;> try simp [matchGprList]
        rename_i w1 v1; cases w1 <;> try simp [matchGprList]
        cases tl2 with
        | cons _ _ => simp [matchGprList]
        | nil => cases rets <;> simp [matchGprList, CallSpec.a64, CallSpec.listGetD]

private def dequeNewV4Spec (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun | [a0] => ⌜a0 = BitVec.ofNat 64 sz⌝ ∗ allocPre | _ => ⌜False⌝)
    (fun _ rets => match rets with
      | [r0] => ⌜r0 ≠ 0#64 ∧ r0.toNat + sz ≤ 2 ^ 64⌝ ∗ ptsToUninit r0 sz ∗ block r0 sz ∗ allocPost
      | _ => ⌜False⌝)

private def dequeDeleteSizedV4Spec (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (ptr : BitVec 64) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun | [a0, a1] => ⌜a0 = ptr ∧ a1 = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
             ptsToUninit ptr sz ∗ block ptr sz ∗ allocPre
         | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def ebFastV4Spec (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun | [sbPtr, valPtr] => ⌜frontSpare + blocks.length < mapCap⌝ ∗
             CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
             ptsToU64 valPtr dqVal newBlk
         | _ => ⌜False⌝)
    (fun args _ => match args with
      | [sbPtr, valPtr] =>
          CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare (blocks ++ [newBlk]) ∗
          ptsToU64 valPtr dqVal newBlk
      | _ => ⌜False⌝)

private def efFastV4Spec (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun | [sbPtr, valPtr] => ⌜0 < frontSpare⌝ ∗
             CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
             ptsToU64 valPtr dqVal newBlk
         | _ => ⌜False⌝)
    (fun args _ => match args with
      | [sbPtr, valPtr] =>
          CxxSplitBufferAt block sbPtr mapFirst mapCap (frontSpare - 1) (newBlk :: blocks) ∗
          ptsToU64 valPtr dqVal newBlk
      | _ => ⌜False⌝)

private def ebNoReallocV4Spec (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun | [sbPtr, valPtr] => ⌜blocks.length < mapCap ∧ mapCap < 2 ^ 59⌝ ∗
             CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
             ptsToU64 valPtr dqVal newBlk
         | _ => ⌜False⌝)
    (fun args _ => match args with
      | [sbPtr, valPtr] =>
          let frontSpare' := splitBufEmplaceBackNextFront mapCap frontSpare blocks.length
          ⌜frontSpare' + (blocks.length + 1) ≤ mapCap⌝ ∗
          CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare' (blocks ++ [newBlk]) ∗
          ptsToU64 valPtr dqVal newBlk
      | _ => ⌜False⌝)

private def addBackCapProg (blockCap blockBytes : Nat) : MidProg :=
  MidProg.add MidProg.empty 6
    { fn := patchDequeAddBackCapL2 blockCap blockBytes, cc := 0, abPred := addBackCapAbPred }

private abbrev addBackCapPost {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (elemRep : BitVec 64 → α → SepProp) (allocPost : SepProp)
    (deqPtr : BitVec 64) (mapCap numBlocks startIdx : Nat) (xs : List α)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
    (patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize)).allocas ab ∗
    matchGprList 0 rets fun _ =>
      ∃ₛ (mapFirst' : BitVec 64) (mapCap' frontSpare' startIdx' : Nat) (blocks' : List (BitVec 64)),
        ⌜startIdx' + xs.length < dequeBlockCap elemSize * blocks'.length ∧
          DequeLayoutWf (dequeBlockCap elemSize) mapCap' frontSpare' blocks'.length startIdx' xs.length ∧
          mapCap' = dequeAddBackCapNextMapCap (dequeBlockCap elemSize) mapCap numBlocks startIdx ∧
          blocks'.length = (if dequeBlockCap elemSize ≤ startIdx then numBlocks else numBlocks + 1) ∧
          startIdx' = (if dequeBlockCap elemSize ≤ startIdx then startIdx - dequeBlockCap elemSize else startIdx)⌝ ∗
        CxxDequeAtRaw block elemSize elemRep deqPtr mapFirst' mapCap' frontSpare' startIdx' blocks' xs ∗
        allocPost)

/-! ## 3. Four-Path Parametric V5 Tier-0 WP Proofs -/

private theorem wp_pathA {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {memmoveStack newStack delStack : Nat}
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hRot : dequeBlockCap elemSize ≤ startIdx) (hNoAlloc : allocPre ⊢ allocPost)
    (ext : Arm64EnvCtx) (deqPtr : BitVec 64)
    (hExtEbLval : ∀ (b0 : BitVec 64) (rest : List (BitVec 64)),
      blocks = b0 :: rest →
      ext.calls 0 1 (ebNoReallocV4Spec block mapFirst mapCap (frontSpare + 1) rest .full b0)) :
    (V4CallSpec.ofCallSpecExact 0 1 0
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)).pre [.int .w64 deqPtr] ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 [.int .w64 deqPtr]
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post [.int .w64 deqPtr]) := by
  simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, dequeAddBackCapSpec, CallSpec.fn1_void,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList, List.map]
  refine pure_sepConj_elim_left fun hCap => ?_
  refine Entails.trans (sepConj_mono_left _ cxxDequeAtRaw_split_map) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNe, hAl, hBnd, _, hXsLen, hWf⟩ => ?_
  have hBPos : 0 < dequeBlockCap elemSize := dequeBlockCap_pos hPos
  have hStartLt : startIdx < 2 * dequeBlockCap elemSize := hWf.startIdx_lt_two_mul
  have hNbPos : 0 < blocks.length := by
    by_cases h0 : blocks.length = 0
    · have hS0 := hWf.2.2.2.1 h0; omega
    · omega
  cases hBlocks : blocks with
  | nil => simp [hBlocks] at hNbPos
  | cons b0 rest =>
    rw [hBlocks] at hWf
    have hExt0 := hExtEbLval b0 rest hBlocks
    prog_inline; intro ab hAb
    prog_alloca_split (ab 0) into [8, 24]
    unfold CxxSplitBufferAt
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hSbWf => ?_
    patch_enter_fn!; prog_steps
    have hUlt : (BitVec.ofNat 64 startIdx).ult (BitVec.ofNat 64 (dequeBlockCap elemSize)) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    rw [hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hFocus := cxxSplitBufferPtrsAt_focus_block (block := block) (mapFirst := mapFirst)
      (mapCap := mapCap) (frontSpare := frontSpare) (blocks := b0 :: rest) (k := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hFocus
    ipm enter as [hF, hB, hE, hEc, hPtrs, hSt, hSz, hBlks, hAlloc, hAbBnd, hAb0, hAb8]
    ipm have [hB0, hClose] consuming hPtrs by hFocus
    ipm exit; rw [pers_emp, emp_sepConj]
    patch_enter_blk!; prog_steps_block; simp only [ptsTo_encodeLE_w64]
    have hSub : BitVec.ofNat 64 startIdx - BitVec.ofNat 64 (dequeBlockCap elemSize) =
        BitVec.ofNat 64 (startIdx - dequeBlockCap elemSize) := bv64_sub_ofNat_of_le hRot (by omega)
    have hBeg : (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) + 8#64 =
        mapFirst + BitVec.ofNat 64 (8 * (frontSpare + 1)) := bv64_ptr_add_8 mapFirst frontSpare
    have hEnd : frontSpare + (b0 :: rest).length = (frontSpare + 1) + rest.length := by
      simp only [List.length_cons]; omega
    have hPackPop : (ptsToU64 deqPtr .full mapFirst ∗
        ptsToU64 (deqPtr + 8#64) .full ((mapFirst + BitVec.ofNat 64 (8 * frontSpare)) + 8#64) ∗
        ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + (b0 :: rest).length))) ∗
        ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full b0 ∗
        (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full b0 -∗
          CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (b0 :: rest))) ⊢
        |==> CxxSplitBufferAt block deqPtr mapFirst mapCap (frontSpare + 1) rest := by
      rw [hBeg, hEnd]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepImp_mp_symm _ _))))) (cxxSplitBufferAt_pack_pop_front hSbWf)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left
        (ptsToU64 (ab 0) .full b0 ∗
          ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx - BitVec.ofNat 64 (dequeBlockCap elemSize)) ∗
          ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
          CxxDequeBlocksAt block elemSize elemRep startIdx (b0 :: rest) xs ∗
          allocPre ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 8#64) 24) hPackPop) ?_)
    patch_enter_blk!; prog_steps_block
    refine elim_bupd_left ?_
    prog_ext_call! hExt0 => _
    · exact ⟨by have := hWf.2.1; simp only [List.length_cons] at this; omega, hCap⟩
    prog_steps_block; prog_reclaim; dsimp only [matchGprList]
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hFs' => ?_
    let fs' := splitBufEmplaceBackNextFront mapCap (frontSpare + 1) rest.length
    have hRotWf := deque_rotate_front_block_wf hWf hRot (mapCap' := mapCap) (frontSpare' := fs')
      (by simp only [List.length_cons]; omega)
    have hWf' : DequeLayoutWf (dequeBlockCap elemSize) mapCap fs' (rest ++ [b0]).length
        (startIdx - dequeBlockCap elemSize) xs.length := by
      simpa [List.length_append, List.length_cons] using hRotWf.2.1
    have hBack' : (startIdx - dequeBlockCap elemSize) + xs.length <
        dequeBlockCap elemSize * (rest ++ [b0]).length := by
      simpa [List.length_append, List.length_cons] using hRotWf.2.2
    refine entails_exists mapFirst <| entails_exists mapCap <| entails_exists fs' <|
      entails_exists (startIdx - dequeBlockCap elemSize) <| entails_exists (rest ++ [b0]) ?_
    refine pure_sepConj_intro_left ⟨hBack', hWf', by simp [dequeAddBackCapNextMapCap, hRot],
      by simp [hRot], by simp [hRot]⟩ ?_
    rw [hSub]
    have hRotBlks : CxxDequeBlocksAt block elemSize elemRep startIdx (b0 :: rest) xs ⊢
        CxxDequeBlocksAt block elemSize elemRep (startIdx - dequeBlockCap elemSize) (rest ++ [b0]) xs :=
      cxxDequeBlocksAt_rotate_front_empty hRot
    ipm enter as [hSb, hSt, hSz, hBlks, hAlloc]
    ipm have hBlks' consuming hBlks by hRotBlks
    ipm have hDeq consuming [hSb, hSt, hSz, hBlks'] by cxxDequeAtRaw_of_split_map hBnd hPos hXsLen hWf'
    ipm have hAlloc' consuming hAlloc by hNoAlloc
    ipm exit; rw [pers_emp, emp_sepConj]; sep_perm

private theorem wp_pathB1 {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {memmoveStack newStack delStack : Nat}
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hNoRot : startIdx < dequeBlockCap elemSize) (hNoGrow : blocks.length < mapCap)
    (hBackSpare : frontSpare + blocks.length < mapCap)
    (ext : Arm64EnvCtx) (deqPtr : BitVec 64)
    (hExtNew : ext.calls 1 2 (dequeNewV4Spec block allocPre allocPost (dequeBlockBytes elemSize)))
    (hExtEbRval : ∀ bNew : BitVec 64,
      ext.calls 2 1 (ebFastV4Spec block mapFirst mapCap frontSpare blocks .full bNew)) :
    (V4CallSpec.ofCallSpecExact 0 1 0
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)).pre [.int .w64 deqPtr] ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 [.int .w64 deqPtr]
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post [.int .w64 deqPtr]) := by
  simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, dequeAddBackCapSpec, CallSpec.fn1_void,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList, List.map]
  refine pure_sepConj_elim_left fun hCap => ?_
  refine Entails.trans (sepConj_mono_left _ cxxDequeAtRaw_split_map) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNe, hAl, hBnd, _, hXsLen, hWf⟩ => ?_
  prog_inline; intro ab hAb
  prog_alloca_split (ab 0) into [8, 24]
  unfold CxxSplitBufferAt
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hSbWf => ?_
  patch_enter_fn!; prog_steps
  have hUlt1 : (BitVec.ofNat 64 startIdx).ult (BitVec.ofNat 64 (dequeBlockCap elemSize)) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  rw [hUlt1]; simp only [↓reduceIte]
  patch_enter_blk!; prog_steps
  have hDiff1 : (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) -
      (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) = BitVec.ofNat 64 (8 * blocks.length) := by
    simpa [Nat.add_sub_cancel_left] using
      bv64_ptr_diff mapFirst (a := frontSpare) (b := frontSpare + blocks.length) (by omega)
  have hDiff2 : (mapFirst + BitVec.ofNat 64 (8 * mapCap)) - mapFirst =
      BitVec.ofNat 64 (8 * mapCap) := by
    simpa [bv64_add_ofNat_zero] using bv64_ptr_diff mapFirst (a := 0) (b := mapCap) (by omega)
  rw [hDiff1, hDiff2]
  have hUle2 : (BitVec.ofNat 64 (8 * mapCap)).ule (BitVec.ofNat 64 (8 * blocks.length)) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  rw [hUle2]; simp only [Bool.false_eq_true, ↓reduceIte]
  patch_enter_blk!; prog_steps
  have hNeBack : ((mapFirst + BitVec.ofNat 64 (8 * mapCap)) ==
      (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))) = false := by
    rw [beq_eq_false_iff_ne]; intro hEq
    have h0 : BitVec.ofNat 64 (8 * mapCap) = BitVec.ofNat 64 (8 * (frontSpare + blocks.length)) := by
      bv_omega
    have h1 := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at h1; omega
  rw [hNeBack]; simp only [Bool.false_eq_true, ↓reduceIte]
  patch_enter_blk!
  ipm enter as [hF, hB, hE, hEc, hPtrs, hSt, hSz, hBlks, hAlloc, hAbBnd, hAb0, hAb8]
  ipm have hSb consuming [hF, hB, hE, hEc, hPtrs] by cxxSplitBufferAt_pack hSbWf
  ipm exit; rw [pers_emp, emp_sepConj]
  prog_ext_call! hExtNew => bNew
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hNewBnd⟩ => ?_
  prog_steps; simp only [ptsTo_encodeLE_w64]
  prog_ext_call! (hExtEbRval bNew) => _
  prog_steps_block; prog_reclaim; dsimp only [matchGprList]
  have hApp := deque_append_block_wf hWf (by omega)
  have hWf' : DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare (blocks ++ [bNew]).length
      startIdx xs.length := by simpa [List.length_append] using hApp.1
  have hBack' : startIdx + xs.length < dequeBlockCap elemSize * (blocks ++ [bNew]).length := by
    simpa [List.length_append] using hApp.2
  have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
  refine entails_exists mapFirst <| entails_exists mapCap <| entails_exists frontSpare <|
    entails_exists startIdx <| entails_exists (blocks ++ [bNew]) ?_
  refine pure_sepConj_intro_left ⟨hBack', hWf', by simp [dequeAddBackCapNextMapCap, hNoGrow],
    by simp [hNotGe], by simp [hNotGe]⟩ ?_
  exact Entails.trans (by sep_perm) (pack_deque_append_block hBnd hPos hXsLen hNewBnd hWf')

private theorem wp_pathB2 {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {memmoveStack newStack delStack : Nat}
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hNoRot : startIdx < dequeBlockCap elemSize) (hNoGrow : blocks.length < mapCap)
    (hNoBack : ¬ frontSpare + blocks.length < mapCap)
    (ext : Arm64EnvCtx) (deqPtr : BitVec 64)
    (hExtNew : ext.calls 1 2 (dequeNewV4Spec block allocPre allocPost (dequeBlockBytes elemSize)))
    (hExtEfRval : ∀ bNew : BitVec 64,
      ext.calls 5 1 (efFastV4Spec block mapFirst mapCap frontSpare blocks .full bNew))
    (hExtEbLval : ∀ bNew : BitVec 64,
      ext.calls 0 1 (ebNoReallocV4Spec block mapFirst mapCap frontSpare blocks .full bNew)) :
    (V4CallSpec.ofCallSpecExact 0 1 0
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)).pre [.int .w64 deqPtr] ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 [.int .w64 deqPtr]
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post [.int .w64 deqPtr]) := by
  simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, dequeAddBackCapSpec, CallSpec.fn1_void,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList, List.map]
  refine pure_sepConj_elim_left fun hCap => ?_
  refine Entails.trans (sepConj_mono_left _ cxxDequeAtRaw_split_map) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNe, hAl, hBnd, _, hXsLen, hWf⟩ => ?_
  have hBackEq : frontSpare + blocks.length = mapCap := by have := hWf.2.1; omega
  have hFsPos : 0 < frontSpare := by omega
  prog_inline; intro ab hAb
  prog_alloca_split (ab 0) into [8, 24]
  unfold CxxSplitBufferAt
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hSbWf => ?_
  patch_enter_fn!; prog_steps
  have hUlt1 : (BitVec.ofNat 64 startIdx).ult (BitVec.ofNat 64 (dequeBlockCap elemSize)) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  rw [hUlt1]; simp only [↓reduceIte]
  patch_enter_blk!; prog_steps
  have hDiff1 : (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) -
      (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) = BitVec.ofNat 64 (8 * blocks.length) := by
    simpa [Nat.add_sub_cancel_left] using
      bv64_ptr_diff mapFirst (a := frontSpare) (b := frontSpare + blocks.length) (by omega)
  have hDiff2 : (mapFirst + BitVec.ofNat 64 (8 * mapCap)) - mapFirst =
      BitVec.ofNat 64 (8 * mapCap) := by
    simpa [bv64_add_ofNat_zero] using bv64_ptr_diff mapFirst (a := 0) (b := mapCap) (by omega)
  rw [hDiff1, hDiff2]
  have hUle2 : (BitVec.ofNat 64 (8 * mapCap)).ule (BitVec.ofNat 64 (8 * blocks.length)) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  rw [hUle2]; simp only [Bool.false_eq_true, ↓reduceIte]
  patch_enter_blk!; prog_steps
  have hEqBack : ((mapFirst + BitVec.ofNat 64 (8 * mapCap)) ==
      (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))) = true := by
    rw [beq_iff_eq, hBackEq]
  rw [hEqBack]; simp only [↓reduceIte]
  patch_enter_blk!
  ipm enter as [hF, hB, hE, hEc, hPtrs, hSt, hSz, hBlks, hAlloc, hAbBnd, hAb0, hAb8]
  ipm have hSb consuming [hF, hB, hE, hEc, hPtrs] by cxxSplitBufferAt_pack hSbWf
  ipm exit; rw [pers_emp, emp_sepConj]
  prog_ext_call! hExtNew => bNew
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hNewBnd⟩ => ?_
  prog_steps; simp only [ptsTo_encodeLE_w64]
  prog_ext_call! (hExtEfRval bNew) => _
  have hFocus := cxxSplitBufferPtrsAt_focus_block (block := block) (mapFirst := mapFirst)
    (mapCap := mapCap) (frontSpare := frontSpare - 1) (blocks := bNew :: blocks) (k := 0) (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hFocus
  have hUnpackFocus : CxxSplitBufferAt block deqPtr mapFirst mapCap (frontSpare - 1) (bNew :: blocks) ⊢
      ptsToU64 deqPtr .full mapFirst ∗
      ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) ∗
      ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1 + (bNew :: blocks).length))) ∗
      ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full bNew ∗
      (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full bNew -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (bNew :: blocks)) := by
    unfold CxxSplitBufferAt; refine pure_sepConj_elim_left fun _ => ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFocus)))
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left
      (ptsToU64 (ab 0) .full bNew ∗ ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
        CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToUninit bNew (dequeBlockBytes elemSize) ∗ block bNew (dequeBlockBytes elemSize) ∗
        allocPost) hUnpackFocus) ?_)
  prog_steps_block; simp only [ptsTo_encodeLE_w64]
  have hBeg : (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) + 8#64 =
      mapFirst + BitVec.ofNat 64 (8 * frontSpare) := by
    simpa [Nat.sub_add_cancel hFsPos] using bv64_ptr_add_8 mapFirst (frontSpare - 1)
  have hEnd : frontSpare - 1 + (bNew :: blocks).length = frontSpare + blocks.length := by
    simp only [List.length_cons]; omega
  have hPackPop2 : (ptsToU64 deqPtr .full mapFirst ∗
      ptsToU64 (deqPtr + 8#64) .full ((mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) + 8#64) ∗
      ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1 + (bNew :: blocks).length))) ∗
      ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full bNew ∗
      (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full bNew -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (bNew :: blocks))) ⊢
      |==> CxxSplitBufferAt block deqPtr mapFirst mapCap frontSpare blocks := by
    rw [hBeg, hEnd]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_mp_symm _ _))))) ?_
    have hP := cxxSplitBufferAt_pack_pop_front (block := block) (ptr := deqPtr)
      (mapFirst := mapFirst) (mapCap := mapCap) (frontSpare := frontSpare - 1)
      (b0 := bNew) (rest := blocks) hSbWf
    rw [Nat.sub_add_cancel hFsPos] at hP; exact hP
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left
      (ptsToU64 (ab 0) .full bNew ∗ ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
        CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToUninit bNew (dequeBlockBytes elemSize) ∗ block bNew (dequeBlockBytes elemSize) ∗
        allocPost) hPackPop2) ?_)
  patch_enter_blk!; prog_steps_block
  refine elim_bupd_left ?_
  prog_ext_call! (hExtEbLval bNew) => _
  prog_steps_block; prog_reclaim; dsimp only [matchGprList]
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hFs' => ?_
  let fs' := splitBufEmplaceBackNextFront mapCap frontSpare blocks.length
  have hApp := deque_append_block_wf
    (deque_remap_wf hWf (mapCap' := mapCap) (frontSpare' := fs') (by omega)) (by omega)
  have hWf' : DequeLayoutWf (dequeBlockCap elemSize) mapCap fs' (blocks ++ [bNew]).length
      startIdx xs.length := by simpa [List.length_append] using hApp.1
  have hBack' : startIdx + xs.length < dequeBlockCap elemSize * (blocks ++ [bNew]).length := by
    simpa [List.length_append] using hApp.2
  have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
  refine entails_exists mapFirst <| entails_exists mapCap <| entails_exists fs' <|
    entails_exists startIdx <| entails_exists (blocks ++ [bNew]) ?_
  refine pure_sepConj_intro_left ⟨hBack', hWf', by simp [dequeAddBackCapNextMapCap, hNoGrow],
    by simp [hNotGe], by simp [hNotGe]⟩ ?_
  exact Entails.trans (by sep_perm) (pack_deque_append_block hBnd hPos hXsLen hNewBnd hWf')

private theorem wp_pathB3_empty {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPost : SepProp}
    {startIdx : Nat} {xs : List α} {ext : Arm64EnvCtx} {deqPtr newFirst bNew : BitVec 64}
    {ab : AllocaId → BitVec 64}
    (hPos : 0 < elemSize) (hNoRot : startIdx < dequeBlockCap elemSize)
    (hBnd : deqPtr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64) (hXsLen : xs.length < 2 ^ 64)
    (hWf : DequeLayoutWf (dequeBlockCap elemSize) 0 0 ([] : List (BitVec 64)).length startIdx xs.length)
    (hSbWf : deqPtr ≠ 0#64 ∧ deqPtr.toNat % 8 = 0 ∧ deqPtr.toNat + 32 ≤ 2 ^ 64)
    (hNewBlkBnd : bNew.toNat + dequeBlockBytes elemSize ≤ 2 ^ 64) :
    (ptsToU64 (ab 0 + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (0 + 1))) ∗
      ptsToUninit bNew (dequeBlockBytes elemSize) ∗ block bNew (dequeBlockBytes elemSize) ∗
      allocPost ∗ ptsToU64 (ab 0 + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * splitBufGrowCap 0)) ∗
      ptsToU64 (ab 0 + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * 0)) ∗
      ptsToU64 (ab 0) .full newFirst ∗ ptsToU64 deqPtr .full 0#64 ∗
      ptsToU64 (deqPtr + 8#64) .full (0#64 + BitVec.ofNat 64 (8 * 0)) ∗
      ptsToU64 (deqPtr + 16#64) .full (0#64 + BitVec.ofNat 64 (8 * (0 + ([] : List (BitVec 64)).length))) ∗
      ptsToU64 (deqPtr + 24#64) .full (0#64 + BitVec.ofNat 64 (8 * 0)) ∗
      ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
      ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
      CxxDequeBlocksAt block elemSize elemRep startIdx [] xs ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      CxxSplitBufferPtrsAt block newFirst (splitBufGrowCap 0) 0 [bNew]) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize)) ext
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 }
      (patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize)) ab
      (addBackCapPost block elemSize elemRep allocPost deqPtr 0 ([] : List (BitVec 64)).length startIdx xs ab)
      (addBackCapPost block elemSize elemRep allocPost deqPtr 0 ([] : List (BitVec 64)).length startIdx xs ab)
      (fun o _ => onExit o) 12
      [.int .w64 deqPtr, .int .w64 newFirst,
       .int .w64 (0#64 + BitVec.ofNat 64 (8 * (0 + ([] : List (BitVec 64)).length))),
       .int .w64 (0#64 + BitVec.ofNat 64 (8 * 0)),
       .int .w64 (newFirst + BitVec.ofNat 64 (8 * (0 + 1))),
       .int .w64 (newFirst + BitVec.ofNat 64 (8 * 0)),
       .int .w64 (newFirst + BitVec.ofNat 64 (8 * splitBufGrowCap 0))] := by
  patch_enter_blk!; prog_steps_block
  patch_enter_blk!; prog_steps_block
  dsimp only [addBackCapPost]; prog_reclaim; simp only [ptsTo_encodeLE_w64]; dsimp only [matchGprList]
  have hApp := deque_append_block_wf
    (deque_remap_wf hWf (mapCap' := splitBufGrowCap 0) (frontSpare' := 0) (by simp))
    (by simp [splitBufGrowCap])
  have hWf' : DequeLayoutWf (dequeBlockCap elemSize) (splitBufGrowCap 0) 0 ([bNew]).length
      startIdx xs.length := by simpa using hApp.1
  have hBack' : startIdx + xs.length < dequeBlockCap elemSize * ([bNew]).length := by
    simpa using hApp.2
  have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
  refine entails_exists newFirst <| entails_exists (splitBufGrowCap 0) <| entails_exists 0 <|
    entails_exists startIdx <| entails_exists [bNew] ?_
  refine pure_sepConj_intro_left ⟨hBack', hWf', by simp [dequeAddBackCapNextMapCap, hNotGe],
    by simp [hNotGe], by simp [hNotGe]⟩ ?_
  have hMul : elemSize.mul (dequeBlockCap elemSize) = dequeBlockBytes elemSize := rfl
  rw [hMul]
  have hPackNew := cxxSplitBufferAt_pack (block := block) (ptr := deqPtr) (mapFirst := newFirst)
    (mapCap := splitBufGrowCap 0) (frontSpare := 0) (blocks := [bNew]) hSbWf
  ipm enter as [hEc, hE, hB, hF, hUn, hBlk, hAlloc, hSt, hSz, hBlks, hPtrs]
  ipm have hSb consuming [hF, hB, hE, hEc, hPtrs] by hPackNew
  ipm have hOut consuming [hSb, hSt, hSz, hBlks, hUn, hBlk, hAlloc] by
    pack_deque_append_block (blocks := []) hBnd hPos hXsLen hNewBlkBnd hWf'
  ipm exit; rw [pers_emp, emp_sepConj]; exact Entails.rfl

private theorem wp_pathB3_loop {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocMid2 allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {ext : Arm64EnvCtx}
    {deqPtr newFirst bNew : BitVec 64} {ab : AllocaId → BitVec 64}
    (hPos : 0 < elemSize) (hNoRot : startIdx < dequeBlockCap elemSize)
    (hCap : mapCap < 2 ^ 59) (hCap0 : mapCap ≠ 0) (hLenEq : blocks.length = mapCap)
    (hBnd : deqPtr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64) (hXsLen : xs.length < 2 ^ 64)
    (hWf : DequeLayoutWf (dequeBlockCap elemSize) mapCap 0 blocks.length startIdx xs.length)
    (hSbWf : deqPtr ≠ 0#64 ∧ deqPtr.toNat % 8 = 0 ∧ deqPtr.toNat + 32 ≤ 2 ^ 64)
    (hMapFirstNe : mapFirst ≠ 0#64) (hAbBnd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hNewBlkBnd : bNew.toNat + dequeBlockBytes elemSize ≤ 2 ^ 64)
    (hExtEfLval : ∀ (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ext.calls 3 1
        (efFastV4Spec block newFirst (splitBufGrowCap mapCap) k (blocks.drop k ++ [bNew])
          .full (blocks[k - 1]'(by omega))))
    (hExtDel : ext.calls 4 1 (dequeDeleteSizedV4Spec block allocMid2 allocPost mapFirst (8 * mapCap))) :
    ∀ k : Nat, 0 < k → k ≤ mapCap →
      (CxxSplitBufferAt block (ab 0) newFirst (splitBufGrowCap mapCap) k (blocks.drop k ++ [bNew]) ∗
        ptsToU64 deqPtr .full mapFirst ∗
        ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
        ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
        ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
        CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ∗
        ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
        CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        ptsToUninit bNew (dequeBlockBytes elemSize) ∗
        block bNew (dequeBlockBytes elemSize) ∗ allocMid2) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased
          (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize)) ext
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 }
        (patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize)) ab
        (addBackCapPost block elemSize elemRep allocPost deqPtr mapCap mapCap startIdx xs ab)
        (addBackCapPost block elemSize elemRep allocPost deqPtr mapCap mapCap startIdx xs ab)
        (fun o _ => onExit o) 10 [.int .w64 deqPtr, .int .w64 (mapFirst + BitVec.ofNat 64 (8 * k))] := by
  have hMapLtNew : mapCap < splitBufGrowCap mapCap := by simp only [splitBufGrowCap]; split <;> omega
  have hDiff2 : (mapFirst + BitVec.ofNat 64 (8 * mapCap)) - mapFirst =
      BitVec.ofNat 64 (8 * mapCap) := by
    simpa [bv64_add_ofNat_zero] using bv64_ptr_diff mapFirst (a := 0) (b := mapCap) (by omega)
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro hk hkle
    patch_enter_blk!; prog_steps_block
    have hSub8 : (mapFirst + BitVec.ofNat 64 (8 * (k' + 1))) - 8#64 =
        mapFirst + BitVec.ofNat 64 (8 * k') := by
      simpa using bv64_ptr_sub_8 mapFirst (k := k' + 1) (by omega)
    rw [hSub8]
    have hFocusK := cxxSplitBufferPtrsAt_focus_block (block := block) (mapFirst := mapFirst)
      (mapCap := mapCap) (frontSpare := 0) (blocks := blocks) (k := k') (by omega)
    simp only [Nat.zero_add] at hFocusK
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left
        (CxxSplitBufferAt block (ab 0) newFirst (splitBufGrowCap mapCap) (k' + 1) (blocks.drop (k' + 1) ++ [bNew]) ∗
          ptsToU64 deqPtr .full mapFirst ∗
          ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
          ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
          CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
          ptsToUninit bNew (dequeBlockBytes elemSize) ∗
          block bNew (dequeBlockBytes elemSize) ∗ allocMid2) hFocusK) ?_)
    have hCallK := hExtEfLval (k' + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hCallK
    prog_ext_call! hCallK => _
    simp only [Nat.add_sub_cancel]
    ipm enter as [[hSb, hBk], hClose, hRest]
    ipm have hPtrs' consuming [hBk, hClose] by sepImp_mp_symm _ _
    ipm exit; rw [pers_emp, emp_sepConj]
    have hDropStep : blocks[k']'(by omega) :: (blocks.drop (k' + 1) ++ [bNew]) =
        blocks.drop k' ++ [bNew] := by
      rw [← List.cons_append]; congr 1
      exact list_cons_drop_pred blocks (k := k' + 1) (by omega) (by omega)
    rw [hDropStep]; prog_steps_block
    cases k' with
    | succ m =>
      have hNeLoop : ((mapFirst + BitVec.ofNat 64 (8 * (m + 1))) !=
          (mapFirst + BitVec.ofNat 64 (8 * 0))) = true := by
        rw [bne_iff_ne]; intro hEq
        have h1 : BitVec.ofNat 64 (8 * (m + 1)) = 0#64 := by bv_omega
        have h2 := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at h2; omega
      rw [hNeLoop]; simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (ih (by omega) (by omega))
    | zero =>
      have hEqDone : ((mapFirst + BitVec.ofNat 64 (8 * 0)) !=
          (mapFirst + BitVec.ofNat 64 (8 * 0))) = false := by simp
      rw [hEqDone]; simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left
          (ptsToU64 deqPtr .full mapFirst ∗
            ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
            ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
            ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
            CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ∗
            ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
            ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
            CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
            ptsToUninit bNew (dequeBlockBytes elemSize) ∗
            block bNew (dequeBlockBytes elemSize) ∗ allocMid2)
          (cxxSplitBufferAt_unpack (block := block) (ptr := ab 0) (mapFirst := newFirst)
            (mapCap := splitBufGrowCap mapCap) (frontSpare := 0) (blocks := blocks ++ [bNew]))) ?_)
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      patch_enter_blk!; prog_steps_block
      patch_enter_blk!; prog_steps_block; simp only [ptsTo_encodeLE_w64]
      have hNotCbz : (mapFirst == 0#64) = false := beq_eq_false_iff_ne.mpr hMapFirstNe
      rw [hNotCbz]; simp only [Bool.false_eq_true, ↓reduceIte]
      patch_enter_blk!; prog_steps_block; rw [hDiff2]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left
          (ptsToU64 deqPtr .full newFirst ∗
            ptsToU64 (deqPtr + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * 0)) ∗
            ptsToU64 (deqPtr + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (0 + (blocks ++ [bNew]).length))) ∗
            ptsToU64 (deqPtr + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * splitBufGrowCap mapCap)) ∗
            CxxSplitBufferPtrsAt block newFirst (splitBufGrowCap mapCap) 0 (blocks ++ [bNew]) ∗
            ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
            ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
            CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
            ptsToUninit bNew (dequeBlockBytes elemSize) ∗
            block bNew (dequeBlockBytes elemSize) ∗ allocMid2 ∗
            ptsToU64 (ab 0) .full mapFirst ∗
            ptsToU64 (ab 0 + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
            ptsToU64 (ab 0 + 16#64) .full
              ((mapFirst + BitVec.ofNat 64 (8 * mapCap)) -
                (((mapFirst + BitVec.ofNat 64 (8 * mapCap)) - (mapFirst + BitVec.ofNat 64 (8 * 0))) &&&
                  0xfffffffffffffff8#64)) ∗
            ptsToU64 (ab 0 + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)))
          (cxxSplitBufferPtrsAt_reclaim_full (block := block) (mapFirst := mapFirst)
            (mapCap := mapCap) (frontSpare := 0) (blocks := blocks) hCap0)) ?_)
      refine elim_bupd_left ?_
      prog_ext_call! hExtDel => _
      prog_steps_block
      refine Entails.trans (pure_sepConj_intro_left hAbBnd Entails.rfl) ?_
      dsimp only [addBackCapPost]; prog_reclaim; dsimp only [matchGprList]
      have hApp := deque_append_block_wf
        (deque_remap_wf hWf (mapCap' := splitBufGrowCap mapCap) (frontSpare' := 0) (by omega)) (by omega)
      have hWf' : DequeLayoutWf (dequeBlockCap elemSize) (splitBufGrowCap mapCap) 0
          (blocks ++ [bNew]).length startIdx xs.length := by simpa [List.length_append] using hApp.1
      have hBack' : startIdx + xs.length < dequeBlockCap elemSize * (blocks ++ [bNew]).length := by
        simpa [List.length_append] using hApp.2
      have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
      refine entails_exists newFirst <| entails_exists (splitBufGrowCap mapCap) <| entails_exists 0 <|
        entails_exists startIdx <| entails_exists (blocks ++ [bNew]) ?_
      refine pure_sepConj_intro_left ⟨hBack', hWf', by simp [dequeAddBackCapNextMapCap, hNotGe],
        by simp [hNotGe, hLenEq], by simp [hNotGe]⟩ ?_
      have hPackNew := cxxSplitBufferAt_pack (block := block) (ptr := deqPtr)
        (mapFirst := newFirst) (mapCap := splitBufGrowCap mapCap) (frontSpare := 0)
        (blocks := blocks ++ [bNew]) hSbWf
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left
          (ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
            ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
            CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
            ptsToUninit bNew (dequeBlockBytes elemSize) ∗
            block bNew (dequeBlockBytes elemSize) ∗ allocPost) hPackNew) ?_)
      exact Entails.trans (by sep_perm) (pack_deque_append_block hBnd hPos hXsLen hNewBlkBnd hWf')

private theorem wp_pathB3 {α : Type} {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPre allocMid1 allocMid2 allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {memmoveStack newStack delStack : Nat}
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hNoRot : startIdx < dequeBlockCap elemSize) (hGrow : ¬ blocks.length < mapCap)
    (ext : Arm64EnvCtx) (deqPtr : BitVec 64)
    (hExtNewMap : ext.calls 1 2 (dequeNewV4Spec block allocPre allocMid1 (8 * splitBufGrowCap mapCap)))
    (hExtNewBlk : ext.calls 1 2
      (dequeNewV4Spec block allocMid1 (if mapCap = 0 then allocPost else allocMid2)
        (dequeBlockBytes elemSize)))
    (hExtEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ext.calls 3 1
        (efFastV4Spec block newFirst (splitBufGrowCap mapCap) k (blocks.drop k ++ [bNew])
          .full (blocks[k - 1]'(by omega))))
    (hExtDel : mapCap ≠ 0 →
      ext.calls 4 1 (dequeDeleteSizedV4Spec block allocMid2 allocPost mapFirst (8 * mapCap))) :
    (V4CallSpec.ofCallSpecExact 0 1 0
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)).pre [.int .w64 deqPtr] ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 [.int .w64 deqPtr]
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post [.int .w64 deqPtr]) := by
  simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, dequeAddBackCapSpec, CallSpec.fn1_void,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList, List.map]
  refine pure_sepConj_elim_left fun hCap => ?_
  refine Entails.trans (sepConj_mono_left _ cxxDequeAtRaw_split_map) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNe, hAl, hBnd, _, hXsLen, hWf⟩ => ?_
  have hLenEq : blocks.length = mapCap := by have := hWf.2.1; omega
  have hFs0 : frontSpare = 0 := by have := hWf.2.1; omega
  subst hFs0
  let newCap := splitBufGrowCap mapCap
  have hNewCapPos : 0 < newCap := by simp only [newCap, splitBufGrowCap]; split <;> omega
  have hMapLtNew : mapCap < newCap := by simp only [newCap, splitBufGrowCap]; split <;> omega
  prog_inline; intro ab hAb
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  unfold CxxSplitBufferAt
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hSbWf => ?_
  patch_enter_fn!; prog_steps_block
  have hUlt1 : (BitVec.ofNat 64 startIdx).ult (BitVec.ofNat 64 (dequeBlockCap elemSize)) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
  rw [hUlt1]; simp only [↓reduceIte]
  patch_enter_blk!; prog_steps_block
  have hDiff1 : (mapFirst + BitVec.ofNat 64 (8 * (0 + blocks.length))) -
      (mapFirst + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (8 * mapCap) := by
    rw [Nat.zero_add, hLenEq]
    simpa [bv64_add_ofNat_zero] using bv64_ptr_diff mapFirst (a := 0) (b := mapCap) (by omega)
  have hDiff2 : (mapFirst + BitVec.ofNat 64 (8 * mapCap)) - mapFirst =
      BitVec.ofNat 64 (8 * mapCap) := by
    simpa [bv64_add_ofNat_zero] using bv64_ptr_diff mapFirst (a := 0) (b := mapCap) (by omega)
  rw [hDiff1, hDiff2]
  have hUle2 : (BitVec.ofNat 64 (8 * mapCap)).ule (BitVec.ofNat 64 (8 * mapCap)) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]; exact Nat.le_refl _
  rw [hUle2]; simp only [↓reduceIte]
  patch_enter_blk!; prog_steps_block
  have hNewCapBv : (if (mapFirst + BitVec.ofNat 64 (8 * mapCap) != mapFirst) = true then
      (BitVec.ofNat 64 (8 * mapCap)).sshiftRight 2 else 1#64) = BitVec.ofNat 64 newCap := by
    rw [bv64_grow_asr2 hCap]
    by_cases h0 : mapCap = 0
    · subst h0; simp [newCap, splitBufGrowCap]
    · have hne : (mapFirst + BitVec.ofNat 64 (8 * mapCap) != mapFirst) = true := by
        rw [bne_iff_ne]; intro hEq
        have h1 : BitVec.ofNat 64 (8 * mapCap) = 0#64 := by bv_omega
        have h2 := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at h2; omega
      simp [hne, newCap, splitBufGrowCap, h0]
  rw [hNewCapBv, bv64_grow_lsr61 hCap]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  patch_enter_blk!; prog_steps_block; rw [bv64_grow_lsl3]
  prog_ext_call! hExtNewMap => newFirst
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hNewMapNe, hNewMapBnd⟩ => ?_
  prog_steps_block; simp only [ptsTo_encodeLE_w64]
  prog_ext_call! hExtNewBlk => bNew
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hNewBlkBnd⟩ => ?_
  prog_steps_block
  have hNeGrow : (BitVec.ofNat 64 (8 * newCap) != BitVec.ofNat 64 (8 * mapCap)) = true := by
    rw [bne_iff_ne]; intro hEq
    have h1 := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at h1
    have hNewCapLt : newCap < 2 ^ 60 := by simp only [newCap, splitBufGrowCap]; split <;> omega
    omega
  rw [hNeGrow]; simp only [↓reduceIte]
  patch_enter_blk!
  have hFresh := cxxSplitBufferPtrsAt_fresh (block := block) (mapFirst := newFirst)
    (mapCap := newCap) (frontSpare := mapCap) (by omega) hNewMapNe (by omega) hNewMapBnd
  have hPush := cxxSplitBufferPtrsAt_push_back_block (block := block) (mapFirst := newFirst)
    (mapCap := newCap) (frontSpare := mapCap) (blocks := []) (by simp; omega)
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at hPush
  ipm enter as [[hNewBlkUn, hNewBlk, hAllocMid2], hAb24, hAb8, hAb0, [hNewMapUn, hNewMapBlk],
    hF, hB, hE, hEc, hPtrs, hSt, hSz, hBlks, hAbBnd, hAb16]
  ipm have hNewPtrs0 consuming [hNewMapBlk, hNewMapUn] by hFresh
  ipm have [hSlotUn, hCloseSlot] consuming hNewPtrs0 by hPush
  ipm exit; rw [pers_emp, emp_sepConj]
  prog_steps_block; simp only [ptsTo_encodeLE_w64]
  have hCloseBNew : (ptsToU64 (newFirst + BitVec.ofNat 64 (8 * mapCap)) .full bNew ∗
      (∀ₛ v, ptsToU64 (newFirst + BitVec.ofNat 64 (8 * mapCap)) .full v -∗
        CxxSplitBufferPtrsAt block newFirst newCap mapCap [v])) ⊢
      CxxSplitBufferPtrsAt block newFirst newCap mapCap [bNew] :=
    Entails.trans (sepConj_mono_right _ (sepForall_elim _ bNew)) (sepImp_mp_symm _ _)
  have hNewEnd : (newFirst + BitVec.ofNat 64 (8 * mapCap)) + 8#64 =
      newFirst + BitVec.ofNat 64 (8 * (mapCap + 1)) := bv64_ptr_add_8 newFirst mapCap
  ipm enter as [hAb16, hSlotBNew, hMid, hCloseSlot]
  ipm have hNewPtrs consuming [hSlotBNew, hCloseSlot] by hCloseBNew
  ipm exit; rw [pers_emp, emp_sepConj, hNewEnd]
  by_cases hCap0 : mapCap = 0
  · have hBlocksNil : blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hCap0; subst hBlocksNil
    have hEq0 : ((mapFirst + BitVec.ofNat 64 (8 * (0 + ([] : List (BitVec 64)).length))) ==
        (mapFirst + BitVec.ofNat 64 (8 * 0))) = true := by simp
    rw [hEq0]; simp only [↓reduceIte]
    have hPtrs0 : CxxSplitBufferPtrsAt block mapFirst 0 0 [] ⊢ ⌜mapFirst = 0#64⌝ := by
      unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]; exact pure_elim fun h => pure_intro h.1
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left
        (ptsToU64 (ab 0 + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (0 + 1))) ∗
          ptsToUninit bNew (dequeBlockBytes elemSize) ∗ block bNew (dequeBlockBytes elemSize) ∗
          allocPost ∗ ptsToU64 (ab 0 + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * newCap)) ∗
          ptsToU64 (ab 0 + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (ab 0) .full newFirst ∗ ptsToU64 deqPtr .full mapFirst ∗
          ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (0 + 0))) ∗
          ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
          ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
          CxxDequeBlocksAt block elemSize elemRep startIdx [] xs ∗
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          CxxSplitBufferPtrsAt block newFirst newCap 0 [bNew]) hPtrs0) ?_)
    refine pure_sepConj_elim_left fun hMapFirst0 => ?_
    subst hMapFirst0
    exact wp_pathB3_empty hPos hNoRot hBnd hXsLen hWf hSbWf hNewBlkBnd
  · simp only [hCap0, ↓reduceIte]
    have hNeEmpty : ((mapFirst + BitVec.ofNat 64 (8 * (0 + blocks.length))) ==
        (mapFirst + BitVec.ofNat 64 (8 * 0))) = false := by
      rw [beq_eq_false_iff_ne, Nat.zero_add, hLenEq]; intro hEq
      have h1 : BitVec.ofNat 64 (8 * mapCap) = 0#64 := by bv_omega
      have h2 := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at h2; omega
    rw [hNeEmpty]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hLenEq]
    have hMapNe0 : CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ⊢
        ⌜mapFirst ≠ 0#64⌝ ∗ CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks := by
      unfold CxxSplitBufferPtrsAt; simp only [hCap0, ↓reduceIte]
      refine pure_sepConj_elim_left fun hP => pure_sepConj_intro_left hP.1 (pure_sepConj_intro_left hP Entails.rfl)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left
        (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (mapCap + 1))) ∗
          ptsToUninit bNew (dequeBlockBytes elemSize) ∗ block bNew (dequeBlockBytes elemSize) ∗
          allocMid2 ∗ ptsToU64 (ab 0 + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * newCap)) ∗
          ptsToU64 (ab 0 + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (ab 0) .full newFirst ∗ ptsToU64 deqPtr .full mapFirst ∗
          ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
          ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
          CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
          CxxSplitBufferPtrsAt block newFirst newCap mapCap [bNew]) hMapNe0) ?_)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hMapFirstNe => ?_
    rw [sepConj_comm (CxxSplitBufferPtrsAt _ _ _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun hAbBnd => ?_
    have hDropEnd : blocks.drop mapCap ++ [bNew] = [bNew] := by
      rw [List.drop_of_length_le (by omega), List.nil_append]
    have hPackBuf0 : (ptsToU64 (ab 0) .full newFirst ∗
        ptsToU64 (ab 0 + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
        ptsToU64 (ab 0 + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (mapCap + 1))) ∗
        ptsToU64 (ab 0 + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * newCap)) ∗
        CxxSplitBufferPtrsAt block newFirst newCap mapCap [bNew]) ⊢
        CxxSplitBufferAt block (ab 0) newFirst newCap mapCap (blocks.drop mapCap ++ [bNew]) := by
      rw [hDropEnd]; exact cxxSplitBufferAt_pack (blocks := [bNew]) ⟨hAb.1, hAb.2, hAbBnd⟩
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left
        (ptsToU64 deqPtr .full mapFirst ∗
          ptsToU64 (deqPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
          ptsToU64 (deqPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 (deqPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ∗
          ptsToU64 (deqPtr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
          ptsToU64 (deqPtr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
          CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
          ptsToUninit bNew (dequeBlockBytes elemSize) ∗
          block bNew (dequeBlockBytes elemSize) ∗ allocMid2) hPackBuf0) ?_)
    exact wp_pathB3_loop hPos hNoRot hCap hCap0 hLenEq hBnd hXsLen hWf hSbWf hMapFirstNe hAbBnd
      hNewBlkBnd (fun k hk hkle => hExtEfLval newFirst bNew k hk hkle) (hExtDel hCap0)
      mapCap (by omega) (Nat.le_refl _)

/-! ## 4. Single Parametric `MidProg` Theorem (`deque_add_back_capacity_of_lower`) -/

private theorem arm64ExtSound_withCall_dequeNew {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocPost : SepProp} {sz newStack : Nat}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup 2 = some (aapcs64CallConv 1 1 0 0 false))
    (hStack : newStack ≤ stackOf 1)
    (hOk : AbiCallOk onExit (ext.symAddr 1) ctx (dequeNewSpec allocPre allocPost block sz newStack)) :
    Arm64ExtSound onExit ctx (ext.withCall 1 2 (dequeNewV4Spec block allocPre allocPost sz))
      stackOf .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr hPrev hCc hStack
    (fun rb => by dsimp only [dequeNewSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [dequeNewSpec, aapcs64GprVals]; exact Entails.rfl)
    hOk (by omega) (by omega)

private theorem arm64ExtSound_withCall_dequeDel {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocPost : SepProp}
    {ptr : BitVec 64} {sz delStack : Nat}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup 1 = some (aapcs64CallConv 2 0 0 0 false))
    (hStack : delStack ≤ stackOf 4)
    (hOk : AbiCallOk onExit (ext.symAddr 4) ctx
      (dequeDeleteSizedSpec allocPre allocPost block ptr sz delStack)) :
    Arm64ExtSound onExit ctx
      (ext.withCall 4 1 (dequeDeleteSizedV4Spec block allocPre allocPost ptr sz)) stackOf .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr hPrev hCc hStack
    (fun rb => by dsimp only [dequeDeleteSizedSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [dequeDeleteSizedSpec, aapcs64GprVals]; exact Entails.rfl)
    hOk (by omega) (by omega)

private theorem fnSpecAt_of_dequeAddBackCap_wp {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {α : Type} {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp} {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} {memmoveStack newStack delStack : Nat}
    {entryAddr : BitVec 64} {ext : Arm64EnvCtx}
    (hSym6 : ext.symAddr 6 = entryAddr)
    (hExt : Arm64ExtSound onExit ctx ext (dequeAddBackCapStackOf memmoveStack newStack delStack) .sysv)
    (hCc0 : ext.callConvs.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (dequeAddBackCapStackOf memmoveStack newStack delStack s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr 6) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false)
        (dequeAddBackCapStackOf memmoveStack newStack delStack 6) .sysv
        addBackCapAbPred (patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize)))
    (hWp : ∀ deqPtr : BitVec 64,
      (V4CallSpec.ofCallSpecExact 0 1 0
        (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
          startIdx blocks xs memmoveStack newStack delStack)).pre [.int .w64 deqPtr] ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 [.int .w64 deqPtr]
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post [.int .w64 deqPtr])) :
    ctx ⊢ FnSpecAt onExit entryAddr
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) := by
  have hLinked : Arm64ProgLinked onExit ctx
      (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
      ext (dequeAddBackCapStackOf memmoveStack newStack delStack) .sysv :=
    (arm64ProgLinked_empty hExt).add hCc0 hLower
  have hWpAll : ∀ args,
      (V4CallSpec.ofCallSpecExact 0 1 0
        (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
          startIdx blocks xs memmoveStack newStack delStack)).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (addBackCapProg (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 6 0 args
        ((V4CallSpec.ofCallSpecExact 0 1 0
          (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
            startIdx blocks xs memmoveStack newStack delStack)).post args) := by
    intro args
    cases args with
    | nil => exact pure_elim False.elim
    | cons a0 tl =>
      cases a0 with
      | int w v =>
        cases w <;> try exact pure_elim False.elim
        cases tl with
        | nil => exact hWp v
        | cons _ _ => exact pure_elim False.elim
      | v128 _ | bool _ => exact pure_elim False.elim
  have hOk := abiCallOk_of_wpProgCall_noTpidr hLinked hCc0
    (callConvToCallSig?_aapcs64C 1 0 (dequeAddBackCapStackOf memmoveStack newStack delStack 6) .sysv
      (by omega) (by omega)) hWpAll
  rw [hSym6] at hOk
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl _) hOk (by omega) (by omega)

/-- Single parametric ProofLib V5 Tier-0 (`MidProg`) theorem for
    `std::__1::deque<T>::__add_back_capacity()` across arbitrary `(elemSize, dequeBlockCap elemSize,
    dequeBlockBytes elemSize)` and arbitrary lowering witness `hLower` matching
    `patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize)`. -/
public theorem deque_add_back_capacity_of_lower
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {α : Type}
    {block : BitVec 64 → Nat → SepProp} (elemSize : Nat)
    (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (memmoveStack newStack delStack : Nat)
    (entryAddr ebLvalAddr ebRvalAddr efLvalAddr efRvalAddr newAddr delAddr : BitVec 64)
    (fn : V4Fn)
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hFn : fn = patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = dequeAddBackCapSymAddr entryAddr ebLvalAddr ebRvalAddr efLvalAddr efRvalAddr newAddr delAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = dequeAddBackCapCcTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        dequeAddBackCapCcTable.lookup cId = some c →
        callConvToCallSig? c (dequeAddBackCapStackOf memmoveStack newStack delStack s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (dequeAddBackCapSymAddr entryAddr ebLvalAddr ebRvalAddr efLvalAddr efRvalAddr newAddr delAddr s)
          (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv 1 0 0 0 false)
        (112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack)) .sysv
        addBackCapAbPred fn)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit ebLvalAddr
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit ebRvalAddr
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit efRvalAddr
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit efLvalAddr
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit newAddr ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit newAddr ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit newAddr ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit delAddr ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack)) :
    ctx ⊢ FnSpecAt onExit entryAddr
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) := by
  subst hFn
  let symAddr := dequeAddBackCapSymAddr entryAddr ebLvalAddr ebRvalAddr efLvalAddr efRvalAddr newAddr delAddr
  let stackOf := dequeAddBackCapStackOf memmoveStack newStack delStack
  let baseExt : Arm64EnvCtx := Arm64EnvCtx.empty symAddr dequeAddBackCapCcTable
  have hBaseSound : Arm64ExtSound onExit ctx baseExt stackOf .sysv :=
    arm64ExtSound_empty symAddr dequeAddBackCapCcTable stackOf
  by_cases hRot : dequeBlockCap elemSize ≤ startIdx
  · -- Path A: rotate front spare block via emplace_back(&)
    let extA := baseExt.withCallFam 0 1
      (fun p : BitVec 64 × List (BitVec 64) =>
        ebNoReallocV4Spec block mapFirst mapCap (frontSpare + 1) p.2 .full p.1)
    have hExtA : Arm64ExtSound onExit ctx extA stackOf .sysv := by
      have hFam := arm64ExtSound_withCallFam_callSpec
        (α := BitVec 64 × List (BitVec 64)) (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
        (sn := fun _ => 80 + memmoveStack)
        (specFam := fun p => splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap
          (frontSpare + 1) p.2 .full p.1 memmoveStack)
        hBaseSound addBackCap_cc1 (fun _ => rfl) (fun _ => Nat.le_refl _)
        (fun p => hEbLval (frontSpare + 1) p.2 p.1) (by omega) (by omega)
      have hEq : extA = baseExt.withCallFam 0 1
          (fun p : BitVec 64 × List (BitVec 64) =>
            V4CallSpec.ofCallSpecExact 1 2 0
              (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap (frontSpare + 1)
                p.2 .full p.1 memmoveStack)) := by
        dsimp only [extA]; congr 1; funext p
        exact fn2_void_v4Spec_eq 1 (80 + memmoveStack) _ _
      rw [hEq]; exact hFam
    exact fnSpecAt_of_dequeAddBackCap_wp (ext := extA) rfl hExtA addBackCap_cc0 hLower fun deqPtr =>
      wp_pathA hPos hCapLt hRot (hNoAlloc hRot) extA deqPtr fun b0 rest _ =>
        Or.inl ⟨rfl, rfl, (b0, rest), rfl⟩
  · have hNoRot : startIdx < dequeBlockCap elemSize := by omega
    by_cases hNoGrow : blocks.length < mapCap
    · by_cases hBack : frontSpare + blocks.length < mapCap
      · -- Path B1: _Znwm(blockBytes) + emplace_back(&&)
        let extB1_0 := baseExt.withCall 1 2
          (dequeNewV4Spec block allocPre allocPost (dequeBlockBytes elemSize))
        let extB1 := extB1_0.withCallFam 2 1
          (fun bNew : BitVec 64 => ebFastV4Spec block mapFirst mapCap frontSpare blocks .full bNew)
        have hExtB1_0 : Arm64ExtSound onExit ctx extB1_0 stackOf .sysv :=
          arm64ExtSound_withCall_dequeNew hBaseSound addBackCap_cc2 (Nat.le_refl _)
            (hNewBlkDirect hNoRot hNoGrow)
        have hExtB1 : Arm64ExtSound onExit ctx extB1 stackOf .sysv := by
          have hFam := arm64ExtSound_withCallFam_callSpec
            (α := BitVec 64) (sym := 2) (ccId := 1) (nArgs := 2) (nRets := 0)
            (sn := fun _ => 80)
            (specFam := fun bNew => splitBufPtrEmplaceBackFastSpec block mapFirst mapCap
              frontSpare blocks .full bNew)
            hExtB1_0 addBackCap_cc1 (fun _ => rfl) (fun _ => Nat.le_refl _)
            (fun bNew => hEbRval bNew) (by omega) (by omega)
          have hEq : extB1 = extB1_0.withCallFam 2 1
              (fun bNew : BitVec 64 => V4CallSpec.ofCallSpecExact 1 2 0
                (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew)) := by
            dsimp only [extB1]; congr 1; funext bNew
            exact fn2_void_v4Spec_eq 1 80 _ _
          rw [hEq]; exact hFam
        exact fnSpecAt_of_dequeAddBackCap_wp (ext := extB1) rfl hExtB1 addBackCap_cc0 hLower fun deqPtr =>
          wp_pathB1 hPos hCapLt hNoRot hNoGrow hBack extB1 deqPtr
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun bNew => Or.inl ⟨rfl, rfl, bNew, rfl⟩)
      · -- Path B2: _Znwm(blockBytes) + emplace_front(&&) + pop_front + emplace_back(&)
        let extB2_0 := baseExt.withCall 1 2
          (dequeNewV4Spec block allocPre allocPost (dequeBlockBytes elemSize))
        let extB2_1 := extB2_0.withCallFam 5 1
          (fun bNew : BitVec 64 => efFastV4Spec block mapFirst mapCap frontSpare blocks .full bNew)
        let extB2 := extB2_1.withCallFam 0 1
          (fun bNew : BitVec 64 => ebNoReallocV4Spec block mapFirst mapCap frontSpare blocks .full bNew)
        have hExtB2_0 : Arm64ExtSound onExit ctx extB2_0 stackOf .sysv :=
          arm64ExtSound_withCall_dequeNew hBaseSound addBackCap_cc2 (Nat.le_refl _)
            (hNewBlkDirect hNoRot hNoGrow)
        have hExtB2_1 : Arm64ExtSound onExit ctx extB2_1 stackOf .sysv := by
          have hFam := arm64ExtSound_withCallFam_callSpec
            (α := BitVec 64) (sym := 5) (ccId := 1) (nArgs := 2) (nRets := 0)
            (sn := fun _ => 80)
            (specFam := fun bNew => splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap
              frontSpare blocks .full bNew)
            hExtB2_0 addBackCap_cc1 (fun _ => rfl) (fun _ => Nat.le_refl _)
            (fun bNew => hEfRval bNew) (by omega) (by omega)
          have hEq : extB2_1 = extB2_0.withCallFam 5 1
              (fun bNew : BitVec 64 => V4CallSpec.ofCallSpecExact 1 2 0
                (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew)) := by
            dsimp only [extB2_1]; congr 1; funext bNew
            exact fn2_void_v4Spec_eq 1 80 _ _
          rw [hEq]; exact hFam
        have hExtB2 : Arm64ExtSound onExit ctx extB2 stackOf .sysv := by
          have hFam := arm64ExtSound_withCallFam_callSpec
            (α := BitVec 64) (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
            (sn := fun _ => 80 + memmoveStack)
            (specFam := fun bNew => splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap
              frontSpare blocks .full bNew memmoveStack)
            hExtB2_1 addBackCap_cc1 (fun _ => rfl) (fun _ => Nat.le_refl _)
            (fun bNew => hEbLval frontSpare blocks bNew) (by omega) (by omega)
          have hEq : extB2 = extB2_1.withCallFam 0 1
              (fun bNew : BitVec 64 => V4CallSpec.ofCallSpecExact 1 2 0
                (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks
                  .full bNew memmoveStack)) := by
            dsimp only [extB2]; congr 1; funext bNew
            exact fn2_void_v4Spec_eq 1 (80 + memmoveStack) _ _
          rw [hEq]; exact hFam
        exact fnSpecAt_of_dequeAddBackCap_wp (ext := extB2) rfl hExtB2 addBackCap_cc0 hLower fun deqPtr =>
          wp_pathB2 hPos hCapLt hNoRot hNoGrow hBack extB2 deqPtr
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            (fun bNew => Or.inr (Or.inl ⟨rfl, rfl, bNew, rfl⟩))
            (fun bNew => Or.inl ⟨rfl, rfl, bNew, rfl⟩)
    · -- Path B3: map reallocation + reverse-copy loop + swap + conditional _ZdlPvm
      by_cases hLenEq : blocks.length = mapCap
      · let extB3_0 := baseExt.withCall 1 2
          (dequeNewV4Spec block allocPre allocMid1 (8 * splitBufGrowCap mapCap))
        let extB3_1 := extB3_0.withCall 1 2
          (dequeNewV4Spec block allocMid1 (if mapCap = 0 then allocPost else allocMid2)
            (dequeBlockBytes elemSize))
        let efIdx := { p : BitVec 64 × BitVec 64 × Nat // 0 < p.2.2 ∧ p.2.2 ≤ blocks.length }
        let extB3_2 := extB3_1.withCallFam 3 1
          (fun q : efIdx =>
            efFastV4Spec block q.1.1 (splitBufGrowCap mapCap) q.1.2.2
              (blocks.drop q.1.2.2 ++ [q.1.2.1]) .full (blocks[q.1.2.2 - 1]'(by omega)))
        have hExtB3_0 : Arm64ExtSound onExit ctx extB3_0 stackOf .sysv :=
          arm64ExtSound_withCall_dequeNew hBaseSound addBackCap_cc2 (Nat.le_refl _)
            (hNewMap hNoRot hLenEq)
        have hExtB3_1 : Arm64ExtSound onExit ctx extB3_1 stackOf .sysv :=
          arm64ExtSound_withCall_dequeNew hExtB3_0 addBackCap_cc2 (Nat.le_refl _)
            (hNewBlkGrow hNoRot hLenEq)
        have hExtB3_2 : Arm64ExtSound onExit ctx extB3_2 stackOf .sysv := by
          have hFam := arm64ExtSound_withCallFam_callSpec
            (α := efIdx) (sym := 3) (ccId := 1) (nArgs := 2) (nRets := 0) (sn := fun _ => 80)
            (specFam := fun q => splitBufPtrEmplaceFrontFastSpec block q.1.1 (splitBufGrowCap mapCap)
              q.1.2.2 (blocks.drop q.1.2.2 ++ [q.1.2.1]) .full (blocks[q.1.2.2 - 1]'(by omega)))
            hExtB3_1 addBackCap_cc1 (fun _ => rfl) (fun _ => Nat.le_refl _)
            (fun q => hEfLval q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) (by omega) (by omega)
          have hEq : extB3_2 = extB3_1.withCallFam 3 1
              (fun q : efIdx => V4CallSpec.ofCallSpecExact 1 2 0
                (splitBufPtrEmplaceFrontFastSpec block q.1.1 (splitBufGrowCap mapCap)
                  q.1.2.2 (blocks.drop q.1.2.2 ++ [q.1.2.1]) .full (blocks[q.1.2.2 - 1]'(by omega)))) := by
            dsimp only [extB3_2]; congr 1; funext q
            exact fn2_void_v4Spec_eq 1 80 _ _
          rw [hEq]; exact hFam
        by_cases hCap0 : mapCap = 0
        · exact fnSpecAt_of_dequeAddBackCap_wp (ext := extB3_2) rfl hExtB3_2 addBackCap_cc0 hLower
            fun deqPtr => wp_pathB3 hPos hCapLt hNoRot hNoGrow extB3_2 deqPtr
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
              (fun nf bn k hk hkle => Or.inl ⟨rfl, rfl, ⟨(nf, bn, k), hk, hkle⟩, rfl⟩)
              (fun h => absurd hCap0 h)
        · let extB3 := extB3_2.withCall 4 1
            (dequeDeleteSizedV4Spec block allocMid2 allocPost mapFirst (8 * mapCap))
          have hExtB3 : Arm64ExtSound onExit ctx extB3 stackOf .sysv :=
            arm64ExtSound_withCall_dequeDel hExtB3_2 addBackCap_cc1 (Nat.le_refl _)
              (hDelMap hNoRot hLenEq hCap0)
          exact fnSpecAt_of_dequeAddBackCap_wp (ext := extB3) rfl hExtB3 addBackCap_cc0 hLower
            fun deqPtr => wp_pathB3 hPos hCapLt hNoRot hNoGrow extB3 deqPtr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
              (fun nf bn k hk hkle => Or.inr (Or.inl ⟨rfl, rfl, ⟨(nf, bn, k), hk, hkle⟩, rfl⟩))
              (fun _ => Or.inl ⟨rfl, rfl, rfl⟩)
      · -- Impossible under DequeLayoutWf (`frontSpare + blocks.length ≤ mapCap`)
        apply fnSpecAt_of_abiCallOk
        rw [AbiCallOk.def_iff]
        intro rb cap _ _
        dsimp only [CallSpec.toAbiSpec, dequeAddBackCapSpec, CallSpec.fn1_void, CallSig.readArgs,
          CallSig.c, CallSig.argLocs, List.map, RegLoc.read, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
        refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ cxxDequeAtRaw_split_map)))))
          (fun _ => Entails.rfl) ?_
        refine Reaches.conseq
          (show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜mapCap < 2 ^ 59⌝ ∗
              (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64 ∧
                0 < elemSize ∧ xs.length < 2 ^ 64 ∧
                DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length⌝ ∗
                CxxSplitBufferAt block rb.x0 mapFirst mapCap frontSpare blocks ∗
                ptsToU64 (rb.x0 + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
                ptsToU64 (rb.x0 + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
                CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs) ∗ allocPre) ⊢
            (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64 ∧
              0 < elemSize ∧ xs.length < 2 ^ 64 ∧
              DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length⌝ ∗
              (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜mapCap < 2 ^ 59⌝ ∗
                CxxSplitBufferAt block rb.x0 mapFirst mapCap frontSpare blocks ∗
                ptsToU64 (rb.x0 + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
                ptsToU64 (rb.x0 + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
                CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗ allocPre)) by sep_perm)
          (fun _ => Entails.rfl) ?_
        refine Reaches.pure_left fun ⟨_, _, _, _, _, hWf⟩ => ?_
        have := hWf.2.1; omega

/-! ## 5. Canonical Instantiations (All 7 Sizes), Unified Dispatch, & `CxxAbiIface` Wrappers -/

private theorem atomLiveVeneers_of_dequeAddBackCap {blockCap blockBytes : Nat}
    {pl : LinkPlacement} :
    DequeAddBackCapLiveVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes) pl ⊢
      AtomLiveVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes)
        dequeAddBackCap512x4096_hints pl := by
  unfold AtomLiveVeneersLoaded
  refine Entails.trans
    (show DequeAddBackCapLiveVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes) pl ⊢
        □ DequeAddBackCapLiveVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes) pl by
      unfold DequeAddBackCapLiveVeneersLoaded; rw [pers_idem]; exact Entails.rfl)
    (pers_mono ?_)
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hlive, hven⟩ => ?_
  have hoff : r.offset = 0x48 ∨ r.offset = 0x74 ∨ r.offset = 0x84 ∨ r.offset = 0xa8 ∨
      r.offset = 0xc4 ∨ r.offset = 0x114 ∨ r.offset = 0x15c ∨ r.offset = 0x17c ∨ r.offset = 0x18c := by
    simp only [dequeAddBackCapCanonAtom, dequeAddBackCapCanonRelocs,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [isLiveAtomOffset, dequeAddBackCap512x4096_hints] at hlive
    · simp [isLiveAtomOffset, dequeAddBackCap512x4096_hints] at hlive
    · simp [isLiveAtomOffset, dequeAddBackCap512x4096_hints] at hlive
  exact DequeAddBackCapLiveVeneersLoaded.get hmem hkind hoff hven

private theorem abiCallOk_of_stackNeed_gt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hBig : 0xfffffffffffffff0 < spec.stackNeed) :
    AbiCallOk onExit entry ctx spec .sysv := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  unfold StackBelow
  refine Reaches.conseq
    (show (ctx ∗ regsOwn rb ∗ (⌜cap ≤ rb.sp.toNat⌝ ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap) ∗ spec.pre rb) ⊢
      (⌜cap ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗ spec.pre rb)) by sep_perm)
    (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun hle => ?_
  have hlt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  omega

private theorem libcxx_deque_add_back_capacity_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat) (canonAtom : CodeAtom)
    (l1 l2 : V4Fn) (hints : Arm64AtomHints) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hPos : 0 < elemSize) (hCapLt : dequeBlockCap elemSize < 4096)
    (hAtomEq : canonAtom = dequeAddBackCapCanonAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
    (hL2Eq : l2 = patchDequeAddBackCapL2 (dequeBlockCap elemSize) (dequeBlockBytes elemSize))
    (hHintsEq : hints = dequeAddBackCap512x4096_hints)
    (hCcTableEq : ccTable = dequeAddBackCap512x4096_ccTable)
    (hCcEq : cc = dequeAddBackCap512x4096_cc)
    (hChk : checkArm64Atom canonAtom ccTable hints l1 = true)
    (hNoTls : fnUsesTlsBase l1 = false)
    (hAllocEq : l2.allocas = l1.allocas)
    (hRaise : l2 = L2.raiseFn .erased l1 L2.L2Hints.default)
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) := by
  let maxCalleeStack := Nat.max (80 + memmoveStack) (Nat.max newStack delStack)
  by_cases hMaxSp : 112 + maxCalleeStack ≤ 0xfffffffffffffff0
  · let pl' := dequeAddBackCapPlacement pl real.id ebLval ebRval efLval efRval throwTarget
    have hCode' : ctx ⊢ CodeAtomLoaded canonAtom pl' := by
      rw [hAtomEq]; exact Entails.trans hCode (dequeAddBackCap_atomCodeLoaded hMatch)
    have hVen' : ctx ⊢ AtomLiveVeneersLoaded canonAtom hints pl' := by
      rw [hAtomEq, hHintsEq]
      exact Entails.trans (Entails.trans hVen (dequeAddBackCapLiveVeneersLoaded_of_match hMatch))
        atomLiveVeneers_of_dequeAddBackCap
    have hEntry' : pl'.atomAddr canonAtom.id = pl.atomAddr real.id := by
      rw [hAtomEq]; exact dequeAddBackCapPlacement_atomAddr pl real.id ebLval ebRval efLval efRval throwTarget
    have hLower : ∀ (envCtx : Arm64EnvCtx),
        envCtx.symAddr = dequeAddBackCapSymAddr (pl.atomAddr real.id) (pl.targetBase ebLval)
          (pl.targetBase ebRval) (pl.targetBase efLval) (pl.targetBase efRval)
          (pl.symAddr "_Znwm") (pl.symAddr "_ZdlPvm") →
        envCtx.callsInd = (fun _ _ _ => False) →
        envCtx.callConvs = dequeAddBackCapCcTable →
        (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
          dequeAddBackCapCcTable.lookup cId = some c →
          callConvToCallSig? c (dequeAddBackCapStackOf memmoveStack newStack delStack s) .sysv = some sig' →
          envCtx.calls s cId sp →
          ctx ⊢ FnSpecAt onExit
            (dequeAddBackCapSymAddr (pl.atomAddr real.id) (pl.targetBase ebLval)
              (pl.targetBase ebRval) (pl.targetBase efLval) (pl.targetBase efRval)
              (pl.symAddr "_Znwm") (pl.symAddr "_ZdlPvm") s)
            (V4CallSpec.toCallSpec sig' sp)) →
        Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr real.id) ctx envCtx
          (aapcs64CallConv 1 0 0 0 false) (112 + maxCalleeStack) .sysv addBackCapAbPred l2 := by
      intro envCtx _ _ _ hEnvCalls
      have hCcLookup : ccTable.lookup l1.cc = some cc := by
        have hL1Cc : l1.cc = 0 := by
          have : l2.cc = l1.cc := by rw [hRaise]; rfl
          rw [← this, hL2Eq]; dsimp only [patchDequeAddBackCapL2]; decide
        rw [hL1Cc, hCcTableEq, hCcEq, addBackCap_cc_eq]; exact addBackCap_cc0
      have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs := by
        rw [hCcEq, addBackCap_cc_eq]; intro l hl; exact hl
      have hNoJump : canonAtom.relocs.all (fun r => r.kind != .jump26) = true := by
        rw [hAtomEq]; dsimp only [dequeAddBackCapCanonAtom]; decide
      have hL1Min := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
        onExit canonAtom pl' ctx ccTable cc hints l1 envCtx maxCalleeStack
        (fun d => dequeAddBackCapStackOf memmoveStack newStack delStack d.sym)
        hCcLookup hPres hNoTls hCode' hVen' hChk
        (by
          intro d hd; rw [hHintsEq] at hd
          simp only [dequeAddBackCap512x4096_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [dequeAddBackCapStackOf, maxCalleeStack, Nat.max_def] <;> split <;> try split <;> omega)
        (by
          intro d calleeCc sig spec hd hLk hSig hCall
          rw [hHintsEq] at hd; rw [hCcTableEq] at hLk
          simp only [dequeAddBackCap512x4096_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨?_, ?_⟩
            · simpa [pl', dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym,
                LinkPlacement.isUndefWeakTarget] using hUwEbLval
            · simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, dequeAddBackCapPlacement,
                dequeSplitBufEmplaceBackLvalSym] using hFn
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨rfl, ?_⟩
            simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase, dequeAddBackCapPlacement_symAddr_new] using hFn
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨?_, ?_⟩
            · simpa [pl', dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym,
                dequeSplitBufEmplaceBackRvalSym, LinkPlacement.isUndefWeakTarget] using hUwEbRval
            · simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, dequeAddBackCapPlacement,
                dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym] using hFn
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨?_, ?_⟩
            · simpa [pl', dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym,
                dequeSplitBufEmplaceBackRvalSym, dequeSplitBufEmplaceFrontLvalSym,
                LinkPlacement.isUndefWeakTarget] using hUwEfLval
            · simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, dequeAddBackCapPlacement,
                dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
                dequeSplitBufEmplaceFrontLvalSym] using hFn
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨rfl, ?_⟩
            simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase, dequeAddBackCapPlacement_symAddr_delete] using hFn
          · have hFn := hEnvCalls _ _ calleeCc sig spec hLk hSig hCall
            refine ⟨?_, ?_⟩
            · simpa [pl', dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym,
                dequeSplitBufEmplaceBackRvalSym, dequeSplitBufEmplaceFrontLvalSym,
                dequeSplitBufEmplaceFrontRvalSym, LinkPlacement.isUndefWeakTarget] using hUwEfRval
            · simpa [pl', dequeAddBackCapSymAddr, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, dequeAddBackCapPlacement,
                dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
                dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym] using hFn)
        (by rw [hHintsEq]; intro _ h; cases h)
        (hIndStackLe := by rw [hHintsEq]; intro _ h; cases h)
        (hCallsInd := by rw [hHintsEq]; intro _ _ _ _ _ h; cases h)
        (hGotPairs := by rw [hHintsEq]; intro _ h; cases h)
        (hTlsDescRefs := by rw [hHintsEq]; intro _ h; cases h)
        (hTailTop := Or.inr (Or.inl hNoJump))
        (hIndCalls := by rw [hHintsEq]; intro _ _ _ _ h; cases h)
        (hGotRefs := by rw [hHintsEq]; intro _ h; cases h)
        (hSyms := by rw [hHintsEq]; intro _ h; cases h)
        (hNoTailAlloc := by rw [hHintsEq]; intro _ h; cases h)
        (hNoIndExt := by rw [hHintsEq]; intro _ h; cases h)
        (hNoTailInd := by rw [hHintsEq]; rfl)
        (hJumpTablesExt := by rw [hHintsEq]; intro _ h; cases h)
        (hNoStxr := hNoStxr)
      have hPersEmp : arm64V4Arch.logic.Persistent emp := pers_emp_persistent arm64V4Arch.logic
      have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp l2 l1 := by
        rw [hRaise]
        exact L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp l1 {}
          (L2.rodataCtxOk_nil arm64V4Arch emp) (L2.rawTableConsistent_empty arm64V4Arch)
      have hL2Min := Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines hAllocEq (affine_elim ctx) hRef hL1Min
      have hL2Min' : Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr real.id) ctx envCtx
          (aapcs64CallConv 1 0 0 0 false) (112 + maxCalleeStack) .sysv addBackCapAbPred l2 := by
        rw [hEntry', hCcEq, addBackCap_cc_eq, hHintsEq] at hL2Min
        intro tp rb cap post tailPost hSpAl hCap hSpGe
        obtain ⟨ab, hLay, hReach⟩ := hL2Min tp rb cap post tailPost hSpAl hCap hSpGe
        have hMaxPos : 0 < maxCalleeStack :=
          Nat.lt_of_lt_of_le (by omega : 0 < 80 + memmoveStack) (Nat.le_max_left _ _)
        exact ⟨ab, addBackCapAbPred_of_layoutMin hMaxPos hMaxSp hLay, hReach⟩
      exact hL2Min'.to_with ⟨fun _ => 16#64, by decide⟩
    exact deque_add_back_capacity_of_lower elemSize elemRep allocPre allocMid1 allocMid2 allocPost
      mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack delStack
      (pl.atomAddr real.id) (pl.targetBase ebLval) (pl.targetBase ebRval)
      (pl.targetBase efLval) (pl.targetBase efRval) (pl.symAddr "_Znwm") (pl.symAddr "_ZdlPvm")
      l2 hPos hCapLt hL2Eq hLower hEbLval hEbRval hEfRval hEfLval
      hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap
  · exact fnSpecAt_of_abiCallOk (abiCallOk_of_stackNeed_gt (by
      dsimp only [CallSpec.toAbiSpec, dequeAddBackCapSpec, CallSpec.fn1_void, CallSig.c]
      omega))

public section

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 8` (`512 × 4096`)
    `std::__1::deque<T>::__add_back_capacity()`. -/
theorem libcxx_deque_add_back_capacity_512x4096_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 512 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 512 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 512 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 512 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 512 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 512 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 8 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 8 dequeAddBackCap512x4096CanonAtom
    dequeAddBackCap512x4096_l1 dequeAddBackCap512x4096_l2 dequeAddBackCap512x4096_hints
    dequeAddBackCap512x4096_ccTable dequeAddBackCap512x4096_cc (by decide) (by decide)
    dequeAddBackCap512x4096CanonAtom_eq l2_eq_512x4096 rfl rfl rfl
    dequeAddBackCap512x4096_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 8` (`512 × 4096`). -/
theorem libcxx_deque_add_back_capacity_512x4096_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 512 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 512 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 512 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 512 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 512 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 512 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 8 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_512x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 16` (`256 × 4096`). -/
theorem libcxx_deque_add_back_capacity_256x4096_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 256 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 256 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 256 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 256 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 256 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 256 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 16 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 16 dequeAddBackCap256x4096CanonAtom
    dequeAddBackCap256x4096_l1 dequeAddBackCap256x4096_l2 dequeAddBackCap256x4096_hints
    dequeAddBackCap256x4096_ccTable dequeAddBackCap256x4096_cc (by decide) (by decide)
    dequeAddBackCap256x4096CanonAtom_eq l2_eq_256x4096 hints_eq_256x4096 ccTable_eq_256x4096 (by decide)
    dequeAddBackCap256x4096_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 16` (`256 × 4096`). -/
theorem libcxx_deque_add_back_capacity_256x4096_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 256 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 256 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 256 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 256 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 256 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 256 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 16 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_256x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 24` (`170 × 4080`). -/
theorem libcxx_deque_add_back_capacity_170x4080_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 170 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 170 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 170 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 170 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 170 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 170 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 24 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 24 dequeAddBackCap170x4080CanonAtom
    dequeAddBackCap170x4080_l1 dequeAddBackCap170x4080_l2 dequeAddBackCap170x4080_hints
    dequeAddBackCap170x4080_ccTable dequeAddBackCap170x4080_cc (by decide) (by decide)
    dequeAddBackCap170x4080CanonAtom_eq l2_eq_170x4080 hints_eq_170x4080 ccTable_eq_170x4080 (by decide)
    dequeAddBackCap170x4080_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 24` (`170 × 4080`). -/
theorem libcxx_deque_add_back_capacity_170x4080_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 170 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 170 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 170 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 170 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 170 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 170 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 24 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_170x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 32` (`128 × 4096`). -/
theorem libcxx_deque_add_back_capacity_128x4096_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 128 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 128 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 128 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 128 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 128 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 128 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 32 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 32 dequeAddBackCap128x4096CanonAtom
    dequeAddBackCap128x4096_l1 dequeAddBackCap128x4096_l2 dequeAddBackCap128x4096_hints
    dequeAddBackCap128x4096_ccTable dequeAddBackCap128x4096_cc (by decide) (by decide)
    dequeAddBackCap128x4096CanonAtom_eq l2_eq_128x4096 hints_eq_128x4096 ccTable_eq_128x4096 (by decide)
    dequeAddBackCap128x4096_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 32` (`128 × 4096`). -/
theorem libcxx_deque_add_back_capacity_128x4096_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 128 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 128 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 128 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 128 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 128 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 128 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 32 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_128x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 40` (`102 × 4080`). -/
theorem libcxx_deque_add_back_capacity_102x4080_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 102 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 102 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 102 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 102 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 102 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 102 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 40 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 40 dequeAddBackCap102x4080CanonAtom
    dequeAddBackCap102x4080_l1 dequeAddBackCap102x4080_l2 dequeAddBackCap102x4080_hints
    dequeAddBackCap102x4080_ccTable dequeAddBackCap102x4080_cc (by decide) (by decide)
    dequeAddBackCap102x4080CanonAtom_eq l2_eq_102x4080 hints_eq_102x4080 ccTable_eq_102x4080 (by decide)
    dequeAddBackCap102x4080_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 40` (`102 × 4080`). -/
theorem libcxx_deque_add_back_capacity_102x4080_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 102 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 102 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 102 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 102 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 102 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 102 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 40 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_102x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 48` (`85 × 4080`). -/
theorem libcxx_deque_add_back_capacity_85x4080_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 85 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 85 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 85 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 85 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 85 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 85 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 48 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 48 dequeAddBackCap85x4080CanonAtom
    dequeAddBackCap85x4080_l1 dequeAddBackCap85x4080_l2 dequeAddBackCap85x4080_hints
    dequeAddBackCap85x4080_ccTable dequeAddBackCap85x4080_cc (by decide) (by decide)
    dequeAddBackCap85x4080CanonAtom_eq l2_eq_85x4080 hints_eq_85x4080 ccTable_eq_85x4080 (by decide)
    dequeAddBackCap85x4080_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 48` (`85 × 4080`). -/
theorem libcxx_deque_add_back_capacity_85x4080_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 85 4080 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 85 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 85 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4080 newStack))
    (hNewMap : startIdx < 85 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 85 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4080 newStack))
    (hDelMap : startIdx < 85 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 48 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_85x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Allocator-parametric `FnSpecAt` contract for `elemSize = 64` (`64 × 4096`). -/
theorem libcxx_deque_add_back_capacity_64x4096_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 64 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 64 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 64 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 64 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 64 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 64 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block 64 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_canon_fnSpecAt 64 dequeAddBackCap64x4096CanonAtom
    dequeAddBackCap64x4096_l1 dequeAddBackCap64x4096_l2 dequeAddBackCap64x4096_hints
    dequeAddBackCap64x4096_ccTable dequeAddBackCap64x4096_cc (by decide) (by decide)
    dequeAddBackCap64x4096CanonAtom_eq l2_eq_64x4096 hints_eq_64x4096 ccTable_eq_64x4096 (by decide)
    dequeAddBackCap64x4096_atom_ok (by decide) (by decide) rfl hMatch
    block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
    blocks xs memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Allocator-parametric `AbiCallOk` contract for `elemSize = 64` (`64 × 4096`). -/
theorem libcxx_deque_add_back_capacity_64x4096_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom 64 4096 real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : 64 ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < 64 → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx (dequeNewSpec allocPre allocPost block 4096 newStack))
    (hNewMap : startIdx < 64 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < 64 → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block 4096 newStack))
    (hDelMap : startIdx < 64 → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block 64 elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_64x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Unified dispatch `FnSpecAt` theorem covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hStd
  rcases hStd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact libcxx_deque_add_back_capacity_512x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_256x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_170x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_128x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_102x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_85x4080_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · exact libcxx_deque_add_back_capacity_64x4096_fnSpecAt hMatch block elemRep allocPre allocMid1
      allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack newStack
      delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Unified dispatch `AbiCallOk` theorem covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_std_fnSpecAt elemSize hStd hMatch block elemRep allocPre
      allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack
      newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval hNoAlloc hNewBlkDirect hNewMap
      hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Post-call `mallocng` physical budget after `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapCxxAbiPhysOut (elemSize mapCap numBlocks startIdx physAvail : Nat) : Nat :=
  let B := dequeBlockCap elemSize
  let blkBytes := dequeBlockBytes elemSize
  if B ≤ startIdx then physAvail
  else if numBlocks < mapCap then physAvail - Mallocng.Pure.mallocPhysCost blkBytes
  else
    let afterAllocs :=
      physAvail - Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap mapCap) -
        Mallocng.Pure.mallocPhysCost blkBytes
    if mapCap = 0 then afterAllocs
    else afterAllocs + Mallocng.Pure.freePhysRefund (8 * mapCap)

/-- Post-call `mallocng` slot budget after `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapCxxAbiSlotsOut (elemSize mapCap numBlocks startIdx slotsAvail : Nat) : Nat :=
  let B := dequeBlockCap elemSize
  let blkBytes := dequeBlockBytes elemSize
  if B ≤ startIdx then slotsAvail
  else if numBlocks < mapCap then slotsAvail - Mallocng.Pure.mallocSlotsCost blkBytes
  else
    slotsAvail - Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap mapCap) -
      Mallocng.Pure.mallocSlotsCost blkBytes

/-- Non-OOM budget guard for `std::__1::deque<T>::__add_back_capacity()` under `CxxAbiIface`. -/
@[expose] def dequeAddBackCapCxxAbiFits (elemSize mapCap numBlocks startIdx physAvail slotsAvail : Nat) : Prop :=
  let B := dequeBlockCap elemSize
  let blkBytes := dequeBlockBytes elemSize
  if B ≤ startIdx then True
  else if numBlocks < mapCap then
    blkBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost blkBytes ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost blkBytes ≤ slotsAvail
  else
    8 * splitBufGrowCap mapCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    blkBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap mapCap) + Mallocng.Pure.mallocPhysCost blkBytes ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap mapCap) + Mallocng.Pure.mallocSlotsCost blkBytes ≤ slotsAvail

end -- public section

private theorem dequeNewSpec_of_cxxAbi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (sz physAvail slotsAvail : Nat) (hPos : 0 < sz)
    (hMax : sz ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost sz ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost sz ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (dequeNewSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost sz)
                  (slotsAvail - Mallocng.Pure.mallocSlotsCost sz))
        cxx.Block sz cxx.newStackNeed) := by
  rw [AbiCallOk.def_iff]
  intro rb stk hsp hstk
  dsimp only [dequeNewSpec]
  refine Reaches.conseq
    (show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗ ⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗ cxx.Heap physAvail slotsAvail) ⊢
      (⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗ cxx.Heap physAvail slotsAvail)) by sep_perm)
    (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hSzLt : sz < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hx0Nat : rb.x0.toNat = sz := by rw [hx0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hSzLt
  have hReqEq : max rb.x0.toNat 1 = sz := by rw [hx0Nat]; omega
  have hBase := cxx.new_ok_in_ctx hCxx physAvail slotsAvail rb stk hsp hstk
  refine Reaches.conseq ?_ ?_ hBase
  · dsimp only [cxxNewNonOomSpec]; rw [hReqEq]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ Entails.rfl))))
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [cxxNewNonOomSpec]; rw [hReqEq]
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hne, by omega⟩ Entails.rfl

private theorem dequeDeleteSizedSpec_of_cxxAbi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (ptr : BitVec 64) (sz physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (dequeDeleteSizedSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail + Mallocng.Pure.freePhysRefund sz) slotsAvail)
        cxx.Block ptr sz cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hCxx (cxx.delete_sized_block_ok ptr sz physAvail slotsAvail)
  refine AbiCallOk.conseq
    (spec := Mallocng.freeBlockBudgetSpec cxx.Heap cxx.Block ptr sz physAvail slotsAvail cxx.deleteStackNeed)
    (spec' := dequeDeleteSizedSpec (cxx.Heap physAvail slotsAvail)
      (cxx.Heap (physAvail + Mallocng.Pure.freePhysRefund sz) slotsAvail)
      cxx.Block ptr sz cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl) hDel
  intro rb
  dsimp only [dequeDeleteSizedSpec, Mallocng.freeBlockBudgetSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl

public section

/-- `CxxAbiIface`-specialized `FnSpecAt` contract covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec cxx.Block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed) := by
  have hElemPos : 0 < elemSize := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hStd
    rcases hStd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hBlkPos : 0 < dequeBlockBytes elemSize := dequeBlockBytes_pos hElemPos
  have hMapGrowPos : 0 < 8 * splitBufGrowCap mapCap := by
    simp only [splitBufGrowCap]; split <;> omega
  let p1 := physAvail - Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap mapCap)
  let s1 := slotsAvail - Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap mapCap)
  let p2 := p1 - Mallocng.Pure.mallocPhysCost (dequeBlockBytes elemSize)
  let s2 := s1 - Mallocng.Pure.mallocSlotsCost (dequeBlockBytes elemSize)
  refine libcxx_deque_add_back_capacity_std_fnSpecAt elemSize hStd hMatch cxx.Block elemRep
    (cxx.Heap physAvail slotsAvail) (cxx.Heap p1 s1) (cxx.Heap p2 s2)
    (cxx.Heap
      (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
      (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
    mapFirst mapCap frontSpare startIdx blocks xs memmoveStack cxx.newStackNeed cxx.deleteStackNeed
    hCode hVen hEbLval hEbRval hEfRval hEfLval ?_ ?_ ?_ ?_ ?_
    hUwEbLval hUwEbRval hUwEfLval hUwEfRval
  · intro hRot
    simp only [dequeAddBackCapCxxAbiPhysOut, dequeAddBackCapCxxAbiSlotsOut, hRot, ↓reduceIte]
    exact Entails.rfl
  · intro hNoRot hNoGrow
    have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
    unfold dequeAddBackCapCxxAbiFits at hFits
    simp only [hNotGe, ↓reduceIte, hNoGrow] at hFits
    simp only [dequeAddBackCapCxxAbiPhysOut, dequeAddBackCapCxxAbiSlotsOut, hNotGe, ↓reduceIte, hNoGrow]
    exact dequeNewSpec_of_cxxAbi cxx hCxx (dequeBlockBytes elemSize) physAvail slotsAvail
      hBlkPos hFits.1 hFits.2.1 hFits.2.2
  · intro hNoRot hLenEq
    have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
    have hNotLt : ¬ blocks.length < mapCap := by omega
    unfold dequeAddBackCapCxxAbiFits at hFits
    simp only [hNotGe, ↓reduceIte, hNotLt] at hFits
    exact dequeNewSpec_of_cxxAbi cxx hCxx (8 * splitBufGrowCap mapCap) physAvail slotsAvail
      hMapGrowPos hFits.1 (by omega) (by omega)
  · intro hNoRot hLenEq
    have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
    have hNotLt : ¬ blocks.length < mapCap := by omega
    unfold dequeAddBackCapCxxAbiFits at hFits
    simp only [hNotGe, ↓reduceIte, hNotLt] at hFits
    by_cases hCap0 : mapCap = 0
    · simp only [hCap0, ↓reduceIte, dequeAddBackCapCxxAbiPhysOut, dequeAddBackCapCxxAbiSlotsOut,
        hNotGe, p1, s1]
      exact dequeNewSpec_of_cxxAbi cxx hCxx (dequeBlockBytes elemSize)
        (physAvail - Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap 0))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap 0))
        hBlkPos hFits.2.1 (by rw [hCap0] at hFits; omega) (by rw [hCap0] at hFits; omega)
    · simp only [hCap0, ↓reduceIte]
      exact dequeNewSpec_of_cxxAbi cxx hCxx (dequeBlockBytes elemSize) p1 s1
        hBlkPos hFits.2.1 (by omega) (by omega)
  · intro hNoRot hLenEq hCap0
    have hNotGe : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
    have hNotLt : ¬ blocks.length < mapCap := by omega
    simp only [dequeAddBackCapCxxAbiPhysOut, dequeAddBackCapCxxAbiSlotsOut, hNotGe, ↓reduceIte,
      hNotLt, hCap0]
    exact dequeDeleteSizedSpec_of_cxxAbi cxx hCxx mapFirst (8 * mapCap) p2 s2

/-- `CxxAbiIface`-specialized `AbiCallOk` contract covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec cxx.Block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_deque_add_back_capacity_std_cxxAbi_fnSpecAt elemSize hStd hMatch cxx hCxx elemRep
      mapFirst mapCap frontSpare startIdx blocks xs physAvail slotsAvail memmoveStack hFits
      hCode hVen hEbLval hEbRval hEfRval hEfLval hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Existential `CxxDequeAt` postcondition corollary (`dequeAddBackCapAtSpec`) covering all 7
    standard canonical element sizes (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_at_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapAtSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  fnSpecAt_dequeAddBackCapAt_of_raw
    (libcxx_deque_add_back_capacity_std_fnSpecAt elemSize hStd hMatch block elemRep
      allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs
      memmoveStack newStack delStack hCode hVen hEbLval hEbRval hEfRval hEfLval
      hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- `CxxAbiIface`-specialized existential `CxxDequeAt` corollary (`dequeAddBackCapAtSpec`) covering
    all 7 standard canonical element sizes (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_at_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type} {real : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hEbLval : ∀ (fs' : Nat) (bs' : List (BitVec 64)) (blk : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebLval)
        (splitBufPtrEmplaceBackNoReallocSpec cxx.Block mapFirst mapCap fs' bs' .full blk memmoveStack))
    (hEbRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase ebRval)
        (splitBufPtrEmplaceBackFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfRval : ∀ bNew : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.targetBase efRval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block mapFirst mapCap frontSpare blocks .full bNew))
    (hEfLval : ∀ (newFirst bNew : BitVec 64) (k : Nat) (_hk : 0 < k) (_hle : k ≤ blocks.length),
      ctx ⊢ FnSpecAt onExit (pl.targetBase efLval)
        (splitBufPtrEmplaceFrontFastSpec cxx.Block newFirst (splitBufGrowCap mapCap) k
          (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))))
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapAtSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed) :=
  fnSpecAt_dequeAddBackCapAt_of_raw
    (libcxx_deque_add_back_capacity_std_cxxAbi_fnSpecAt elemSize hStd hMatch cxx hCxx elemRep
      mapFirst mapCap frontSpare startIdx blocks xs physAvail slotsAvail memmoveStack hFits
      hCode hVen hEbLval hEbRval hEfRval hEfLval hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

end -- public section

end VerifiedLibraries.Libcxx.Deque
