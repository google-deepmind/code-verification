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
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Atoms

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import ProofLib.Arm64.Object.PlacementTransport

/-!
# Immediate-Parametric LLVM `libc++` `std::__tree::__tree_deleter::operator()` Proof

Placement-generic, node-size-parametric, payload-parametric, and allocator-parametric
`ProofLib.ABI.V2` (`FnSpecAt` / `AbiCallOk`) verification of LLVM 22 `libc++` POD
`std::__1::__tree::__tree_deleter::operator()(__node_pointer __nd)` (`rbTreeDeleterCanonAtom`,
`80` B, `20` insns, `2` `.call26` relocs: `+0x24` recursive self-call, `+0x34` `_ZdlPvm`):
- Works for **any** `nodeSize : Nat` with `32 ≤ nodeSize`, `nodeSize < 65536`, `nodeSize % 8 = 0`
  (covering 48-byte set nodes, 72-byte / 80-byte / 88-byte map nodes, and arbitrary POD nodes
  in one theorem via exact AArch64 `MOVZ W1, #nodeSize` decoding).
- Works for **any** payload predicate `pay : BitVec 64 → α → SepProp` reclaiming to
  `ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize` (with convenience
  specializations for `rbNodePayWithPad` taking `valPay p a ⊢ |==> ptsToUninit p (nodeSize - 32)`
  and for full `CxxRbPtrTreeAt`).
- Works for **any** allocator model via `allocState : Nat → SepProp`, stepping
  `allocState k → allocState (k + t.size)` across `_ZdlPvm(node, nodeSize)` calls with stack
  usage `48 * t.leftDepth + deleteStack`.
- Supports both direct `bl` calls and linker range-extension veneers via
  `RbTreeDeleterLiveVeneersLoaded` and `AtomVeneersLoaded`.
-/

set_option autoImplicit false
set_option maxRecDepth 400000

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure

/-! ## 1. Exact AArch64 `MOVZ W1, #nodeSize` Decoding & Stepping -/

private theorem and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hsub : M' &&& M = M') (hval : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M'
      = u &&& (M &&& M') := by rw [BitVec.and_comm M M', hsub]
    _ = (u &&& M) &&& M' := (BitVec.and_assoc u M M').symm
    _ = V &&& M' := by rw [hu]
    _ = V' := hval

private theorem getLsbD_of_mask {u M V : BitVec 32} {i : Nat}
    (hu : u &&& M = V) (hm : M.getLsbD i = true) :
    u.getLsbD i = V.getLsbD i := by
  have h := congrArg (fun x => x.getLsbD i) hu
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at h
  exact h

private theorem extractLsb'_of_mask {u M V : BitVec 32} {lo len : Nat}
    (hu : u &&& M = V) (hm : M.extractLsb' lo len = BitVec.allOnes len) :
    u.extractLsb' lo len = V.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmi : M.getLsbD (lo + i) = true := by
    have h := congrArg (fun x => x.getLsbD i) hm
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hi, decide_true,
      Bool.true_and] at h
    exact h
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_of_mask hu hmi

private theorem getLsbD_ofNat32_false_ge {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    (BitVec.ofNat 32 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    rfl
  · simp [h32]

private theorem getLsbD_ofNat32_eq {n k i : Nat} (hi : i < k) (hk : k ≤ 32) :
    (BitVec.ofNat 32 n).getLsbD i = (BitVec.ofNat k n).getLsbD i := by
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hi, show i < 32 by omega]

private theorem nat_and_ffff_eq_mod (n : Nat) : n &&& 0xFFFF = n % 65536 := by
  have h := Nat.and_two_pow_sub_one_eq_mod n 16
  simpa using h

private theorem movW1Word_and_hdr (nodeSize : Nat) :
    rbTreeDeleterMovW1Word nodeSize &&& 0xffe0001f#32 = 0x52800001#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold rbTreeDeleterMovW1Word
  rw [nat_and_ffff_eq_mod]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h5 : i < 5
  · have hm : (0xffe0001f#32).getLsbD i = true :=
      (show ∀ j < 5, (0xffe0001f#32).getLsbD j = true by decide) i h5
    simp [h5, hm]
  · by_cases h21 : i < 21
    · have hm : (0xffe0001f#32).getLsbD i = false :=
        (show ∀ j < 21, 5 ≤ j → (0xffe0001f#32).getLsbD j = false by decide) i h21 (by omega)
      have hv : (0x52800001#32).getLsbD i = false :=
        (show ∀ j < 21, 5 ≤ j → (0x52800001#32).getLsbD j = false by decide) i h21 (by omega)
      simp [hm, hv]
    · have himm : (BitVec.ofNat 32 (nodeSize % 65536)).getLsbD (i - 5) = false :=
        getLsbD_ofNat32_false_ge (k := 16) (Nat.mod_lt _ (by decide)) (by omega)
      have hm : (0xffe0001f#32).getLsbD i = true :=
        (show ∀ j < 32, 21 ≤ j → (0xffe0001f#32).getLsbD j = true by decide) i hi (by omega)
      simp [h5, himm, hm]

private theorem beq_false_of_hdr_ne {u M V target : BitVec 32}
    (hu : u &&& M = V) (hne : target &&& M ≠ V) : (u == target) = false :=
  beq_false_of_ne fun heq => hne (heq ▸ hu)

private theorem beq_false_of_and_ne {u M V M' target : BitVec 32}
    (hu : u &&& M = V) (hsub : M' &&& M = M') (hne : target &&& M' ≠ V &&& M') :
    (u &&& M' == target) = false := by
  refine beq_false_of_ne fun heq => hne ?_
  have h1 := and_submask hu hsub rfl
  have h2 : (u &&& M') &&& M' = u &&& M' := by
    rw [BitVec.and_assoc, BitVec.and_self]
  rw [← heq, h2, h1]

private theorem decode_movW1Word (nodeSize : Nat) (hsz : nodeSize < 65536) :
    Arm64.decode (rbTreeDeleterMovW1Word nodeSize) =
      some (.moveWide .W32 .MOVZ (Reg.fromZRBits 1#5) (BitVec.ofNat 16 nodeSize) 0) := by
  have hu := movW1Word_and_hdr nodeSize
  have h1 := beq_false_of_hdr_ne hu (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne hu (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c : (rbTreeDeleterMovW1Word nodeSize &&& 0xfffff01f#32 == 0xd503201f#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have hsub := congrArg (· &&& 0xffe0001f#32) heq
    have hlhs : (rbTreeDeleterMovW1Word nodeSize &&& 0xfffff01f#32) &&& 0xffe0001f#32 =
        0x52800001#32 := by
      rw [BitVec.and_assoc, show (0xfffff01f#32 &&& 0xffe0001f#32) = 0xffe0001f#32 by decide, hu]
    rw [hlhs] at hsub
    exact absurd hsub (by decide)
  have h2d : (rbTreeDeleterMovW1Word nodeSize &&& 0xffff0000#32 == 0x00000000#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have hsub := congrArg (· &&& 0xffe00000#32) heq
    have hlhs : (rbTreeDeleterMovW1Word nodeSize &&& 0xffff0000#32) &&& 0xffe00000#32 =
        0x52800000#32 := by
      rw [BitVec.and_assoc, show (0xffff0000#32 &&& 0xffe00000#32) = 0xffe00000#32 by decide]
      exact and_submask hu rfl rfl
    rw [hlhs] at hsub
    exact absurd hsub (by decide)
  have h2e : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32 == 0xd50b7420#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have hsub := congrArg (· &&& 0xffe00000#32) heq
    have hlhs : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32) &&& 0xffe00000#32 =
        0x52800000#32 := by
      rw [BitVec.and_assoc, show (0xffffffe0#32 &&& 0xffe00000#32) = 0xffe00000#32 by decide]
      exact and_submask hu rfl rfl
    rw [hlhs] at hsub
    exact absurd hsub (by decide)
  have h2f : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32 == 0xd50b7b20#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have hsub := congrArg (· &&& 0xffe00000#32) heq
    have hlhs : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32) &&& 0xffe00000#32 =
        0x52800000#32 := by
      rw [BitVec.and_assoc, show (0xffffffe0#32 &&& 0xffe00000#32) = 0xffe00000#32 by decide]
      exact and_submask hu rfl rfl
    rw [hlhs] at hsub
    exact absurd hsub (by decide)
  have h2g : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32 == 0xd50b7520#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have hsub := congrArg (· &&& 0xffe00000#32) heq
    have hlhs : (rbTreeDeleterMovW1Word nodeSize &&& 0xffffffe0#32) &&& 0xffe00000#32 =
        0x52800000#32 := by
      rw [BitVec.and_assoc, show (0xffffffe0#32 &&& 0xffe00000#32) = 0xffe00000#32 by decide]
      exact and_submask hu rfl rfl
    rw [hlhs] at hsub
    exact absurd hsub (by decide)
  have h3 : (rbTreeDeleterMovW1Word nodeSize &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask hu (M' := 0x1f000000#32) (V' := 0x12000000#32) rfl rfl]; rfl
  have h4 : (rbTreeDeleterMovW1Word nodeSize &&& 0x1f800000#32 == 0x11000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have h5 : (rbTreeDeleterMovW1Word nodeSize &&& 0x1f800000#32 == 0x12000000#32) = false := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have h6 : (rbTreeDeleterMovW1Word nodeSize &&& 0x1f800000#32 == 0x12800000#32) = true := by
    rw [and_submask hu (M' := 0x1f800000#32) (V' := 0x12800000#32) rfl rfl]; rfl
  have hsf : (rbTreeDeleterMovW1Word nodeSize).getLsbD 31 = false := getLsbD_of_mask hu rfl
  have hopc : (rbTreeDeleterMovW1Word nodeSize).extractLsb' 29 2 = 2#2 :=
    extractLsb'_of_mask hu rfl
  have hhw : (rbTreeDeleterMovW1Word nodeSize).extractLsb' 21 2 = 0#2 :=
    extractLsb'_of_mask hu rfl
  have hrd : (rbTreeDeleterMovW1Word nodeSize).extractLsb' 0 5 = 1#5 :=
    extractLsb'_of_mask hu rfl
  have himm16 : (rbTreeDeleterMovW1Word nodeSize).extractLsb' 5 16 = BitVec.ofNat 16 nodeSize := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold rbTreeDeleterMovW1Word
    rw [nat_and_ffff_eq_mod, Nat.mod_eq_of_lt hsz]
    have hbase : (0x52800001#32).getLsbD (5 + i) = false :=
      (show ∀ j < 16, (0x52800001#32).getLsbD (5 + j) = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show ¬ (5 + i < 5) by omega, hbase, decide_true,
      decide_false, Bool.true_and, Bool.not_false, Bool.false_or, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq hi (by decide)
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h2f, h2g, h3, h4, h5, h6, hsf, hopc, hhw, hrd, himm16,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem step_movW1Word_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {nodeSize : Nat} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsz : nodeSize < 65536)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (rbTreeDeleterMovW1Word nodeSize)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits 1#5) (BitVec.ofNat 64 nodeSize)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.moveWide .W32 .MOVZ (Reg.fromZRBits 1#5) (BitVec.ofNat 16 nodeSize) 0) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits 1#5) (BitVec.ofNat 64 nodeSize)) := by
    dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
    have hval : (((BitVec.ofNat 16 nodeSize).zeroExtend 64 <<< 0).truncate 32).zeroExtend 64 =
        BitVec.ofNat 64 nodeSize := by
      apply BitVec.eq_of_toNat_eq
      change (((BitVec.setWidth 64 (BitVec.ofNat 16 nodeSize) <<< 0).setWidth 32).setWidth 64).toNat =
        (BitVec.ofNat 64 nodeSize).toNat
      simp only [BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 64)]
    rw [hval]
  exact Reaches.step_pure_in_ctx hcode halign (decode_movW1Word nodeSize hsz) heval hcont

/-! ## 2. Relocation-Free Sub-Atoms & Call-Site Extraction for `rbTreeDeleterCanonAtom` -/

private def delHeadId : AtomId := AtomId.mk "libcxx_rbtree_del_sub" 0
private def delMidId : AtomId := AtomId.mk "libcxx_rbtree_del_sub" 1
private def delTailId : AtomId := AtomId.mk "libcxx_rbtree_del_sub" 2

private def delHeadAtom : CodeAtom := {
  id := delHeadId,
  debugName := "rbTreeDeleter_head_0x00_0x24",
  align := 4,
  bytes := [
    0x61#8, 0x02#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x81#8, 0x02#8, 0x40#8, 0xf9#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8
  ],
  relocs := []
}

private def delMidAtom : CodeAtom := {
  id := delMidId,
  debugName := "rbTreeDeleter_mid_0x28_0x30",
  align := 4,
  bytes := [
    0x95#8, 0x06#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8
  ],
  relocs := []
}

private def delTailAtom : CodeAtom := {
  id := delTailId,
  debugName := "rbTreeDeleter_tail_0x38_0x50",
  align := 4,
  bytes := [
    0xf4#8, 0x03#8, 0x15#8, 0xaa#8, 0x15#8, 0xff#8, 0xff#8, 0xb5#8,
    0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := []
}

private def delSubPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun a =>
      if a == delHeadId then pl.atomAddr canonRbTreeDeleterId
      else if a == delMidId then pl.atomAddr canonRbTreeDeleterId + 0x28#64
      else if a == delTailId then pl.atomAddr canonRbTreeDeleterId + 0x38#64
      else pl.atomAddr a }

private theorem rbTreeDeleterCanonAtom_bytes_len (nodeSize : Nat) :
    (rbTreeDeleterCanonAtom nodeSize).bytes.length = 80 := by
  simp [rbTreeDeleterCanonAtom, rbTreeDeleterPrefixBytes, rbTreeDeleterSuffixBytes]

private theorem rbTreeDeleterCanonAtom_head_slice (nodeSize : Nat) :
    ((rbTreeDeleterCanonAtom nodeSize).bytes.drop 0).take 36 = delHeadAtom.bytes := by
  have h1 : (rbTreeDeleterPrefixBytes ++
      Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize) ++ rbTreeDeleterSuffixBytes).take 36 =
      rbTreeDeleterPrefixBytes.take 36 := by
    rw [List.append_assoc, List.take_append_of_le_length (by decide)]
  simp only [rbTreeDeleterCanonAtom, List.drop_zero, h1]
  decide

private theorem rbTreeDeleterCanonAtom_mid_slice (nodeSize : Nat) :
    ((rbTreeDeleterCanonAtom nodeSize).bytes.drop 40).take 8 = delMidAtom.bytes := by
  have h1 : ((rbTreeDeleterPrefixBytes ++
      Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize) ++ rbTreeDeleterSuffixBytes).drop 40).take 8 =
      (rbTreeDeleterPrefixBytes.drop 40).take 8 := by
    rw [List.append_assoc, List.drop_append_of_le_length (by decide),
      List.take_append_of_le_length (by decide)]
  simp only [rbTreeDeleterCanonAtom, h1]
  decide

private theorem rbTreeDeleterCanonAtom_tail_slice (nodeSize : Nat) :
    ((rbTreeDeleterCanonAtom nodeSize).bytes.drop 56).take 24 = delTailAtom.bytes := by
  have hlen : (rbTreeDeleterPrefixBytes ++
      Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize)).length = 52 := by
    simp [rbTreeDeleterPrefixBytes]
  have hdrop : (rbTreeDeleterPrefixBytes ++
      Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize) ++ rbTreeDeleterSuffixBytes).drop 56 =
      rbTreeDeleterSuffixBytes.drop 4 := by
    rw [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [rbTreeDeleterCanonAtom, hdrop]
  decide

private theorem word32OfBytesLE_eq_of_getElem? {xs ys : List (BitVec 8)} {o1 o2 : Nat}
    (h : ∀ k < 4, xs[o1 + k]? = ys[o2 + k]?) :
    word32OfBytesLE xs o1 = word32OfBytesLE ys o2 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  unfold Arm64.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, h0, h1, h2, h3]

private theorem rbTreeDeleterCanonAtom_word30 (nodeSize : Nat) :
    word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 0x30 =
      rbTreeDeleterMovW1Word nodeSize := by
  have h1 : word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 48 =
      word32OfBytesLE (Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize)) 0 := by
    refine word32OfBytesLE_eq_of_getElem? fun k hk => ?_
    simp only [rbTreeDeleterCanonAtom, List.append_assoc, Nat.zero_add]
    have hpref : rbTreeDeleterPrefixBytes.length = 48 := by decide
    rw [List.getElem?_append_right (by omega), hpref, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp; omega)]
  rw [h1]
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 (rbTreeDeleterMovW1Word nodeSize)

private theorem rbTreeDeleterCanonAtom_word24 (nodeSize : Nat) :
    word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 0x24 &&& 0xfc000000#32 =
      0x94000000#32 := by
  have h1 : word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 36 =
      word32OfBytesLE rbTreeDeleterPrefixBytes 36 := by
    refine word32OfBytesLE_eq_of_getElem? fun k hk => ?_
    simp only [rbTreeDeleterCanonAtom, List.append_assoc]
    have hpref : rbTreeDeleterPrefixBytes.length = 48 := by decide
    rw [List.getElem?_append_left (by omega)]
  rw [h1]
  decide

private theorem rbTreeDeleterCanonAtom_word34 (nodeSize : Nat) :
    word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 0x34 &&& 0xfc000000#32 =
      0x94000000#32 := by
  have h1 : word32OfBytesLE (rbTreeDeleterCanonAtom nodeSize).bytes 52 =
      word32OfBytesLE rbTreeDeleterSuffixBytes 0 := by
    refine word32OfBytesLE_eq_of_getElem? fun k hk => ?_
    have hlen : (rbTreeDeleterPrefixBytes ++
        Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize)).length = 52 := by
      simp [rbTreeDeleterPrefixBytes]
    simp only [rbTreeDeleterCanonAtom, Nat.zero_add]
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  rw [h1]
  decide

private theorem delHeadLoaded_of_deleter (nodeSize : Nat) (pl : LinkPlacement) :
    CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl ⊢
      CodeAtomLoaded delHeadAtom (delSubPl pl) := by
  refine CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 0)
    (by simp [delSubPl, delHeadAtom, delHeadId, rbTreeDeleterCanonAtom]) rfl ?_
  have hlen := rbTreeDeleterCanonAtom_bytes_len nodeSize
  have hsl := rbTreeDeleterCanonAtom_head_slice nodeSize
  have hsubLen : delHeadAtom.bytes.length = 36 := rfl
  rw [hlen, hsubLen, hsl]
  dsimp only [rbTreeDeleterCanonAtom]
  decide

private theorem delMidLoaded_of_deleter (nodeSize : Nat) (pl : LinkPlacement) :
    CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl ⊢
      CodeAtomLoaded delMidAtom (delSubPl pl) := by
  refine CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 0x28)
    (by simp [delSubPl, delMidAtom, delMidId, delHeadId, rbTreeDeleterCanonAtom]) rfl ?_
  have hlen := rbTreeDeleterCanonAtom_bytes_len nodeSize
  have hsl := rbTreeDeleterCanonAtom_mid_slice nodeSize
  have hsubLen : delMidAtom.bytes.length = 8 := rfl
  rw [hlen, hsubLen, hsl]
  dsimp only [rbTreeDeleterCanonAtom]
  decide

private theorem delTailLoaded_of_deleter (nodeSize : Nat) (pl : LinkPlacement) :
    CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl ⊢
      CodeAtomLoaded delTailAtom (delSubPl pl) := by
  refine CodeAtomLoaded.sliceSubAtom_noReloc (startOff := 0x38)
    (by simp [delSubPl, delTailAtom, delTailId, delMidId, delHeadId, rbTreeDeleterCanonAtom]) rfl ?_
  have hlen := rbTreeDeleterCanonAtom_bytes_len nodeSize
  have hsl := rbTreeDeleterCanonAtom_tail_slice nodeSize
  have hsubLen : delTailAtom.bytes.length = 24 := rfl
  rw [hlen, hsubLen, hsl]
  dsimp only [rbTreeDeleterCanonAtom]
  decide

private theorem delMovW1Loaded_of_deleter (nodeSize : Nat) (pl : LinkPlacement) :
    CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl ⊢
      ⌜(pl.atomAddr canonRbTreeDeleterId + 0x30#64).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr canonRbTreeDeleterId + 0x30#64)
          (leBytes32 (rbTreeDeleterMovW1Word nodeSize)) := by
  have h := codeAtomLoaded_word_noReloc (atom := rbTreeDeleterCanonAtom nodeSize) (pl := pl)
    (off := 0x30) (by decide) (by rw [rbTreeDeleterCanonAtom_bytes_len]; omega)
    (by dsimp only [rbTreeDeleterCanonAtom]; decide)
    (by dsimp only [rbTreeDeleterCanonAtom]; decide)
  rw [rbTreeDeleterCanonAtom_word30] at h
  exact h

/-! ## 3. Unspilled Callee-Saved Register Tracking -/

private def DelUnspilled (rb0 rb : MachineRegs) : Prop :=
  rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem DelUnspilled.step_cs {rb0 rb1 rb2 : MachineRegs}
    (hcs : CalleeSavedPreservedFor .sysv rb1 rb2) (h : DelUnspilled rb0 rb1) :
    DelUnspilled rb0 rb2 := by
  rcases h with ⟨h22, h23, h24, h25, h26, h27, h28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hcs.x22_eq.trans h22, hcs.x23_eq.trans h23, hcs.x24_eq.trans h24,
    hcs.x25_eq.trans h25, hcs.x26_eq.trans h26, hcs.x27_eq.trans h27, hcs.x28_eq.trans h28,
    hcs.d8_eq.trans d8, hcs.d9_eq.trans d9, hcs.d10_eq.trans d10, hcs.d11_eq.trans d11,
    hcs.d12_eq.trans d12, hcs.d13_eq.trans d13, hcs.d14_eq.trans d14, hcs.d15_eq.trans d15⟩

private theorem DelUnspilled.merge {rb0 rbGpr rbSimd rbOut : MachineRegs}
    (hg : DelUnspilled rb0 rbGpr) (hs : DelUnspilled rb0 rbSimd)
    (h22 : rbOut.x22 = rbGpr.x22 := by rfl) (h23 : rbOut.x23 = rbGpr.x23 := by rfl)
    (h24 : rbOut.x24 = rbGpr.x24 := by rfl) (h25 : rbOut.x25 = rbGpr.x25 := by rfl)
    (h26 : rbOut.x26 = rbGpr.x26 := by rfl) (h27 : rbOut.x27 = rbGpr.x27 := by rfl)
    (h28 : rbOut.x28 = rbGpr.x28 := by rfl)
    (hs8 : rbOut.simd.v8 = rbSimd.simd.v8 := by rfl)
    (hs9 : rbOut.simd.v9 = rbSimd.simd.v9 := by rfl)
    (hs10 : rbOut.simd.v10 = rbSimd.simd.v10 := by rfl)
    (hs11 : rbOut.simd.v11 = rbSimd.simd.v11 := by rfl)
    (hs12 : rbOut.simd.v12 = rbSimd.simd.v12 := by rfl)
    (hs13 : rbOut.simd.v13 = rbSimd.simd.v13 := by rfl)
    (hs14 : rbOut.simd.v14 = rbSimd.simd.v14 := by rfl)
    (hs15 : rbOut.simd.v15 = rbSimd.simd.v15 := by rfl) :
    DelUnspilled rb0 rbOut := by
  rcases hg with ⟨g22, g23, g24, g25, g26, g27, g28, _, _, _, _, _, _, _, _⟩
  rcases hs with ⟨_, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨h22.trans g22, h23.trans g23, h24.trans g24, h25.trans g25,
    h26.trans g26, h27.trans g27, h28.trans g28,
    (congrArg (BitVec.truncate 64) hs8).trans d8,
    (congrArg (BitVec.truncate 64) hs9).trans d9,
    (congrArg (BitVec.truncate 64) hs10).trans d10,
    (congrArg (BitVec.truncate 64) hs11).trans d11,
    (congrArg (BitVec.truncate 64) hs12).trans d12,
    (congrArg (BitVec.truncate 64) hs13).trans d13,
    (congrArg (BitVec.truncate 64) hs14).trans d14,
    (congrArg (BitVec.truncate 64) hs15).trans d15⟩

public section

/-! ## 4. Live-Veneer Bundle & Allocator / Deleter Specifications -/

/-- Persistent bundle asserting that any linker range-extension veneers at the two call sites
    (`0x24` self-call, `0x34` `_ZdlPvm`) of a `rbTreeDeleter` atom `real` are 4-byte aligned
    and loaded in executable memory. -/
@[expose] def RbTreeDeleterLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x24 ∨ r.offset = 0x34) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentRbTreeDeleterLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (RbTreeDeleterLiveVeneersLoaded real pl) := by
  unfold RbTreeDeleterLiveVeneersLoaded
  infer_instance

theorem RbTreeDeleterLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x24 ∨ r.offset = 0x34) (hven : pl.veneerAt real.id r.offset = some v) :
    RbTreeDeleterLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold RbTreeDeleterLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Discharge `RbTreeDeleterLiveVeneersLoaded` from `veneerAt = none` at `0x24` and `0x34`. -/
theorem rbTreeDeleterLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h24 : pl.veneerAt real.id 0x24 = none)
    (h34 : pl.veneerAt real.id 0x34 = none) :
    emp ⊢ RbTreeDeleterLiveVeneersLoaded real pl := by
  unfold RbTreeDeleterLiveVeneersLoaded
  refine Entails.trans (Entails.of_eq pers_emp.symm) (pers_mono ?_)
  refine sepForall_intro fun _ => sepForall_intro fun _ => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with hOff | hOff <;> rw [hOff] at hVen
  · rw [h24] at hVen; cases hVen
  · rw [h34] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `RbTreeDeleterLiveVeneersLoaded real pl`. -/
theorem rbTreeDeleterLiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom}
    {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ RbTreeDeleterLiveVeneersLoaded real pl := by
  unfold RbTreeDeleterLiveVeneersLoaded
  refine Entails.trans (Entails.of_eq (pers_eq_self (AtomVeneersLoaded real pl)).symm) (pers_mono ?_)
  refine sepForall_intro fun _ => sepForall_intro fun _ => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, _, hven⟩ => ?_
  exact AtomVeneersLoaded.get hmem hkind hven

/-- Allocator-parametric `CallSpec` for sized deallocation `operator delete(void* p, size_t sz)`
    (`_ZdlPvm`), releasing a `nodeSize`-byte node at `p` and advancing `allocState k` to
    `allocState (k + 1)`. -/
@[expose] def rbTreeDeleteNodeCallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (nodeSize : Nat) (p : BitVec 64) (k deleteStack : Nat) :
    CallSpec :=
  .fn2_void (stackNeed := deleteStack)
    (pre := fun ptrArg szArg =>
      ⌜ptrArg = p ∧ szArg = BitVec.ofNat 64 nodeSize ∧
        p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
      ptsToUninit p nodeSize ∗
      nodeBlock p nodeSize ∗
      allocState k)
    (post := fun _ _ => allocState (k + 1))

/-- Calling-convention-abstract `CallSpec` for immediate-parametric LLVM 22 `libc++` POD
    `std::__1::__tree::__tree_deleter::operator()(this, node*)`:
    frees every node in `RbPtrTreeOwn pay parentPtr t` and advances `allocState k` to
    `allocState (k + t.size)` with stack usage `48 * t.leftDepth + deleteStack`. -/
@[expose] def rbTreeDeleterCallSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (allocState : Nat → SepProp) (parentPtr : BitVec 64) (t : RbPtrTree α)
    (k deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 48 * t.leftDepth + deleteStack)
    (pre := fun _ nodeArg =>
      ⌜nodeArg = t.rootPtr⌝ ∗
      RbPtrTreeOwn pay parentPtr t ∗
      allocState k)
    (post := fun _ _ => allocState (k + t.size))

/-- `AbiSpec` form of `rbTreeDeleterCallSpec`. -/
@[expose] def rbTreeDeleterSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (allocState : Nat → SepProp) (parentPtr : BitVec 64) (t : RbPtrTree α)
    (k deleteStack : Nat) : AbiSpec :=
  (rbTreeDeleterCallSpec pay allocState parentPtr t k deleteStack).toAbiSpec

/-- `CallSpec` freeing all nodes of a full `CxxRbPtrTreeAt pay treePtr t` while leaving the
    24-byte `std::__tree` header intact (for `std::__tree::~__tree()`). -/
@[expose] def rbTreeDeleterTreeCallSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (allocState : Nat → SepProp) (treePtr : BitVec 64) (t : RbPtrTree α)
    (k deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 48 * t.leftDepth + deleteStack)
    (pre := fun _ nodeArg =>
      ⌜nodeArg = t.rootPtr⌝ ∗
      CxxRbPtrTreeAt pay treePtr t ∗
      allocState k)
    (post := fun _ _ =>
      CxxRbHeaderAt treePtr (t.leftmostPtr (treePtr + 8#64)) t.rootPtr t.size ∗
      allocState (k + t.size))

end

/-! ## 5. Veneer-Aware `call26` Helper & Core Canonical Proof -/

private theorem rbTreeDeleterLiveVeneers_transport {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {selfSym : String}
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true) :
    RbTreeDeleterLiveVeneersLoaded real pl ⊢
      AtomVeneersLoaded (rbTreeDeleterCanonAtom nodeSize)
        (pullPlacement0 pl (rbTreeIdMap1 canonRbTreeDeleterId real.id)
          (rbTreeDeleterSymMap selfSym)) := by
  unfold isRbTreeDeleterAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  have hid : real.id = rbTreeIdMap1 canonRbTreeDeleterId real.id
      (rbTreeDeleterCanonAtom nodeSize).id := by
    simp [rbTreeIdMap1, rbTreeDeleterCanonAtom, canonRbTreeDeleterId]
  have hget := @RbTreeDeleterLiveVeneersLoaded.get real pl
  unfold AtomVeneersLoaded
  refine Entails.trans
    (Entails.of_eq (pers_eq_self (RbTreeDeleterLiveVeneersLoaded real pl)).symm) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, hven⟩ => ?_
  have hOff : r.offset = 0x24 ∨ r.offset = 0x34 := by
    dsimp only [rbTreeDeleterCanonAtom] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let idMap := rbTreeIdMap1 canonRbTreeDeleterId real.id
  let symMap := rbTreeDeleterSymMap selfSym
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x24 ∨
      (remapReloc0 idMap symMap r).offset = 0x34 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have h0 : (remapReloc0 idMap symMap r).offset = r.offset := by
      simp [remapReloc0, remapReloc0For]
    rw [h0]
    dsimp only [pullPlacement0] at hven
    rwa [hid]
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  have hgoal := hget hmem' hkind' hOff' hven'
  rw [← hres] at hgoal
  exact hgoal

private theorem callTarget_abiCallOk_of_veneers {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {r : RelocSite} {spec : CallSpec}
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26) (hadd : r.addend = 0)
    (hok : AbiCallOk onExit (pl.targetBase r.target) ctx spec.toAbiSpec spec.sig.flavor) :
    AbiCallOk onExit (pl.callTarget atom.id r.offset r.target) ctx spec.toAbiSpec spec.sig.flavor := by
  have hfn : ctx ⊢ FnSpecAt onExit (pl.resolveTarget r.target r.addend) spec := by
    rw [hadd, LinkPlacement.resolveTarget_zero]
    exact fnSpecAt_of_abiCallOk hok
  have hstep := atomVeneersLoaded_callTargetAddend (onExit := onExit) (atom := atom) (pl := pl)
    (r := r) (spec := spec) hmem (Or.inl hkind)
  have hfn' : ctx ⊢ FnSpecAt onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) spec :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (Entails.trans (sepConj_mono hven hfn) hstep)
  have hct : pl.callTargetAddend atom.id r.offset r.target r.addend =
      pl.callTarget atom.id r.offset r.target := by
    simp [LinkPlacement.callTargetAddend, LinkPlacement.callTarget, hadd,
      LinkPlacement.resolveTarget_zero]
  rw [hct] at hfn'
  exact abiCallOk_of_fnSpecAt hfn'

private theorem fn2_readArg0 (stk : Nat) (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 stk .sysv).readArgs rb) 0 = rb.x0 := rfl

private theorem fn2_readArg1 (stk : Nat) (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 stk .sysv).readArgs rb) 1 = rb.x1 := rfl

private theorem deleter_canon_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl)
    (hVen : ctx ⊢ AtomVeneersLoaded (rbTreeDeleterCanonAtom nodeSize) pl)
    (hSelfAddr : pl.symAddr rbTreeDeleterSelfSym = pl.atomAddr canonRbTreeDeleterId)
    (hSelfDef : pl.undefWeak rbTreeDeleterSelfSym = false)
    (kEnd : Nat)
    (hDel : ∀ (p : BitVec 64) (k : Nat),
      k < kEnd →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p k deleteStack).toAbiSpec .sysv) :
    ∀ (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat),
      k + t.size ≤ kEnd →
      AbiCallOk onExit (pl.atomAddr canonRbTreeDeleterId) ctx
        (rbTreeDeleterCallSpec pay allocState parentPtr t k deleteStack).toAbiSpec .sysv := by
  have hHead : ctx ⊢ CodeAtomLoaded delHeadAtom (delSubPl pl) :=
    Entails.trans hCode (delHeadLoaded_of_deleter nodeSize pl)
  have hMid : ctx ⊢ CodeAtomLoaded delMidAtom (delSubPl pl) :=
    Entails.trans hCode (delMidLoaded_of_deleter nodeSize pl)
  have hTail : ctx ⊢ CodeAtomLoaded delTailAtom (delSubPl pl) :=
    Entails.trans hCode (delTailLoaded_of_deleter nodeSize pl)
  have hMovW1 : ctx ⊢
      ⌜(pl.atomAddr canonRbTreeDeleterId + 0x30#64).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr canonRbTreeDeleterId + 0x30#64)
          (leBytes32 (rbTreeDeleterMovW1Word nodeSize)) :=
    Entails.trans hCode (delMovW1Loaded_of_deleter nodeSize pl)
  have hHeadAddr : (delSubPl pl).atomAddr delHeadAtom.id = pl.atomAddr canonRbTreeDeleterId := by
    simp [delSubPl, delHeadAtom, delHeadId]
  have hMidAddr : (delSubPl pl).atomAddr delMidAtom.id =
      pl.atomAddr canonRbTreeDeleterId + 0x28#64 := by
    simp [delSubPl, delMidAtom, delMidId, delHeadId]
  have hTailAddr : (delSubPl pl).atomAddr delTailAtom.id =
      pl.atomAddr canonRbTreeDeleterId + 0x38#64 := by
    simp [delSubPl, delTailAtom, delTailId, delMidId, delHeadId]
  have hRel24 : relocSiteAt (rbTreeDeleterCanonAtom nodeSize).relocs 0x24 =
      some { offset := 0x24, kind := .call26, target := .sym rbTreeDeleterSelfSym true, addend := 0 } := by
    dsimp only [rbTreeDeleterCanonAtom]; decide
  have hRel34 : relocSiteAt (rbTreeDeleterCanonAtom nodeSize).relocs 0x34 =
      some { offset := 0x34, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 } := by
    dsimp only [rbTreeDeleterCanonAtom]; decide
  have hMem24 : { offset := 0x24, kind := .call26, target := .sym rbTreeDeleterSelfSym true, addend := 0 } ∈
      (rbTreeDeleterCanonAtom nodeSize).relocs := by
    simp [rbTreeDeleterCanonAtom]
  have hMem34 : { offset := 0x34, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 } ∈
      (rbTreeDeleterCanonAtom nodeSize).relocs := by
    simp [rbTreeDeleterCanonAtom]
  suffices hstrong : ∀ (n : Nat) (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat),
      t.size ≤ n → k + t.size ≤ kEnd →
      AbiCallOk onExit (pl.atomAddr canonRbTreeDeleterId) ctx
        (rbTreeDeleterCallSpec pay allocState parentPtr t k deleteStack).toAbiSpec .sysv from
    fun par t k hk => hstrong t.size par t k (Nat.le_refl _) hk
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro parentPtr t k hsz hkEnd
    cases t with
    | empty =>
      apply AbiCallOk.of_exact_stack
      intro rb0 hsp
      dsimp only [rbTreeDeleterCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void,
        RbPtrTree.rootPtr, RbPtrTree.leftDepth, RbPtrTree.size, RbPtrTreeOwn]
      rw [fn2_readArg1]
      sym_open_inv as ⟨h1⟩
      rw [← hHeadAddr]
      sym_steps to 0x0
      sym_branch hbr
      · have hretPc : (delSubPl pl).atomAddr delHeadAtom.id + 0x4c#64 =
            (delSubPl pl).atomAddr delTailAtom.id + 0x14#64 := by
          rw [hHeadAddr, hTailAddr]; bv_omega
        rw [hretPc]
        sym_steps to 0x14
        simp only [Nat.add_zero]
        sym_ret
      · exfalso; simp [h1] at hbr
    | node ptr isBlack a l r =>
      apply AbiCallOk.of_exact_stack
      intro rb0 hsp
      dsimp only [rbTreeDeleterCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void,
        RbPtrTree.rootPtr, RbPtrTree.leftDepth, RbPtrTree.size]
      rw [fn2_readArg1, rbPtrTreeOwn_node_eq]
      dsimp only [CallSig.c, RbNodeFieldsOwn, RbNodePay]
      sym_open_inv as ⟨h1, hwf⟩
      have hstkGe : 48 * max (l.leftDepth + 1) r.leftDepth + deleteStack =
          48 + (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) := by omega
      rw [hstkGe]
      rw [← hHeadAddr]
      sym_steps to 0x0
      sym_branch hbr
      · exfalso
        rw [h1] at hbr
        have hp0 : ptr = 0#64 := beq_iff_eq.mp hbr
        exact hwf.1 hp0
      · sym_stack_alloc 48
        sym_steps to 0x1c
        sym_bind_regs rbInit
        have hloop :
            ∀ (cur : RbPtrTree α) (curPar curPtr : BitVec 64) (curB : Bool) (curA : α)
              (l0 r0 : RbPtrTree α)
              (hcur : cur = .node curPtr curB curA l0 r0)
              (kCur : Nat) (rb : MachineRegs),
              rb.sp = rb0.sp - 48#64 →
              rb.x20 = curPtr →
              rb.x19 = rb0.x0 →
              DelUnspilled rb0 rb →
              48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack ≥
                48 * (cur.leftDepth - 1) + deleteStack →
              cur.size ≤ n →
              kCur + cur.size ≤ kEnd →
              Reaches onExit ((delSubPl pl).atomAddr delHeadAtom.id + 0x1c#64)
                (ctx ∗ regsOwn rb ∗
                  StackBelow (rb0.sp - 48#64)
                    (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) ∗
                  ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsToU64 (rb0.sp - 48#64 + 16#64) .full rb0.x21 ∗
                  ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗
                  ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                  RbPtrTreeOwn pay curPar cur ∗ allocState kCur)
                (fun pc' =>
                  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
                    StackBelow rb0.sp
                      (48 + (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack)) ∗
                    allocState (kCur + cur.size)) := by
          intro cur
          induction cur with
          | empty => intro _ _ _ _ _ _ h; cases h
          | node cp cb ca cl cr _ ihcr =>
            intro curPar curPtr curB curA l0 r0 hcur kCur rb hrbsp hrbx20 hrbx19 hunsp
              hstkBnd hcurSz hkCur
            cases hcur
            dsimp only [RbPtrTree.leftDepth, RbPtrTree.size] at hstkBnd hcurSz hkCur ⊢
            rw [rbPtrTreeOwn_node_eq]
            dsimp only [RbNodeFieldsOwn, RbNodePay]
            sym_open_inv as ⟨hcpWf⟩
            have hrbspAlign : rb.sp.toNat % 16 = 0 := by rw [hrbsp]; bv_solve
            -- Step 0x1c (`ldr x1, [x20]`), 0x20 (`mov x0, x19`) -> pc = +0x24
            sym_steps to 0x24
            sym_bind_regs rbCall1
            -- Recursive call at +0x24 (`bl self`) on left subtree `cl`
            have hclLt : cl.size < n := by omega
            have hclOk0 := ih cl.size hclLt cp cl kCur (Nat.le_refl _) (by omega)
            have hclOkTgt : AbiCallOk onExit
                (pl.targetBase (.sym rbTreeDeleterSelfSym true)) ctx
                (rbTreeDeleterCallSpec pay allocState cp cl kCur deleteStack).toAbiSpec .sysv := by
              simpa [LinkPlacement.targetBase, hSelfAddr] using hclOk0
            have hclOkCall := callTarget_abiCallOk_of_veneers hVen hMem24 rfl rfl hclOkTgt
            have hclStack :
                (rbTreeDeleterCallSpec pay allocState cp cl kCur deleteStack).toAbiSpec.stackNeed ≤
                  48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack := by
              dsimp only [rbTreeDeleterCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, CallSig.c]
              have : cl.leftDepth ≤ max (cl.leftDepth + 1) cr.leftDepth - 1 := by omega
              omega
            have hpc24 : (delSubPl pl).atomAddr delHeadAtom.id + 0x24#64 =
                pl.atomAddr (rbTreeDeleterCanonAtom nodeSize).id + BitVec.ofNat 64 0x24 := by
              rw [hHeadAddr]; rfl
            rw [hpc24]
            let Rcl : SepProp :=
              ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsToU64 (rb0.sp - 48#64 + 16#64) .full rb0.x21 ∗
              ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗
              ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
              ptsTo cp .full (leBytes64 cl.rootPtr) ∗
              ptsTo (cp + 8#64) .full (leBytes64 cr.rootPtr) ∗
              ptsTo (cp + 16#64) .full (leBytes64 curPar) ∗
              ptsTo (cp + 24#64) .full [if cb then 1#8 else 0#8] ∗
              pay cp ca ∗
              RbPtrTreeOwn pay cp cr
            refine Reaches.mono_pre ?_
              (step_atom_call26_frameX30 (rb := rbCall1) (R := Rcl)
                (CallSpec.toAbiSpec_frameX30 _)
                hCode hRel24 rfl rfl (by simp [LinkPlacement.isUndefWeakTarget, hSelfDef])
                (rbTreeDeleterCanonAtom_word24 nodeSize)
                (by dsimp only [rbTreeDeleterCanonAtom]; decide)
                hrbspAlign hclStack hclOkCall fun rb1 hcs1 => ?_)
            · dsimp only [rbTreeDeleterCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, Rcl]
              rw [fn2_readArg1]
              have hspC1 : rbCall1.sp = rb0.sp - 48#64 := hrbsp
              rw [hspC1]
              have hx1C1 : rbCall1.x1 = cl.rootPtr := rfl
              rw [hx1C1]
              sep_frame
            · -- After recursive call on `cl`: pc = +0x28
              dsimp only [rbTreeDeleterCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, Rcl]
              have hunsp1 : DelUnspilled rb0 rb1 := DelUnspilled.step_cs hcs1 hunsp
              have hrb1sp : rb1.sp = rb0.sp - 48#64 := by
                have := hcs1.sp_eq; rw [← hrbsp]; exact this
              have hrb1x20 : rb1.x20 = cp := by
                have := hcs1.x20_eq; rw [← hrbx20]; exact this
              have hrb1x19 : rb1.x19 = rb0.x0 := by
                have := hcs1.x19_eq; rw [← hrbx19]; exact this
              have hpc28 : (pl.atomAddr (rbTreeDeleterCanonAtom nodeSize).id + BitVec.ofNat 64 0x24) + 4#64 =
                  (delSubPl pl).atomAddr delMidAtom.id + 0x0#64 := by
                rw [hMidAddr]; dsimp only [rbTreeDeleterCanonAtom]; bv_omega
              rw [hpc28]
              -- Step 0x28 (`ldr x21, [x20, #8]`), 0x2c (`mov x0, x20`) -> pc = +0x30
              sym_steps to 0x8
              -- Step 0x30 (`mov w1, #nodeSize`) using exact parametric MOVZ decoder
              have hpc30 : (delSubPl pl).atomAddr delMidAtom.id + 0x8#64 =
                  pl.atomAddr canonRbTreeDeleterId + 0x30#64 := by
                rw [hMidAddr]; bv_omega
              rw [hpc30]
              refine Reaches.mono_pre
                (Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
                  (sepConj_mono_left _ (Entails.trans hMovW1 (sepConj_elim_left _ _)))))
                  (by sep_perm)) ?_
              sym_open_inv as ⟨halign30⟩
              refine step_movW1Word_in_ctx hlt
                (Entails.trans hMovW1 (sepConj_elim_right _ _))
                halign30 ?_
              sym_bind_regs rbCall2
              -- Now at +0x34 (`bl _ZdlPvm`): reclaim current node `cp` to `ptsToUninit cp nodeSize ∗ nodeBlock cp nodeSize`
              have hpc34 : (pl.atomAddr canonRbTreeDeleterId + 0x30#64) + 4#64 =
                  pl.atomAddr (rbTreeDeleterCanonAtom nodeSize).id + BitVec.ofNat 64 0x34 := by
                dsimp only [rbTreeDeleterCanonAtom]; bv_omega
              rw [hpc34]
              have hrecl :
                  (ptsTo cp .full (leBytes64 cl.rootPtr) ∗
                   ptsTo (cp + 8#64) .full (leBytes64 cr.rootPtr) ∗
                   ptsTo (cp + 16#64) .full (leBytes64 curPar) ∗
                   ptsTo (cp + 24#64) .full [if cb then 1#8 else 0#8] ∗
                   pay cp ca) ⊢
                  |==> (⌜cp.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
                        ptsToUninit cp nodeSize ∗ nodeBlock cp nodeSize) := by
                have hbase := rbNodeFieldsOwn_to_uninit (nodeSize := nodeSize) (pay := pay)
                  (nodeBlock := nodeBlock) hge (by omega) hpay cp cl.rootPtr cr.rootPtr curPar cb ca
                unfold RbNodeFieldsOwn RbNodePay at hbase
                refine Entails.trans ?_ (Entails.trans hbase (bupd_mono ?_))
                · refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _
                      (pure_sepConj_intro_left hcpWf Entails.rfl)))))
                  sep_perm
                · refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2 Entails.rfl
              sym_bupd hrecl as ⟨hcpWrap⟩
              -- Call `_ZdlPvm(cp, nodeSize)` at +0x34
              have hdelOk0 := hDel cp (kCur + cl.size) (by omega) hcpWf.1 hcpWf.2.1 hcpWrap
              have hdelOkTgt : AbiCallOk onExit
                  (pl.targetBase (.sym "_ZdlPvm" false)) ctx
                  (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize cp (kCur + cl.size)
                    deleteStack).toAbiSpec .sysv := by
                simpa [LinkPlacement.targetBase] using hdelOk0
              have hdelOkCall := callTarget_abiCallOk_of_veneers hVen hMem34 rfl rfl hdelOkTgt
              have hdelStack :
                  (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize cp (kCur + cl.size)
                    deleteStack).toAbiSpec.stackNeed ≤
                    48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack := by
                dsimp only [rbTreeDeleteNodeCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, CallSig.c]
                omega
              have hrb1spAlign : rb1.sp.toNat % 16 = 0 := by rw [hrb1sp]; bv_solve
              have hrbCall2sp : rbCall2.sp = rb1.sp := rfl
              let Rdel : SepProp :=
                ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsToU64 (rb0.sp - 48#64 + 16#64) .full rb0.x21 ∗
                ptsToUninit (rb0.sp - 48#64 + 24#64) 8 ∗
                ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                RbPtrTreeOwn pay cp cr
              refine Reaches.mono_pre ?_
                (step_atom_call26_frameX30 (rb := rbCall2) (R := Rdel)
                  (CallSpec.toAbiSpec_frameX30 _)
                  hCode hRel34 rfl rfl (by simp [LinkPlacement.isUndefWeakTarget])
                  (rbTreeDeleterCanonAtom_word34 nodeSize)
                  (by dsimp only [rbTreeDeleterCanonAtom]; decide)
                  (by rw [hrbCall2sp]; exact hrb1spAlign)
                  hdelStack hdelOkCall fun rb2 hcs2 => ?_)
              · dsimp only [rbTreeDeleteNodeCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, Rdel]
                rw [fn2_readArg0, fn2_readArg1, hrbCall2sp]
                have hsbEq : StackBelow rbCall1.sp (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) =
                    StackBelow rb1.sp (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) := by
                  have h1 : rbCall1.sp = rb0.sp - 48#64 := hrbsp
                  rw [h1, hrb1sp]
                rw [hsbEq]
                have hx0C2 : rbCall2.x0 = cp := hrb1x20
                have hx1C2 : rbCall2.x1 = BitVec.ofNat 64 nodeSize := rfl
                have hcp0 : cp ≠ 0#64 := hcpWf.1
                have hcpAl : cp.toNat % 8 = 0 := hcpWf.2.1
                rw [hx0C2, hx1C2]
                sep_frame
              · -- After `_ZdlPvm`: pc = +0x38 (`delTailAtom` +0x0)
                dsimp only [rbTreeDeleteNodeCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, Rdel]
                have hunsp2 : DelUnspilled rb0 rb2 :=
                  DelUnspilled.step_cs hcs2 (DelUnspilled.merge hunsp1 hunsp1)
                have hrb2sp : rb2.sp = rb0.sp - 48#64 := by
                  have := hcs2.sp_eq; rw [hrbCall2sp, hrb1sp] at this; exact this
                have hrb2x21 : rb2.x21 = cr.rootPtr := by
                  have := hcs2.x21_eq; exact this
                have hrb2x19 : rb2.x19 = rb0.x0 := by
                  have := hcs2.x19_eq; rw [← hrb1x19]; exact this
                have hpc38 : (pl.atomAddr (rbTreeDeleterCanonAtom nodeSize).id + BitVec.ofNat 64 0x34) + 4#64 =
                    (delSubPl pl).atomAddr delTailAtom.id + 0x0#64 := by
                  rw [hTailAddr]; dsimp only [rbTreeDeleterCanonAtom]; bv_omega
                rw [hpc38]
                have hsbBack : StackBelow rbCall2.sp (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) =
                    StackBelow (rb0.sp - 48#64) (48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack) := by
                  rw [hrbCall2sp, hrb1sp]
                sep_rw [hsbBack]
                -- Step +0x38 (`mov x20, x21`), +0x3c (`cbnz x21, 0x1c`)
                sym_steps to 0x4
                cases cr with
                | empty =>
                  dsimp only [RbPtrTree.rootPtr, RbPtrTree.size, RbPtrTreeOwn] at hrb2x21 ⊢
                  sym_branch hbrR
                  · exfalso
                    simp [hrb2x21] at hbrR
                  · have hrb2spAlign : rb2.sp.toNat % 16 = 0 := by rw [hrb2sp]; bv_solve
                    sym_steps to 0x14
                    sym_stack_free
                    rcases hunsp2 with ⟨hx22, hx23, hx24, hx25, hx26, hx27, hx28,
                      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
                    have hEq : kCur + cl.size + 1 = kCur + (cl.size + 1 + 0) := by omega
                    rw [hEq]
                    have hspRestore : rb2.sp + 48#64 = rb0.sp := by rw [hrb2sp]; bv_solve
                    sym_ret
                | node rp rb_c ra rl rr =>
                  dsimp only [RbPtrTree.rootPtr] at hrb2x21
                  rw [rbPtrTreeOwn_node_eq]
                  dsimp only [RbNodeFieldsOwn, RbNodePay]
                  sym_open_inv as ⟨hrpWf⟩
                  sym_branch hbrR
                  · sym_bind_regs rbNext
                    have hloopPc : (delSubPl pl).atomAddr delTailAtom.id - 28#64 =
                        (delSubPl pl).atomAddr delHeadAtom.id + 0x1c#64 := by
                      rw [hTailAddr, hHeadAddr]; bv_omega
                    rw [hloopPc]
                    have hcrBnd : 48 * (max (l.leftDepth + 1) r.leftDepth - 1) + deleteStack ≥
                        48 * ((RbPtrTree.node rp rb_c ra rl rr).leftDepth - 1) + deleteStack := by
                      dsimp only [RbPtrTree.leftDepth] at hstkBnd ⊢
                      omega
                    have hcrSz : (RbPtrTree.node rp rb_c ra rl rr).size ≤ n := by omega
                    have hkCr : (kCur + cl.size + 1) + (RbPtrTree.node rp rb_c ra rl rr).size ≤ kEnd := by
                      omega
                    have hunspNext : DelUnspilled rb0 rbNext :=
                      DelUnspilled.merge hunsp2 hunsp2
                    have hcont := ihcr cp rp rb_c ra rl rr rfl (kCur + cl.size + 1) rbNext
                      (by simpa [rbNext] using hrb2sp)
                      (by simpa [rbNext] using hrb2x21)
                      (by simpa [rbNext] using hrb2x19)
                      hunspNext hcrBnd hcrSz hkCr
                    have hEq : kCur + cl.size + 1 + (RbPtrTree.node rp rb_c ra rl rr).size =
                        kCur + (cl.size + 1 + (RbPtrTree.node rp rb_c ra rl rr).size) := by omega
                    rw [hEq] at hcont
                    refine Reaches.mono_pre ?_ hcont
                    rw [rbPtrTreeOwn_node_eq]
                    dsimp only [RbNodeFieldsOwn, RbNodePay]
                    sep_frame
                  · exfalso
                    have hnz : rp ≠ 0#64 := hrpWf.1
                    simp [hrb2x21, hnz] at hbrR
        have hunsp0 : DelUnspilled rb0 rbInit :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hgo := hloop (.node ptr isBlack a l r) parentPtr ptr isBlack a l r rfl k rbInit
          rfl h1 rfl hunsp0 (by dsimp only [RbPtrTree.leftDepth]; omega)
          (by dsimp only [RbPtrTree.size] at hsz ⊢; exact hsz)
          (by dsimp only [RbPtrTree.size] at hkEnd ⊢; exact hkEnd)
        refine Reaches.mono_pre ?_ hgo
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbNodeFieldsOwn, RbNodePay]
        sep_frame

public section

/-- Placement-generic `AbiCallOk` for immediate-parametric LLVM 22 `libc++` POD
    `std::__1::__tree::__tree_deleter::operator()` matching `rbTreeDeleterCanonAtom nodeSize`
    with live-site veneers (`0x24`, `0x34`). -/
theorem libcxx_rbTree_deleter_liveVeneers_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (_halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTreeDeleterLiveVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTreeDeleterSpec pay allocState parentPtr t k deleteStack) .sysv := by
  let idMap := rbTreeIdMap1 canonRbTreeDeleterId real.id
  let symMap := rbTreeDeleterSymMap selfSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize) pl' :=
    Entails.trans hCode (codeAtomLoaded_of_rbTreeDeleter_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded (rbTreeDeleterCanonAtom nodeSize) pl' :=
    Entails.trans hVen (rbTreeDeleterLiveVeneers_transport hMatch)
  have hSelfAddr' : pl'.symAddr rbTreeDeleterSelfSym = pl'.atomAddr canonRbTreeDeleterId := by
    simp [pl', pullPlacement0, idMap, symMap, rbTreeIdMap1, rbTreeDeleterSymMap, hSelfAddr]
  have hSelfDef' : pl'.undefWeak rbTreeDeleterSelfSym = false := by
    simp [pl', pullPlacement0, symMap, rbTreeDeleterSymMap, hSelfDef]
  have hEntry : pl'.atomAddr canonRbTreeDeleterId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, idMap, rbTreeIdMap1]
  have hDelSym : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
    simp [pl', pullPlacement0, symMap, rbTreeDeleterSymMap, rbTreeDeleterSelfSym]
  have hok := deleter_canon_abi_ok hge hlt pay nodeBlock
    (fun j => allocState (k + j)) hpay hCode' hVen' hSelfAddr' hSelfDef' t.size
    (fun p j hj hp0 hpa hpw => by
      rw [hDelSym]
      have hfn := hDel p (k + j) (by omega) (by omega) hp0 hpa hpw
      have hok0 := abiCallOk_of_fnSpecAt hfn
      have hEqSpec :
          rbTreeDeleteNodeCallSpec nodeBlock (fun i => allocState (k + i)) nodeSize p j deleteStack =
          rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p (k + j) deleteStack := by
        simp [rbTreeDeleteNodeCallSpec, Nat.add_assoc]
      rw [hEqSpec]
      exact hok0)
    parentPtr t 0 (by omega)
  rw [hEntry] at hok
  simpa [rbTreeDeleterSpec, rbTreeDeleterCallSpec] using hok

/-- Placement-generic `FnSpecAt` for immediate-parametric LLVM 22 `libc++` POD
    `std::__1::__tree::__tree_deleter::operator()` with live-site veneers. -/
theorem libcxx_rbTree_deleter_liveVeneers_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTreeDeleterLiveVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTreeDeleterCallSpec pay allocState parentPtr t k deleteStack) :=
  fnSpecAt_of_abiCallOk
    (libcxx_rbTree_deleter_liveVeneers_abi_ok hge hlt halign8 pay nodeBlock allocState hpay
      hMatch hCode hVen hSelfAddr hSelfDef parentPtr t k hDel)

/-- Placement-generic `AbiCallOk` for immediate-parametric LLVM 22 `libc++` POD
    `std::__1::__tree::__tree_deleter::operator()` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_deleter_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTreeDeleterSpec pay allocState parentPtr t k deleteStack) .sysv :=
  libcxx_rbTree_deleter_liveVeneers_abi_ok hge hlt halign8 pay nodeBlock allocState hpay
    hMatch hCode (Entails.trans hVen rbTreeDeleterLiveVeneersLoaded_of_atomVeneersLoaded)
    hSelfAddr hSelfDef parentPtr t k hDel

/-- Placement-generic `FnSpecAt` for immediate-parametric LLVM 22 `libc++` POD
    `std::__1::__tree::__tree_deleter::operator()` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_deleter_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTreeDeleterCallSpec pay allocState parentPtr t k deleteStack) :=
  fnSpecAt_of_abiCallOk
    (libcxx_rbTree_deleter_abi_ok hge hlt halign8 pay nodeBlock allocState hpay
      hMatch hCode hVen hSelfAddr hSelfDef parentPtr t k hDel)

/-- Convenience specialization of `libcxx_rbTree_deleter_liveVeneers_fnSpecAt` for standard
    `rbNodePayWithPad` payloads where `valPay` reclaims `[p..p + nodeSize - 32)` to uninit. -/
theorem libcxx_rbTree_deleter_withPad_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valPay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hval : ∀ p a, valPay p a ⊢ |==> ptsToUninit p (nodeSize - 32))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTreeDeleterLiveVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (parentPtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTreeDeleterCallSpec (rbNodePayWithPad nodeSize nodeBlock valPay)
        allocState parentPtr t k deleteStack) :=
  libcxx_rbTree_deleter_liveVeneers_fnSpecAt hge hlt halign8
    (rbNodePayWithPad nodeSize nodeBlock valPay) nodeBlock allocState
    (fun p a _ => rbNodePayWithPad_to_uninit hge (by omega) hval p a)
    hMatch hCode hVen hSelfAddr hSelfDef parentPtr t k hDel

/-- Frame `rbTreeDeleterCallSpec` across the 24-byte `CxxRbHeaderAt` of a full
    `CxxRbPtrTreeAt pay treePtr t`, freeing all nodes and returning the intact header. -/
theorem libcxx_rbTree_deleter_tree_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {selfSym : String} {nodeSize deleteStack : Nat}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTreeDeleterLiveVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr selfSym = pl.atomAddr real.id)
    (hSelfDef : pl.undefWeak selfSym = false)
    (treePtr : BitVec 64) (t : RbPtrTree α) (k : Nat)
    (hDel : ∀ (p : BitVec 64) (j : Nat),
      k ≤ j → j < k + t.size →
      p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + nodeSize ≤ 2 ^ 64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (rbTreeDeleteNodeCallSpec nodeBlock allocState nodeSize p j deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTreeDeleterTreeCallSpec pay allocState treePtr t k deleteStack) := by
  have hbase := libcxx_rbTree_deleter_liveVeneers_abi_ok hge hlt halign8 pay nodeBlock allocState
    hpay hMatch hCode hVen hSelfAddr hSelfDef (treePtr + 8#64) t k hDel
  refine fnSpecAt_of_abiCallOk ?_
  have hfr := AbiCallOk.frame
    (CxxRbHeaderAt treePtr (t.leftmostPtr (treePtr + 8#64)) t.rootPtr t.size) hbase
  refine AbiCallOk.conseq
    (spec := (rbTreeDeleterSpec pay allocState (treePtr + 8#64) t k deleteStack).frame
      (CxxRbHeaderAt treePtr (t.leftmostPtr (treePtr + 8#64)) t.rootPtr t.size))
    (spec' := (rbTreeDeleterTreeCallSpec pay allocState treePtr t k deleteStack).toAbiSpec)
    (Nat.le_refl _) ?_ ?_ hfr
  · intro rb
    dsimp only [rbTreeDeleterTreeCallSpec, rbTreeDeleterSpec, rbTreeDeleterCallSpec,
      CallSpec.toAbiSpec, CallSpec.fn2_void, CallSig.c, CallSpec.a64, CallSig.readArgs,
      AbiSpec.frame, CxxRbPtrTreeAt]
    sep_perm
  · intro rb rb'
    dsimp only [rbTreeDeleterTreeCallSpec, rbTreeDeleterSpec, rbTreeDeleterCallSpec,
      CallSpec.toAbiSpec, CallSpec.fn2_void, CallSig.c, CallSpec.a64, CallSig.readArgs,
      AbiSpec.frame]
    sep_perm

end

end VerifiedLibraries.Libcxx.RbTree
