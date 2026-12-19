/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlkemKeccak2_136_06Decomp
import GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim
meta import Lean
meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute

/-!
# Dual-Lane NEON `keccak2<136, {0x06, 0x1f}>` (`SHA3-256` & `SHAKE-256`) V2 Proofs (`KeccakNeon136`)

Unified `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` proofs for both `keccak2_136_06Atom`
(`SHA3-256`) and `keccak2_136_1fAtom` (`SHAKE-256`, `outLen ∈ {32, 128}`), sharing the
block-absorption loop (`B0–B7`) across both variants via `KeccakNeonPermute` and
`KeccakNeonBlockSim` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId BasicBlock Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_136_06Decomp (
  mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
  mlkemKeccak2_136_06_decompiled mlkemKeccak2_136_06_ir_2 mlkemKeccak2_136_06_ir_4
  mlkemKeccak2_136_06_ir_6 mlkemKeccak2_136_06_ir_8
)
open GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp (
  mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
  mlkemKeccak2_136_1f_decompiled mlkemKeccak2_136_1f_ir_2 mlkemKeccak2_136_1f_ir_4
  mlkemKeccak2_136_1f_ir_6 mlkemKeccak2_136_1f_ir_8
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb sha3_256List shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full ptsTo_to_uninit_exact
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccak2_136_06Atom keccak2_136_1fAtom keccakRcAtom
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakXorBlock packDualState packDualState_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorbPrefix_zero keccakAbsorbPrefix_succ keccakAbsorb_eq_final
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs loopSlotsProp
  checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes leBytes128_zero_eq leBytes64_zero_eq packDualState_zero
  zeroChunks ptsTo_zeroChunks_eq padPreLast replicate_split_at pad_pre_strb
  pad_after_strb_merge pad0_split_last pad0_merge_last truncate8_or32_0x80
  ptsTo_split_drop ptsTo_split_block136 single_of_dual_136_06 single_of_dual_136_1f
  umulh_lsr7_magic_eq_div136 condHolds_CC_lt136_iff condHolds_HI_self_false
  condHolds_NE_sub_eq_decide bv64_sub_of_le_nat rem136_src_bound
  loadBlock136CallSpec fnSpecAt_loadBlock136
  squeeze2_136_CallSpec fnSpecAt_squeeze2_136 extract_sha3_256_eq extract_shake256_eq
  argsMatch_c3 argsMatch_c5
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (
  ipm_cut wpOps_append uninitChunks ptsToUninit_eq_chunks BBase BVal BSlot BSemCtx
  bSlotsProp bSlotsProp_append scratchChain bSlotsProp_scratch_eq
  uninit16s_elim_scratchChain scratchChain_bupd_uninit16 packDualState_to_scratchChain
  checkKeccakBlockOps wpOps_jump_of_check wpBlock_ret_of_check wpBlock_condBrNE_of_check
  wpOps_prefix_of_check dualSlotsList scratchSlotsList uninit16SlotsList loopSlotsList
  blkSlotsList pad1PreSlotsList sqzSlotsList
  ptsTo_packDualState_eq_bSlots loopSlotsProp_eq_bSlots ptsTo_blk_eq_bSlots
  ptsTo_pad1Pre_eq_bSlots ptsToUninit16s_eq_bSlots bSlots_sqz_eq_extract
  loopParamsBVal loopExitBVal map_loopParamsBVal map_loopExitBVal
)

/-! ## 1. Variant Dispatch, Loop Specs, & Reflective Block Checkers -/

private def mkCtx136 (ds : BitVec 8) (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (msg0 msg1 : List (BitVec 8)) (pass64 : List (BitVec 64)) : BSemCtx :=
  ⟨17, ds, ab0, s0, s1, msg0, msg1, pass64⟩

private def cfg136 (pl : LinkPlacement) (is1f : Bool) : CallCfg :=
  if is1f then CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv
  else CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv

private def ir136 (is1f : Bool) : VDec.IR.IRFn :=
  if is1f then mlkemKeccak2_136_1fIR else mlkemKeccak2_136_06IR

private def ds136 (is1f : Bool) : BitVec 8 := if is1f then 0x1f#8 else 0x06#8
private def ds64_136 (is1f : Bool) : BitVec 64 := if is1f then 31#64 else 6#64
private def ir2_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_2 else mlkemKeccak2_136_06_ir_2
private def ir4_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_4 else mlkemKeccak2_136_06_ir_4
private def ir6_136 (is1f : Bool) : BasicBlock :=
  if is1f then mlkemKeccak2_136_1f_ir_6 else mlkemKeccak2_136_06_ir_6

private theorem ds136_and_80 (is1f : Bool) : ds136 is1f &&& 0x80#8 = 0#8 := by
  cases is1f <;> decide

private def spec06_L1 : KeccakLoopSpec := {
  params := [.lane 11, .lane 23, .lane 16, .lane 9, .lane 19, .lane 18, .lane 4, .lane 12,
             .lane 17, .lane 6, .lane 1, .lane 24, .lane 13, .lane 2, .rcBase, .rcOff,
             .lane 5, .lane 0, .lane 3, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 7), (144#64, some 8), (160#64, some 14)]
  exitArgs := [.pass 0, .pass 1, .lane 0, .lane 1, .lane 2, .lane 3, .lane 4, .lane 5,
               .lane 24, .lane 6, .lane 9, .lane 10, .lane 11, .lane 12, .lane 13, .lane 15,
               .lane 16, .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23,
               .pass 2, .pass 3, .rcBase, .pass 4, .pass 5]
}

private def spec06_L2 : KeccakLoopSpec := {
  params := [.lane 12, .lane 18, .lane 11, .lane 16, .lane 14, .lane 19, .lane 24, .lane 23,
             .lane 1, .lane 2, .lane 17, .lane 13, .lane 5, .lane 0, .lane 3, .rcBase, .rcOff,
             .lane 21, .lane 22, .lane 10, .lane 15, .lane 20, .pass 0, .pass 1, .pass 2]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, some 7), (112#64, some 6),
            (128#64, some 9), (144#64, some 8), (160#64, some 4)]
  exitArgs := [.lane 0, .lane 1, .lane 24, .lane 2, .lane 3, .lane 5, .lane 20, .lane 21,
               .lane 22, .lane 23, .pass 0, .pass 1, .pass 2]
}

private def spec1f_L1 : KeccakLoopSpec :=
  { spec06_L1 with
    params := spec06_L1.params ++ [.pass 6, .pass 7]
    exitArgs := spec06_L1.exitArgs ++ [.pass 6, .pass 7] }

private def spec1f_L2 : KeccakLoopSpec := {
  params := [.lane 11, .lane 16, .lane 12, .lane 18, .lane 7, .lane 23, .lane 24, .lane 1,
             .lane 19, .lane 17, .lane 9, .lane 14, .rcBase, .rcOff, .lane 13, .lane 8,
             .lane 5, .lane 0, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none),
            (112#64, some 2), (128#64, some 3), (144#64, some 6), (160#64, some 4)]
  exitArgs := [.pass 0, .pass 1, .pass 2, .pass 3,
               .lane 24, .lane 0, .lane 1, .lane 8, .lane 9, .lane 10, .lane 11,
               .lane 5, .lane 7, .lane 12, .lane 13, .lane 14, .lane 15, .lane 16,
               .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23]
}

private def specL1 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L1 else spec06_L1
private def specL2 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L2 else spec06_L2

/-! ### Fast Primitive-Recursor Checker for `checkKeccakLoop` -/

private noncomputable def fastNatCmp (a b : Nat) : Ordering :=
  @Bool.rec (fun _ => Ordering)
    (@Bool.rec (fun _ => Ordering) .gt .eq (Nat.beq a b))
    .lt (Nat.blt a b)

private theorem fastNatCmp_eq (a b : Nat) : fastNatCmp a b = compare a b := by
  unfold fastNatCmp
  change @Bool.rec (fun _ => Ordering) (@Bool.rec (fun _ => Ordering) .gt .eq (Nat.beq a b)) .lt (Nat.blt a b) =
    compareOfLessAndEq a b
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · have hb : Nat.blt a b = true := Nat.blt_eq.mpr hlt
    rw [hb]; simp [hlt]
  · have hb : Nat.blt a b = false := by
      cases h : Nat.blt a b
      · rfl
      · exact absurd (Nat.blt_eq.mp h) hlt
    rw [hb]; simp only [hlt, ↓reduceIte]
    by_cases heq : a = b
    · subst heq; rw [Nat.beq_refl]; simp
    · have hne : Nat.beq a b = false := by
        cases h : Nat.beq a b
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) heq
      rw [hne]; simp [heq]

private noncomputable def fastKExprTag : KeccakNeonPermute.KExpr → Nat :=
  @KeccakNeonPermute.KExpr.rec (fun _ => Nat)
    (fun _ => 0) 1 (fun _ => 2) (fun _ _ _ _ => 3) (fun _ _ _ _ => 4)
    (fun _ _ _ _ => 5) (fun _ _ _ _ => 6) (fun _ _ _ => 7) (fun _ _ _ _ _ => 8) (fun _ _ _ => 9)

private theorem fastKExprTag_eq (e : KeccakNeonPermute.KExpr) : fastKExprTag e = e.tag := by
  cases e <;> rfl

private noncomputable def fastKExprBeq : KeccakNeonPermute.KExpr → KeccakNeonPermute.KExpr → Bool :=
  @KeccakNeonPermute.KExpr.rec (fun _ => KeccakNeonPermute.KExpr → Bool)
    (fun k1 e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun k2 => Nat.beq k1 k2) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) true (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun k1 e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun k2 => Nat.beq k1 k2) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun a2 b2 _ _ => @Bool.rec (fun _ => Bool) false (ihb b2) (iha a2)) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun a2 b2 _ _ => @Bool.rec (fun _ => Bool) false (ihb b2) (iha a2))
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun a2 b2 _ _ => @Bool.rec (fun _ => Bool) false (ihb b2) (iha a2)) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun a2 b2 _ _ => @Bool.rec (fun _ => Bool) false (ihb b2) (iha a2)) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun s1 _ iha e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun s2 a2 _ => @Bool.rec (fun _ => Bool) false (iha a2) (Nat.beq s1 s2)) (fun _ _ _ _ _ => false) (fun _ _ _ => false) e2)
    (fun s1 _ _ ihd ihn e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false)
      (fun s2 d2 n2 _ _ => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (ihn n2) (ihd d2)) (Nat.beq s1 s2)) (fun _ _ _ => false) e2)
    (fun s1 _ iha e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Bool)
      (fun _ => false) false (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false)
      (fun s2 a2 _ => @Bool.rec (fun _ => Bool) false (iha a2) (Nat.beq s1 s2)) e2)

private theorem bool_rec_and (a b : Bool) : @Bool.rec (fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

private theorem fastKExprBeq_eq (a b : KeccakNeonPermute.KExpr) : fastKExprBeq a b = a.beq b := by
  induction a generalizing b with
  | var k1 => cases b <;> rfl
  | rc => cases b <;> rfl
  | scratch k1 => cases b <;> rfl
  | xor a1 b1 iha ihb =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq b1 _) (fastKExprBeq a1 _) = _
    rw [bool_rec_and, iha, ihb]; rfl
  | bic a1 b1 iha ihb =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq b1 _) (fastKExprBeq a1 _) = _
    rw [bool_rec_and, iha, ihb]; rfl
  | or a1 b1 iha ihb =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq b1 _) (fastKExprBeq a1 _) = _
    rw [bool_rec_and, iha, ihb]; rfl
  | add2d a1 b1 iha ihb =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq b1 _) (fastKExprBeq a1 _) = _
    rw [bool_rec_and, iha, ihb]; rfl
  | shl2d s1 a1 iha =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq a1 _) (Nat.beq s1 _) = _
    rw [bool_rec_and, iha]; rfl
  | usra2d s1 d1 n1 ihd ihn =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (fastKExprBeq n1 _) (fastKExprBeq d1 _)) (Nat.beq s1 _) = _
    rw [bool_rec_and, bool_rec_and, ihd, ihn, ← Bool.and_assoc]; rfl
  | rot2d s1 a1 iha =>
    cases b <;> try rfl
    change @Bool.rec (fun _ => Bool) false (fastKExprBeq a1 _) (Nat.beq s1 _) = _
    rw [bool_rec_and, iha]; rfl

private noncomputable def fastOrdThen (o1 o2 : Ordering) : Ordering :=
  @Ordering.rec (fun _ => Ordering) .lt o2 .gt o1

private theorem fastOrdThen_eq (o1 o2 : Ordering) :
    fastOrdThen o1 o2 = (match o1 with | .eq => o2 | o => o) := by
  cases o1 <;> rfl

private noncomputable def fastKExprCmp : KeccakNeonPermute.KExpr → KeccakNeonPermute.KExpr → Ordering :=
  @KeccakNeonPermute.KExpr.rec (fun _ => KeccakNeonPermute.KExpr → Ordering)
    (fun k1 e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun k2 => fastNatCmp k1 k2) .lt (fun _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt)
      (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .eq (fun _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt)
      (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun k1 e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun k2 => fastNatCmp k1 k2) (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt)
      (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun a2 b2 _ _ => fastOrdThen (iha a2) (ihb b2)) (fun _ _ _ _ => .lt)
      (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun a2 b2 _ _ => fastOrdThen (iha a2) (ihb b2))
      (fun _ _ _ _ => .lt) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt)
      (fun a2 b2 _ _ => fastOrdThen (iha a2) (ihb b2)) (fun _ _ _ _ => .lt) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun _ _ iha ihb e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt)
      (fun _ _ _ _ => .gt) (fun a2 b2 _ _ => fastOrdThen (iha a2) (ihb b2)) (fun _ _ _ => .lt) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun s1 _ iha e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt)
      (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt) (fun s2 a2 _ => fastOrdThen (fastNatCmp s1 s2) (iha a2)) (fun _ _ _ _ _ => .lt) (fun _ _ _ => .lt) e2)
    (fun s1 _ _ ihd ihn e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt)
      (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ => .gt)
      (fun s2 d2 n2 _ _ => fastOrdThen (fastNatCmp s1 s2) (fastOrdThen (ihd d2) (ihn n2))) (fun _ _ _ => .lt) e2)
    (fun s1 _ iha e2 => @KeccakNeonPermute.KExpr.rec (fun _ => Ordering)
      (fun _ => .gt) .gt (fun _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt)
      (fun _ _ _ _ => .gt) (fun _ _ _ _ => .gt) (fun _ _ _ => .gt) (fun _ _ _ _ _ => .gt)
      (fun s2 a2 _ => fastOrdThen (fastNatCmp s1 s2) (iha a2)) e2)

private theorem fastKExprCmp_eq (a b : KeccakNeonPermute.KExpr) : fastKExprCmp a b = a.cmp b := by
  induction a generalizing b with
  | var k1 => cases b <;> first | exact fastNatCmp_eq _ _ | rfl
  | rc => cases b <;> rfl
  | scratch k1 => cases b <;> first | exact fastNatCmp_eq _ _ | rfl
  | xor a1 b1 iha ihb =>
    cases b <;> try rfl
    change fastOrdThen (fastKExprCmp a1 _) (fastKExprCmp b1 _) = _
    rw [fastOrdThen_eq, iha, ihb]; rfl
  | bic a1 b1 iha ihb =>
    cases b <;> try rfl
    change fastOrdThen (fastKExprCmp a1 _) (fastKExprCmp b1 _) = _
    rw [fastOrdThen_eq, iha, ihb]; rfl
  | or a1 b1 iha ihb =>
    cases b <;> try rfl
    change fastOrdThen (fastKExprCmp a1 _) (fastKExprCmp b1 _) = _
    rw [fastOrdThen_eq, iha, ihb]; rfl
  | add2d a1 b1 iha ihb =>
    cases b <;> try rfl
    change fastOrdThen (fastKExprCmp a1 _) (fastKExprCmp b1 _) = _
    rw [fastOrdThen_eq, iha, ihb]; rfl
  | shl2d s1 a1 iha =>
    cases b <;> try rfl
    change fastOrdThen (fastNatCmp s1 _) (fastKExprCmp a1 _) = _
    rw [fastOrdThen_eq, fastNatCmp_eq, iha]; rfl
  | usra2d s1 d1 n1 ihd ihn =>
    cases b <;> try rfl
    change fastOrdThen (fastNatCmp s1 _) (fastOrdThen (fastKExprCmp d1 _) (fastKExprCmp n1 _)) = _
    rw [fastOrdThen_eq, fastOrdThen_eq, fastNatCmp_eq, ihd, ihn]; rfl
  | rot2d s1 a1 iha =>
    cases b <;> try rfl
    change fastOrdThen (fastNatCmp s1 _) (fastKExprCmp a1 _) = _
    rw [fastOrdThen_eq, fastNatCmp_eq, iha]; rfl

private noncomputable def fastFlattenXorAcc :
    KeccakNeonPermute.KExpr → List KeccakNeonPermute.KExpr → List KeccakNeonPermute.KExpr :=
  @KeccakNeonPermute.KExpr.rec (fun _ => List KeccakNeonPermute.KExpr → List KeccakNeonPermute.KExpr)
    (fun k acc => .var k :: acc)
    (fun acc => .rc :: acc)
    (fun id acc => .scratch id :: acc)
    (fun _ _ iha ihb acc => iha (ihb acc))
    (fun a b _ _ acc => .bic a b :: acc)
    (fun a b _ _ acc => .or a b :: acc)
    (fun a b _ _ acc => .add2d a b :: acc)
    (fun sh a _ acc => .shl2d sh a :: acc)
    (fun sh vd vn _ _ acc => .usra2d sh vd vn :: acc)
    (fun k a _ acc => .rot2d k a :: acc)

private theorem fastFlattenXorAcc_eq (e : KeccakNeonPermute.KExpr) (acc : List KeccakNeonPermute.KExpr) :
    fastFlattenXorAcc e acc = KeccakNeonPermute.flattenXor e ++ acc := by
  induction e generalizing acc with
  | xor a b iha ihb =>
    change fastFlattenXorAcc a (fastFlattenXorAcc b acc) = _
    rw [ihb, iha, KeccakNeonPermute.flattenXor, List.append_assoc]
  | _ => rfl

private noncomputable def fastInsertSorted (x : KeccakNeonPermute.KExpr) :
    List KeccakNeonPermute.KExpr → List KeccakNeonPermute.KExpr :=
  @List.rec KeccakNeonPermute.KExpr (fun _ => List KeccakNeonPermute.KExpr)
    [x]
    (fun y ys ih =>
      @Ordering.rec (fun _ => List KeccakNeonPermute.KExpr)
        (x :: y :: ys) (x :: y :: ys) (y :: ih) (fastKExprCmp x y))

private theorem fastInsertSorted_eq (x : KeccakNeonPermute.KExpr) (xs : List KeccakNeonPermute.KExpr) :
    fastInsertSorted x xs = KeccakNeonPermute.insertSorted x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change @Ordering.rec (fun _ => List KeccakNeonPermute.KExpr) (x :: y :: ys) (x :: y :: ys)
      (y :: fastInsertSorted x ys) (fastKExprCmp x y) = _
    rw [fastKExprCmp_eq, ih]
    conv => rhs; unfold KeccakNeonPermute.insertSorted
    cases x.cmp y <;> rfl

private noncomputable def fastSortKExprs :
    List KeccakNeonPermute.KExpr → List KeccakNeonPermute.KExpr :=
  @List.rec KeccakNeonPermute.KExpr (fun _ => List KeccakNeonPermute.KExpr)
    []
    (fun x _ ih => fastInsertSorted x ih)

private theorem fastSortKExprs_eq (xs : List KeccakNeonPermute.KExpr) :
    fastSortKExprs xs = KeccakNeonPermute.sortKExprs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change fastInsertSorted x (fastSortKExprs xs) = _
    rw [ih, fastInsertSorted_eq]; rfl

private noncomputable def fastRebuildXor : List KeccakNeonPermute.KExpr → KeccakNeonPermute.KExpr :=
  @List.rec KeccakNeonPermute.KExpr (fun _ => KeccakNeonPermute.KExpr)
    (.var 0)
    (fun x rest ih =>
      @List.rec KeccakNeonPermute.KExpr (fun _ => KeccakNeonPermute.KExpr) x (fun _ _ _ => .xor x ih) rest)

private theorem fastRebuildXor_eq : ∀ xs : List KeccakNeonPermute.KExpr,
    fastRebuildXor xs = KeccakNeonPermute.rebuildXor xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    change KeccakNeonPermute.KExpr.xor x (fastRebuildXor (y :: rest)) = _
    rw [fastRebuildXor_eq (y :: rest)]; rfl

private noncomputable def fastMkXor (a b : KeccakNeonPermute.KExpr) : KeccakNeonPermute.KExpr :=
  fastRebuildXor (fastSortKExprs (fastFlattenXorAcc a (fastFlattenXorAcc b [])))

private theorem fastMkXor_eq (a b : KeccakNeonPermute.KExpr) :
    fastMkXor a b = KeccakNeonPermute.mkXor a b := by
  unfold fastMkXor KeccakNeonPermute.mkXor
  rw [fastFlattenXorAcc_eq, fastFlattenXorAcc_eq, List.append_nil, fastSortKExprs_eq, fastRebuildXor_eq]

private noncomputable def fastMkOr (a b : KeccakNeonPermute.KExpr) : KeccakNeonPermute.KExpr :=
  @Bool.rec (fun _ => KeccakNeonPermute.KExpr) (.or a b) a (fastKExprBeq a b)

private theorem fastMkOr_eq (a b : KeccakNeonPermute.KExpr) :
    fastMkOr a b = KeccakNeonPermute.mkOr a b := by
  unfold fastMkOr KeccakNeonPermute.mkOr; rw [fastKExprBeq_eq]; cases a.beq b <;> rfl

private noncomputable def fastMkRot (k : Nat) (a : KeccakNeonPermute.KExpr) : KeccakNeonPermute.KExpr :=
  @Bool.rec (fun _ => KeccakNeonPermute.KExpr) (.rot2d k a) a (Nat.beq k 0)

private theorem fastMkRot_eq (k : Nat) (a : KeccakNeonPermute.KExpr) :
    fastMkRot k a = KeccakNeonPermute.mkRot k a := by
  unfold fastMkRot KeccakNeonPermute.mkRot
  cases h : Nat.beq k 0
  · have h' : (k == 0) = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
  · have h' : (k == 0) = true := h
    simp only [h', ↓reduceIte]

private noncomputable def fastMkUsra (sh : Nat) (vd vn : KeccakNeonPermute.KExpr) : KeccakNeonPermute.KExpr :=
  match vd with
  | .add2d x y =>
    @Bool.rec (fun _ => KeccakNeonPermute.KExpr) (.usra2d sh (.add2d x y) vn) (.rot2d 1 vn)
      (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (fastKExprBeq y vn) (fastKExprBeq x vn)) (Nat.beq sh 63))
  | .shl2d k x =>
    @Bool.rec (fun _ => KeccakNeonPermute.KExpr) (.usra2d sh (.shl2d k x) vn) (.rot2d k vn)
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false
          (@Bool.rec (fun _ => Bool) false (Nat.beq (Nat.add k sh) 64) (Nat.blt k 64))
          (Nat.blt 0 k))
        (fastKExprBeq x vn))
  | _ => .usra2d sh vd vn

private theorem fastMkUsra_eq (sh : Nat) (vd vn : KeccakNeonPermute.KExpr) :
    fastMkUsra sh vd vn = KeccakNeonPermute.mkUsra sh vd vn := by
  cases vd with
  | add2d x y =>
    unfold fastMkUsra KeccakNeonPermute.mkUsra; dsimp only
    rw [bool_rec_and, bool_rec_and, fastKExprBeq_eq, fastKExprBeq_eq]
    have h1 : (Nat.beq sh 63 && (x.beq vn && y.beq vn)) = ((sh == 63) && x.beq vn && y.beq vn) := by
      rw [← Bool.and_assoc]; rfl
    rw [h1]; cases ((sh == 63) && x.beq vn && y.beq vn) <;> rfl
  | shl2d k x =>
    unfold fastMkUsra KeccakNeonPermute.mkUsra; dsimp only
    rw [bool_rec_and, bool_rec_and, bool_rec_and, fastKExprBeq_eq]
    have h1 : (x.beq vn && (Nat.blt 0 k && (Nat.blt k 64 && Nat.beq (Nat.add k sh) 64))) =
        (x.beq vn && Nat.blt 0 k && Nat.blt k 64 && (k + sh == 64)) := by
      simp only [Bool.and_assoc]; rfl
    rw [h1]; cases (x.beq vn && Nat.blt 0 k && Nat.blt k 64 && (k + sh == 64)) <;> rfl
  | _ => rfl

private noncomputable def fastKeccakCExpr (x : Nat) : KeccakNeonPermute.KExpr :=
  fastMkXor (fastMkXor (fastMkXor (fastMkXor (.var x) (.var (x + 5))) (.var (x + 10))) (.var (x + 15)))
    (.var (x + 20))

private noncomputable def fastKeccakDExpr (x : Nat) : KeccakNeonPermute.KExpr :=
  fastMkXor (fastKeccakCExpr ((x + 4) % 5)) (fastMkRot 1 (fastKeccakCExpr ((x + 1) % 5)))

private noncomputable def fastKeccakAThetaExpr (idx : Nat) : KeccakNeonPermute.KExpr :=
  fastMkXor (.var idx) (fastKeccakDExpr (idx % 5))

private noncomputable def fastKeccakBRhoPiExpr (idx : Nat) : KeccakNeonPermute.KExpr :=
  let x' := idx % 5
  let y' := idx / 5
  let x := (x' + 3 * y') % 5
  let y := x'
  fastMkRot (HookDischarge.CryptoMlKem.Spec.Keccak.keccakRhoOffset (5 * y + x)) (fastKeccakAThetaExpr (5 * y + x))

private noncomputable def fastKeccakSpecRound (idx : Nat) : KeccakNeonPermute.KExpr :=
  let x := idx % 5
  let y := idx / 5
  let chi := fastMkXor (fastKeccakBRhoPiExpr (5 * y + x))
    (.bic (fastKeccakBRhoPiExpr (5 * y + (x + 2) % 5))
          (fastKeccakBRhoPiExpr (5 * y + (x + 1) % 5)))
  @Bool.rec (fun _ => KeccakNeonPermute.KExpr) chi (fastMkXor chi .rc) (Nat.beq idx 0)

private theorem fastKeccakSpecRound_eq (idx : Nat) :
    fastKeccakSpecRound idx = KeccakNeonPermute.keccakSpecRound idx := by
  have hc : ∀ x, fastKeccakCExpr x = KeccakNeonPermute.keccakCExpr x := fun x => by
    unfold fastKeccakCExpr KeccakNeonPermute.keccakCExpr; repeat rw [fastMkXor_eq]
  have hd : ∀ x, fastKeccakDExpr x = KeccakNeonPermute.keccakDExpr x := fun x => by
    unfold fastKeccakDExpr KeccakNeonPermute.keccakDExpr; rw [fastMkXor_eq, fastMkRot_eq, hc, hc]
  have ha : ∀ i, fastKeccakAThetaExpr i = KeccakNeonPermute.keccakAThetaExpr i := fun i => by
    unfold fastKeccakAThetaExpr KeccakNeonPermute.keccakAThetaExpr; rw [fastMkXor_eq, hd]
  have hb : ∀ i, fastKeccakBRhoPiExpr i = KeccakNeonPermute.keccakBRhoPiExpr i := fun i => by
    unfold fastKeccakBRhoPiExpr KeccakNeonPermute.keccakBRhoPiExpr; dsimp only; rw [fastMkRot_eq, ha]
  unfold fastKeccakSpecRound KeccakNeonPermute.keccakSpecRound
  dsimp only; rw [fastMkXor_eq, hb, hb, hb]
  cases h : Nat.beq idx 0
  · have h' : (idx == 0) = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
  · rw [fastMkXor_eq]
    have h' : (idx == 0) = true := h
    simp only [h', ↓reduceIte]

private meta def kExprToExpr : KeccakNeonPermute.KExpr → Lean.Expr
  | .var k => Lean.mkApp (Lean.mkConst ``KeccakNeonPermute.KExpr.var) (Lean.mkNatLit k)
  | .rc => Lean.mkConst ``KeccakNeonPermute.KExpr.rc
  | .scratch id => Lean.mkApp (Lean.mkConst ``KeccakNeonPermute.KExpr.scratch) (Lean.mkNatLit id)
  | .xor a b => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.xor) (kExprToExpr a) (kExprToExpr b)
  | .bic a b => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.bic) (kExprToExpr a) (kExprToExpr b)
  | .or a b => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.or) (kExprToExpr a) (kExprToExpr b)
  | .add2d a b => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.add2d) (kExprToExpr a) (kExprToExpr b)
  | .shl2d sh a => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.shl2d) (Lean.mkNatLit sh) (kExprToExpr a)
  | .usra2d sh vd vn => Lean.mkApp3 (Lean.mkConst ``KeccakNeonPermute.KExpr.usra2d) (Lean.mkNatLit sh) (kExprToExpr vd) (kExprToExpr vn)
  | .rot2d k a => Lean.mkApp2 (Lean.mkConst ``KeccakNeonPermute.KExpr.rot2d) (Lean.mkNatLit k) (kExprToExpr a)

local syntax (name := keccakSpecListSyn) "keccak_spec_list%" : term

@[local term_elab keccakSpecListSyn]
private meta def elabKeccakSpecList : Lean.Elab.Term.TermElab := fun _ _ => do
  let keTy := Lean.mkConst ``KeccakNeonPermute.KExpr
  let mut acc := Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) keTy
  for i in [0 : 25] do
    let k := 24 - i
    acc := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) keTy
      (kExprToExpr (KeccakNeonPermute.keccakSpecRound k)) acc
  return acc

private def kSpecList : List KeccakNeonPermute.KExpr := keccak_spec_list%

private noncomputable def fastGetKExpr : List KeccakNeonPermute.KExpr → Nat → KeccakNeonPermute.KExpr :=
  @List.rec KeccakNeonPermute.KExpr (fun _ => Nat → KeccakNeonPermute.KExpr)
    (fun _ => .var 0)
    (fun v _ ih i => @Nat.rec (fun _ => KeccakNeonPermute.KExpr) v (fun j _ => ih j) i)

private noncomputable def fastSpecTbl (k : Nat) : KeccakNeonPermute.KExpr := fastGetKExpr kSpecList k

private noncomputable def checkKSpecTblAux : Nat → List KeccakNeonPermute.KExpr → Bool :=
  fun k xs => @List.rec KeccakNeonPermute.KExpr (fun _ => Nat → Bool)
    (fun _ => true)
    (fun e _ ih i => @Bool.rec (fun _ => Bool) false (ih (Nat.succ i)) (fastKExprBeq e (fastKeccakSpecRound i)))
    xs k

private theorem checkKSpecTblAux_sound : ∀ (xs : List KeccakNeonPermute.KExpr) (base k : Nat),
    checkKSpecTblAux base xs = true → k < xs.length →
    fastGetKExpr xs k = KeccakNeonPermute.keccakSpecRound (base + k)
  | [], _, _, _, hk => by cases hk
  | e :: rest, base, k, h, hk => by
    change @Bool.rec (fun _ => Bool) false (checkKSpecTblAux (Nat.succ base) rest)
      (fastKExprBeq e (fastKeccakSpecRound base)) = true at h
    rw [bool_rec_and, Bool.and_eq_true, fastKExprBeq_eq] at h
    cases k with
    | zero =>
      rw [Nat.add_zero]
      exact (eq_of_beq h.1).trans (fastKeccakSpecRound_eq base)
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hk
      have ih := checkKSpecTblAux_sound rest (base + 1) j h.2 hj
      change fastGetKExpr rest j = _
      rw [ih, show base + 1 + j = base + (j + 1) by omega]

private theorem kSpecList_ok : checkKSpecTblAux 0 kSpecList = true := rfl

private theorem fastSpecTbl_eq (k : Nat) (hk : Nat.blt k 25 = true) :
    fastSpecTbl k = KeccakNeonPermute.keccakSpecRound k := by
  have hlt : k < kSpecList.length := Nat.blt_eq.mp hk
  have h := checkKSpecTblAux_sound kSpecList 0 k kSpecList_ok hlt
  rw [Nat.zero_add] at h; exact h

private noncomputable def fastKValBeq : KeccakNeonPermute.KVal → KeccakNeonPermute.KVal → Bool :=
  @KeccakNeonPermute.KVal.rec (fun _ => KeccakNeonPermute.KVal → Bool)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun b => Nat.beq a.toFin.val b.toFin.val) (fun _ => false) false false false false false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun b => Nat.beq a.toFin.val b.toFin.val) false false false false false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) true false false false false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false true false false false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false true false false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false true false (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false false true (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false false false (fun b => Nat.beq a.toFin.val b.toFin.val) (fun _ => false) (fun _ => false) (fun _ => false) v2)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false false false (fun _ => false) (fun b => Nat.beq a.toFin.val b.toFin.val) (fun _ => false) (fun _ => false) v2)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false false false (fun _ => false) (fun _ => false) (fun b => fastKExprBeq a b) (fun _ => false) v2)
    (fun a v2 => @KeccakNeonPermute.KVal.rec (fun _ => Bool) (fun _ => false) (fun _ => false) false false false false false (fun _ => false) (fun _ => false) (fun _ => false) (fun b => Nat.beq a b) v2)

private theorem bv_natBeq_eq {w : Nat} (a b : BitVec w) : Nat.beq a.toFin.val b.toFin.val = (a == b) := by
  cases h : (a == b)
  · cases hb : Nat.beq a.toFin.val b.toFin.val
    · rfl
    · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
  · rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _

private theorem fastKValBeq_eq (a b : KeccakNeonPermute.KVal) : fastKValBeq a b = a.beq b := by
  cases a <;> cases b <;> first | rfl | exact fastKExprBeq_eq _ _

private noncomputable def fastKValListBeq :
    List KeccakNeonPermute.KVal → List KeccakNeonPermute.KVal → Bool :=
  @List.rec KeccakNeonPermute.KVal (fun _ => List KeccakNeonPermute.KVal → Bool)
    (fun ys => @List.rec KeccakNeonPermute.KVal (fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun x _ ih ys =>
      @List.rec KeccakNeonPermute.KVal (fun _ => Bool) false
        (fun y ys' _ => @Bool.rec (fun _ => Bool) false (ih ys') (fastKValBeq x y)) ys)

private theorem fastKValListBeq_eq (xs ys : List KeccakNeonPermute.KVal) :
    fastKValListBeq xs ys = (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change @Bool.rec (fun _ => Bool) false (fastKValListBeq xs ys) (fastKValBeq x y) = _
      rw [bool_rec_and, fastKValBeq_eq, ih]; rfl

private noncomputable def fastKEnvGet : List KeccakNeonPermute.KVal → Nat → KeccakNeonPermute.KVal :=
  @List.rec KeccakNeonPermute.KVal (fun _ => Nat → KeccakNeonPermute.KVal)
    (fun _ => .const64 0#64)
    (fun v _ ih i => @Nat.rec (fun _ => KeccakNeonPermute.KVal) v (fun j _ => ih j) i)

private theorem fastKEnvGet_eq (env : List KeccakNeonPermute.KVal) (i : Nat) :
    fastKEnvGet env i = KeccakNeonPermute.kEnvGet env i := by
  induction env generalizing i with
  | nil => rfl
  | cons v rest ih => cases i with | zero => rfl | succ j => exact ih j

private noncomputable def fastSlotPull (offVal : Nat) :
    List (BitVec 64 × KeccakNeonPermute.KExpr) →
      Option (KeccakNeonPermute.KExpr × List (BitVec 64 × KeccakNeonPermute.KExpr)) :=
  @List.rec (BitVec 64 × KeccakNeonPermute.KExpr)
    (fun _ => Option (KeccakNeonPermute.KExpr × List (BitVec 64 × KeccakNeonPermute.KExpr)))
    none
    (fun kv rest ih =>
      @Bool.rec (fun _ => Option (KeccakNeonPermute.KExpr × List (BitVec 64 × KeccakNeonPermute.KExpr)))
        (@Option.rec (KeccakNeonPermute.KExpr × List (BitVec 64 × KeccakNeonPermute.KExpr))
          (fun _ => Option (KeccakNeonPermute.KExpr × List (BitVec 64 × KeccakNeonPermute.KExpr)))
          none (fun p => some (p.1, kv :: p.2)) ih)
        (some (kv.2, rest))
        (Nat.beq kv.1.toFin.val offVal))

private theorem fastSlotPull_eq (off : BitVec 64) (slots : List (BitVec 64 × KeccakNeonPermute.KExpr)) :
    fastSlotPull off.toFin.val slots = KeccakNeonPermute.slotPull off slots := by
  induction slots with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    change @Bool.rec (fun _ => _)
      (@Option.rec _ (fun _ => _) none (fun p => some (p.1, (k, v) :: p.2)) (fastSlotPull off.toFin.val rest))
      (some (v, rest)) (Nat.beq k.toFin.val off.toFin.val) = _
    rw [bv_natBeq_eq, ih]
    conv => rhs; unfold KeccakNeonPermute.slotPull
    cases h : (k == off)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases KeccakNeonPermute.slotPull off rest <;> rfl
    · simp only [↓reduceIte]

private theorem bv4_3_append_toNat (a : BitVec 4) (b : BitVec 3) :
    (a ++ b).toNat = Nat.add (Nat.mul a.toFin.val 8) b.toFin.val := by
  rw [BitVec.toNat_append]
  have h1 : a.toNat <<< 3 = a.toNat * 8 := by rw [Nat.shiftLeft_eq]
  have hb : b.toNat < 8 := b.isLt
  have h2 : a.toNat * 8 ||| b.toNat = a.toNat * 8 + b.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, show a.toNat * 8 + b.toNat = 2 ^ 3 * a.toNat + b.toNat by omega,
        Nat.testBit_two_pow_mul_add a.toNat hb i]
    by_cases hi : i < 3
    · have h0 : (a.toNat * 8).testBit i = false := by
        rw [show a.toNat * 8 = 2 ^ 3 * a.toNat + 0 by omega, Nat.testBit_two_pow_mul_add _ (by decide) i]; simp [hi]
      simp [hi, h0]
    · have h0 : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
      rw [show a.toNat * 8 = 2 ^ 3 * a.toNat + 0 by omega, Nat.testBit_two_pow_mul_add _ (by decide) i]
      simp [hi, h0]
  rw [h1, h2]; rfl

private noncomputable def fastSimKeccakPure (op : VDec.IR.PureOp) (args : List KeccakNeonPermute.KVal) :
    Option KeccakNeonPermute.KVal :=
  match op with
  | .allocaAddr slot n =>
    @Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
      (@List.rec KeccakNeonPermute.KVal (fun _ => Option KeccakNeonPermute.KVal)
        (some (.ab (BitVec.ofInt 64 n))) (fun _ _ _ => none) args)
      (Nat.beq slot 0)
  | .const64 v =>
    @List.rec KeccakNeonPermute.KVal (fun _ => Option KeccakNeonPermute.KVal)
      (some (.const64 v)) (fun _ _ _ => none) args
  | .add64 =>
    match args with
    | [.ab off, .const64 c] => some (.ab (off + c))
    | [.rcBase, .rcOff] => some .rcPtr
    | [.rcOff, .const64 c] => @Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none (some .rcOffNext) (Nat.beq c.toFin.val 8)
    | _ => none
  | .sub64 =>
    match args with | [.rcOffNext, .const64 c] => some (.subNext c) | _ => none
  | .subFlags64 =>
    match args with | [.rcOffNext, .const64 c] => some (.flagsSub c) | _ => none
  | .simdReplicate q w =>
    match q, w, args with | true, .X64, [.rcVal64] => some (.v128 .rc) | _, _, _ => none
  | .simdThreeSame q u size opc =>
    match args with
    | [.v128 a, .v128 b] =>
      @Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
        (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal)
          (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal)
            (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
              (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal)
                (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none (some (.v128 (fastMkOr a b))) (Nat.beq size.toFin.val 2))
                (some (.v128 (.bic a b))) (Nat.beq size.toFin.val 1))
              (Nat.beq opc.toFin.val 3))
            (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none (some (.v128 (.add2d a b))) (Nat.beq size.toFin.val 3))
            (Nat.beq opc.toFin.val 16))
          (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
            (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none (some (.v128 (fastMkXor a b))) (Nat.beq opc.toFin.val 3))
            (Nat.beq size.toFin.val 0))
          u)
        q
    | _ => none
  | .simdImmShift q isOp immh immb opc =>
    let imm := Nat.add (Nat.mul immh.toFin.val 8) immb.toFin.val
    @Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
      (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
        (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal)
          (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
            (match args with | [.v128 a] => some (.v128 (.shl2d (Nat.sub imm 64) a)) | _ => none)
            (Nat.beq opc.toFin.val 10))
          (@Bool.rec (fun _ => Option KeccakNeonPermute.KVal) none
            (match args with | [.v128 vn, .v128 vd] => some (.v128 (fastMkUsra (Nat.sub 128 imm) vd vn)) | _ => none)
            (Nat.beq opc.toFin.val 2))
          isOp)
        (Nat.ble 64 imm))
      q
  | _ => none

private theorem fastSimKeccakPure_eq (op : VDec.IR.PureOp) (args : List KeccakNeonPermute.KVal) :
    fastSimKeccakPure op args = KeccakNeonPermute.simKeccakPure op args := by
  cases op with
  | allocaAddr slot n =>
    unfold fastSimKeccakPure KeccakNeonPermute.simKeccakPure; dsimp only
    cases h : Nat.beq slot 0 <;> cases args <;>
      simp [show (slot == 0) = _ from h]
  | const64 v =>
    unfold fastSimKeccakPure KeccakNeonPermute.simKeccakPure
    cases args <;> rfl
  | add64 =>
    unfold fastSimKeccakPure KeccakNeonPermute.simKeccakPure
    rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try (simp; done)
    cases a1 <;> cases a2 <;> try rfl
    rename_i c
    have hc : Nat.beq c.toFin.val 8 = (c == 8#64) := bv_natBeq_eq c 8#64
    dsimp only; rw [hc]; cases (c == 8#64) <;> rfl
  | sub64 => rfl
  | subFlags64 => rfl
  | simdReplicate q w => rfl
  | simdThreeSame q u size opc =>
    unfold fastSimKeccakPure KeccakNeonPermute.simKeccakPure
    rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try (simp; done)
    cases a1 <;> cases a2 <;> try rfl
    have hs0 : Nat.beq size.toFin.val 0 = (size == 0#2) := bv_natBeq_eq size 0#2
    have hs1 : Nat.beq size.toFin.val 1 = (size == 1#2) := bv_natBeq_eq size 1#2
    have hs2 : Nat.beq size.toFin.val 2 = (size == 2#2) := bv_natBeq_eq size 2#2
    have hs3 : Nat.beq size.toFin.val 3 = (size == 3#2) := bv_natBeq_eq size 3#2
    have ho3 : Nat.beq opc.toFin.val 3 = (opc == 3#5) := bv_natBeq_eq opc 3#5
    have ho16 : Nat.beq opc.toFin.val 16 = (opc == 16#5) := bv_natBeq_eq opc 16#5
    dsimp only
    rw [hs0, hs1, hs2, hs3, ho3, ho16, fastMkXor_eq, fastMkOr_eq]
    cases q <;> cases u <;> cases h0 : (size == 0#2) <;> cases h1 : (size == 1#2) <;>
      cases h2 : (size == 2#2) <;> cases h3 : (size == 3#2) <;>
      cases hc3 : (opc == 3#5) <;> cases hc16 : (opc == 16#5) <;> simp_all
  | simdImmShift q isOp immh immb opc =>
    unfold fastSimKeccakPure KeccakNeonPermute.simKeccakPure; dsimp only
    rw [bv4_3_append_toNat immh immb]
    have ho10 : Nat.beq opc.toFin.val 10 = (opc == 10#5) := bv_natBeq_eq opc 10#5
    have ho2 : Nat.beq opc.toFin.val 2 = (opc == 2#5) := bv_natBeq_eq opc 2#5
    rw [ho10, ho2]
    cases q <;> cases hle : Nat.ble 64 (Nat.add (Nat.mul immh.toFin.val 8) immb.toFin.val) <;>
      cases isOp <;> cases h10 : (opc == 10#5) <;> cases h2 : (opc == 2#5) <;>
      try (simp_all; done)
    · simp only [Bool.not_true, Bool.not_false, Bool.or_self, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      rcases args with _ | ⟨a1, _ | _⟩ <;> try (simp; done)
      cases a1 <;> rfl
    · simp only [Bool.not_true, Bool.or_self, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try (simp; done)
      cases a1 <;> cases a2 <;> try (simp; done)
      dsimp only; rw [fastMkUsra_eq]; rfl
  | _ => rfl

private noncomputable def fastMapEnv (env : List KeccakNeonPermute.KVal) :
    List Nat → List KeccakNeonPermute.KVal :=
  @List.rec Nat (fun _ => List KeccakNeonPermute.KVal) [] (fun i _ ih => fastKEnvGet env i :: ih)

private theorem fastMapEnv_eq (env : List KeccakNeonPermute.KVal) (idxs : List Nat) :
    fastMapEnv env idxs = idxs.map (KeccakNeonPermute.kEnvGet env) := by
  induction idxs with
  | nil => rfl
  | cons i rest ih =>
    change fastKEnvGet env i :: fastMapEnv env rest = _
    rw [fastKEnvGet_eq, ih]; rfl

private noncomputable def fastSimKeccakOps :
    List VDec.IR.Op → List KeccakNeonPermute.KVal → List (BitVec 64 × KeccakNeonPermute.KExpr) →
      Option (List KeccakNeonPermute.KVal × List (BitVec 64 × KeccakNeonPermute.KExpr)) :=
  @List.rec VDec.IR.Op
    (fun _ => List KeccakNeonPermute.KVal → List (BitVec 64 × KeccakNeonPermute.KExpr) →
      Option (List KeccakNeonPermute.KVal × List (BitVec 64 × KeccakNeonPermute.KExpr)))
    (fun env slots => some (env, slots))
    (fun op _ ih env slots =>
      match op with
      | .pure pOp argIdxs =>
        match fastSimKeccakPure pOp (fastMapEnv env argIdxs) with
        | some v => ih (v :: env) slots
        | none => none
      | .load .X64 false true addrIdx =>
        match fastKEnvGet env addrIdx with
        | .rcPtr => ih (.rcVal64 :: env) slots
        | _ => none
      | .loadQ addrIdx =>
        match fastKEnvGet env addrIdx with
        | .ab off =>
          match fastSlotPull off.toFin.val slots with
          | some (e, _) => ih (.v128 e :: env) slots
          | none => none
        | _ => none
      | .loadPairQ addrIdx =>
        match fastKEnvGet env addrIdx with
        | .ab off =>
          match fastSlotPull off.toFin.val slots with
          | some (e1, rem1) =>
            match fastSlotPull (off + 16#64).toFin.val rem1 with
            | some (e2, _) => ih (.v128 e2 :: .v128 e1 :: env) slots
            | none => none
          | none => none
        | _ => none
      | .storeQ addrIdx valIdx =>
        match fastKEnvGet env addrIdx, fastKEnvGet env valIdx with
        | .ab off, .v128 eNew =>
          match fastSlotPull off.toFin.val slots with
          | some (_, rem) => ih env ((off, eNew) :: rem)
          | none => none
        | _, _ => none
      | .storePairQ addrIdx v1Idx v2Idx =>
        match fastKEnvGet env addrIdx, fastKEnvGet env v1Idx, fastKEnvGet env v2Idx with
        | .ab off, .v128 e1New, .v128 e2New =>
          match fastSlotPull off.toFin.val slots with
          | some (_, rem1) =>
            match fastSlotPull (off + 16#64).toFin.val rem1 with
            | some (_, rem2) => ih env ((off, e1New) :: (off + 16#64, e2New) :: rem2)
            | none => none
          | none => none
        | _, _, _ => none
      | _ => none)

private theorem fastSimKeccakOps_eq (ops : List VDec.IR.Op) (env : List KeccakNeonPermute.KVal)
    (slots : List (BitVec 64 × KeccakNeonPermute.KExpr)) :
    fastSimKeccakOps ops env slots = KeccakNeonPermute.simKeccakOps ops env slots := by
  induction ops generalizing env slots with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pure pOp argIdxs =>
      change (match fastSimKeccakPure pOp (fastMapEnv env argIdxs) with
        | some v => fastSimKeccakOps rest (v :: env) slots | none => none) = _
      rw [fastMapEnv_eq, fastSimKeccakPure_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.simKeccakPure pOp (argIdxs.map (KeccakNeonPermute.kEnvGet env)) with
      | none => rfl
      | some v => exact ih (v :: env) slots
    | load w sgn o64 addrIdx =>
      cases w <;> cases sgn <;> cases o64 <;> try rfl
      change (match fastKEnvGet env addrIdx with | .rcPtr => fastSimKeccakOps rest (.rcVal64 :: env) slots | _ => none) = _
      rw [fastKEnvGet_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.kEnvGet env addrIdx <;> try rfl
      exact ih (.rcVal64 :: env) slots
    | loadQ addrIdx =>
      change (match fastKEnvGet env addrIdx with
        | .ab off => match fastSlotPull off.toFin.val slots with | some (e, _) => fastSimKeccakOps rest (.v128 e :: env) slots | none => none
        | _ => none) = _
      rw [fastKEnvGet_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.kEnvGet env addrIdx <;> try rfl
      rename_i off; dsimp only; rw [fastSlotPull_eq]
      cases KeccakNeonPermute.slotPull off slots with | none => rfl | some p => exact ih (.v128 p.1 :: env) slots
    | loadPairQ addrIdx =>
      change (match fastKEnvGet env addrIdx with
        | .ab off => match fastSlotPull off.toFin.val slots with
          | some (e1, rem1) => match fastSlotPull (off + 16#64).toFin.val rem1 with
            | some (e2, _) => fastSimKeccakOps rest (.v128 e2 :: .v128 e1 :: env) slots | none => none
          | none => none
        | _ => none) = _
      rw [fastKEnvGet_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.kEnvGet env addrIdx <;> try rfl
      rename_i off; dsimp only; rw [fastSlotPull_eq]
      cases KeccakNeonPermute.slotPull off slots with
      | none => rfl
      | some p1 =>
        dsimp only; rw [fastSlotPull_eq]
        cases KeccakNeonPermute.slotPull (off + 16#64) p1.2 with
        | none => rfl
        | some p2 => exact ih (.v128 p2.1 :: .v128 p1.1 :: env) slots
    | storeQ addrIdx valIdx =>
      change (match fastKEnvGet env addrIdx, fastKEnvGet env valIdx with
        | .ab off, .v128 eNew => match fastSlotPull off.toFin.val slots with
          | some (_, rem) => fastSimKeccakOps rest env ((off, eNew) :: rem) | none => none
        | _, _ => none) = _
      rw [fastKEnvGet_eq, fastKEnvGet_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.kEnvGet env addrIdx <;> cases KeccakNeonPermute.kEnvGet env valIdx <;> try rfl
      rename_i off eNew; dsimp only; rw [fastSlotPull_eq]
      cases KeccakNeonPermute.slotPull off slots with | none => rfl | some p => exact ih env ((off, eNew) :: p.2)
    | storePairQ addrIdx v1Idx v2Idx =>
      change (match fastKEnvGet env addrIdx, fastKEnvGet env v1Idx, fastKEnvGet env v2Idx with
        | .ab off, .v128 e1New, .v128 e2New => match fastSlotPull off.toFin.val slots with
          | some (_, rem1) => match fastSlotPull (off + 16#64).toFin.val rem1 with
            | some (_, rem2) => fastSimKeccakOps rest env ((off, e1New) :: (off + 16#64, e2New) :: rem2) | none => none
          | none => none
        | _, _, _ => none) = _
      rw [fastKEnvGet_eq, fastKEnvGet_eq, fastKEnvGet_eq]
      conv => rhs; unfold KeccakNeonPermute.simKeccakOps
      dsimp only
      cases KeccakNeonPermute.kEnvGet env addrIdx <;> cases KeccakNeonPermute.kEnvGet env v1Idx <;>
        cases KeccakNeonPermute.kEnvGet env v2Idx <;> try rfl
      rename_i off e1New e2New; dsimp only; rw [fastSlotPull_eq]
      cases KeccakNeonPermute.slotPull off slots with
      | none => rfl
      | some p1 =>
        dsimp only; rw [fastSlotPull_eq]
        cases KeccakNeonPermute.slotPull (off + 16#64) p1.2 with
        | none => rfl
        | some p2 => exact ih env ((off, e1New) :: (off + 16#64, e2New) :: p2.2)
    | _ => rfl

private noncomputable def fastParamNextKVal : KeccakNeonPermute.KParamDesc → KeccakNeonPermute.KVal
  | .lane k => .v128 (fastSpecTbl k)
  | .rcBase => .rcBase
  | .rcOff => .rcOffNext
  | .pass i => .pass i

private noncomputable def fastExitNextKVal : KeccakNeonPermute.KExitDesc → KeccakNeonPermute.KVal
  | .lane k => .v128 (fastSpecTbl k)
  | .rcBase => .rcBase
  | .pass i => .pass i

private theorem map_fastParamNextKVal_eq (ps : List KeccakNeonPermute.KParamDesc)
    (hbd : ps.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    ps.map fastParamNextKVal = ps.map KeccakNeonPermute.KParamDesc.nextKVal := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases p with
    | lane k =>
      simp only [List.map_cons, fastParamNextKVal, KeccakNeonPermute.KParamDesc.nextKVal,
        fastSpecTbl_eq k hbd.1, ih hbd.2]
    | _ => simp [fastParamNextKVal, KeccakNeonPermute.KParamDesc.nextKVal, ih hbd.2]

private theorem map_fastExitNextKVal_eq (es : List KeccakNeonPermute.KExitDesc)
    (hbd : es.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    es.map fastExitNextKVal = es.map KeccakNeonPermute.KExitDesc.nextKVal := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    cases e with
    | lane k =>
      simp only [List.map_cons, fastExitNextKVal, KeccakNeonPermute.KExitDesc.nextKVal,
        fastSpecTbl_eq k hbd.1, ih hbd.2]
    | _ => simp [fastExitNextKVal, KeccakNeonPermute.KExitDesc.nextKVal, ih hbd.2]

private noncomputable def fastCheckFinalSlots :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KeccakNeonPermute.KExpr) → Bool :=
  @List.rec (BitVec 64 × Option Nat) (fun _ => List (BitVec 64 × KeccakNeonPermute.KExpr) → Bool)
    (fun cur => @List.rec _ (fun _ => Bool) true (fun _ _ _ => false) cur)
    (fun p _ ih cur =>
      match fastSlotPull p.1.toFin.val cur with
      | none => false
      | some (e, rem) =>
        @Bool.rec (fun _ => Bool) false (ih rem)
          (match p.2 with | none => true | some k => fastKExprBeq e (fastSpecTbl k)))

private theorem fastCheckFinalSlots_eq (specSlots : List (BitVec 64 × Option Nat))
    (cur : List (BitVec 64 × KeccakNeonPermute.KExpr))
    (hbd : specSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true) :
    fastCheckFinalSlots specSlots cur = KeccakNeonPermute.checkFinalSlots specSlots cur := by
  induction specSlots generalizing cur with
  | nil => cases cur <;> rfl
  | cons p rest ih =>
    rcases p with ⟨off, optLane⟩
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    unfold fastCheckFinalSlots; dsimp only
    rw [fastSlotPull_eq]
    conv => rhs; unfold KeccakNeonPermute.checkFinalSlots
    cases KeccakNeonPermute.slotPull off cur with
    | none => rfl
    | some er =>
      rcases er with ⟨e, rem⟩
      dsimp only
      change @Bool.rec (fun _ => Bool) false (fastCheckFinalSlots rest rem) _ = _
      rw [bool_rec_and, ih rem hbd.2]
      cases optLane with
      | none => rfl
      | some k =>
        dsimp only at hbd ⊢
        rw [fastKExprBeq_eq, fastSpecTbl_eq k hbd.1]; rfl

private noncomputable def fastCheckKeccakLoop (fn : VDec.IR.IRFn) (bid exitBid : VDec.IR.BlockId)
    (spec : KeccakLoopSpec) : Bool :=
  if !KeccakNeonPermute.checkLaneBounds spec then false
  else
    match fn.blocks[bid]? with
    | none => false
    | some blk =>
      match blk.term with
      | .condBr (.flags .NE fIdx) tBid tArgs fBid fArgs =>
        if tBid != bid || fBid != exitBid then false
        else
          let initEnv := (spec.params.map KeccakNeonPermute.KParamDesc.initKVal).reverse
          let initSlots := KeccakNeonPermute.initSymSlots 0 spec.slots
          match fastSimKeccakOps blk.ops initEnv initSlots with
          | none => false
          | some (env', slots') =>
            @Bool.rec (fun _ => Bool) false
              (@Bool.rec (fun _ => Bool) false
                (@Bool.rec (fun _ => Bool) false
                  (fastCheckFinalSlots spec.slots slots')
                  (fastKValListBeq (fastMapEnv env' fArgs) (spec.exitArgs.map fastExitNextKVal)))
                (fastKValListBeq (fastMapEnv env' tArgs) (spec.params.map fastParamNextKVal)))
              (fastKValBeq (fastKEnvGet env' fIdx) (.flagsSub 0xc0#64))
      | _ => false

private theorem fastCheckKeccakLoop_sound {fn : VDec.IR.IRFn} {bid exitBid : VDec.IR.BlockId}
    {spec : KeccakLoopSpec} (h : fastCheckKeccakLoop fn bid exitBid spec = true) :
    checkKeccakLoop fn bid exitBid spec = true := by
  unfold fastCheckKeccakLoop at h; unfold checkKeccakLoop
  cases hbd : KeccakNeonPermute.checkLaneBounds spec
  · simp [hbd] at h
  · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold KeccakNeonPermute.checkLaneBounds at hbd
    simp only [Bool.and_eq_true] at hbd
    cases hblk : fn.blocks[bid]? with
    | none => simp [hblk] at h
    | some blk =>
      simp only [hblk] at h ⊢
      generalize blk.term = tm at h ⊢
      cases tm with
      | condBr c tBid tArgs fBid fArgs =>
        cases c with
        | flags cc fIdx =>
          cases cc <;> try (simp at h)
          dsimp only at h ⊢
          rcases h with ⟨⟨rfl, rfl⟩, h⟩
          simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [fastSimKeccakOps_eq] at h
          cases hsim : KeccakNeonPermute.simKeccakOps blk.ops _ _ with
          | none => rw [hsim] at h; cases h
          | some es =>
            rw [hsim] at h; dsimp only at h ⊢
            rw [bool_rec_and, bool_rec_and, bool_rec_and, fastKValBeq_eq, fastKEnvGet_eq,
              fastKValListBeq_eq, fastKValListBeq_eq, fastMapEnv_eq, fastMapEnv_eq,
              map_fastParamNextKVal_eq _ hbd.1.1, map_fastExitNextKVal_eq _ hbd.2,
              fastCheckFinalSlots_eq _ _ hbd.1.2] at h
            simpa only [Bool.and_assoc, BEq.beq] using h
        | _ => simp at h
      | _ => simp at h

private theorem specL1_chk (is1f : Bool) : checkKeccakLoop (ir136 is1f) 3 4 (specL1 is1f) = true := by
  cases is1f <;> exact fastCheckKeccakLoop_sound rfl
private theorem specL2_chk (is1f : Bool) : checkKeccakLoop (ir136 is1f) 7 8 (specL2 is1f) = true := by
  cases is1f <;> exact fastCheckKeccakLoop_sound rfl

private theorem chkShape_06 :
    checkFnCallSpecShape mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
      (CallSig.c 3 1 1040).argLocs (CallSig.c 3 1 1040).retLocs = true := by decide +kernel
private theorem chkShape_1f :
    checkFnCallSpecShape mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
      (CallSig.c 5 1 1136).argLocs (CallSig.c 5 1 1136).retLocs = true := by decide +kernel

-- Straight-line reflective checks (`B2`, `B4`, `B6`, `B8`) for both `0x06` and `0x1f`
private def b2Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.ptr .ab0 176#64, .pass 9, .pass 2, .const64 0#64, .pass 10, .pass 11,
     .pass 8, .pass 7, .pass 6, .pass 5, .pass 3, .pass 1, .pass 4, .pass 2, .pass 0]
  else
    [.ptr .ab0 176#64, .pass 7, .pass 2, .const64 0#64, .pass 8, .pass 9,
     .pass 6, .pass 5, .pass 3, .pass 1, .pass 4, .pass 2, .pass 0]
private def b2PassBVs (is1f : Bool) : List BVal :=
  [.pass 0, .pass 1, .pass 2, .pass 3, .pass 5, .pass 6] ++ if is1f then [.pass 7, .pass 8] else []
private def b2Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal false (.pass 4) (.const64 0#64) (b2PassBVs is1f) (specL1 is1f).params
private def b2Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [29, 16, 24, 34, 13, 14, 2, 20, 23, 8, 10, 32, 19, 5, 55, 37,
                1, 11, 4, 26, 17, 30, 40, 27, 57, 54, 56, 53, 52, 51, 50, 49]
  else [51, 28, 42, 60, 23, 24, 4, 34, 41, 14, 18, 56, 33, 9, 83, 65,
        3, 19, 8, 46, 29, 52, 68, 47, 85, 82, 84, 81, 80, 79]
private theorem chkB2_136 (is1f : Bool) :
    checkKeccakBlockOps 17 ((ir2_136 is1f).ops.drop 7) (b2Env136 is1f)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11)
      (dualSlotsList .ab0 176 false ++ loopSlotsList (specL1 is1f).slots false)
      [(b2Idxs136 is1f, b2Exp136 is1f)] = true := by cases is1f <;> decide +kernel

private def b4In136 (is1f : Bool) : List BVal :=
  loopExitBVal (.pass 4) (b2PassBVs is1f) (specL1 is1f).exitArgs
private def b4T136 (is1f : Bool) : List BVal :=
  [.passAdd 0 1#64, .pass 2, .pass 4, .pass 1, .pass 3, .pass 5, .pass 6] ++
  if is1f then [.pass 7, .pass 8] else []
private def b4F136 (is1f : Bool) : List BVal :=
  [.pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6] ++
  if is1f then [.pass 7, .pass 8] else []
private def b4CIdx136 (is1f : Bool) : Nat := if is1f then 15 else 43
private def b4TIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [17, 28, 26, 51, 27, 25, 24, 23, 22] else [45, 56, 54, 79, 55, 53, 52]
private def b4FIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [51, 28, 27, 26, 25, 24, 23, 22] else [79, 56, 55, 54, 53, 52]
private theorem chkB4_136 (is1f : Bool) :
    checkKeccakBlockOps 17 (ir4_136 is1f).ops (b4In136 is1f).reverse
      (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL1 is1f).slots false)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11)
      [([b4CIdx136 is1f], [.flagsSub 0 1#64 1]), (b4TIdxs136 is1f, b4T136 is1f),
       (b4FIdxs136 is1f, b4F136 is1f)] = true := by cases is1f <;> decide +kernel

private def b6Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.const32 31#32, .pass 9, .ptr .ab0 720#64, .ptr .ab0 720#64, .ptr .ab0 720#64,
     .pass 10, .pass 7, .const64 0#64, .pass 6, .pass 11, .const64 16#64,
     .pass 3, .pass 2, .pass 1, .pass 0, .pass 4, .const64 31#64, .pass 8, .pass 7, .pass 5]
  else
    [.const32 6#32, .pass 7, .ptr .ab0 720#64, .ptr .ab0 720#64, .ptr .ab0 720#64,
     .pass 8, .pass 5, .const64 0#64, .pass 4, .pass 9, .const64 16#64,
     .pass 1, .pass 0, .pass 2, .const64 6#64, .pass 6, .pass 5, .pass 3]
private def b6RcPass (is1f : Bool) : BVal := if is1f then .pass 4 else .pass 2
private def b6PassBVs (is1f : Bool) : List BVal :=
  if is1f then [.pass 0, .pass 1, .pass 2, .pass 3] else [.pass 0, .pass 1, .ptr .ab0 720#64]
private def b6Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal true (b6RcPass is1f) (.const64 0#64) (b6PassBVs is1f) (specL2 is1f).params
private def b6Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [31, 9, 18, 96, 58, 11, 10, 64, 36, 97, 49, 13, 141, 19, 14, 50,
                1, 65, 111, 110, 48, 5, 35, 140, 139, 138, 137]
  else [32, 21, 54, 18, 25, 20, 13, 14, 8, 110, 27, 26, 3, 9, 109, 197,
        168, 142, 141, 55, 19, 126, 196, 195, 187]
private theorem chkB6_136 (is1f : Bool) :
    checkKeccakBlockOps 17 ((ir6_136 is1f).ops.drop 12) (b6Env136 is1f)
      (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11 ++
       blkSlotsList .ab0 576 8 false ++ pad1PreSlotsList .ab0 720 8)
      (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL2 is1f).slots true ++
       blkSlotsList .ab0 576 8 false ++ blkSlotsList .ab0 720 8 true)
      [(b6Idxs136 is1f, b6Exp136 is1f)] = true := by cases is1f <;> decide +kernel

private def b8In06 : List BVal :=
  loopExitBVal (.pass 2) [.ptr (.pass 0) 0#64, .ptr (.pass 1) 0#64, .ptr .ab0 720#64] spec06_L2.exitArgs
private theorem chk06_b8 :
    checkKeccakBlockOps 17 mlkemKeccak2_136_06_ir_8.ops b8In06.reverse
      (loopSlotsList spec06_L2.slots false ++ scratchSlotsList .ab0 176 25 ++
       uninit16SlotsList (.pass 0) 0 2 ++ uninit16SlotsList (.pass 1) 0 2)
      (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
       sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true)
      [([36], [.ptr .ab0 720#64])] = true := by decide +kernel

private def b8In1f : List BVal :=
  loopExitBVal (.pass 4) [.pass 0, .pass 1, .pass 2, .pass 3] spec1f_L2.exitArgs
private def b8CallArgs1f : List BVal :=
  [.ptr .ab0 176#64, .pass 1, .pass 2, .pass 3, .pass 0, .pass 2]
private theorem chk1f_b8 :
    checkKeccakBlockOps 17 (mlkemKeccak2_136_1f_ir_8.ops.take 39) b8In1f.reverse
      (loopSlotsList spec1f_L2.slots false ++ scratchSlotsList .ab0 176 25)
      (scratchSlotsList .ab0 0 11 ++ dualSlotsList .ab0 176 false)
      [([0, 23, 21, 19, 52, 17], b8CallArgs1f)] = true := by decide +kernel

/-! ## 2. Stack Splitting, `B0`/`B5` Helpers, & Unified `B1–B7` Proofs -/

private theorem split_uninit_864 (ab0 : BitVec 64) :
    ptsToUninit ab0 864 =
      (ptsToUninit ab0 176 ∗ ptsToUninit (ab0 + 176#64) 400 ∗
       ptsToUninit (ab0 + 576#64) 136 ∗ ptsToUninit (ab0 + 712#64) 8 ∗
       ptsToUninit (ab0 + 720#64) 136 ∗ ptsToUninit (ab0 + 856#64) 8) := by
  have h := ptsToUninit_eq_chunks ab0 0 [176, 400, 136, 8, 136, 8] (by decide) (by decide)
  simpa [uninitChunks] using h

private theorem split_uninit_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsToUninit (ab0 + BitVec.ofNat 64 off) 136 = uninitChunks ab0 off [32, 32, 32, 32, 8] :=
  ptsToUninit_eq_chunks ab0 off [32, 32, 32, 32, 8] (by decide) (by decide)

private theorem merge_zero_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (List.replicate 136 0#8) =
      zeroChunks ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] :=
  ptsTo_zeroChunks_eq ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] (by decide) (by decide)

private theorem list_eq_2 {α : Type} {xs : List α} (h : xs.length = 2) :
    ∃ a b, xs = [a, b] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h; exact ⟨a, b, rfl⟩

private theorem list_eq_4 {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h; exact ⟨a, b, c, d, rfl⟩

local macro "rcases_extra" hex:term : tactic => `(tactic| (
  first
  | (rcases list_eq_2 $hex with ⟨_, _, _hEx⟩; subst _hEx)
  | (rcases list_eq_4 $hex with ⟨_, _, _, _, _hEx⟩; subst _hEx)))

private abbrev q136 (m : List (BitVec 8)) : Nat := m.length / 136
private abbrev r136 (m : List (BitVec 8)) : Nat := m.length % 136
private abbrev tail136 (m : List (BitVec 8)) : List (BitVec 8) := m.drop (136 * q136 m)
private abbrev rcAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr keccakRcAtom.id
private abbrev slicePts (desc : BitVec 64) (dq : Dfrac) (p0 p1 : BitVec 64)
    (m0 m1 : List (BitVec 8)) : SepProp :=
  ptsTo desc dq (keccakSlicePairBytes p0 m0.length p1 m1.length)
private abbrev wp136 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (is1f : Bool)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bid : Nat) (args : List Val) (tailPost : List Val → SepProp) : SepProp :=
  wpBlock onExit (cfg136 pl is1f) (ir136 is1f) ab post bid args tailPost

local macro "dsimp_mc" : tactic => `(tactic|
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64])

private abbrev B0Spec136 (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (dqDesc : Dfrac) (desc : BitVec 64) (len : Nat)
    (post tailPost : List Val → SepProp) (is1f : Bool) (extraIn extraOut : List (BitVec 64)) : Prop :=
  ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗ ptsToUninit (ab 0 + 176#64) 400) ∗
   ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
     ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
    (if len < 136 then
      wp136 onExit pl is1f ab post 5
        ([.i64 (BitVec.ofNat 64 (len / 136)), .i64 desc, .i64 (BitVec.ofNat 64 len),
          .i64 (rcAddr pl)] ++ extraOut.map .i64) tailPost
     else
      wp136 onExit pl is1f ab post 1
        ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 (len / 136)),
          .i64 (BitVec.ofNat 64 len)] ++ extraOut.map .i64) tailPost))) ⊢
  wp136 onExit pl is1f ab post 0 (.i64 desc :: extraIn.map .i64) tailPost

local macro "prove_b0_136" ab:term:max hlt32:term:max mcfg:ident upat:ipat : tactic => `(tactic| (
  have hrcId : Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_29AtomId = keccakRcAtom.id := rfl
  dsimp only [B0Spec136, wp136, cfg136, ir136, rcAddr, List.map, List.cons_append, List.nil_append]
  try simp only [Bool.false_eq_true]
  simp only [↓reduceIte]
  iStart as [[hd1 hu400] hcont]
  have hsp := ptsToUninit_eq_chunks ($ab 0) 176
    [16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32] (by decide) (by decide)
  simp only [uninitChunks, Nat.reduceAdd] at hsp
  iDestruct (Entails.of_eq hsp) with [hu400] as $upat
  wp_steps
  wp_branch hbr0 <;> (
    rw [condHolds_CC_lt136_iff $hlt32] at hbr0
    try (rw [decide_eq_true_eq] at hbr0)
    try (rw [decide_eq_false_iff_not] at hbr0)
    simp only [hbr0, ↓reduceIte, umulh_lsr7_magic_eq_div136 $hlt32, $mcfg:ident,
      List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [packDualState_zero,
      show ptsTo ($ab 0 + 176#64) .full (List.replicate 400 0#8) =
          zeroChunks ($ab 0) 176 (List.replicate 25 16) from
        ptsTo_zeroChunks_eq ($ab 0) 176 (List.replicate 25 16) (by decide) (by decide)]
    simp only [zeroChunks, List.replicate, Nat.reduceAdd, leBytes128_zero_eq]; iFrame)))

private theorem b0_zero_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc e0 e1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost false [e0, e1] [e0, e1] := by
  prove_b0_136 ab hlt32 mlkemKeccak2_136_06MachCFG [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]

private theorem b0_zero_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc o0 l0 o1 l1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost true [o0, l0, o1, l1] [l1, o0, l0, o1] := by
  prove_b0_136 ab hlt32 mlkemKeccak2_136_1fMachCFG [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]

private theorem b0_zero_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extraIn extraOut : List (BitVec 64))
    (hex : extraOut.length = if is1f then 4 else 2)
    (hin : if is1f then ∃ o0 l0 o1 l1, extraIn = [o0, l0, o1, l1] ∧ extraOut = [l1, o0, l0, o1]
           else extraIn = extraOut)
    (hlt32 : len < 2 ^ 32) :
    B0Spec136 pl onExit ab dqDesc desc len post tailPost is1f extraIn extraOut := by
  cases is1f
  · simp only [Bool.false_eq_true, ↓reduceIte] at hin hex; subst hin
    rcases list_eq_2 hex with ⟨e0, e1, rfl⟩; exact b0_zero_136_06 hlt32
  · simp only [↓reduceIte] at hin; rcases hin with ⟨o0, l0, o1, l1, rfl, rfl⟩
    exact b0_zero_136_1f hlt32

private structure B5Facts (ab0 p0 : BitVec 64) (ds : BitVec 8) (dq0 : Dfrac) (m : List (BitVec 8)) where
  rem0_len : (tail136 m).length = r136 m
  rem0_lt : (tail136 m).length < 136
  rem0_eq : tail136 m = m.drop (q136 m * 136)
  mul_q : ((BitVec.ofNat 64 (q136 m) + (BitVec.ofNat 64 (q136 m) <<< 4)) <<< 3) =
    BitVec.ofNat 64 (136 * q136 m)
  sub_q : BitVec.ofNat 64 m.length - BitVec.ofNat 64 (136 * q136 m) = BitVec.ofNat 64 (r136 m)
  mc0_dst : (ab0 + 576#64).toNat + r136 m ≤ 2 ^ 64
  mc0_src : (p0 + BitVec.ofNat 64 (136 * q136 m)).toNat + r136 m ≤ 2 ^ 64
  sp_msg0 : ptsTo p0 dq0 m =
    (ptsTo p0 dq0 (m.take (136 * q136 m)) ∗ ptsTo (p0 + BitVec.ofNat 64 (136 * q136 m)) dq0 (tail136 m))
  sp0_strb : ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full (List.replicate (136 - r136 m) 0#8) =
    (ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full [0#8] ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + (r136 m + 1))) .full (List.replicate (136 - 1 - r136 m) 0#8))
  hm0_strb : (ptsTo (ab0 + 576#64) .full (tail136 m) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + r136 m)) .full [ds] ∗
     ptsTo (ab0 + BitVec.ofNat 64 (576 + (r136 m + 1))) .full (List.replicate (136 - 1 - r136 m) 0#8)) =
    ptsTo (ab0 + 576#64) .full (padPreLast 136 ds (tail136 m))
  hsp0_last : ptsTo (ab0 + 576#64) .full (padPreLast 136 ds (tail136 m)) =
    (ptsTo (ab0 + 576#64) .full ((padPreLast 136 ds (tail136 m)).take 135) ∗
     ptsTo (ab0 + 711#64) .full [(padPreLast 136 ds (tail136 m)).getD 135 0#8])
  hm0_last : (ptsTo (ab0 + 576#64) .full ((padPreLast 136 ds (m.drop (q136 m * 136))).take 135) ∗
     ptsTo (ab0 + 711#64) .full [(padPreLast 136 ds (m.drop (q136 m * 136))).getD 135 0#8 ||| 0x80#8]) =
    ptsTo (ab0 + 576#64) .full (keccakLastBlock 136 ds m)

private theorem mkB5Facts (ab0 p0 : BitVec 64) (ds : BitVec 8) (dq0 : Dfrac) (msg0 : List (BitVec 8))
    (hds80 : ds &&& 0x80#8 = 0#8) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hpad0_bnd : (ab0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Facts ab0 p0 ds dq0 msg0 := by
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : (msg0.length / 136) * 136 ≤ msg0.length := by omega
  have hrem_len : (msg0.drop (136 * (msg0.length / 136))).length = msg0.length % 136 := by simp; omega
  have hrem_lt : (msg0.drop (136 * (msg0.length / 136))).length < 136 := by
    rw [hrem_len]; exact Nat.mod_lt _ (by decide)
  refine ⟨hrem_len, hrem_lt, by rw [Nat.mul_comm], add_lsl4_lsl3_eq_mul136 _, ?_,
    by dsimp only [r136]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_sub_of_le_nat (by dsimp only [q136]; omega) (by omega)]
    congr 1; dsimp only [q136, r136]; omega
  · have := rem136_src_bound (p := p0) (len := msg0.length) (q := msg0.length / 136) hle0 hp0_bnd
    rwa [show msg0.length - (msg0.length / 136) * 136 = msg0.length % 136 by omega] at this
  · have h := ptsTo_split_drop p0 dq0 msg0 ((msg0.length / 136) * 136) hle0 (by omega)
    rwa [Nat.mul_comm] at h
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad_pre_strb (ab0 + 576#64) (rateBytes := 136) (remLen := msg0.length % 136) (by omega) (by decide)
  · have h := pad_after_strb_merge (ab0 + 576#64) (rateBytes := 136) ds
      (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
    rw [hrem_len] at h; simpa only [AtomSep.atomAddr_add_off_add] using h
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_split_last (ab0 + 576#64) (rateBytes := 136) (by decide) ds
        (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_merge_last (ab0 + 576#64) (rateBytes := 136) (by decide) (ds := ds) hds80 msg0 (by decide)

private abbrev B5Spec136 (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (dqDesc dq0 : Dfrac) (desc p0 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (post tailPost : List Val → SepProp)
    (is1f : Bool) (extra : List (BitVec 64)) : Prop :=
  ((CodeAtomLoaded memcpyAtom pl ∗ ptsTo desc dqDesc (leBytes64 p0) ∗
    ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
    ptsTo p0 dq0 msg0 ∗ ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 720#64) 136) ∗
   ((ptsTo desc dqDesc (leBytes64 p0) ∗
     ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
     ptsTo p0 dq0 msg0 ∗ ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
     ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) -∗
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 (r136 msg0)),
        .i64 (BitVec.ofNat 64 (136 * q136 msg0)), .i64 (ds64_136 is1f),
        .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)) ⊢
  wp136 onExit pl is1f ab post 5
    ([.i64 (BitVec.ofNat 64 (q136 msg0)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
      .i64 (rcAddr pl)] ++ extra.map .i64) tailPost

local macro "prove_b5_136" pl:term:max hpl:term:max onExit:term:max ab:term:max
    dq0:term:max p0:term:max msg0:term:max hlen_eq:ident hlt32:term:max
    hp0_bnd:term:max hpad0_bnd:term:max ds:term:max upat:ipat vpat:ipat : tactic => `(tactic| (
  have bf := mkB5Facts ($ab 0) $p0 $ds $dq0 $msg0 (by decide) $hlt32 $hp0_bnd $hpad0_bnd
  have hrep := replicate_split_at ($ab 0 + 576#64) (rateBytes := 136) (remLen := r136 $msg0)
    (Nat.le_of_lt (Nat.mod_lt ($msg0).length (show 0 < 136 by decide))) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hrep
  dsimp only [B5Spec136, wp136, cfg136, ir136, ds136, ds64_136, List.map, List.cons_append, List.nil_append]
  try simp only [Bool.false_eq_true]
  simp only [↓reduceIte]
  iStart as [[#hmc hd0 hd3 hm0 hupad0 hupad1] hcont]
  have hsp0 := split_uninit_136_pad ($ab 0) 576; simp only [uninitChunks, Nat.reduceAdd] at hsp0
  iDestruct (Entails.of_eq hsp0) with [hupad0] as $upat
  wp_steps
  iApply (ipm_cut (ptsTo ($ab 0 + 576#64) .full (List.replicate 136 0#8)))
  iSplitR [hd0 hd3 hm0 hupad1 hcont]
  · rw [merge_zero_136_pad]; simp only [zeroChunks, Nat.reduceAdd, leBytes128_zero_eq, leBytes64_zero_eq]; iFrame
  iIntros hpad0; rw [bf.mul_q, bf.sub_q]
  iDestruct (Entails.of_eq hrep) with [hpad0] as [hpad0_pre hpad0_tail]
  iDestruct (Entails.of_eq bf.sp_msg0) with [hm0] as [hm0_pre hm0_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := $onExit) (entry := ($pl).symAddr "memcpy")
    (dq := $dq0) (dstBs := List.replicate (r136 $msg0) 0#8)
    (srcBs := tail136 $msg0) (n := r136 $msg0) (stackNeed := 0)
    (memcpy_sym_ok $dq0 _ _ ($hpl).sym_memcpy) (hn := by dsimp only [r136]; omega)) with [#hmc] as #hmc0
  wp_call (memcpyFullCallSpec $dq0 (List.replicate (r136 $msg0) 0#8) (tail136 $msg0) (r136 $msg0) 0)
  iSplitL [hpad0_pre hm0_rem]
  · dsimp_mc; iSplitL []
    · iPureIntro; exact ⟨by simp, bf.rem0_len, rfl, bf.mc0_dst, bf.mc0_src⟩
    · iFrame
  dsimp_mc; iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0_rem]
  iDestruct (Entails.of_eq bf.sp_msg0.symm) with [hm0_pre hm0_rem] as hm0
  iDestruct (Entails.of_eq bf.sp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
  wp_steps
  iDestruct (Entails.of_eq bf.hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
  iDestruct (Entails.of_eq bf.hsp0_last) with [hpad0_prelast] as [hpad0_135 hpad0_last]
  have hsp1 := split_uninit_136_pad ($ab 0) 720; simp only [uninitChunks, Nat.reduceAdd] at hsp1
  iDestruct (Entails.of_eq hsp1) with [hupad1] as $vpat
  wp_steps
  rw [truncate8_or32_0x80, leBytes128_zero_eq, leBytes64_zero_eq, bf.rem0_eq]
  iDestruct (Entails.of_eq bf.hm0_last) with [hpad0_135 hpad0_last] as hpad0
  iApply (ipm_cut (ptsTo ($ab 0 + 720#64) .full (List.replicate 136 0#8)))
  iSplitR [hd0 hd3 hm0 hpad0 hcont]
  · rw [merge_zero_136_pad]; simp only [zeroChunks, Nat.reduceAdd]; iFrame
  iIntros hpad1
  wp_branch hbr5
  · rw [$hlen_eq:ident, condHolds_HI_self_false] at hbr5; cases hbr5
  · try rw [show BitVec.zeroExtend 64 6#32 = 6#64 from rfl]
    try rw [show BitVec.zeroExtend 64 0x1f#32 = 31#64 from rfl]
    iApply hcont; iFrame))

private theorem b5_pad_136_06 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 e0 e1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost false [e0, e1] := by
  prove_b5_136 pl hpl onExit ab dq0 p0 msg0 hlen_eq hlt32 hp0_bnd hpad0_bnd 0x06#8 [u0 u1 u2 u3 u4] [v0 v1 v2 v3 v4]

private theorem b5_pad_136_1f {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 e0 e1 e2 e3 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost true [e0, e1, e2, e3] := by
  prove_b5_136 pl hpl onExit ab dq0 p0 msg0 hlen_eq hlt32 hp0_bnd hpad0_bnd 0x1f#8 [u0 u1 u2 u3 u4] [v0 v1 v2 v3 v4]

private theorem b5_pad_136 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    B5Spec136 pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost is1f extra := by
  cases is1f
  · rcases list_eq_2 hex with ⟨e0, e1, rfl⟩
    exact b5_pad_136_06 hpl hlen_eq hlt32 hp0_bnd hpad0_bnd
  · rcases list_eq_4 hex with ⟨e0, e1, e2, e3, rfl⟩
    exact b5_pad_136_1f hpl hlen_eq hlt32 hp0_bnd hpad0_bnd

private theorem b2_prefix_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 dq1 : Dfrac}
    {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (k : Nat) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hk1_le : (k + 1) * 136 ≤ msg0.length) :
    let q := msg0.length / 136
    let blk0 := (msg0.drop (k * 136)).take 136
    let blk1 := (msg1.drop (k * 136)).take 136
    let s0 := keccakAbsorbPrefix 17 msg0 k
    let s1 := keccakAbsorbPrefix 17 msg1 k
    let s0x := keccakXorBlock 17 s0 blk0
    let s1x := keccakXorBlock 17 s1 blk1
    let c2 := mkCtx136 (ds136 is1f) (ab 0) s0x s1x msg0 msg1
      ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
        rcAddr pl] ++ extra ++
       [((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3),
        BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4), BitVec.ofNat 64 k <<< 4])
    ((CodeAtomLoaded loadBlock136Atom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState s0 s1)) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full (packDualState s0x s1x)) -∗
      wpOps onExit (cfg136 pl is1f) ab ((ir2_136 is1f).ops.drop 7) ((b2Env136 is1f).map (BVal.denote c2))
        (fun env => VDec.V2.wpTerm onExit (cfg136 pl is1f)
          (fun bid args => wp136 onExit pl is1f ab post bid args tailPost)
          post (ir2_136 is1f).term env (ir136 is1f).allocas ab tailPost))) ⊢
    wp136 onExit pl is1f ab post 2
      ([.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (rcAddr pl),
        .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136
  set blk0 := (msg0.drop (k * 136)).take 136; set blk1 := (msg1.drop (k * 136)).take 136
  set s0 := keccakAbsorbPrefix 17 msg0 k; set s1 := keccakAbsorbPrefix 17 msg1 k
  have hlbId :
      Generated.Crypto.rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
      loadBlock136Atom.id := rfl
  cases is1f <;>
    (rcases_extra hex
     simp only [wp136, cfg136, ir136, ir2_136, b2Env136, ds136, mkCtx136, Bool.false_eq_true, ↓reduceIte,
       List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
     iStart as [[#hlb hdesc hm0 hm1 hst] hcont]
     iApply (VDec.V2.wpBlock_step (by rfl))
     conv =>
       arg 3
       first
         | (rw [← List.take_append_drop 7 mlkemKeccak2_136_06_ir_2.ops]
            dsimp only [mlkemKeccak2_136_06_ir_2, List.take, List.cons_append, List.nil_append])
         | (rw [← List.take_append_drop 7 mlkemKeccak2_136_1f_ir_2.ops]
            dsimp only [mlkemKeccak2_136_1f_ir_2, List.take, List.cons_append, List.nil_append])
     wp_steps
     iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega))) with [hm0] as [hm0_pre hm0_blk hm0_post]
     iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega))) with [hm1] as [hm1_pre hm1_blk hm1_post]
     iDestruct (fnSpecAt_loadBlock136 (pl := pl) (onExit := onExit) (dqDesc := dqDesc)
       (dq0 := dq0) (dq1 := dq1) (p0 := p0) (len0 := msg0.length) (p1 := p1) (len1 := msg1.length)
       (off := 136 * k) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1)) with [#hlb] as #hlbFn
     wp_call (loadBlock136CallSpec dqDesc dq0 dq1 p0 msg0.length p1 msg1.length (136 * k) s0 s1 blk0 blk1)
     iSplitL []; · rw [hlbId]; iExact hlbFn
     iSplitL [hst hdesc hm0_blk hm1_blk]
     · simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
         List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
       iSplitL []; · iPureIntro; exact ⟨add_lsl4_lsl3_eq_mul136 k, by simp [blk0]; omega, by simp [blk1]; omega,
         by omega, by omega, hlt32, by omega, by omega, by omega⟩
       · iFrame
     simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
     iIntros [hst hdesc hm0_blk hm1_blk]
     iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)).symm) with [hm0_pre hm0_blk hm0_post] as hm0
     iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)).symm) with [hm1_pre hm1_blk hm1_post] as hm1
     dsimp only [mlkemKeccak2_136_06_ir_2, mlkemKeccak2_136_1f_ir_2]
     iApply hcont; iFrame)

private theorem keccak136_block_loop {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} (dqDesc dq0 dq1 : Dfrac)
    {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hge136 : 136 ≤ msg0.length) :
    ((CodeAtomLoaded loadBlock136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState) ∗
      scratchChain (ab 0) 0 11) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full
         (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
           (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
       scratchChain (ab 0) 0 11) -∗
      wp136 onExit pl is1f ab post 5
        ([.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
          .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)) ⊢
    wp136 onExit pl is1f ab post 1
      ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 (msg0.length / 136)),
        .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
  set q := msg0.length / 136
  have hq_pos : 0 < q := Nat.div_pos hge136 (by decide)
  have hq_lt : q < 2 ^ 64 := by omega
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hir2_term : (ir2_136 is1f).term = .jump 3 (b2Idxs136 is1f) := by cases is1f <;> rfl
  have hir4_blk : (ir136 is1f).blocks[4]? = some (ir4_136 is1f) := by cases is1f <;> rfl
  have hir4_term : (ir4_136 is1f).term = .condBr (.flags .NE (b4CIdx136 is1f)) 2 (b4TIdxs136 is1f) 5 (b4FIdxs136 is1f) := by
    cases is1f <;> rfl
  let Inv : Nat → VDec.IR.BlockId → List Val → SepProp := fun rem bid args =>
    ∃ₛ k : Nat,
      ⌜bid = 2 ∧ k < q ∧ rem = q - k ∧
        args = [.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (rcAddr pl),
                .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64⌝ ∗
      CodeAtomLoaded loadBlock136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
      scratchChain (ab 0) 0 11 ∗
      ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
        scratchChain (ab 0) 0 11) -∗
       wp136 onExit pl is1f ab post 5
         ([.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
           .i64 (rcAddr pl)] ++ extra.map .i64) tailPost)
  have hloop := VDec.V2.wpBlock_nat_loop (onExit := onExit) (cfg := cfg136 pl is1f) (fn := ir136 is1f)
    (allocaBase := ab) (post := post) (tailPost := tailPost) Inv (by
      intro rem bid args ih; dsimp only [Inv]
      iStart as ⟨k, %hp, #hlb, #hrc, hdesc, hm0, hm1, hst, hscr, hcont⟩
      rcases hp with ⟨rfl, hk_lt, hrem_eq, rfl⟩
      have hk1_le : (k + 1) * 136 ≤ msg0.length := by omega
      set blk0 := (msg0.drop (k * 136)).take 136; set blk1 := (msg1.drop (k * 136)).take 136
      set s0 := keccakAbsorbPrefix 17 msg0 k; set s1 := keccakAbsorbPrefix 17 msg1 k
      set s0x := keccakXorBlock 17 s0 blk0; set s1x := keccakXorBlock 17 s1 blk1
      let c2 := mkCtx136 (ds136 is1f) (ab 0) s0x s1x msg0 msg1
        ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
          rcAddr pl] ++ extra ++
         [((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3),
          BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4), BitVec.ofNat 64 k <<< 4])
      iApply (b2_prefix_136 (dqDesc := dqDesc) (dq0 := dq0) (dq1 := dq1) is1f k extra hex hlen_eq hlt32 hp0_bnd hp1_bnd hk1_le)
      iSplitL [hdesc hm0 hm1 hst]; · iFrame
      iIntros [hdesc hm0 hm1 hst]
      rw [hir2_term]
      iApply (wpOps_jump_of_check c2 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) (chkB2_136 is1f))
      iSplitL [hst hscr]
      · rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 176 false,
          bSlotsProp_scratch_eq c2 .ab0 0 11]
        dsimp only [BBase.denote, c2, mkCtx136]; iFrame
      iIntros hsl2
      have hsl2_eq : bSlotsProp c2 (dualSlotsList .ab0 176 false ++ loopSlotsList (specL1 is1f).slots false) =
          (ptsTo (ab 0 + 176#64) .full (packDualState s0x s1x) ∗ loopSlotsProp (ab 0) s0x s1x (specL1 is1f).slots) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 176 false, ← loopSlotsProp_eq_bSlots c2 _ false]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c2, mkCtx136]
      iDestruct (Entails.of_eq hsl2_eq) with [hsl2] as [hst hslots]
      have hpass2 : (b2PassBVs is1f).map (BVal.denote c2) =
          [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length)] ++
          extra.map .i64 := by cases is1f <;> (rcases_extra hex; rfl)
      dsimp only [b2Exp136]
      rw [map_loopParamsBVal c2 false (.pass 4) (.const64 0#64) (rcAddr pl) 0#64 _ _ rfl rfl, hpass2]
      iApply (wpBlock_keccak24_of_check (specL1 is1f) (specL1_chk is1f) s0x s1x _)
      iSplitL []; · iExact hrc
      iSplitL [hslots]; · iExact hslots
      iIntros [_hrc hslots]
      let c4 := mkCtx136 (ds136 is1f) (ab 0) (keccakF1600 s0x) (keccakF1600 s1x) msg0 msg1
        ([BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length,
          rcAddr pl] ++ extra)
      have hb4 : evalLoopExitArgs (keccakF1600 s0x) (keccakF1600 s1x) (rcAddr pl)
          ([.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length)] ++
            extra.map .i64) (specL1 is1f).exitArgs = (b4In136 is1f).map (BVal.denote c4) := by
        dsimp only [b4In136]
        rw [map_loopExitBVal c4 (.pass 4) (rcAddr pl) _ _ rfl]
        congr 1; cases is1f <;> (rcases_extra hex; rfl)
      rw [hb4]
      iApply (wpBlock_condBrNE_of_check c4 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) hir4_blk hir4_term (chkB4_136 is1f))
      iDestruct (packDualState_to_scratchChain (ab 0) 176 s0x s1x) with [hst] as hstScr
      iSplitL [hstScr hslots]
      · rw [bSlotsProp_append, bSlotsProp_scratch_eq c4 .ab0 176 25, ← loopSlotsProp_eq_bSlots c4 _ false]
        dsimp only [BBase.denote, c4, mkCtx136]; iFrame
      iIntros hsl4
      have hsl4_eq : bSlotsProp c4 (dualSlotsList .ab0 176 false ++ scratchSlotsList .ab0 0 11) =
          (ptsTo (ab 0 + 176#64) .full (packDualState (keccakF1600 s0x) (keccakF1600 s1x)) ∗
           scratchChain (ab 0) 0 11) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c4 .ab0 176 false, bSlotsProp_scratch_eq c4 .ab0 0 11]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c4, mkCtx136]
      iDestruct (Entails.of_eq hsl4_eq) with [hsl4] as [hst hscr]
      have hb4T : (b4T136 is1f).map (BVal.denote c4) =
          [.i64 (BitVec.ofNat 64 k + 1#64), .i64 desc, .i64 (rcAddr pl),
           .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64 := by
        cases is1f <;> (rcases_extra hex; rfl)
      have hb4F : (b4F136 is1f).map (BVal.denote c4) =
          [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
           .i64 (rcAddr pl)] ++ extra.map .i64 := by
        cases is1f <;> (rcases_extra hex; rfl)
      rw [hb4T, hb4F]
      simp only [BVal.denote, Val.asFlags, c4, mkCtx136,
        List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by simp [BitVec.ofNat_add],
        condHolds_NE_sub_eq_decide (by omega) hq_lt,
        ← keccakAbsorbPrefix_succ 17 msg0 k, ← keccakAbsorbPrefix_succ 17 msg1 k]
      by_cases hne : k + 1 ≠ q
      · rw [decide_eq_true hne]; simp only [↓reduceIte]
        iApply (ih (q - (k + 1)) (by omega) 2 _); dsimp only [Inv]; iExists (k + 1)
        iSplitL []; · iPureIntro; exact ⟨rfl, by omega, rfl, rfl⟩
        iFrame
      · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show k + 1 = q from Classical.byContradiction hne]; iApply hcont; iFrame)
  have hb1 : wp136 onExit pl is1f ab post 2
        ([.i64 0#64, .i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 q),
          .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost ⊢
      wp136 onExit pl is1f ab post 1
        ([.i64 desc, .i64 (rcAddr pl), .i64 (BitVec.ofNat 64 q),
          .i64 (BitVec.ofNat 64 msg0.length)] ++ extra.map .i64) tailPost := by
    cases is1f <;> (
      rcases_extra hex
      dsimp only [wp136, cfg136, ir136, List.map, List.cons_append, List.nil_append]
      try simp only [Bool.false_eq_true]
      simp only [↓reduceIte]
      iStart as h; wp_steps; wp_jump; iExact h)
  iStart as [[#hlb #hrc hdesc hm0 hm1 hst hscr] hcont]
  iApply (hb1)
  rw [show packDualState keccakZeroState keccakZeroState =
      packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) by
    rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
  iApply (hloop q 2 _); dsimp only [Inv]; iExists 0
  iSplitL []; · iPureIntro; exact ⟨rfl, hq_pos, by omega, rfl⟩
  iFrame

private def l2PassArgs (is1f : Bool) (ab0 : BitVec 64) (extra : List (BitVec 64)) : List Val :=
  if is1f then extra.map .i64 else extra.map .i64 ++ [.i64 (ab0 + 720#64)]

private theorem b6_prefix_136 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq1 : Dfrac} {desc p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    let q := msg0.length / 136
    let remLen := msg0.length % 136
    let rem1 := msg1.drop ((msg1.length / 136) * 136)
    let c6 := mkCtx136 (ds136 is1f) (ab 0) (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q) msg0 msg1
      (extra ++ [rcAddr pl, desc, p1, BitVec.ofNat 64 remLen,
        BitVec.ofNat 64 (136 * q), ab 0 + BitVec.ofNat 64 (720 + remLen),
        p1 + BitVec.ofNat 64 (136 * q), desc + 16#64])
    ((CodeAtomLoaded memcpyAtom pl ∗ ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
      ptsTo p1 dq1 msg1 ∗ ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 720#64) .full ((padPreLast 136 (ds136 is1f) rem1).take 135) ∗
       ptsTo (ab 0 + 855#64) .full [(padPreLast 136 (ds136 is1f) rem1).getD 135 0#8]) -∗
      wpOps onExit (cfg136 pl is1f) ab ((ir6_136 is1f).ops.drop 12) ((b6Env136 is1f).map (BVal.denote c6))
        (fun env => VDec.V2.wpTerm onExit (cfg136 pl is1f)
          (fun bid args => wp136 onExit pl is1f ab post bid args tailPost)
          post (ir6_136 is1f).term env (ir136 is1f).allocas ab tailPost))) ⊢
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 remLen), .i64 (BitVec.ofNat 64 (136 * q)),
        .i64 (ds64_136 is1f), .i64 (rcAddr pl)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136; set remLen := msg0.length % 136; set rem1 := msg1.drop (136 * q)
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hdiv1 := Nat.div_add_mod msg1.length 136
  have hle1 : q * 136 ≤ msg1.length := by omega
  have hrem1_len : rem1.length = remLen := by simp [rem1, remLen]; omega
  have hrem1_lt : rem1.length < 136 := by rw [hrem1_len]; exact Nat.mod_lt _ (by decide)
  have hrem1_eq : rem1 = msg1.drop ((msg1.length / 136) * 136) := by simp [rem1, hq_eq, Nat.mul_comm]
  have hmc1_src : (p1 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p1) (len := msg1.length) (q := q) hle1 hp1_bnd
    rwa [show msg1.length - q * 136 = remLen by omega] at this
  have hsp_msg1 := ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg1
  have hsp1_strb := pad_pre_strb (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  let ds := ds136 is1f
  cases is1f <;>
    (rcases_extra hex
     simp only [wp136, cfg136, ir136, ir6_136, b6Env136, ds136, ds64_136, mkCtx136, Bool.false_eq_true, ↓reduceIte,
       List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
     iStart as [[#hmc hd2 hm1 hpad1] hcont]
     iApply (VDec.V2.wpBlock_step (by rfl))
     conv =>
       arg 3
       first
         | (rw [← List.take_append_drop 12 mlkemKeccak2_136_06_ir_6.ops]
            dsimp only [mlkemKeccak2_136_06_ir_6, List.take, List.cons_append, List.nil_append])
         | (rw [← List.take_append_drop 12 mlkemKeccak2_136_1f_ir_6.ops]
            dsimp only [mlkemKeccak2_136_1f_ir_6, List.take, List.cons_append, List.nil_append])
     wp_steps
     iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)))
       with [hpad1] as [hpad1_pre hpad1_tail]
     iDestruct (Entails.of_eq hsp_msg1) with [hm1] as [hm1_pre hm1_rem]
     iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
       (dq := dq1) (dstBs := List.replicate remLen 0#8) (srcBs := rem1) (n := remLen) (stackNeed := 0)
       (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy)) with [#hmc] as #hmc1
     wp_call (memcpyFullCallSpec dq1 (List.replicate remLen 0#8) rem1 remLen 0)
     iSplitL [hpad1_pre hm1_rem]
     · dsimp_mc; iSplitL []; · iPureIntro; exact ⟨by simp, hrem1_len, rfl, by omega, hmc1_src⟩
       iFrame
     dsimp_mc; iIntros %_mc1 [%hmc1_ret hpad1_msg hm1_rem]
     iDestruct (Entails.of_eq hsp_msg1.symm) with [hm1_pre hm1_rem] as hm1
     iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
     iterate 4 wp_step
     have hm1_strb := pad_after_strb_merge (ab 0 + 720#64) (rateBytes := 136) ds rem1 hrem1_lt (by decide)
     rw [hrem1_len] at hm1_strb
     simp only [ds, ds136, Bool.false_eq_true, ↓reduceIte, AtomSep.atomAddr_add_off_add] at hm1_strb
     iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
     have hsp1_last := pad0_split_last (ab 0 + 720#64) (rateBytes := 136) (by decide) ds rem1 hrem1_lt (by decide)
     simp only [ds, ds136, Bool.false_eq_true, ↓reduceIte, AtomSep.atomAddr_add_off_add] at hsp1_last
     iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_135 hpad1_last]
     rw [hmc1_ret, hrem1_eq]
     dsimp only [mlkemKeccak2_136_06_ir_6, mlkemKeccak2_136_1f_ir_6]
     try rw [show BitVec.truncate 32 6#64 = 6#32 from rfl]
     try rw [show BitVec.truncate 32 31#64 = 31#32 from rfl]
     iApply hcont; iFrame)

private theorem keccak136_b6_to_b8 {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (dqDesc dq1 : Dfrac) {desc p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extra : List (BitVec 64))
    (hex : extra.length = if is1f then 4 else 2)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    let q := msg0.length / 136
    let s0f := keccakAbsorb 17 (ds136 is1f) msg0
    let s1f := keccakAbsorb 17 (ds136 is1f) msg1
    ((CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
      scratchChain (ab 0) 0 11 ∗
      ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
      ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       loopSlotsProp (ab 0) s0f s1f (specL2 is1f).slots ∗ scratchChain (ab 0) 176 25 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 720#64) 136) -∗
      wp136 onExit pl is1f ab post 8
        (evalLoopExitArgs s0f s1f (rcAddr pl)
          (l2PassArgs is1f (ab 0) extra) (specL2 is1f).exitArgs) tailPost)) ⊢
    wp136 onExit pl is1f ab post 6
      ([.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)), .i64 (BitVec.ofNat 64 (136 * q)),
        .i64 (ds64_136 is1f), .i64 (rcAddr pl)] ++ extra.map .i64) tailPost := by
  dsimp only
  set q := msg0.length / 136; set remLen := msg0.length % 136
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hir6_term : (ir6_136 is1f).term = .jump 7 (b6Idxs136 is1f) := by cases is1f <;> rfl
  let c6 := mkCtx136 (ds136 is1f) (ab 0) (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q) msg0 msg1
    (extra ++ [rcAddr pl, desc, p1, BitVec.ofNat 64 remLen,
      BitVec.ofNat 64 (136 * q), ab 0 + BitVec.ofNat 64 (720 + remLen),
      p1 + BitVec.ofNat 64 (136 * q), desc + 16#64])
  iStart as [[#hmc #hrc hd2 hm1 hst hscr hpad0 hpad1] hcont]
  iApply (b6_prefix_136 hpl (dqDesc := dqDesc) (dq1 := dq1) is1f extra hex hlen_eq hlt32 hp1_bnd hpad1_bnd)
  iSplitL [hd2 hm1 hpad1]; · iFrame
  iIntros [hd2 hm1 hpad1_135 hpad1_last]
  rw [hir6_term]
  iApply (wpOps_jump_of_check c6 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) (chkB6_136 is1f))
  iSplitL [hst hscr hpad0 hpad1_135 hpad1_last]
  · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      ← ptsTo_packDualState_eq_bSlots c6 .ab0 176 false, bSlotsProp_scratch_eq c6 .ab0 0 11,
      ← ptsTo_blk_eq_bSlots c6 .ab0 576 8 false rfl (by decide),
      ← ptsTo_pad1Pre_eq_bSlots c6 .ab0 720 8 rfl (by decide) (ds136_and_80 is1f)]
    dsimp only [BBase.denote, BSemCtx.s0, BSemCtx.s1, BSemCtx.blk0, BSemCtx.pad1Pre, BSemCtx.rateBytes, c6, mkCtx136]
    iFrame
  iIntros hsl6
  have hsl6_eq :
      bSlotsProp c6 (scratchSlotsList .ab0 176 25 ++ loopSlotsList (specL2 is1f).slots true ++
        blkSlotsList .ab0 576 8 false ++ blkSlotsList .ab0 720 8 true) =
      (((scratchChain (ab 0) 176 25 ∗ loopSlotsProp (ab 0) c6.s0' c6.s1' (specL2 is1f).slots) ∗
        ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 (ds136 is1f) msg0)) ∗
       ptsTo (ab 0 + 720#64) .full (keccakLastBlock 136 (ds136 is1f) msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c6 .ab0 176 25, ← loopSlotsProp_eq_bSlots c6 _ true,
      ← ptsTo_blk_eq_bSlots c6 .ab0 576 8 false rfl (by decide),
      ← ptsTo_blk_eq_bSlots c6 .ab0 720 8 true rfl (by decide)]; rfl
  iDestruct (Entails.of_eq hsl6_eq) with [hsl6] as [[[hstScr hslots] hpad0] hpad1]
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 (ds136 is1f) msg0)) with [hpad0] as hu576
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 (ds136 is1f) msg1)) with [hpad1] as hu720
  have hrc6 : (b6RcPass is1f).denote c6 = .i64 (rcAddr pl) := by
    cases is1f <;> (rcases_extra hex; rfl)
  have hpass6 : (b6PassBVs is1f).map (BVal.denote c6) = l2PassArgs is1f (ab 0) extra := by
    cases is1f <;> (rcases_extra hex; rfl)
  dsimp only [b6Exp136]
  rw [map_loopParamsBVal c6 true (b6RcPass is1f) (.const64 0#64) (rcAddr pl) 0#64 _ _ hrc6 rfl, hpass6]
  iApply (wpBlock_keccak24_of_check (specL2 is1f) (specL2_chk is1f) c6.s0' c6.s1' _)
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  have hs0f : keccakF1600 c6.s0' = keccakAbsorb 17 (ds136 is1f) msg0 :=
    (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg0).symm
  have hs1f : keccakF1600 c6.s1' = keccakAbsorb 17 (ds136 is1f) msg1 := by
    dsimp only [c6, BSemCtx.s1', BSemCtx.blk1, BSemCtx.rateBytes, mkCtx136]
    rw [← hq_eq]; exact (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg1).symm
  rw [hs0f, hs1f]; iApply hcont; iFrame

/-! ## 3. Shared Body Driver, `B8` Squeezes, & Exported AAPCS64 `AbiCallOk` Contracts -/

private theorem keccak136_body_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (dqDesc dq0 dq1 : Dfrac) {desc p0 p1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (extraIn extraOut : List (BitVec 64))
    (hex : extraOut.length = if is1f then 4 else 2)
    (hin : if is1f then ∃ o0 l0 o1 l1, extraIn = [o0, l0, o1, l1] ∧ extraOut = [l1, o0, l0, o1]
           else extraIn = extraOut)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64) :
    let s0f := keccakAbsorb 17 (ds136 is1f) msg0
    let s1f := keccakAbsorb 17 (ds136 is1f) msg1
    ((CodeAtomLoaded loadBlock136Atom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit (ab 0) 864) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       loopSlotsProp (ab 0) s0f s1f (specL2 is1f).slots ∗ scratchChain (ab 0) 176 25 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 712#64) 8 ∗
       ptsToUninit (ab 0 + 720#64) 136 ∗ ptsToUninit (ab 0 + 856#64) 8) -∗
      wp136 onExit pl is1f ab post 8
        (evalLoopExitArgs s0f s1f (rcAddr pl)
          (l2PassArgs is1f (ab 0) extraOut) (specL2 is1f).exitArgs) tailPost)) ⊢
    wp136 onExit pl is1f ab post 0 (.i64 desc :: extraIn.map .i64) tailPost := by
  dsimp only
  have hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iStart as [[#hlb #hmc #hrc hdesc hm0 hm1 h864] hcont]
  iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
    with [hdesc] as [hd0 hd1 hd2 hd3]
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0))) with [h864] as
    [hu176 hu400 hupad0 hupad0_8 hupad1 hupad1_8]
  iApply (uninit16s_elim_scratchChain (ab 0) 0 11 (by decide))
  iSplitL [hu176]; · rw [BitVec.add_zero]; iExact hu176
  iIntros hscr
  iApply (b0_zero_136 (dqDesc := dqDesc) is1f extraIn extraOut hex hin hlt32)
  iSplitL [hd1 hu400]; · iFrame
  iIntros [hd1 hst]
  by_cases hlt136 : msg0.length < 136 <;> (
    simp only [hlt136, ↓reduceIte]
    first
    | rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [Nat.div_eq_of_lt hlt136, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
    | (iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
       iApply (keccak136_block_loop dqDesc dq0 dq1 is1f extraOut hex hlen_eq hlt32 hp0_bnd hp1_bnd (by omega))
       iSplitL [hdesc hm0 hm1 hst hscr]; · iFrame
       iIntros [hdesc hm0 hm1 hst hscr]
       iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
        with [hdesc] as [hd0 hd1 hd2 hd3])
    iApply (b5_pad_136 hpl (dqDesc := dqDesc) (dq0 := dq0) is1f extraOut hex hlen_eq hlt32 hp0_bnd hpad0_bnd)
    iSplitL [hd0 hd3 hm0 hupad0 hupad1]; · iFrame
    iIntros [hd0 hd3 hm0 hpad0 hpad1]
    iApply (keccak136_b6_to_b8 hpl dqDesc dq1 is1f extraOut hex hlen_eq hlt32 hp1_bnd hpad1_bnd)
    iSplitL [hd2 hm1 hst hscr hpad0 hpad1]; · iFrame
    iIntros [hd2 hm1 hslots hstScr hu576 hu720]
    iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
      with [hd0 hd1 hd2 hd3] as hdesc
    iApply hcont; iFrame)

private theorem hu176_bupd (ab0 : BitVec 64) :
    scratchChain ab0 0 11 ⊢ |==> ptsToUninit ab0 176 := by
  simpa [BitVec.add_zero] using scratchChain_bupd_uninit16 ab0 0 11 (by decide)

private def keccak2_136_06CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 1040)
    (pre := fun desc out0 out1 =>
      ⌜msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit out0 32 ∗ ptsToUninit out1 32)
    (post := fun desc out0 out1 _ =>
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1))

private theorem keccak2_136_06_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit (cfg136 pl false) (KeccakNeonLoadedCtx pl) (ir136 false)
      (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  rcases argsMatch_c3 hargs with ⟨desc, out0, out1, rfl⟩
  have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := le_trans (hbounds 0 864 rfl) (by decide)
  simp only [keccak2_136_06CallSpec, CallSpec.fn3, CallSpec.a64, VDec.V2.abiValsOfVals,
    AtomSep.ABI.V2.AbiVal.as64, ir136, Bool.false_eq_true, ↓reduceIte,
    VDec.IR.allocasUninit, mlkemKeccak2_136_06IR]
  dsimp only [CallSpec.listGetD, List.map, VDec.V2.abiValOfVal]
  iStart as [#hctx hpre halloc]; unfold KeccakNeonLoadedCtx
  iDestruct hctx as [#hlb #_hsqz #_h06 #_h1f #_h72 #hmc #hrc]
  iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]; iDestruct halloc as [h864 _hemp]
  rcases hp with ⟨hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  iApply (keccak136_body_ok hpl dqDesc dq0 dq1 false [out0, out1] [out0, out1] rfl rfl hlen_eq hlt32 hp0_bnd hp1_bnd hab_bnd)
  iSplitL [hdesc hm0 hm1 h864]; · iFrame
  iIntros [hdesc hm0 hm1 hslots hstScr hu576 hupad0_8 hu720 hupad1_8]
  let c8 := mkCtx136 0x06#8 (ab 0) (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1)
    msg0 msg1 [out0, out1, rcAddr pl]
  have hb8 : evalLoopExitArgs (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1)
      (rcAddr pl) (l2PassArgs false (ab 0) [out0, out1]) spec06_L2.exitArgs =
      b8In06.map (BVal.denote c8) := by
    simp only [b8In06, l2PassArgs, Bool.false_eq_true, ↓reduceIte]
    rw [map_loopExitBVal c8 (.pass 2) (rcAddr pl) _ _ rfl]
    simp only [List.map, List.cons_append, List.nil_append, BVal.denote, BBase.denote, c8, mkCtx136,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.add_zero]
  simp only [ds136, specL2, Bool.false_eq_true, ↓reduceIte]
  rw [hb8]
  iApply (wpBlock_ret_of_check c8 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide)
    (show (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide) (by rfl) (by rfl) chk06_b8)
  iSplitL [hslots hstScr ho0 ho1]
  · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      ← loopSlotsProp_eq_bSlots c8 _ false, bSlotsProp_scratch_eq c8 .ab0 176 25,
      ← ptsToUninit16s_eq_bSlots c8 (.pass 0) 0 2 (by decide),
      ← ptsToUninit16s_eq_bSlots c8 (.pass 1) 0 2 (by decide)]
    simp only [BBase.denote, c8, mkCtx136, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
    iFrame
  iIntros hsl8
  have hsl8_eq :
      bSlotsProp c8 (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
        sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true) =
      (((scratchChain (ab 0) 0 11 ∗ scratchChain (ab 0) 176 25) ∗
        ptsTo out0 .full (sha3_256List msg0)) ∗ ptsTo out1 .full (sha3_256List msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c8 .ab0 0 11, bSlotsProp_scratch_eq c8 .ab0 176 25,
      bSlots_sqz_eq_extract c8 (.pass 0) 0 2 false (show 2 * 2 ≤ 17 by decide) (by decide),
      bSlots_sqz_eq_extract c8 (.pass 1) 0 2 true (show 2 * 2 ≤ 17 by decide) (by decide)]
    simp only [BBase.denote, c8, mkCtx136, Bool.false_eq_true, ↓reduceIte,
      show 16 * 2 = 32 from rfl, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
    rw [extract_sha3_256_eq msg0, extract_sha3_256_eq msg1]
  iDestruct (Entails.of_eq hsl8_eq) with [hsl8] as [[[hscr11 hscr25] ho0] ho1]
  iMod (hu176_bupd (ab 0)) with [hscr11] as hu176
  iMod (scratchChain_bupd_uninit16 (ab 0) 176 25 (by decide)) with [hscr25] as hu400
  iModIntro
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
    with [hu176 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
  simp only [VDec.IR.allocasUninit]
  iFrame

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_06Atom) (m := mlkemKeccak2_136_06MachCFG)
    (pl := pl) [0xac, 0x464, 0x4b4] (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl <;>
        first | exact hpl.ven_k88_06_load | exact hpl.ven_k88_06_mc0 | exact hpl.ven_k88_06_mc1) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := KeccakNeonLoadedCtx pl)
    keccak2_136_06Atom mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
    (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) 16
    (by unfold KeccakNeonLoadedCtx; iStart as [_ _ hc _ _ _ _]; iExact hc)
    hven mlkemKeccak2_136_06_decompiled
    (keccak2_136_06_v2_ok hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_06CallSpec, CallSpec.fn3, CallSig.c, mlkemKeccak2_136_06Hints])
    (hchkShape := chkShape_06)
  have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn <;>
    (intros; dsimp only [keccak2_136_06Spec, keccak2_136_06CallSpec, CallSpec.fn3,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
     rw [hg3]; dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
       List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]; exact Entails.rfl)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_136_06 (keccak2_136_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

private def keccak2_136_1fCallSpec (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec where
  sig := CallSig.c 5 1 1136
  pre := fun args =>
    let a i := (args.getD i (.gpr 0#64)).as64
    ⌜(outLen = 32 ∨ outLen = 128) ∧ a 2 = BitVec.ofNat 64 outLen ∧ a 4 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    slicePts (a 0) dqDesc p0 p1 msg0 msg1 ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit (a 1) outLen ∗ ptsToUninit (a 3) outLen
  post := fun args _ =>
    let a i := (args.getD i (.gpr 0#64)).as64
    slicePts (a 0) dqDesc p0 p1 msg0 msg1 ∗ ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo (a 1) .full (shake256List outLen msg0) ∗ ptsTo (a 3) .full (shake256List outLen msg1)

private theorem keccak2_136_1f_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit (cfg136 pl true) (KeccakNeonLoadedCtx pl) (ir136 true)
      (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  rcases argsMatch_c5 hargs with ⟨desc, out0, outLen0, out1, outLen1, rfl⟩
  have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := le_trans (hbounds 0 864 rfl) (by decide)
  simp only [keccak2_136_1fCallSpec, VDec.V2.abiValsOfVals, List.getD_eq_getElem?_getD,
    AtomSep.ABI.V2.AbiVal.as64, ir136, ↓reduceIte, VDec.IR.allocasUninit, mlkemKeccak2_136_1fIR]
  dsimp only [List.map, VDec.V2.abiValOfVal, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  iStart as [#hctx hpre halloc]; unfold KeccakNeonLoadedCtx
  iDestruct hctx as [#hlb #hsqz #_h06 #_h1f #_h72 #hmc #hrc]
  iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]; iDestruct halloc as [h864 _hemp]
  rcases hp with ⟨hout, rfl, rfl, hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  iApply (keccak136_body_ok hpl dqDesc dq0 dq1 true
    [out0, BitVec.ofNat 64 outLen, out1, BitVec.ofNat 64 outLen]
    [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1]
    rfl ⟨_, _, _, _, rfl, rfl⟩ hlen_eq hlt32 hp0_bnd hp1_bnd hab_bnd)
  iSplitL [hdesc hm0 hm1 h864]; · iFrame
  iIntros [hdesc hm0 hm1 hslots hstScr hu576 hupad0_8 hu720 hupad1_8]
  let c8 := mkCtx136 0x1f#8 (ab 0) (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1)
    msg0 msg1 [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1, rcAddr pl]
  have hb8 : evalLoopExitArgs (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1)
      (rcAddr pl)
      (l2PassArgs true (ab 0) [BitVec.ofNat 64 outLen, out0, BitVec.ofNat 64 outLen, out1])
      spec1f_L2.exitArgs = b8In1f.map (BVal.denote c8) := by
    simp only [b8In1f, l2PassArgs, ↓reduceIte]
    rw [map_loopExitBVal c8 (.pass 4) (rcAddr pl) _ _ rfl]
    simp only [List.map, BVal.denote, c8, mkCtx136, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [ds136, specL2, ↓reduceIte]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [hb8, ← List.map_reverse, ← List.take_append_drop 39 mlkemKeccak2_136_1f_ir_8.ops]
  iApply (wpOps_append _ _ _ _)
  iApply (wpOps_prefix_of_check c8 rfl (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide)
    (show (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide) chk1f_b8)
  iSplitL [hslots hstScr]
  · rw [bSlotsProp_append, ← loopSlotsProp_eq_bSlots c8 _ false, bSlotsProp_scratch_eq c8 .ab0 176 25]
    dsimp only [BBase.denote, c8, mkCtx136]; iFrame
  iIntros env' [%hcallArgs hsl8]
  have hsl8_eq : bSlotsProp c8 (scratchSlotsList .ab0 0 11 ++ dualSlotsList .ab0 176 false) =
      (scratchChain (ab 0) 0 11 ∗ ptsTo (ab 0 + 176#64) .full (packDualState c8.s0 c8.s1)) := by
    rw [bSlotsProp_append, bSlotsProp_scratch_eq c8 .ab0 0 11, ← ptsTo_packDualState_eq_bSlots c8 .ab0 176 false]; rfl
  iDestruct (Entails.of_eq hsl8_eq) with [hsl8] as [hscr11 hst]
  dsimp only [mlkemKeccak2_136_1f_ir_8, List.drop]
  iDestruct (fnSpecAt_squeeze2_136 (pl := pl) (onExit := onExit) (dqS := .full)
    (s0 := c8.s0) (s1 := c8.s1) hout) with [#hsqz] as #hsqzFn
  iApply (VDec.V2.wpOps_call (spec := squeeze2_136_CallSpec outLen .full c8.s0 c8.s1)
    (hchk := by
      simp only [cfg136, ↓reduceIte, CallCfg.ofFn, VDec.V2.CallCfg.checkCall, squeeze2_136_CallSpec]
      decide))
  rw [hcallArgs]
  dsimp only [b8CallArgs1f, List.map, BVal.denote, BBase.denote, BSemCtx.pass64, c8, mkCtx136,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal]
  iSplitL []
  · have hsqzId :
        Generated.Crypto.rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
        squeeze2_136Atom.id := rfl
    simp only [cfg136, ↓reduceIte, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemKeccak2_136_1fMachCFG,
      LinkPlacement.targetBase, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hsqzId]
    iExact hsqzFn
  iSplitL [hst ho0 ho1]
  · simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨trivial, trivial, trivial⟩
    iFrame
  simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
  iIntros _rv %_hval [hst ho0 ho1]
  iApply (VDec.V2.wpOps_nil)
  iMod (hu176_bupd (ab 0)) with [hscr11] as hu176
  iMod (ptsTo_to_uninit_exact (packDualState_length c8.s0 c8.s1)) with [hst] as hu400
  wp_ret_raw
  rw [extract_shake256_eq hout msg0, extract_shake256_eq hout msg1]
  iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
    with [hu176 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
  simp only [VDec.IR.allocasUninit]
  iFrame

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_1fAtom) (m := mlkemKeccak2_136_1fMachCFG)
    (pl := pl) [0xb4, 0x46c, 0x4bc, 0x91c] (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl <;>
        first | exact hpl.ven_k88_1f_load | exact hpl.ven_k88_1f_mc0 | exact hpl.ven_k88_1f_mc1 | exact hpl.ven_k88_1f_sqz) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := KeccakNeonLoadedCtx pl)
    keccak2_136_1fAtom mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
    (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) 96
    (by unfold KeccakNeonLoadedCtx; iStart as [_ _ _ hc _ _ _]; iExact hc)
    hven mlkemKeccak2_136_1f_decompiled
    (keccak2_136_1f_v2_ok hpl onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_1fCallSpec, CallSig.c, mlkemKeccak2_136_1fHints])
    (hchkShape := chkShape_1f)
  have hg5 : AtomSep.ABI.V2.RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn <;>
    (intros; dsimp only [keccak2_136_1fSpec, keccak2_136_1fCallSpec, CallSig.readArgs, CallSig.readRets, CallSig.c]
     rw [hg5]; dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
       List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
       Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]; exact Entails.rfl)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  single_of_dual_136_1f (keccak2_136_1f_atom_ok hpl onExit outLen dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136
