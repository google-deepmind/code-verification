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
import GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

/-!
# Dual-Lane NEON `keccak2<136, 0x1f>` (`SHAKE-256`) ProofLib V2 Proof (`KeccakNeon136_1f`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts (`keccak2_136_1f_atom_ok` and
`keccak2_136_1f_single_atom_ok`) for `keccak2_136_1fAtom` (`outLen ∈ {32, 128}`,
`LibsignalBinary`) via ProofLib V2 over `MlkemKeccak2_136_1fDecomp`, using pure
computational reflection (`KeccakNeonPermute`) for both `24`-round `Keccak-f[1600]`
loops (`B3→B4` and `B7→B8`) and delegating absorption/squeezing to the V2 contracts
for `load_block<136>` and `squeeze2<136>`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1f

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp (
  mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
  mlkemKeccak2_136_1f_decompiled
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full
  ptsTo_to_uninit_exact ptsToU128_to_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccak2_136_1fAtom keccakRcAtom
  KeccakNeonPlacement KeccakNeonLoadedCtx
  keccakXorBlock dualLane packDualState packDualState_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorbPrefix_zero keccakAbsorbPrefix_succ
  keccakAbsorb_eq_final
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs scratchSlot128
  ptsTo_to_scratchSlot128 scratchSlot128_bupd_uninit loopSlotsProp
  checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes padPreLast
  replicate_split_at pad_pre_strb pad_after_strb_merge pad0_split_last pad0_merge_last
  truncate8_or32_0x80 leBytes64_zero_eq wpOps_storeZeroPairQ_uninit
  dualLane_keccakXorBlock_ge xor_zip1_dualLane xor_zip2_dualLane xor_ld1_dualLane
  single_of_dual_136_1f
  dualSlots25 ptsTo_packDualState_eq_dualSlots25 merge_zero_state400_16s
  split_uninit_state400 split_uninit_864 split_uninit_136_128_8 split_uninit_128_4x32
  merge_zero_136_32s split_uninit_48_3x16 split_uninit_128_8x16
  ptsTo_split_drop ptsTo_split_block136 blk136Slots ptsTo_blk136_eq_slots
  pad136_prelast_split_slots pad136_merge_tail8
  umulh_lsr7_magic_eq_div136 condHolds_CC_lt136_iff condHolds_HI_self_false
  condHolds_NE_sub_eq_decide bv64_sub_of_le_nat rem136_src_bound
  loadBlock136CallSpec fnSpecAt_loadBlock136
  squeeze2_136_CallSpec fnSpecAt_squeeze2_136 extract_shake256_eq
  scratchSlot128_eq scratchSlots11 uninit176_elim_scratch11
  wpOps_loadPairQ_off_k wpOps_storePairQ_off_k wpOps_storePairQ_uninit32 wpOps_append
)

local macro "step_lpq" off:term:max h1:ident h2:ident : tactic =>
  `(tactic| (
    iDestruct (wpOps_loadPairQ_off_k $off) with [$h1:ident $h2:ident] as __pair_step
    iApply __pair_step
    iIntros [$h1:ident $h2:ident]))

local macro "step_spq" off:term:max h1:ident h2:ident : tactic =>
  `(tactic| (
    iDestruct (wpOps_storePairQ_off_k $off) with [$h1:ident $h2:ident] as __pair_step
    iApply __pair_step
    iIntros [$h1:ident $h2:ident]
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as128]))

private theorem wpOps_storePairQ_uninit32_k {base : BitVec 64} (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 32 ⊢
    (∀ₛ (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
        (v1Idx v2Idx : Nat) (rest : List VDec.IR.Op) (envTail : List Val) (K : List Val → SepProp),
      (ptsTo (base + BitVec.ofNat 64 off) .full
         (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet (.i64 (base + BitVec.ofNat 64 off) :: envTail) v1Idx))) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) .full
         (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet (.i64 (base + BitVec.ofNat 64 off) :: envTail) v2Idx))) -∗
        wpOps onExit cfg ab rest (.i64 (base + BitVec.ofNat 64 off) :: envTail) K) -∗
      wpOps onExit cfg ab (.storePairQ 0 v1Idx v2Idx :: rest) (.i64 (base + BitVec.ofNat 64 off) :: envTail) K) := by
  iStart as hu
  iIntros onExit cfg ab v1Idx v2Idx rest envTail K hk
  iApply (wpOps_storePairQ_uninit32 rfl)
  iSplitL [hu]; · iExact hu
  rw [AtomSep.atomAddr_add_off_add]
  iExact hk

local macro "step_spq_u32" off:term:max u:ident h1:ident h2:ident : tactic =>
  `(tactic| (
    iDestruct (wpOps_storePairQ_uninit32_k $off) with [$u:ident] as __pair_step
    iApply __pair_step
    iIntros [$h1:ident $h2:ident]
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as128]))

/-! ## 1. Loop Reflection Specs, Shape Check, & Stack-Slot Utilities -/

private def spec136_1f_L1 : KeccakLoopSpec := {
  params := [.lane 11, .lane 23, .lane 16, .lane 9, .lane 19, .lane 18, .lane 4, .lane 12,
             .lane 17, .lane 6, .lane 1, .lane 24, .lane 13, .lane 2, .rcBase, .rcOff,
             .lane 5, .lane 0, .lane 3, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 7), (144#64, some 8), (160#64, some 14)]
  exitArgs := [.pass 0, .pass 1, .lane 0, .lane 1, .lane 2, .lane 3, .lane 4, .lane 5,
               .lane 24, .lane 6, .lane 9, .lane 10, .lane 11, .lane 12, .lane 13, .lane 15,
               .lane 16, .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23,
               .pass 2, .pass 3, .rcBase, .pass 4, .pass 5, .pass 6, .pass 7]
}

private def spec136_1f_L2 : KeccakLoopSpec := {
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

private theorem spec136_1f_L1_check :
    checkKeccakLoop mlkemKeccak2_136_1fIR 3 4 spec136_1f_L1 = true := by
  decide +kernel

private theorem spec136_1f_L2_check :
    checkKeccakLoop mlkemKeccak2_136_1fIR 7 8 spec136_1f_L2 = true := by
  decide +kernel

private theorem keccak136_1f_chkShape :
    checkFnCallSpecShape mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
      (CallSig.c 5 1 1136).argLocs (CallSig.c 5 1 1136).retLocs = true := by
  decide +kernel

private theorem loopSlots_L2_bupd_uninit176 (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    loopSlotsProp ab0 s0 s1 spec136_1f_L2.slots ⊢
      |==> (ptsToUninit ab0 128 ∗ ptsToUninit (ab0 + 128#64) 48) := by
  dsimp only [spec136_1f_L2, loopSlotsProp]
  iStart as [s0' s1' s2' s3' s4' s5' s6' l2 l3 l6 l4 _hemp]
  iMod (scratchSlot128_bupd_uninit _) with [s0'] as u0
  iMod (scratchSlot128_bupd_uninit _) with [s1'] as u1
  iMod (scratchSlot128_bupd_uninit _) with [s2'] as u2
  iMod (scratchSlot128_bupd_uninit _) with [s3'] as u3
  iMod (scratchSlot128_bupd_uninit _) with [s4'] as u4
  iMod (scratchSlot128_bupd_uninit _) with [s5'] as u5
  iMod (scratchSlot128_bupd_uninit _) with [s6'] as u6
  iMod (ptsToU128_to_uninit _ _) with [l2] as u7
  iMod (ptsToU128_to_uninit _ _) with [l3] as u8
  iMod (ptsToU128_to_uninit _ _) with [l6] as u9
  iMod (ptsToU128_to_uninit _ _) with [l4] as u10
  iModIntro
  have hsp48 := split_uninit_48_3x16 (ab0 + 128#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp48
  rw [split_uninit_128_8x16 ab0, hsp48]
  iFrame

private theorem dualSlots25_any_bupd_uninit400 (ab0 : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : BitVec 128) :
    (ptsTo (ab0 + 176#64) .full (leBytes128 v0) ∗ ptsTo (ab0 + 192#64) .full (leBytes128 v1) ∗
     ptsTo (ab0 + 208#64) .full (leBytes128 v2) ∗ ptsTo (ab0 + 224#64) .full (leBytes128 v3) ∗
     ptsTo (ab0 + 240#64) .full (leBytes128 v4) ∗ ptsTo (ab0 + 256#64) .full (leBytes128 v5) ∗
     ptsTo (ab0 + 272#64) .full (leBytes128 v6) ∗ ptsTo (ab0 + 288#64) .full (leBytes128 v7) ∗
     ptsTo (ab0 + 304#64) .full (leBytes128 v8) ∗ ptsTo (ab0 + 320#64) .full (leBytes128 v9) ∗
     ptsTo (ab0 + 336#64) .full (leBytes128 v10) ∗ ptsTo (ab0 + 352#64) .full (leBytes128 v11) ∗
     ptsTo (ab0 + 368#64) .full (leBytes128 v12) ∗ ptsTo (ab0 + 384#64) .full (leBytes128 v13) ∗
     ptsTo (ab0 + 400#64) .full (leBytes128 v14) ∗ ptsTo (ab0 + 416#64) .full (leBytes128 v15) ∗
     ptsTo (ab0 + 432#64) .full (leBytes128 v16) ∗ ptsTo (ab0 + 448#64) .full (leBytes128 v17) ∗
     ptsTo (ab0 + 464#64) .full (leBytes128 v18) ∗ ptsTo (ab0 + 480#64) .full (leBytes128 v19) ∗
     ptsTo (ab0 + 496#64) .full (leBytes128 v20) ∗ ptsTo (ab0 + 512#64) .full (leBytes128 v21) ∗
     ptsTo (ab0 + 528#64) .full (leBytes128 v22) ∗ ptsTo (ab0 + 544#64) .full (leBytes128 v23) ∗
     ptsTo (ab0 + 560#64) .full (leBytes128 v24)) ⊢
      |==> ptsToUninit (ab0 + 176#64) 400 := by
  iStart as [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  iMod (ptsToU128_to_uninit _ _) with [l0] as u0
  iMod (ptsToU128_to_uninit _ _) with [l1] as u1
  iMod (ptsToU128_to_uninit _ _) with [l2] as u2
  iMod (ptsToU128_to_uninit _ _) with [l3] as u3
  iMod (ptsToU128_to_uninit _ _) with [l4] as u4
  iMod (ptsToU128_to_uninit _ _) with [l5] as u5
  iMod (ptsToU128_to_uninit _ _) with [l6] as u6
  iMod (ptsToU128_to_uninit _ _) with [l7] as u7
  iMod (ptsToU128_to_uninit _ _) with [l8] as u8
  iMod (ptsToU128_to_uninit _ _) with [l9] as u9
  iMod (ptsToU128_to_uninit _ _) with [l10] as u10
  iMod (ptsToU128_to_uninit _ _) with [l11] as u11
  iMod (ptsToU128_to_uninit _ _) with [l12] as u12
  iMod (ptsToU128_to_uninit _ _) with [l13] as u13
  iMod (ptsToU128_to_uninit _ _) with [l14] as u14
  iMod (ptsToU128_to_uninit _ _) with [l15] as u15
  iMod (ptsToU128_to_uninit _ _) with [l16] as u16
  iMod (ptsToU128_to_uninit _ _) with [l17] as u17
  iMod (ptsToU128_to_uninit _ _) with [l18] as u18
  iMod (ptsToU128_to_uninit _ _) with [l19] as u19
  iMod (ptsToU128_to_uninit _ _) with [l20] as u20
  iMod (ptsToU128_to_uninit _ _) with [l21] as u21
  iMod (ptsToU128_to_uninit _ _) with [l22] as u22
  iMod (ptsToU128_to_uninit _ _) with [l23] as u23
  iMod (ptsToU128_to_uninit _ _) with [l24] as u24
  iModIntro
  have hm :
      ptsToUninit (ab0 + 176#64) 400 =
        (ptsToUninit (ab0 + 176#64) 16 ∗ ptsToUninit (ab0 + 192#64) 16 ∗
         ptsToUninit (ab0 + 208#64) 16 ∗ ptsToUninit (ab0 + 224#64) 16 ∗
         ptsToUninit (ab0 + 240#64) 16 ∗ ptsToUninit (ab0 + 256#64) 16 ∗
         ptsToUninit (ab0 + 272#64) 16 ∗ ptsToUninit (ab0 + 288#64) 16 ∗
         ptsToUninit (ab0 + 304#64) 16 ∗ ptsToUninit (ab0 + 320#64) 16 ∗
         ptsToUninit (ab0 + 336#64) 16 ∗ ptsToUninit (ab0 + 352#64) 16 ∗
         ptsToUninit (ab0 + 368#64) 16 ∗ ptsToUninit (ab0 + 384#64) 16 ∗
         ptsToUninit (ab0 + 400#64) 16 ∗ ptsToUninit (ab0 + 416#64) 16 ∗
         ptsToUninit (ab0 + 432#64) 16 ∗ ptsToUninit (ab0 + 448#64) 16 ∗
         ptsToUninit (ab0 + 464#64) 16 ∗ ptsToUninit (ab0 + 480#64) 16 ∗
         ptsToUninit (ab0 + 496#64) 16 ∗ ptsToUninit (ab0 + 512#64) 16 ∗
         ptsToUninit (ab0 + 528#64) 16 ∗ ptsToUninit (ab0 + 544#64) 16 ∗
         ptsToUninit (ab0 + 560#64) 16) := by
    rw [show (400 : Nat) =
      16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 +
      (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))))))))))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add]
  rw [hm]; iFrame

private theorem split_uninit_state400_384_16 (base : BitVec 64) :
    ptsToUninit base 400 = (ptsToUninit base 384 ∗ ptsToUninit (base + 384#64) 16) := by
  rw [show (400 : Nat) = 384 + 16 from rfl, ptsToUninit_add (by decide)]

private theorem split_uninit_384_12x32 (base : BitVec 64) :
    ptsToUninit base 384 =
      (ptsToUninit base 32 ∗ ptsToUninit (base + 32#64) 32 ∗
       ptsToUninit (base + 64#64) 32 ∗ ptsToUninit (base + 96#64) 32 ∗
       ptsToUninit (base + 128#64) 32 ∗ ptsToUninit (base + 160#64) 32 ∗
       ptsToUninit (base + 192#64) 32 ∗ ptsToUninit (base + 224#64) 32 ∗
       ptsToUninit (base + 256#64) 32 ∗ ptsToUninit (base + 288#64) 32 ∗
       ptsToUninit (base + 320#64) 32 ∗ ptsToUninit (base + 352#64) 32) := by
  rw [show (384 : Nat) = 32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + 32)))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

/-! ## 2. Staged Block Proofs (`B0`, `B2→B3→B4` Loop, `B5`, `B6`, `B8` Calling `squeeze2<136>`) -/

private theorem keccak136_1f_b0_zero {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc out0 outLen0 out1 outLen1 : BitVec 64}
    {len : Nat} {post tailPost : List Val → SepProp}
    (hlt32 : len < 2 ^ 32) :
    (ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
     ptsToUninit (ab 0 + 176#64) 400 ∗
     ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
       ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
      (if len < 136 then
        wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
          mlkemKeccak2_136_1fIR ab post 5
          [.i64 (BitVec.ofNat 64 (len / 136)), .i64 desc, .i64 (BitVec.ofNat 64 len),
           .i64 (pl.atomAddr keccakRcAtom.id), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost
       else
        wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
          mlkemKeccak2_136_1fIR ab post 1
          [.i64 desc, .i64 (pl.atomAddr keccakRcAtom.id), .i64 (BitVec.ofNat 64 (len / 136)),
           .i64 (BitVec.ofNat 64 len), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost))) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      mlkemKeccak2_136_1fIR ab post 0 [.i64 desc, .i64 out0, .i64 outLen0, .i64 out1, .i64 outLen1] tailPost := by
  iStart as [hd1 hu400 hcont]
  have hsp400 := split_uninit_state400 (ab 0 + 176#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp400
  iDestruct (Entails.of_eq hsp400) with [hu400] as
    [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]
  wp_steps
  have hrcId : Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_29AtomId = keccakRcAtom.id := rfl
  wp_branch hbr0
  · rw [condHolds_CC_lt136_iff hlt32, decide_eq_true_eq] at hbr0
    simp only [hbr0, ↓reduceIte]
    rw [umulh_lsr7_magic_eq_div136 hlt32]
    simp only [mlkemKeccak2_136_1fMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [← merge_zero_state400_16s (ab 0 + 176#64)]
    simp only [AtomSep.atomAddr_add_off_add]
    iFrame
  · rw [condHolds_CC_lt136_iff hlt32, decide_eq_false_iff_not] at hbr0
    simp only [hbr0, ↓reduceIte]
    rw [umulh_lsr7_magic_eq_div136 hlt32]
    simp only [mlkemKeccak2_136_1fMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [← merge_zero_state400_16s (ab 0 + 176#64)]
    simp only [AtomSep.atomAddr_add_off_add]
    iFrame

private theorem keccak136_1f_b2_load_lanes {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {k q desc len rcBase outLen1 out0 outLen0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {post tailPost : List Val → SepProp} :
    (ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
     scratchSlots11 (ab 0) ∗
     ((ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
       loopSlotsProp (ab 0) s0 s1 spec136_1f_L1.slots) -∗
      wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 3
        (evalLoopParams s0 s1 rcBase 0#64
          [.i64 k, .i64 q, .i64 desc, .i64 len, .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
          spec136_1f_L1.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_2.ops.drop 7)
      [.i64 (ab 0 + 176#64), .i64 ((k + (k <<< 4)) <<< 3), .i64 desc, .i64 0#64,
       .i64 (k + (k <<< 4)), .i64 (k <<< 4),
       .i64 out1, .i64 outLen0, .i64 out0, .i64 outLen1, .i64 len, .i64 q, .i64 rcBase, .i64 desc, .i64 k]
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_2.term env
        mlkemKeccak2_136_1fIR.allocas ab tailPost) := by
  iStart as [hst hscr hcont]
  unfold scratchSlots11
  iDestruct hscr as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 sc8 sc9 sc10]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc8] as ⟨v8, hs128⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc9] as ⟨v9, hs144⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc10] as ⟨v10, hs160⟩
  have hst_eq := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_eq
  simp only [AtomSep.atomAddr_add_off_add] at hst_eq
  iDestruct (Entails.of_eq hst_eq) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_2, List.drop]
  wp_steps; step_lpq 400 l14 l15
  wp_steps; step_lpq 304 l8 l9
  wp_steps; step_lpq 336 l10 l11
  wp_steps; step_lpq 496 l20 l21
  wp_steps; step_lpq 432 l16 l17
  wp_steps; step_spq 144 hs144 hs160
  wp_steps; step_lpq 368 l12 l13
  wp_steps; step_lpq 528 l22 l23
  wp_steps; step_lpq 464 l18 l19
  wp_steps; step_lpq 176 l0 l1
  wp_steps; step_lpq 272 l6 l7
  wp_steps; step_lpq 208 l2 l3
  wp_steps; step_lpq 240 l4 l5
  wp_steps
  wp_jump
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hargs_eq :
      [.v128 (dualLane s0 s1 11), .v128 (dualLane s0 s1 23), .v128 (dualLane s0 s1 16),
       .v128 (dualLane s0 s1 9), .v128 (dualLane s0 s1 19), .v128 (dualLane s0 s1 18),
       .v128 (dualLane s0 s1 4), .v128 (dualLane s0 s1 12), .v128 (dualLane s0 s1 17),
       .v128 (dualLane s0 s1 6), .v128 (dualLane s0 s1 1), .v128 (dualLane s0 s1 24),
       .v128 (dualLane s0 s1 13), .v128 (dualLane s0 s1 2), .i64 rcBase, .i64 0#64,
       .v128 (dualLane s0 s1 5), .v128 (dualLane s0 s1 0), .v128 (dualLane s0 s1 3),
       .v128 (dualLane s0 s1 21), .v128 (dualLane s0 s1 22), .v128 (dualLane s0 s1 10),
       .v128 (dualLane s0 s1 15), .v128 (dualLane s0 s1 20),
       .i64 k, .i64 q, .i64 desc, .i64 len, .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] =
      evalLoopParams s0 s1 rcBase 0#64
        [.i64 k, .i64 q, .i64 desc, .i64 len, .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
        spec136_1f_L1.params := by
    simp only [spec136_1f_L1, evalLoopParams, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hargs_eq]
  iApply hcont
  rw [hst_eq]
  dsimp only [spec136_1f_L1, loopSlotsProp]
  simp only [BitVec.add_zero]
  iFrame

private theorem keccak136_1f_b4_store_lanes {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {k q : Nat} {desc len rcBase outLen1 out0 outLen0 out1 : BitVec 64}
    {old0 old1 s0 s1 : KeccakState} {post tailPost : List Val → SepProp}
    (hk_lt : k + 1 < 2 ^ 64) (hq_lt : q < 2 ^ 64) :
    (ptsTo (ab 0 + 176#64) .full (packDualState old0 old1) ∗
     loopSlotsProp (ab 0) s0 s1 spec136_1f_L1.slots ∗
     ((ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗ scratchSlots11 (ab 0)) -∗
      (if k + 1 ≠ q then
        wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 2
          [.i64 (BitVec.ofNat 64 (k + 1)), .i64 desc, .i64 rcBase,
           .i64 (BitVec.ofNat 64 q), .i64 len, .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost
       else
        wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 5
          [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 len,
           .i64 rcBase, .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost))) ⊢
    wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 4
      (evalLoopExitArgs s0 s1 rcBase
        [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 len,
         .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
        spec136_1f_L1.exitArgs) tailPost := by
  iStart as [hst hslots hcont]
  simp only [spec136_1f_L1, evalLoopExitArgs, loopSlotsProp, BitVec.add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  iDestruct hslots as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 hs128 hs144 hs160 _hemp]
  have hst_old := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) old0 old1
  unfold dualSlots25 at hst_old
  simp only [AtomSep.atomAddr_add_off_add] at hst_old
  iDestruct (Entails.of_eq hst_old) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  iApply (VDec.V2.wpBlock_step (by rfl))
  wp_steps; step_lpq 128 hs128 hs144
  wp_steps; step_spq 176 l0 l1
  wp_steps; step_spq 208 l2 l3
  wp_steps; step_spq 240 l4 l5
  wp_steps; step_spq 272 l6 l7
  wp_steps; step_spq 304 l8 l9
  wp_steps; step_spq 336 l10 l11
  wp_steps; step_spq 368 l12 l13
  wp_steps; step_spq 400 l14 l15
  wp_steps; step_spq 432 l16 l17
  wp_steps; step_spq 464 l18 l19
  wp_steps; step_spq 496 l20 l21
  wp_steps; step_spq 528 l22 l23
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by simp [BitVec.ofNat_add]]
  have hst_new := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_new
  simp only [AtomSep.atomAddr_add_off_add] at hst_new
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs128] as sc8
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs144] as sc9
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs160] as sc10
  wp_branch hbr4
  · rw [condHolds_NE_sub_eq_decide hk_lt hq_lt, decide_eq_true_eq] at hbr4
    split_ifs
    iApply hcont; rw [hst_new]; unfold scratchSlots11; iFrame
  · rw [condHolds_NE_sub_eq_decide hk_lt hq_lt, decide_eq_false_iff_not] at hbr4
    split_ifs
    iApply hcont; rw [hst_new]; unfold scratchSlots11; iFrame

private theorem keccak136_1f_block_loop {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 dq1 : Dfrac}
    {desc p0 p1 outLen1 out0 outLen0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hge136 : 136 ≤ msg0.length) :
    (CodeAtomLoaded loadBlock136Atom pl ∗
     RODataAtomLoaded keccakRcAtom pl ∗
     ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
     ptsTo p0 dq0 msg0 ∗
     ptsTo p1 dq1 msg1 ∗
     ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState) ∗
     scratchSlots11 (ab 0) ∗
     ((ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
       ptsTo p0 dq0 msg0 ∗
       ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full
         (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
           (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
       scratchSlots11 (ab 0)) -∗
      wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
        mlkemKeccak2_136_1fIR ab post 5
        [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
         .i64 (pl.atomAddr keccakRcAtom.id), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost)) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      mlkemKeccak2_136_1fIR ab post 1
      [.i64 desc, .i64 (pl.atomAddr keccakRcAtom.id), .i64 (BitVec.ofNat 64 (msg0.length / 136)),
       .i64 (BitVec.ofNat 64 msg0.length), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost := by
  set cfg := CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv
  set q := msg0.length / 136
  have hq_pos : 0 < q := Nat.div_pos hge136 (by decide)
  have hq_lt : q < 2 ^ 64 := by omega
  have hdiv0 := Nat.div_add_mod msg0.length 136
  let Inv : Nat → VDec.IR.BlockId → List Val → SepProp := fun rem bid args =>
    ∃ₛ k : Nat,
      ⌜bid = 2 ∧ k < q ∧ rem = q - k ∧
        args = [.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (pl.atomAddr keccakRcAtom.id),
                .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length),
                .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]⌝ ∗
      CodeAtomLoaded loadBlock136Atom pl ∗
      RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full
        (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
      scratchSlots11 (ab 0) ∗
      ((ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + 176#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
        scratchSlots11 (ab 0)) -∗
       wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 5
         [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
          .i64 (pl.atomAddr keccakRcAtom.id), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost)
  have hloop := VDec.V2.wpBlock_nat_loop (onExit := onExit) (cfg := cfg) (fn := mlkemKeccak2_136_1fIR)
    (allocaBase := ab) (post := post) (tailPost := tailPost) Inv (by
      intro rem bid args ih
      dsimp only [Inv]
      iStart as ⟨k, %hp, #hlb, #hrc, hdesc, hm0, hm1, hst, hscr, hcont⟩
      rcases hp with ⟨rfl, hk_lt, hrem_eq, rfl⟩
      have hk1_le : (k + 1) * 136 ≤ msg0.length := by omega
      have hblk0_len : ((msg0.drop (k * 136)).take 136).length = 136 := by simp; omega
      have hblk1_len : ((msg1.drop (k * 136)).take 136).length = 136 := by simp; omega
      set blk0 := (msg0.drop (k * 136)).take 136
      set blk1 := (msg1.drop (k * 136)).take 136
      set s0 := keccakAbsorbPrefix 17 msg0 k
      set s1 := keccakAbsorbPrefix 17 msg1 k
      iApply (VDec.V2.wpBlock_step (by rfl))
      rw [← List.take_append_drop 7 GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_2.ops]
      dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_2, List.take,
        List.cons_append, List.nil_append]
      wp_steps
      iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)))
        with [hm0] as [hm0_pre hm0_blk hm0_post]
      iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)))
        with [hm1] as [hm1_pre hm1_blk hm1_post]
      iDestruct (fnSpecAt_loadBlock136 (pl := pl) (onExit := onExit) (dqDesc := dqDesc)
        (dq0 := dq0) (dq1 := dq1) (p0 := p0) (len0 := msg0.length) (p1 := p1) (len1 := msg1.length)
        (off := 136 * k) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1))
        with [#hlb] as #hlbFn
      wp_call (loadBlock136CallSpec dqDesc dq0 dq1 p0 msg0.length p1 msg1.length (136 * k) s0 s1 blk0 blk1)
      iSplitL []
      · have hlbId :
            Generated.Crypto.rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
            loadBlock136Atom.id := rfl
        rw [hlbId]; iExact hlbFn
      iSplitL [hst hdesc hm0_blk hm1_blk]
      · simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL []
        · iPureIntro
          exact ⟨add_lsl4_lsl3_eq_mul136 k, hblk0_len, hblk1_len, by omega, by omega,
            hlt32, by omega, by omega, by omega⟩
        · iFrame
      simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
      iIntros [hst hdesc hm0_blk hm1_blk]
      iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)).symm)
        with [hm0_pre hm0_blk hm0_post] as hm0
      iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)).symm)
        with [hm1_pre hm1_blk hm1_post] as hm1
      iApply (keccak136_1f_b2_load_lanes (k := BitVec.ofNat 64 k) (q := BitVec.ofNat 64 q)
        (desc := desc) (len := BitVec.ofNat 64 msg0.length)
        (rcBase := pl.atomAddr keccakRcAtom.id)
        (outLen1 := outLen1) (out0 := out0) (outLen0 := outLen0) (out1 := out1)
        (s0 := keccakXorBlock 17 s0 blk0) (s1 := keccakXorBlock 17 s1 blk1))
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iIntros [hst hslots]
      iApply (wpBlock_keccak24_of_check spec136_1f_L1 spec136_1f_L1_check
        (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)
        [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc,
         .i64 (BitVec.ofNat 64 msg0.length), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1])
      iSplitL []; · iExact hrc
      iSplitL [hslots]; · iExact hslots
      iIntros [_hrc hslots]
      iApply (keccak136_1f_b4_store_lanes (k := k) (q := q)
        (desc := desc) (len := BitVec.ofNat 64 msg0.length)
        (rcBase := pl.atomAddr keccakRcAtom.id)
        (outLen1 := outLen1) (out0 := out0) (outLen0 := outLen0) (out1 := out1)
        (old0 := keccakXorBlock 17 s0 blk0) (old1 := keccakXorBlock 17 s1 blk1)
        (s0 := keccakF1600 (keccakXorBlock 17 s0 blk0))
        (s1 := keccakF1600 (keccakXorBlock 17 s1 blk1)) (by omega) hq_lt)
      iSplitL [hst]; · iExact hst
      iSplitL [hslots]; · iExact hslots
      iIntros [hst hscr]
      have hsucc0 : keccakF1600 (keccakXorBlock 17 s0 blk0) = keccakAbsorbPrefix 17 msg0 (k + 1) :=
        (keccakAbsorbPrefix_succ 17 msg0 k).symm
      have hsucc1 : keccakF1600 (keccakXorBlock 17 s1 blk1) = keccakAbsorbPrefix 17 msg1 (k + 1) :=
        (keccakAbsorbPrefix_succ 17 msg1 k).symm
      rw [hsucc0, hsucc1]
      split_ifs with hne
      · iApply (ih (q - (k + 1)) (by omega) 2 _)
        dsimp only [Inv]
        iExists (k + 1)
        iSplitL []; · iPureIntro; exact ⟨rfl, by omega, rfl, rfl⟩
        iFrame
      · have heq : k + 1 = q := Classical.byContradiction hne
        rw [heq]
        iApply hcont; iFrame)
  iStart as [#hlb #hrc hdesc hm0 hm1 hst hscr hcont]
  wp_steps
  wp_jump
  rw [show packDualState keccakZeroState keccakZeroState =
      packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) by
    rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
  iApply (hloop q 2 _)
  dsimp only [Inv]
  iExists 0
  iSplitL []; · iPureIntro; exact ⟨rfl, hq_pos, by omega, rfl⟩
  iFrame

private theorem keccak136_1f_b5_pad {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 outLen1 out0 outLen0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    (CodeAtomLoaded memcpyAtom pl ∗
     ptsTo desc dqDesc (leBytes64 p0) ∗
     ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
     ptsTo p0 dq0 msg0 ∗
     ptsToUninit (ab 0 + 576#64) 136 ∗
     ptsToUninit (ab 0 + 720#64) 136 ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
       ptsTo p0 dq0 msg0 ∗
       ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
       ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) -∗
      wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
        mlkemKeccak2_136_1fIR ab post 6
        [.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)),
         .i64 (BitVec.ofNat 64 (136 * (msg0.length / 136))),
         .i64 31#64, .i64 (pl.atomAddr keccakRcAtom.id),
         .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost)) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      mlkemKeccak2_136_1fIR ab post 5
      [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
       .i64 (pl.atomAddr keccakRcAtom.id), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] tailPost := by
  set q := msg0.length / 136
  set remLen := msg0.length % 136
  set rem0 := msg0.drop (136 * q)
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : q * 136 ≤ msg0.length := by omega
  have hrem0_len : rem0.length = remLen := by simp [rem0, remLen]; omega
  have hrem0_lt : rem0.length < 136 := by rw [hrem0_len]; exact Nat.mod_lt _ (by decide)
  have hrem0_eq : rem0 = msg0.drop ((msg0.length / 136) * 136) := by simp [rem0, q, Nat.mul_comm]
  have hmul_q : ((BitVec.ofNat 64 q + (BitVec.ofNat 64 q <<< 4)) <<< 3) = BitVec.ofNat 64 (136 * q) :=
    add_lsl4_lsl3_eq_mul136 q
  have hsub_q : BitVec.ofNat 64 msg0.length - BitVec.ofNat 64 (136 * q) = BitVec.ofNat 64 remLen := by
    rw [bv64_sub_of_le_nat (by omega) (by omega)]
    congr 1; omega
  have hmc0_dst : (ab 0 + 576#64).toNat + remLen ≤ 2 ^ 64 := by omega
  have hmc0_src : (p0 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p0) (len := msg0.length) (q := q) hle0 hp0_bnd
    have hsub : msg0.length - q * 136 = remLen := by omega
    rwa [hsub] at this
  iStart as [#hmc hd0 hd3 hm0 hupad0 hupad1 hcont]
  have hsp0_128_8 := split_uninit_136_128_8 (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_128_8
  iDestruct (Entails.of_eq hsp0_128_8) with [hupad0] as [up0_128 up0_8]
  wp_steps
  have hsp0_4x32 := split_uninit_128_4x32 (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_4x32
  iDestruct (Entails.of_eq hsp0_4x32) with [up0_128] as [up0_0 up0_32 up0_64 up0_96]
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_0]; · iExact up0_0
  iIntros hp0_0; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_32]; · iExact up0_32
  iIntros hp0_32; iterate 2 wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_64]; · iExact up0_64
  iIntros hp0_64; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_96]; · iExact up0_96
  iIntros hp0_96; wp_step
  rw [leBytes64_zero_eq]
  have hm0_z136 := merge_zero_136_32s (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hm0_z136
  iDestruct (Entails.of_eq hm0_z136) with [hp0_0 hp0_32 hp0_64 hp0_96 up0_8] as hpad0
  rw [hmul_q, hsub_q]
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 576#64) (rateBytes := 136)
    (remLen := remLen) (by omega) (by decide))) with [hpad0] as [hpad0_pre hpad0_tail]
  have hsp_msg0 := ptsTo_split_drop p0 dq0 msg0 (q * 136) hle0 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg0
  iDestruct (Entails.of_eq hsp_msg0) with [hm0] as [hm0_pre hm0_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq0) (dstBs := List.replicate remLen 0#8) (srcBs := rem0)
    (n := remLen) (stackNeed := 0) (memcpy_sym_ok dq0 _ _ hpl.sym_memcpy))
    with [#hmc] as #hmc0
  wp_call (memcpyFullCallSpec dq0 (List.replicate remLen 0#8) rem0 remLen 0)
  iSplitL [hpad0_pre hm0_rem]
  · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simp, hrem0_len, rfl, hmc0_dst, hmc0_src⟩
    iFrame
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0_rem]
  iDestruct (Entails.of_eq hsp_msg0.symm) with [hm0_pre hm0_rem] as hm0
  have hsp0_strb := pad_pre_strb (ab 0 + 576#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_strb
  iDestruct (Entails.of_eq hsp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
  wp_steps
  have hm0_strb := pad_after_strb_merge (ab 0 + 576#64) (rateBytes := 136) 0x1f#8 rem0 hrem0_lt (by decide)
  rw [hrem0_len] at hm0_strb
  simp only [AtomSep.atomAddr_add_off_add] at hm0_strb
  iDestruct (Entails.of_eq hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
  have hsp0_last := pad0_split_last (ab 0 + 576#64) (rateBytes := 136) (by decide) 0x1f#8 rem0 hrem0_lt (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_last
  iDestruct (Entails.of_eq hsp0_last) with [hpad0_prelast] as [hpad0_135 hpad0_last]
  have hsp1_128_8 := split_uninit_136_128_8 (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_128_8
  iDestruct (Entails.of_eq hsp1_128_8) with [hupad1] as [up1_128 up1_8]
  wp_steps
  have hsp1_4x32 := split_uninit_128_4x32 (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_4x32
  iDestruct (Entails.of_eq hsp1_4x32) with [up1_128] as [up1_0 up1_32 up1_64 up1_96]
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_0]; · iExact up1_0
  iIntros hp1_0; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_32]; · iExact up1_32
  iIntros hp1_32; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_64]; · iExact up1_64
  iIntros hp1_64; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_96]; · iExact up1_96
  iIntros hp1_96; wp_steps
  rw [truncate8_or32_0x80, leBytes64_zero_eq, hrem0_eq]
  have hm0_last := pad0_merge_last (ab 0 + 576#64) (rateBytes := 136) (by decide) (ds := 0x1f#8)
    (by decide) msg0 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hm0_last
  iDestruct (Entails.of_eq hm0_last) with [hpad0_135 hpad0_last] as hpad0
  have hm1_z136 := merge_zero_136_32s (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hm1_z136
  iDestruct (Entails.of_eq hm1_z136) with [hp1_0 hp1_32 hp1_64 hp1_96 up1_8] as hpad1
  wp_branch hbr5
  · rw [hlen_eq, condHolds_HI_self_false] at hbr5; cases hbr5
  · rw [show BitVec.zeroExtend 64 (0x1f#32) = 31#64 from rfl]
    iApply hcont; iFrame

private abbrev mkEnv79 (dead : Nat → Val)
    (v1 v2 v3 v4 v6 v7 v10 v29 v30 v43 v44 v70 v71 v72 v73 v74 : Val) : List Val :=
  [dead 0, v1, v2, v3, v4, dead 5, v6, v7, dead 8, dead 9,
   v10, dead 11, dead 12, dead 13, dead 14, dead 15, dead 16, dead 17, dead 18, dead 19,
   dead 20, dead 21, dead 22, dead 23, dead 24, dead 25, dead 26, dead 27, dead 28, v29,
   v30, dead 31, dead 32, dead 33, dead 34, dead 35, dead 36, dead 37, dead 38, dead 39,
   dead 40, dead 41, dead 42, v43, v44, dead 45, dead 46, dead 47, dead 48, dead 49,
   dead 50, dead 51, dead 52, dead 53, dead 54, dead 55, dead 56, dead 57, dead 58, dead 59,
   dead 60, dead 61, dead 62, dead 63, dead 64, dead 65, dead 66, dead 67, dead 68, dead 69,
   v70, v71, v72, v73, v74, dead 75, dead 76, dead 77, dead 78]

private theorem k_eq_mkEnv79 {K : List Val → SepProp} (E : List Val)
    (v1 v2 v3 v4 v6 v7 v10 v29 v30 v43 v44 v70 v71 v72 v73 v74 : Val)
    (h : E = mkEnv79 (fun i => E.getD i (.i64 0#64))
      v1 v2 v3 v4 v6 v7 v10 v29 v30 v43 v44 v70 v71 v72 v73 v74) :
    K (mkEnv79 (fun i => E.getD i (.i64 0#64))
      v1 v2 v3 v4 v6 v7 v10 v29 v30 v43 v44 v70 v71 v72 v73 v74) ⊢ K E :=
  Entails.of_eq (congrArg K h.symm)

private theorem keccak136_1f_b6_xor_part1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase outLen1 out0 outLen0 out1 desc p1 : BitVec 64}
    {remLen q : Nat} {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {K : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x1f#8 msg0
    let blk1 := keccakLastBlock 136 0x1f#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    let pad1Pre := padPreLast 136 0x1f#8 (msg1.drop ((msg1.length / 136) * 136))
    (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0 s1 0)) ∗
     ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
     ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
     ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
     ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
     ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
     ptsTo (ab 0 + 288#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
     ptsTo (ab 0 + 448#64) .full (leBytes128 (dualLane s0 s1 17)) ∗
     ptsTo (ab 0 + 464#64) .full (leBytes128 (dualLane s0 s1 18)) ∗
     ptsTo (ab 0 + 512#64) .full (leBytes128 (dualLane s0 s1 21)) ∗
     ptsTo (ab 0 + 528#64) .full (leBytes128 (dualLane s0 s1 22)) ∗
     ptsTo (ab 0 + 576#64) .full (leBytes128 (word128OfBytesLE blk0 0)) ∗
     ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE blk0 16)) ∗
     ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE blk0 32)) ∗
     ptsTo (ab 0 + 624#64) .full (leBytes128 (word128OfBytesLE blk0 48)) ∗
     ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE blk0 64)) ∗
     ptsTo (ab 0 + 656#64) .full (leBytes128 (word128OfBytesLE blk0 80)) ∗
     ptsTo (ab 0 + 720#64) .full (leBytes128 (word128OfBytesLE blk1 0)) ∗
     ptsTo (ab 0 + 736#64) .full (leBytes128 (word128OfBytesLE blk1 16)) ∗
     ptsTo (ab 0 + 752#64) .full (leBytes128 (word128OfBytesLE blk1 32)) ∗
     ptsTo (ab 0 + 768#64) .full (leBytes128 (word128OfBytesLE blk1 48)) ∗
     ptsTo (ab 0 + 784#64) .full (leBytes128 (word128OfBytesLE blk1 64)) ∗
     ptsTo (ab 0 + 800#64) .full (leBytes128 (word128OfBytesLE blk1 80)) ∗
     ptsTo (ab 0 + 848#64) .full ((pad1Pre.take 135).drop 128) ∗
     ptsTo (ab 0 + 855#64) .full [pad1Pre.getD 135 0#8] ∗
     (∀ₛ dead : Nat → Val,
       (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0' s1' 2)) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0' s1' 3)) ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
        ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
        ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
        ptsTo (ab 0 + 288#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
        ptsTo (ab 0 + 448#64) .full (leBytes128 (dualLane s0 s1 17)) ∗
        ptsTo (ab 0 + 464#64) .full (leBytes128 (dualLane s0 s1 18)) ∗
        ptsTo (ab 0 + 512#64) .full (leBytes128 (dualLane s0 s1 21)) ∗
        ptsTo (ab 0 + 528#64) .full (leBytes128 (dualLane s0 s1 22)) ∗
        ptsTo (ab 0 + 576#64) .full (leBytes128 (word128OfBytesLE blk0 0)) ∗
        ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE blk0 16)) ∗
        ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE blk0 32)) ∗
        ptsTo (ab 0 + 624#64) .full (leBytes128 (word128OfBytesLE blk0 48)) ∗
        ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE blk0 64)) ∗
        ptsTo (ab 0 + 656#64) .full (leBytes128 (word128OfBytesLE blk0 80)) ∗
        ptsTo (ab 0 + 720#64) .full (leBytes128 (word128OfBytesLE blk1 0)) ∗
        ptsTo (ab 0 + 736#64) .full (leBytes128 (word128OfBytesLE blk1 16)) ∗
        ptsTo (ab 0 + 752#64) .full (leBytes128 (word128OfBytesLE blk1 32)) ∗
        ptsTo (ab 0 + 768#64) .full (leBytes128 (word128OfBytesLE blk1 48)) ∗
        ptsTo (ab 0 + 784#64) .full (leBytes128 (word128OfBytesLE blk1 64)) ∗
        ptsTo (ab 0 + 800#64) .full (leBytes128 (word128OfBytesLE blk1 80)) ∗
        ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128))) -∗
       K (mkEnv79 dead
         (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)))
         (.v128 (dualLane s0' s1' 6))
         (.v128 (word128OfBytesLE blk1 80)) (.v128 (word128OfBytesLE blk1 64))
         (.v128 (word128OfBytesLE blk0 80)) (.v128 (word128OfBytesLE blk0 64))
         (.v128 (dualLane s0 s1 7))
         (.v128 (dualLane s0 s1 18)) (.v128 (dualLane s0 s1 17))
         (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
         (.i64 out1) (.i64 outLen0) (.i64 out0) (.i64 outLen1) (.i64 rcBase)))) ⊢
    wpOps onExit cfg ab
      ((GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12).take 51)
      [.i32 (BitVec.truncate 32 31#64), .i64 (ab 0 + BitVec.ofNat 64 (720 + remLen)),
       .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64),
       .i64 (p1 + BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen),
       .i64 0#64, .i64 p1, .i64 (desc + 16#64), .i64 16#64,
       .i64 out1, .i64 outLen0, .i64 out0, .i64 outLen1, .i64 rcBase, .i64 31#64,
       .i64 (BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen), .i64 desc]
      K := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l0 l1 l2 l3 l4 l5 l6 l7 l17 l18 l21 l22 p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_tail7 hpad1B hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6, List.drop, List.take]
  wp_steps; step_lpq 576 p0_0 p0_1
  wp_steps; step_lpq 720 p1_0 p1_1
  wp_steps; step_lpq 176 l0 l1
  wp_steps; step_lpq 512 l21 l22
  wp_steps; step_lpq 608 p0_2 p0_3
  wp_steps; step_lpq 208 l2 l3
  wp_steps
  rw [truncate8_or32_0x80]
  have hm_tail8 := pad136_merge_tail8 (ab 0 + 720#64) (ds := 0x1f#8) (by decide) msg1
  simp only [AtomSep.atomAddr_add_off_add] at hm_tail8
  rw [← List.getD_eq_getElem?_getD]
  iDestruct (Entails.of_eq hm_tail8) with [p1_tail7 hpad1B] as p1_8
  step_lpq 448 l17 l18
  wp_steps; step_lpq 752 p1_2 p1_3
  wp_steps; step_spq 176 l0 l1
  wp_steps; step_lpq 240 l4 l5
  wp_steps; step_spq 208 l2 l3
  wp_steps; step_lpq 272 l6 l7
  wp_steps; step_lpq 640 p0_4 p0_5
  wp_steps; step_lpq 784 p1_4 p1_5
  wp_steps; step_spq 240 l4 l5
  wp_steps
  have hL0 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 0 0 rfl (by decide)
  have hL1 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 0 1 rfl (by decide)
  have hL2 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 16 2 rfl (by decide)
  have hL3 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 16 3 rfl (by decide)
  have hL4 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 32 4 rfl (by decide)
  have hL5 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 32 5 rfl (by decide)
  have hL6 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 48 6 rfl (by decide)
  rw [hL0, hL1, hL2, hL3, hL4, hL5, hL6]
  iApply (k_eq_mkEnv79 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)
  iApply hcont
  iFrame

private abbrev mkEnv108 (dead : Nat → Val)
    (v0 v1 v3 v4 v7 v8 v10 v11 v12 v20 v21 v26 v27 v58 v59 v72 v73 v99 v100 v101 v102 v103 : Val) : List Val :=
  [v0, v1, dead 2, v3, v4, dead 5, dead 6, v7, v8, dead 9,
   v10, v11, v12, dead 13, dead 14, dead 15, dead 16, dead 17, dead 18, dead 19,
   v20, v21, dead 22, dead 23, dead 24, dead 25, v26, v27, dead 28, dead 29,
   dead 30, dead 31, dead 32, dead 33, dead 34, dead 35, dead 36, dead 37, dead 38, dead 39,
   dead 40, dead 41, dead 42, dead 43, dead 44, dead 45, dead 46, dead 47, dead 48, dead 49,
   dead 50, dead 51, dead 52, dead 53, dead 54, dead 55, dead 56, dead 57, v58, v59,
   dead 60, dead 61, dead 62, dead 63, dead 64, dead 65, dead 66, dead 67, dead 68, dead 69,
   dead 70, dead 71, v72, v73, dead 74, dead 75, dead 76, dead 77, dead 78, dead 79,
   dead 80, dead 81, dead 82, dead 83, dead 84, dead 85, dead 86, dead 87, dead 88, dead 89,
   dead 90, dead 91, dead 92, dead 93, dead 94, dead 95, dead 96, dead 97, dead 98, v99,
   v100, v101, v102, v103, dead 104, dead 105, dead 106, dead 107]

private theorem k_eq_mkEnv108 {K : List Val → SepProp} (E : List Val)
    (v0 v1 v3 v4 v7 v8 v10 v11 v12 v20 v21 v26 v27 v58 v59 v72 v73 v99 v100 v101 v102 v103 : Val)
    (h : E = mkEnv108 (fun i => E.getD i (.i64 0#64))
      v0 v1 v3 v4 v7 v8 v10 v11 v12 v20 v21 v26 v27 v58 v59 v72 v73 v99 v100 v101 v102 v103) :
    K (mkEnv108 (fun i => E.getD i (.i64 0#64))
      v0 v1 v3 v4 v7 v8 v10 v11 v12 v20 v21 v26 v27 v58 v59 v72 v73 v99 v100 v101 v102 v103) ⊢ K E :=
  Entails.of_eq (congrArg K h.symm)

private theorem keccak136_1f_b6_xor_part2a {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase outLen1 out0 outLen0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {dead : Nat → Val} {K : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x1f#8 msg0
    let blk1 := keccakLastBlock 136 0x1f#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
     ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
     ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
     ptsTo (ab 0 + 304#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
     ptsTo (ab 0 + 320#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
     ptsTo (ab 0 + 336#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
     ptsTo (ab 0 + 352#64) .full (leBytes128 (dualLane s0 s1 11)) ∗
     ptsTo (ab 0 + 368#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
     ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE blk0 96)) ∗
     ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE blk0 112)) ∗
     ptsTo (ab 0 + 816#64) .full (leBytes128 (word128OfBytesLE blk1 96)) ∗
     ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE blk1 112)) ∗
     scratchSlot128 (ab 0 + 144#64) ∗
     (∀ₛ dead2 : Nat → Val,
       (ptsTo (ab 0 + 144#64) .full (leBytes128 (dualLane s0' s1' 6)) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
        ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0' s1' 6)) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
        ptsTo (ab 0 + 336#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
        ptsTo (ab 0 + 352#64) .full (leBytes128 (dualLane s0 s1 11)) ∗
        ptsTo (ab 0 + 368#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
        ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE blk0 96)) ∗
        ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE blk0 112)) ∗
        ptsTo (ab 0 + 816#64) .full (leBytes128 (word128OfBytesLE blk1 96)) ∗
        ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE blk1 112))) -∗
       K (mkEnv108 dead2
         (.v128 (dualLane s0 s1 12)) (.v128 (dualLane s0 s1 11))
         (.v128 (word128OfBytesLE blk1 112)) (.v128 (word128OfBytesLE blk1 96))
         (.v128 (word128OfBytesLE blk0 112)) (.v128 (word128OfBytesLE blk0 96))
         (.v128 (dualLane s0' s1' 10)) (.v128 (dualLane s0' s1' 9)) (.v128 (dualLane s0' s1' 8))
         (.v128 (dualLane s0' s1' 7))
         (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
         (.v128 (dualLane s0' s1' 1)) (.v128 (dualLane s0' s1' 0))
         (.v128 (dualLane s0 s1 18)) (.v128 (dualLane s0 s1 17))
         (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
         (.i64 out1) (.i64 outLen0) (.i64 out0) (.i64 outLen1) (.i64 rcBase)))) ⊢
    wpOps onExit cfg ab
      (((GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12).drop 51).take 26)
      (mkEnv79 dead
        (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)))
        (.v128 (dualLane s0' s1' 6))
        (.v128 (word128OfBytesLE blk1 80)) (.v128 (word128OfBytesLE blk1 64))
        (.v128 (word128OfBytesLE blk0 80)) (.v128 (word128OfBytesLE blk0 64))
        (.v128 (dualLane s0 s1 7))
        (.v128 (dualLane s0 s1 18)) (.v128 (dualLane s0 s1 17))
        (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
        (.i64 out1) (.i64 outLen0) (.i64 out0) (.i64 outLen1) (.i64 rcBase))
      K := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l0 l1 l6 l8 l9 l10 l11 l12 p0_6 p0_7 p1_6 p1_7 sc9 hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6, List.drop, List.take]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc9] as ⟨_, hs144⟩
  wp_steps; step_lpq 176 l0 l1
  wp_steps; step_lpq 304 l8 l9
  wp_steps; step_lpq 672 p0_6 p0_7
  wp_steps; step_lpq 816 p1_6 p1_7
  wp_steps; step_lpq 352 l11 l12
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hL7 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 48 7 rfl (by decide)
  have hL8 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 64 8 rfl (by decide)
  have hL9 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 64 9 rfl (by decide)
  have hL10 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 80 10 rfl (by decide)
  rw [hL7, hL8, hL9, hL10]
  iApply (k_eq_mkEnv108 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)
  iApply hcont
  iFrame

private theorem keccak136_1f_b6_xor_part2b {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase outLen1 out0 outLen0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {dead2 : Nat → Val} {post tailPost : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x1f#8 msg0
    let blk1 := keccakLastBlock 136 0x1f#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    (ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0' s1' 2)) ∗
     ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0' s1' 3)) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
     ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
     ptsTo (ab 0 + 384#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
     ptsTo (ab 0 + 400#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
     ptsTo (ab 0 + 416#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
     ptsTo (ab 0 + 432#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
     ptsTo (ab 0 + 480#64) .full (leBytes128 (dualLane s0 s1 19)) ∗
     ptsTo (ab 0 + 496#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
     ptsTo (ab 0 + 544#64) .full (leBytes128 (dualLane s0 s1 23)) ∗
     ptsTo (ab 0 + 560#64) .full (leBytes128 (dualLane s0 s1 24)) ∗
     ptsTo (ab 0 + 704#64) .full (leBytes64 (word64OfBytesLE blk0 128)) ∗
     ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128)) ∗
     scratchSlot128 (ab 0 + 112#64) ∗
     scratchSlot128 (ab 0 + 128#64) ∗
     scratchSlot128 (ab 0 + 160#64) ∗
     ((ptsTo (ab 0 + 112#64) .full (leBytes128 (dualLane s0' s1' 2)) ∗
       ptsTo (ab 0 + 128#64) .full (leBytes128 (dualLane s0' s1' 3)) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
       ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0' s1' 2)) ∗
       ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0' s1' 3)) ∗
       ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
       ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
       ptsTo (ab 0 + 384#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
       ptsTo (ab 0 + 400#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
       ptsTo (ab 0 + 416#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
       ptsTo (ab 0 + 432#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
       ptsTo (ab 0 + 480#64) .full (leBytes128 (dualLane s0 s1 19)) ∗
       ptsTo (ab 0 + 496#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
       ptsTo (ab 0 + 544#64) .full (leBytes128 (dualLane s0 s1 23)) ∗
       ptsTo (ab 0 + 560#64) .full (leBytes128 (dualLane s0 s1 24)) ∗
       ptsTo (ab 0 + 704#64) .full (leBytes64 (word64OfBytesLE blk0 128)) ∗
       ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128))) -∗
      wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 7
        (evalLoopParams s0' s1' rcBase 0#64 [.i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
          spec136_1f_L2.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (((GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12).drop 51).drop 26)
      (mkEnv108 dead2
        (.v128 (dualLane s0 s1 12)) (.v128 (dualLane s0 s1 11))
        (.v128 (word128OfBytesLE blk1 112)) (.v128 (word128OfBytesLE blk1 96))
        (.v128 (word128OfBytesLE blk0 112)) (.v128 (word128OfBytesLE blk0 96))
        (.v128 (dualLane s0' s1' 10)) (.v128 (dualLane s0' s1' 9)) (.v128 (dualLane s0' s1' 8))
        (.v128 (dualLane s0' s1' 7))
        (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
        (.v128 (dualLane s0' s1' 1)) (.v128 (dualLane s0' s1' 0))
        (.v128 (dualLane s0 s1 18)) (.v128 (dualLane s0 s1 17))
        (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
        (.i64 out1) (.i64 outLen0) (.i64 out0) (.i64 outLen1) (.i64 rcBase))
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.term env
        mlkemKeccak2_136_1fIR.allocas ab tailPost) := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l2 l3 l4 l5 l13 l14 l15 l16 l19 l20 l23 l24 p0_8 p1_8 sc7 sc8 sc10 hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6, List.drop]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc7] as ⟨_, hs112⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc8] as ⟨_, hs128⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc10] as ⟨_, hs160⟩
  wp_steps; step_lpq 480 l19 l20
  wp_steps; step_lpq 384 l13 l14
  wp_steps; step_lpq 416 l15 l16
  wp_steps; step_lpq 544 l23 l24
  wp_steps; step_lpq 208 l2 l3
  wp_steps; step_spq 112 hs112 hs128
  wp_steps; step_lpq 240 l4 l5
  wp_steps
  wp_jump
  dsimp only [VDec.IR.envGet, mkEnv108]
  have hL11 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 80 11 rfl (by decide)
  have hL12 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 96 12 rfl (by decide)
  have hL13 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 96 13 rfl (by decide)
  have hL14 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 112 14 rfl (by decide)
  have hL15 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 112 15 rfl (by decide)
  have hL16 := xor_ld1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 128 16 rfl (by decide)
  have hLge : ∀ idx, 17 ≤ idx → idx < 25 → dualLane s0 s1 idx = dualLane s0' s1' idx :=
    fun idx h1 h2 => dualLane_keccakXorBlock_ge s0 s1 blk0 blk1 h1 h2
  simp only [show (8 : Nat) * 8 = 64 from rfl]
  rw [hL11, hL12, hL13, hL14, hL15, hL16]
  have hargs_eq :
      [.v128 (dualLane s0' s1' 11), .v128 (dualLane s0' s1' 16), .v128 (dualLane s0' s1' 12),
       .v128 (dualLane s0 s1 18), .v128 (dualLane s0' s1' 7), .v128 (dualLane s0 s1 23),
       .v128 (dualLane s0 s1 24), .v128 (dualLane s0' s1' 1), .v128 (dualLane s0 s1 19),
       .v128 (dualLane s0 s1 17), .v128 (dualLane s0' s1' 9), .v128 (dualLane s0' s1' 14),
       .i64 rcBase, .i64 0#64, .v128 (dualLane s0' s1' 13), .v128 (dualLane s0' s1' 8),
       .v128 (dualLane s0' s1' 5), .v128 (dualLane s0' s1' 0), .v128 (dualLane s0 s1 21),
       .v128 (dualLane s0 s1 22), .v128 (dualLane s0' s1' 10), .v128 (dualLane s0' s1' 15),
       .v128 (dualLane s0 s1 20), .i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1] =
      evalLoopParams s0' s1' rcBase 0#64 [.i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
        spec136_1f_L2.params := by
    rw [hLge 17 (by decide) (by decide), hLge 18 (by decide) (by decide),
      hLge 19 (by decide) (by decide), hLge 20 (by decide) (by decide),
      hLge 21 (by decide) (by decide), hLge 22 (by decide) (by decide),
      hLge 23 (by decide) (by decide), hLge 24 (by decide) (by decide)]
    simp only [spec136_1f_L2, evalLoopParams, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hargs_eq]
  iApply hcont
  iFrame

private theorem keccak136_1f_b6_xor_state {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase outLen1 out0 outLen0 out1 desc p1 : BitVec 64}
    {remLen q : Nat} {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x1f#8 msg0
    let blk1 := keccakLastBlock 136 0x1f#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    let pad1Pre := padPreLast 136 0x1f#8 (msg1.drop ((msg1.length / 136) * 136))
    (ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
     scratchSlots11 (ab 0) ∗
     ptsTo (ab 0 + 576#64) .full blk0 ∗
     ptsTo (ab 0 + 720#64) .full (pad1Pre.take 135) ∗
     ptsTo (ab 0 + 855#64) .full [pad1Pre.getD 135 0#8] ∗
     ((loopSlotsProp (ab 0) s0' s1' spec136_1f_L2.slots ∗
       ptsToUninit (ab 0 + 176#64) 400 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗
       ptsToUninit (ab 0 + 720#64) 136) -∗
      wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post 7
        (evalLoopParams s0' s1' rcBase 0#64 [.i64 outLen1, .i64 out0, .i64 outLen0, .i64 out1]
          spec136_1f_L2.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12)
      [.i32 (BitVec.truncate 32 31#64), .i64 (ab 0 + BitVec.ofNat 64 (720 + remLen)),
       .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64),
       .i64 (p1 + BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen),
       .i64 0#64, .i64 p1, .i64 (desc + 16#64), .i64 16#64,
       .i64 out1, .i64 outLen0, .i64 out0, .i64 outLen1, .i64 rcBase, .i64 31#64,
       .i64 (BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen), .i64 desc]
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_1fIR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.term env
        mlkemKeccak2_136_1fIR.allocas ab tailPost) := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  iStart as [hst hscr hpad0 hpad1T hpad1B hcont]
  have hst_eq := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_eq
  simp only [AtomSep.atomAddr_add_off_add] at hst_eq
  iDestruct (Entails.of_eq hst_eq) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  have hp0_eq := ptsTo_blk136_eq_slots (ab 0 + 576#64) blk0 (keccakLastBlock_length 136 0x1f#8 msg0)
  unfold blk136Slots at hp0_eq
  simp only [AtomSep.atomAddr_add_off_add] at hp0_eq
  iDestruct (Entails.of_eq hp0_eq) with [hpad0] as [p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p0_6 p0_7 p0_8]
  have hp1_eq := pad136_prelast_split_slots (ab 0 + 720#64) (ds := 0x1f#8) (by decide) msg1
  simp only [AtomSep.atomAddr_add_off_add] at hp1_eq
  iDestruct (Entails.of_eq hp1_eq) with [hpad1T] as [p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_6 p1_7 p1_tail7]
  rw [← List.take_append_drop 51 (GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12)]
  iApply (wpOps_append _ _ _ _)
  iApply (keccak136_1f_b6_xor_part1 (rcBase := rcBase) (outLen1 := outLen1) (out0 := out0)
    (outLen0 := outLen0) (out1 := out1) (desc := desc) (p1 := p1) (remLen := remLen) (q := q)
    (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1))
  iFrame [l0 l1 l2 l3 l4 l5 l6 l7 l17 l18 l21 l22 p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_tail7 hpad1B]
  iIntros dead [l0 l1 l2 l3 l4 l5 l6 l7 l17 l18 l21 l22 p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_8]
  unfold scratchSlots11
  iDestruct hscr as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 sc8 sc9 sc10]
  rw [← List.take_append_drop 26 ((GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops.drop 12).drop 51)]
  iApply (wpOps_append _ _ _ _)
  iApply (keccak136_1f_b6_xor_part2a (rcBase := rcBase) (outLen1 := outLen1) (out0 := out0)
    (outLen0 := outLen0) (out1 := out1) (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1) (dead := dead))
  iFrame [l0 l1 l6 l8 l9 l10 l11 l12 p0_6 p0_7 p1_6 p1_7 sc9]
  iIntros dead2 [hs144 l0 l1 l6 l8 l9 l10 l11 l12 p0_6 p0_7 p1_6 p1_7]
  iApply (keccak136_1f_b6_xor_part2b (rcBase := rcBase) (outLen1 := outLen1) (out0 := out0)
    (outLen0 := outLen0) (out1 := out1) (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1) (dead2 := dead2))
  iFrame [l2 l3 l4 l5 l13 l14 l15 l16 l19 l20 l23 l24 p0_8 p1_8 sc7 sc8 sc10]
  iIntros [hs112 hs128 hs160 l2 l3 l4 l5 l13 l14 l15 l16 l19 l20 l23 l24 p0_8 p1_8]
  iDestruct (Entails.of_eq hp0_eq.symm) with [p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p0_6 p0_7 p0_8] as hpad0_all
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 0x1f#8 msg0)) with [hpad0_all] as hu576
  have hp1_full := ptsTo_blk136_eq_slots (ab 0 + 720#64) blk1 (keccakLastBlock_length 136 0x1f#8 msg1)
  unfold blk136Slots at hp1_full
  simp only [AtomSep.atomAddr_add_off_add] at hp1_full
  iDestruct (Entails.of_eq hp1_full.symm) with [p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_6 p1_7 p1_8] as hpad1_all
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 0x1f#8 msg1)) with [hpad1_all] as hu720
  iMod (dualSlots25_any_bupd_uninit400 (ab 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    with [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
    as hu400
  iApply hcont
  dsimp only [spec136_1f_L2, loopSlotsProp]
  simp only [BitVec.add_zero]
  iFrame

private theorem keccak136_1f_b8_squeeze {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64} {outLen : Nat}
    {s0 s1 : KeccakState} {post tailPost : List Val → SepProp}
    (hout : outLen = 32 ∨ outLen = 128) :
    (CodeAtomLoaded squeeze2_136Atom pl ∗
     loopSlotsProp (ab 0) s0 s1 spec136_1f_L2.slots ∗
     ptsToUninit (ab 0 + 176#64) 400 ∗
     ptsToUninit out0 outLen ∗
     ptsToUninit out1 outLen ∗
     (∀ₛ rv : BitVec 64,
       (ptsToUninit (ab 0) 128 ∗
        ptsToUninit (ab 0 + 128#64) 48 ∗
        ptsToUninit (ab 0 + 176#64) 400 ∗
        ptsTo out0 .full ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 17 s0).take outLen) ∗
        ptsTo out1 .full ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 17 s1).take outLen)) -∗
       post [.i64 rv])) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      mlkemKeccak2_136_1fIR ab post 8
      (evalLoopExitArgs s0 s1 rcBase
        [.i64 (BitVec.ofNat 64 outLen), .i64 out0, .i64 (BitVec.ofNat 64 outLen), .i64 out1]
        spec136_1f_L2.exitArgs)
      tailPost := by
  iStart as [#hsqz hslots hu400 ho0 ho1 hpost]
  simp only [spec136_1f_L2, evalLoopExitArgs, loopSlotsProp, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  iDestruct hslots as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 hs112 hs128 hs144 hs160 _hemp]
  have hsp400 := split_uninit_state400_384_16 (ab 0 + 176#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp400
  iDestruct (Entails.of_eq hsp400) with [hu400] as [u384 u24]
  iApply (VDec.V2.wpBlock_step (by rfl))
  wp_steps; step_lpq 112 hs112 hs128
  wp_steps
  have hsp384 := split_uninit_384_12x32 (ab 0 + 176#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp384
  iDestruct (Entails.of_eq hsp384) with [u384] as
    [u01 u23 u45 u67 u89 u1011 u1213 u1415 u1617 u1819 u2021 u2223]
  step_spq_u32 176 u01 st0 st1
  wp_step; step_spq_u32 208 u23 st2 st3
  wp_step; step_lpq 144 hs144 hs160
  wp_step; step_spq_u32 304 u89 st8 st9
  wp_step; step_spq_u32 336 u1011 st10 st11
  wp_step; step_spq_u32 240 u45 st4 st5
  wp_step; step_spq_u32 272 u67 st6 st7
  wp_step; step_spq_u32 368 u1213 st12 st13
  wp_step; step_spq_u32 400 u1415 st14 st15
  wp_step; step_spq_u32 432 u1617 st16 st17
  wp_step; step_spq_u32 464 u1819 st18 st19
  wp_step; step_spq_u32 496 u2021 st20 st21
  wp_step; step_spq_u32 528 u2223 st22 st23
  wp_step
  have hst_eq := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_eq
  simp only [AtomSep.atomAddr_add_off_add] at hst_eq
  iDestruct (Entails.of_eq hst_eq.symm) with
    [st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 st11 st12 st13 st14 st15 st16 st17 st18 st19 st20 st21 st22 st23 u24] as hst
  iDestruct (fnSpecAt_squeeze2_136 (pl := pl) (onExit := onExit) (dqS := .full) (s0 := s0) (s1 := s1) hout)
    with [#hsqz] as #hsqzFn
  wp_call (squeeze2_136_CallSpec outLen .full s0 s1)
  iSplitL []
  · have hsqzId :
        Generated.Crypto.rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
        squeeze2_136Atom.id := rfl
    rw [hsqzId]; iExact hsqzFn
  iSplitL [hst ho0 ho1]
  · simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨trivial, trivial, trivial⟩
    iFrame
  simp only [squeeze2_136_CallSpec, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %rv [hst ho0 ho1]
  have hloop_eq :
      (scratchSlot128 (ab 0) ∗ scratchSlot128 (ab 0 + 16#64) ∗
       scratchSlot128 (ab 0 + 32#64) ∗ scratchSlot128 (ab 0 + 48#64) ∗
       scratchSlot128 (ab 0 + 64#64) ∗ scratchSlot128 (ab 0 + 80#64) ∗
       scratchSlot128 (ab 0 + 96#64) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
       ptsTo (ab 0 + 128#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
       ptsTo (ab 0 + 144#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ emp) =
      loopSlotsProp (ab 0) s0 s1 spec136_1f_L2.slots := by
    dsimp only [spec136_1f_L2, loopSlotsProp]; simp only [BitVec.add_zero]
  iDestruct (Entails.of_eq hloop_eq) with [sc0 sc1 sc2 sc3 sc4 sc5 sc6 hs112 hs128 hs144 hs160 _hemp] as hslots'
  iMod (loopSlots_L2_bupd_uninit176 (ab 0) s0 s1) with [hslots'] as [hu128 hu48]
  iMod (ptsTo_to_uninit_exact (packDualState_length s0 s1)) with [hst] as hu400
  wp_ret_raw
  iApply hpost; iFrame

private theorem keccak136_1f_b6_to_end {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {outLen : Nat} {dqDesc dq1 : Dfrac} {desc p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hout : outLen = 32 ∨ outLen = 128)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    (CodeAtomLoaded memcpyAtom pl ∗
     CodeAtomLoaded squeeze2_136Atom pl ∗
     RODataAtomLoaded keccakRcAtom pl ∗
     ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
     ptsTo p1 dq1 msg1 ∗
     ptsToUninit out0 outLen ∗
     ptsToUninit out1 outLen ∗
     ptsTo (ab 0 + 176#64) .full
       (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
         (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
     scratchSlots11 (ab 0) ∗
     ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
     ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8) ∗
     (∀ₛ rv : BitVec 64,
       (ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
        ptsTo p1 dq1 msg1 ∗
        ptsTo out0 .full (shake256List outLen msg0) ∗
        ptsTo out1 .full (shake256List outLen msg1) ∗
        ptsToUninit (ab 0) 128 ∗
        ptsToUninit (ab 0 + 128#64) 48 ∗
        ptsToUninit (ab 0 + 176#64) 400 ∗
        ptsToUninit (ab 0 + 576#64) 136 ∗
        ptsToUninit (ab 0 + 720#64) 136) -∗
       post [.i64 rv])) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      mlkemKeccak2_136_1fIR ab post 6
      [.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)),
       .i64 (BitVec.ofNat 64 (136 * (msg0.length / 136))),
       .i64 31#64, .i64 (pl.atomAddr keccakRcAtom.id),
       .i64 (BitVec.ofNat 64 outLen), .i64 out0, .i64 (BitVec.ofNat 64 outLen), .i64 out1] tailPost := by
  set q := msg0.length / 136
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  set remLen := msg0.length % 136
  set rem1 := msg1.drop (136 * q)
  have hdiv1 := Nat.div_add_mod msg1.length 136
  have hle1 : q * 136 ≤ msg1.length := by omega
  have hrem1_len : rem1.length = remLen := by simp [rem1, remLen]; omega
  have hrem1_lt : rem1.length < 136 := by rw [hrem1_len]; exact Nat.mod_lt _ (by decide)
  have hmc1_dst : (ab 0 + 720#64).toNat + remLen ≤ 2 ^ 64 := by omega
  have hmc1_src : (p1 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p1) (len := msg1.length) (q := q) hle1 hp1_bnd
    have hsub : msg1.length - q * 136 = remLen := by omega
    rwa [hsub] at this
  iStart as [#hmc #hsqz #hrc hd2 hm1 ho0 ho1 hst hscr hpad0 hpad1 hcont]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [← List.take_append_drop 12 GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6.ops]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_1fDecomp.mlkemKeccak2_136_1f_ir_6, List.take,
    List.cons_append, List.nil_append]
  wp_steps
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 720#64) (rateBytes := 136)
    (remLen := remLen) (by omega) (by decide))) with [hpad1] as [hpad1_pre hpad1_tail]
  have hsp_msg1 := ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg1
  iDestruct (Entails.of_eq hsp_msg1) with [hm1] as [hm1_pre hm1_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq1) (dstBs := List.replicate remLen 0#8) (srcBs := rem1)
    (n := remLen) (stackNeed := 0) (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy))
    with [#hmc] as #hmc1
  wp_call (memcpyFullCallSpec dq1 (List.replicate remLen 0#8) rem1 remLen 0)
  iSplitL [hpad1_pre hm1_rem]
  · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simp, hrem1_len, rfl, hmc1_dst, hmc1_src⟩
    iFrame
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %_mc1 [%hmc1_ret hpad1_msg hm1_rem]
  iDestruct (Entails.of_eq hsp_msg1.symm) with [hm1_pre hm1_rem] as hm1
  have hsp1_strb := pad_pre_strb (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
  iterate 4 wp_step
  have hm1_strb := pad_after_strb_merge (ab 0 + 720#64) (rateBytes := 136) 0x1f#8 rem1 hrem1_lt (by decide)
  rw [hrem1_len] at hm1_strb
  simp only [AtomSep.atomAddr_add_off_add] at hm1_strb
  iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
  have hsp1_last := pad0_split_last (ab 0 + 720#64) (rateBytes := 136) (by decide) 0x1f#8 rem1 hrem1_lt (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_last
  iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_135 hpad1_last]
  have hrem1_eq : rem1 = msg1.drop ((msg1.length / 136) * 136) := by simp [rem1, hq_eq, Nat.mul_comm]
  rw [hmc1_ret, hrem1_eq]
  iApply (keccak136_1f_b6_xor_state (rcBase := pl.atomAddr keccakRcAtom.id)
    (outLen1 := BitVec.ofNat 64 outLen) (out0 := out0)
    (outLen0 := BitVec.ofNat 64 outLen) (out1 := out1) (desc := desc) (p1 := p1)
    (remLen := remLen) (q := q)
    (s0 := keccakAbsorbPrefix 17 msg0 q) (s1 := keccakAbsorbPrefix 17 msg1 q)
    (msg0 := msg0) (msg1 := msg1))
  iSplitL [hst]; · iExact hst
  iSplitL [hscr]; · iExact hscr
  iSplitL [hpad0]; · iExact hpad0
  iSplitL [hpad1_135]; · iExact hpad1_135
  iSplitL [hpad1_last]; · iExact hpad1_last
  iIntros [hslots hu400 hu576 hu720]
  iApply (wpBlock_keccak24_of_check spec136_1f_L2 spec136_1f_L2_check
    (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 q) (keccakLastBlock 136 0x1f#8 msg0))
    (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 q) (keccakLastBlock 136 0x1f#8 msg1))
    [.i64 (BitVec.ofNat 64 outLen), .i64 out0, .i64 (BitVec.ofNat 64 outLen), .i64 out1])
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  iApply (keccak136_1f_b8_squeeze hout)
  iSplitL []; · iExact hsqz
  iSplitL [hslots]; · iExact hslots
  iSplitL [hu400]; · iExact hu400
  iSplitL [ho0]; · iExact ho0
  iSplitL [ho1]; · iExact ho1
  iIntros rv [hu128 hu48 hu400 ho0 ho1]
  have habs0 :
      keccakF1600 (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 q) (keccakLastBlock 136 0x1f#8 msg0)) =
      keccakAbsorb 17 0x1f#8 msg0 :=
    (keccakAbsorb_eq_final (rateLanes := 17) (by decide) 0x1f#8 msg0).symm
  have habs1 :
      keccakF1600 (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 q) (keccakLastBlock 136 0x1f#8 msg1)) =
      keccakAbsorb 17 0x1f#8 msg1 := by
    rw [← hq_eq]
    exact (keccakAbsorb_eq_final (rateLanes := 17) (by decide) 0x1f#8 msg1).symm
  rw [habs0, habs1, extract_shake256_eq hout msg0, extract_shake256_eq hout msg1]
  iApply hcont; iFrame

/-! ## 3. Main V2 Proof & Exported AAPCS64 `AbiCallOk` Contracts -/

private def Keccak136_1fCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_136_1fAtom pl ∗
  CodeAtomLoaded loadBlock136Atom pl ∗
  CodeAtomLoaded squeeze2_136Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak136_1fCtx (pl : LinkPlacement) :
    SepPersistent (Keccak136_1fCtx pl) := by
  unfold Keccak136_1fCtx; infer_instance

private def keccak2_136_1fCallSpec (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec where
  sig := CallSig.c 5 1 1136
  pre := fun args =>
    let desc := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let len0 := (args.getD 2 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    let len1 := (args.getD 4 (.gpr 0#64)).as64
    ⌜(outLen = 32 ∨ outLen = 128) ∧
      len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsToUninit out0 outLen ∗
    ptsToUninit out1 outLen
  post := fun args _ =>
    let desc := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full (shake256List outLen msg0) ∗
    ptsTo out1 .full (shake256List outLen msg1)

private theorem keccak2_136_1f_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit
      (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
      (Keccak136_1fCtx pl) mlkemKeccak2_136_1fIR
      (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  have hg5 : AtomSep.ABI.V2.RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  simp only [VDec.V2.ArgsMatchSig, keccak2_136_1fCallSpec, CallSig.c, hg5] at hargs
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
  · exact False.elim hargs
  · exact False.elim hargs.2
  · exact False.elim hargs.2.2
  · exact False.elim hargs.2.2.2
  · exact False.elim hargs.2.2.2.2
  · cases a0 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.1 | i64 desc =>
    cases a1 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.1 | i64 out0 =>
    cases a2 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.2.1 | i64 outLen0 =>
    cases a3 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.2.2.1 | i64 out1 =>
    cases a4 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.2.2.2.1 | i64 outLen1 =>
    have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := by
      have h := hbounds 0 864 rfl
      have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [keccak2_136_1fCallSpec, VDec.V2.abiValsOfVals,
      List.getD_eq_getElem?_getD, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit, mlkemKeccak2_136_1fIR]
    iStart as [#hctx hpre halloc]
    unfold Keccak136_1fCtx
    iDestruct hctx as [#hcode #hlb #hsqz #hmc #hrc]
    iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]
    iDestruct halloc as [h864 _hemp]
    rcases hp with ⟨hout, rfl, rfl, hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
    iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
      with [hdesc] as [hd0 hd1 hd2 hd3]
    iDestruct (Entails.of_eq (split_uninit_864 (ab 0))) with [h864] as
      [hu128 hu48 hu400 hupad0 hupad0_8 hupad1 hupad1_8]
    iApply (uninit176_elim_scratch11 (ab 0))
    iSplitL [hu128]; · iExact hu128
    iSplitL [hu48]; · iExact hu48
    iIntros hscr
    have hb5_to_end :
        (ptsTo desc dqDesc (leBytes64 p0) ∗
         ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg0.length)) ∗
         ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
         ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
         ptsTo p0 dq0 msg0 ∗
         ptsTo p1 dq1 msg1 ∗
         ptsToUninit out0 outLen ∗
         ptsToUninit out1 outLen ∗
         ptsTo (ab 0 + 176#64) .full
           (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
             (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
         scratchSlots11 (ab 0) ∗
         ptsToUninit (ab 0 + 576#64) 136 ∗
         ptsToUninit (ab 0 + 712#64) 8 ∗
         ptsToUninit (ab 0 + 720#64) 136 ∗
         ptsToUninit (ab 0 + 856#64) 8 ∗
         CodeAtomLoaded memcpyAtom pl ∗
         CodeAtomLoaded squeeze2_136Atom pl ∗
         RODataAtomLoaded keccakRcAtom pl) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints 96 .sysv)
          mlkemKeccak2_136_1fIR ab
          (fun _ =>
            (ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
             ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
             ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1)) ∗
            ptsToUninit (ab 0) 864 ∗ emp)
          5 [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc,
             .i64 (BitVec.ofNat 64 msg0.length), .i64 (pl.atomAddr keccakRcAtom.id),
             .i64 (BitVec.ofNat 64 outLen), .i64 out0, .i64 (BitVec.ofNat 64 outLen), .i64 out1]
          (fun _ =>
            ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
            ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
            ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1)) := by
      iStart as [hd0 hd1 hd2 hd3 hm0 hm1 ho0 ho1 hst hscr hupad0 hupad0_8 hupad1 hupad1_8 #hmc #hsqz #hrc]
      iApply (keccak136_1f_b5_pad (dqDesc := dqDesc) (dq0 := dq0) hpl hlen_eq hlt32 hp0_bnd hpad0_bnd)
      iSplitL []; · iExact hmc
      iSplitL [hd0]; · iExact hd0
      iSplitL [hd3]; · iExact hd3
      iSplitL [hm0]; · iExact hm0
      iSplitL [hupad0]; · iExact hupad0
      iSplitL [hupad1]; · iExact hupad1
      iIntros [hd0 hd3 hm0 hpad0 hpad1]
      iApply (keccak136_1f_b6_to_end (dqDesc := dqDesc) (dq1 := dq1) hpl hout hlen_eq hlt32 hp1_bnd hpad1_bnd)
      iSplitL []; · iExact hmc
      iSplitL []; · iExact hsqz
      iSplitL []; · iExact hrc
      iSplitL [hd2]; · iExact hd2
      iSplitL [hm1]; · iExact hm1
      iSplitL [ho0]; · iExact ho0
      iSplitL [ho1]; · iExact ho1
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iSplitL [hpad0]; · iExact hpad0
      iSplitL [hpad1]; · iExact hpad1
      iIntros _rv [hd2 hm1 ho0 ho1 hu128 hu48 hu400 hu576 hu720]
      iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
        with [hu128 hu48 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
      iFrame
    iApply (keccak136_1f_b0_zero (dqDesc := dqDesc) hlt32)
    iSplitL [hd1]; · iExact hd1
    iSplitL [hu400]; · iExact hu400
    iIntros [hd1 hst]
    by_cases hlt136 : msg0.length < 136
    · simp only [hlt136, ↓reduceIte]
      have hdiv_z : msg0.length / 136 = 0 := Nat.div_eq_of_lt hlt136
      rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [hdiv_z, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
      iApply (hb5_to_end); iFrame
    · simp only [hlt136, ↓reduceIte]
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
      iApply (keccak136_1f_block_loop (dqDesc := dqDesc) (dq0 := dq0) (dq1 := dq1) hlen_eq hlt32 hp0_bnd hp1_bnd (by omega))
      iSplitL []; · iExact hlb
      iSplitL []; · iExact hrc
      iSplitL [hdesc]; · iExact hdesc
      iSplitL [hm0]; · iExact hm0
      iSplitL [hm1]; · iExact hm1
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iIntros [hdesc hm0 hm1 hst hscr]
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
        with [hdesc] as [hd0 hd1 hd2 hd3]
      iApply (hb5_to_end); iFrame
  · exact False.elim hargs.2.2.2.2.2

private theorem keccak2_136_1f_core {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Keccak136_1fCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_1fAtom) (m := mlkemKeccak2_136_1fMachCFG)
    (pl := pl) [0xb4, 0x46c, 0x4bc, 0x91c] (by
      intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl
      · exact hpl.ven_k88_1f_load
      · exact hpl.ven_k88_1f_mc0
      · exact hpl.ven_k88_1f_mc1
      · exact hpl.ven_k88_1f_sqz) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := Keccak136_1fCtx pl)
    keccak2_136_1fAtom mlkemKeccak2_136_1fMachCFG mlkemKeccak2_136_1fHints mlkemKeccak2_136_1fIR
    (keccak2_136_1fCallSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) 96
    (by unfold Keccak136_1fCtx; iStart as [hc _ _ _ _]; iExact hc)
    hven mlkemKeccak2_136_1f_decompiled
    (keccak2_136_1f_v2_ok hpl onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_1fCallSpec, CallSig.c, mlkemKeccak2_136_1fHints])
    (hchkShape := keccak136_1f_chkShape)
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn
  · intro rb
    dsimp only [keccak2_136_1fSpec, keccak2_136_1fCallSpec, CallSig.readArgs, CallSig.c]
    have hg5 : AtomSep.ABI.V2.RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg5]
    dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
    exact Entails.rfl
  · intro rb rb' _
    dsimp only [keccak2_136_1fSpec, keccak2_136_1fCallSpec,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
    have hg5 : AtomSep.ABI.V2.RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg5]
    dsimp only [List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
    exact Entails.rfl

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by unfold KeccakNeonLoadedCtx Keccak136_1fCtx; iStart as [h1 h2 _ h3 _ h4 h5]; iFrame)
    (keccak2_136_1f_core hpl onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  single_of_dual_136_1f (keccak2_136_1f_atom_ok hpl onExit outLen dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1f
