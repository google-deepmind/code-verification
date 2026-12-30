/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` Simple Arms (ProofLib V5) (`StatesRecvVDecArmsSimple`)

Proves `AbiCallOk` for `KeysUnsampled` (`arm_keysUnsampled_ok`) and
`HeaderReceived` (`arm_headerReceived_ok`) via ProofLib V5
(`GeneratedLean.VDec.SpqrV5StatesRecvDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId V4Fn Val wpBlockTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (arm64V4Arch)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch States Message MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn MessageOwn PolyDecoderOwn
  SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderReceivedOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvEnvCtx statesRecvL2 ByteVecTail
  hab_4096_bnd hab_ab_bnd regsOfGprList
  spqrByteVecOwn_unpack spqrByteVecOwn_pack byteVecTail_zero byteVecTail_reclaim
  cap_eq_zero_of_bv statesRecvResultOwn_err_epochOutOfRange
  epilogueStateBytes epilogueStateBytes_length epilogue_174_finish_ok
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64 ptsToCells ptsTo_split_cells_full
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split wp_reloc_open
  pull_pure_mid bupd_elim_left sepExists_left open_byteVec
  vecReady vecReady_zero vecReady_nz byteVec_bupd_ready
  wpOps_call_freeBlockNoRefund wpTerm_tailCall_freeBlockNoRefund_bupd
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args wpOps_call_v5_1_args wpTerm_tailCall_v5_void_args
  bupd_wpOps_store_erased bupd_apply_before_store
  epilogue174Args epilogue174PreFlex epilogue174Pre
  pack_epilogue_result_none epilogueSliceBytes
  epilogueStateBytes_take64_direct epilogueStateBytes_take488_off
  ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  reclaim_ab_probe_432 reclaim_self_unified reclaim_self_after_drop
)

/-! ## 1. Arm 0: `KeysUnsampled` -/

local macro "prep_epilogue464 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident "," b880:ident "," hb880:ident : tactic =>
  `(tactic| (
    prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_materialize ($ab 0 + 464#64); intro $b432 $hb432
    prog_materialize ($ab 0 + 480#64); intro $b448 $hb448
    prog_materialize ($ab 0 + 512#64); intro $b480 $hb480
    prog_materialize ($ab 0 + 528#64); intro $b496 $hb496
    prog_materialize ($ab 0 + 912#64); intro $b880 $hb880
    sep_rw [StatesRecvVDecBase.ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) $b480 $hb480]))

set_option maxHeartbeats 800000 in
theorem arm_keysUnsampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysUnsampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysUnsampled s))
        (statesRecvSlotsNeed deps contracts (.keysUnsampled s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  refine pull_pure_mid fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  have hab_bnd := hab_4096_bnd hab
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine sepExists_elim fun tail864 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail864.length = 864⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨_, htail864⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 8#64).toNat + 56 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (selfPtr + 8#64) .full s.uc.auth.rootKey ∗ _) ?_
  refine open_byteVec fun rkCap rkPtr hrk_bnd hrk_le hrk_cap hrk_nn hrk_buf => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (selfPtr + 8#64 + 24#64) .full s.uc.auth.macKey ∗ _) ?_
  refine open_byteVec fun mkCap mkPtr hmk_bnd hmk_le hmk_cap hmk_nn hmk_buf => ?_
  have _hjt_len := StatesRecvVDecBase.statesRecvJtAtom_bytes_len
  refine Entails.trans
    (by sep_rw [LibsignalBinary.Proofs.Spqr.RelocOwn.ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
        exact Entails.rfl) ?_
  prog_enter
  prog_steps
  have hsym0 : arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 0 =
      pl.atomAddr statesRecvJtAtom.id := rfl
  have hsym1 : arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 1 =
      pl.atomAddr statesRecvAtom.id := rfl
  have hsh0 : (0#64 : BitVec 64) <<< 1 = 0#64 := by decide
  have hjt0 : (statesRecvJtAtom.bytes.drop 0).take 2 = [0x00#8, 0x00#8] := by decide +kernel
  sep_rw [StatesRecvVDecHelpers3.ptsTo_discarded_subslice
    (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes 0 2 (by omega) (by omega)]
  simp only [hsym0, hsym1, hsh0, hjt0]
  prog_steps 2
  have hdec0 : ProofLib.V4.Val.decodeLE .w16
      (List.take ProofLib.V4.MemW.w16.bytes (List.drop 0 [0x00#8, 0x00#8])) =
      .int .w16 0#16 := by decide +kernel
  have hassert0 :
      ProofLib.V4.evalCorePureOp
        (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
        (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.cmp .eq .w64)
        [ProofLib.V4.evalCorePureOp
            (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
            (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.bin .add .w64)
            [.int .w64 (pl.atomAddr statesRecvAtom.id + 136#64),
              ProofLib.V4.evalCorePureOp
                (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
                (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.bin .shl .w64)
                [ProofLib.V4.evalCorePureOp
                    (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
                    (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.zext .w16 .w64)
                    [.int .w16 0#16],
                  .int .w64 2#64]],
          .int .w64 (pl.atomAddr statesRecvAtom.id + 136#64)] = .bool true := by
    simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp,
      ProofLib.V4.Val.asInt, ProofLib.V4.argAt]
  simp only [hdec0, hsym1, hassert0]
  prog_steps
  prog_alloca_split (ab 0 + 8#64) into [448, 8, 3632]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]
  split
  · rename_i hle
    -- `msg.epoch ≤ s.uc.epoch`: `blk 68 → 174`
    have hrecv : States.recv K (.keysUnsampled s) msg =
        .ok { key := none, state := .keysUnsampled s } := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt
        simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
    rw [hrecv]
    have hmk16 :
        (ptsToU64 (selfPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
          ptsToU64 (selfPtr + 8#64 + 24#64 + 16#64) .full
            (BitVec.ofNat 64 s.uc.auth.macKey.length)) =
          ptsTo (selfPtr + 0x28#64) .full
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact StatesRecvVDecBase.ptsTo_join_u64 selfPtr mkPtr (by decide) (by simp)
    sep_rw [hmk16]
    prog_enter
    prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8]
    prog_alloca_split (ab 0 + 464#64) into [464, 3168]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
    prog_materialize (ab 0 + 432#64)
    intro b400 hb400
    prog_materialize (ab 0 + 440#64)
    intro b408 hb408
    prog_materialize (ab 0 + 448#64)
    intro b416 hb416
    sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 432#64) b400 hb400,
      ptsTo_bytes8_eq_u64 (ab 0 + 440#64) b408 hb408,
      ptsTo_bytes8_eq_u64 (ab 0 + 448#64) b416 hb416]
    prog_steps_block
    rename_i u0 hu0 u1 hu1 u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6 u7 hu7 u8 hu8 u9 hu9
      u10 hu10 u11 hu11 u12 hu12 u13 hu13 u14 hu14 u15 hu15 u16 hu16 u17 hu17
      u18 hu18 u19 hu19 u20 hu20 u21 hu21
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_64 hu0
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu1; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu2
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu3; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu4
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu5; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu6
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu7; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu8
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu9; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu10
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu11; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu12
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu13; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu14
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu15; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu16
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu17; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu18
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu19; obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu20
    obtain ⟨_, rfl⟩ := StatesRecvVDecHelpers3.val_eq_128 hu21
    have hmk16_dec :
        Val.decodeLE .w128
          (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) =
        .v128 (word128OfBytesLE
          (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0) := by
      have h0 := StatesRecvVDecHelpers3.val_decodeLE_w128_slice
        (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0 (by simp)
      simpa [List.take_of_length_le] using h0
    rw [hmk16_dec]
    sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) [0x00#8, 0x00#8]]
    let Hku : SepProp :=
      ptsTo rkPtr .full s.uc.auth.rootKey ∗
      ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length ∗
      ptsTo mkPtr .full s.uc.auth.macKey ∗
      ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length
    let selfFrame : SepProp :=
      ptsToU64 selfPtr .full 2#64 ∗
      ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (selfPtr + 8#64 + 8#64) .full rkPtr ∗
      ptsToU64 (selfPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 8#64 + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo (selfPtr + 0x28#64) .full
        (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) ∗
      ptsToU64 (selfPtr + 8#64 + 48#64) .full s.uc.epoch ∗
      ptsTo (selfPtr + 64#64) .full tail864
    have hself_reclaim : selfFrame ⊢ |==> ptsToUninit selfPtr 928 := by
      dsimp only [selfFrame]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_alloca_reclaim
    refine Entails.trans ?_
      (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
        _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b400 0) (word64OfBytesLE b408 0) (word64OfBytesLE b416 0)
        rkPtr (word64OfBytesLE b480 0)
        b432 b448 b496 b880
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
        (ptsToUninit (ab 0 + 928#64) 3168) selfFrame
        (.keysUnsampled s) (.ok { key := none, state := .keysUnsampled s })
        Hku (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
        (Nat.sub_le _ _) (Nat.sub_le _ _)
        (reclaim_ab_probe_432 ab) (bupd_intro _) hself_reclaim ?_)
    · simp only [Hku, selfFrame, BitVec.add_assoc, BitVec.reduceAdd]
      sep_cancel
    · refine pack_epilogue_result_none m.Block outPtr 2#64 56 (.keysUnsampled s) _
        (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkPtr ++
          leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
          leBytes64 (BitVec.ofNat 64 mkCap) ++
          leBytes128 (word128OfBytesLE
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0) ++
          leBytes64 s.uc.epoch)
        b432 Hku _ hout_bnd (epilogueStateBytes_length hb448 hb496 hb880) (by omega)
        (by simp) hb432
        (by simpa only [BitVec.reduceZeroExtend] using epilogueStateBytes_take64_direct)
        fun tail htail => ?_
      dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Hku]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
      have h64 : BitVec.ofNat 64 (8 + 56) = 64#64 := by decide
      rw [h64]
      have hmk_le128 : leBytes128 (word128OfBytesLE
          (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0) =
          leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
          List.take_of_length_le (by simp)]
      rw [hmk_le128]
      simp only [List.append_assoc]
      repeat rw [AtomSep.ptsTo_append (by simp)]
      simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      have hrk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
        hrk_le hrk_cap hrk_nn hrk_buf
      have hmk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap
        s.uc.auth.macKey
        (by
          rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
          exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
        hmk_le hmk_cap hmk_nn hmk_buf
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrk_pack hmk_pack
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))
          (sepConj_mono_left _ (pure_sepConj_intro_left
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) Entails.rfl)))))
      sep_rw [hrk_pack, hmk_pack]; sep_cancel
  · rename_i hle
    -- `s.uc.epoch < msg.epoch`: `blk 2 → 3/4 → 5/tailCall 902`
    have hrecv : States.recv K (.keysUnsampled s) msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_left_iff.mpr fun hngt => by
        simp only [BitVec.lt_def] at hngt
        simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
    rw [hrecv]
    prog_enter
    prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
    prog_materialize (outPtr + 9#64)
    intro pad7 hpad7
    prog_materialize (outPtr + 24#64)
    intro pad8 hpad8
    prog_materialize (outPtr + 32#64)
    intro tail928 htail928
    sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) [0x00#8, 0x00#8]]
    refine Entails.trans (by sep_perm) (bupd_elim_left (byteVec_bupd_ready m (ptr := rkPtr) hrk_le hrk_cap) ?_)
    refine Entails.trans (by sep_perm) (bupd_elim_left (byteVec_bupd_ready m (ptr := mkPtr) hmk_le hmk_cap) ?_)
    have hab_recl :
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 448 ∗
          ptsToU64 (ab 0 + 456#64) .full rkPtr ∗ ptsToUninit (ab 0 + 464#64) 3632) ⊢
          |==> ptsToUninit (ab 0) 4096 := by
      prog_alloca_reclaim
    prog_steps
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
      StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]
    have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
      pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
    dsimp only [vecNoneNicheWord] at herr_pack
    have hpts8 : ptsTo (outPtr + 8#64) .full [4#8] = ptsToU8 (outPtr + 8#64) .full 4#8 := rfl
    rw [hpts8]
    sep_rw [herr_pack]
    let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
        (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
      .error (.err (.epochOutOfRange msg.epoch))
    let selfFrame : SepProp :=
      ptsToU64 selfPtr .full 2#64 ∗
      ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (selfPtr + 16#64) .full rkPtr ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 32#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (selfPtr + 40#64) .full mkPtr ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 56#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 64#64) .full tail864
    have hself_recl : selfFrame ⊢ |==> ptsToUninit selfPtr 928 := by
      dsimp only [selfFrame]; prog_alloca_reclaim
    have hblk4 :
        StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
          (.keysUnsampled s) resErr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail 4 [.int .w64 mkPtr, .int .w64 (BitVec.ofNat 64 mkCap)]
          (StatesRecvResultOwn (F := F) m.Block outPtr .full resErr ∗
            selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
            vecReady m mkCap mkPtr ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
            ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 448 ∗
            ptsToU64 (ab 0 + 456#64) .full rkPtr ∗ ptsToUninit (ab 0 + 464#64) 3632) := by
      dsimp only [StatesRecvReaches]
      prog_enter; prog_steps
      split
      · rename_i hmk0
        have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
        subst hz; rw [vecReady_zero m mkPtr]
        prog_enter; prog_steps
        dsimp only [statesRecvIrPost, ProofLib.V4.envGetList]
        refine Entails.trans (by sep_perm) (bupd_elim_left hab_recl ?_)
        refine Entails.trans (by sep_perm) (bupd_elim_left hself_recl ?_)
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_right _
          (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        sep_cancel
      · rename_i hmk0
        have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
        rw [vecReady_nz m mkPtr hnz]
        prog_enter; prog_steps
        apply wpTerm_tailCall_freeBlockNoRefund_bupd hab mkPtr mkCap physAvail slotsAvail hmk_nn
        · rfl
        · exact hab_recl
        · sep_frame; exact Entails.rfl
        · dsimp only [statesRecvTailPost]
          refine Entails.trans (by sep_perm) (bupd_elim_left hself_recl ?_)
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ physAvail)
          refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
          refine Entails.trans ?_
            (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl)
          sep_cancel
    split
    · rename_i hrk0
      have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
      subst hz; rw [vecReady_zero m rkPtr]
      refine Entails.trans ?_ hblk4
      dsimp only [selfFrame]; sep_cancel
    · rename_i hrk0
      have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
      rw [vecReady_nz m rkPtr hnz]
      prog_enter; prog_steps
      apply wpOps_call_freeBlockNoRefund rkPtr rkCap physAvail slotsAvail hrk_nn
      · rfl
      · sep_frame; exact Entails.rfl
      · prog_steps_block
        refine Entails.trans ?_ hblk4
        dsimp only [selfFrame]; sep_cancel

/-! ## 2. Arm 6: `HeaderReceived` -/

private theorem join_hdr80_dec (p : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64) (decBs : List (BitVec 8))
    (hdec : decBs.length = 400) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4 ∗
      ptsToU64 (p + 40#64) .full w5 ∗ ptsToU64 (p + 48#64) .full w6 ∗
      ptsToU64 (p + 56#64) .full w7 ∗ ptsToU64 (p + 64#64) .full w8 ∗
      ptsToU64 (p + 72#64) .full w9 ∗ ptsTo (p + 80#64) .full decBs) =
      ptsTo p .full
        (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
          (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
          (leBytes64 w8 ++ (leBytes64 w9 ++ decBs)))))))))) := by
  repeat rw [StatesRecvVDecBase.ptsTo_join_u64 p _ (by decide) (by simp [hdec])]
  rw [show ptsToU64 p .full w0 = ptsToU64 (p + 0#64) .full w0 by rw [BitVec.add_zero],
      StatesRecvVDecBase.ptsTo_join_u64 p w0 (by decide) (by simp [hdec]), BitVec.add_zero]

private abbrev bs480Widths : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8]

private theorem split_bs480_cells (base : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 480) :
    ptsTo base .full bs = ptsToCells base .full bs 0 bs480Widths :=
  ptsTo_split_cells_full base .full bs bs480Widths (by decide) (by rw [h]; decide) (by decide)

set_option maxHeartbeats 800000 in
theorem arm_headerReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.headerReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerReceived s))
        (statesRecvSlotsNeed deps contracts (.headerReceived s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  refine pull_pure_mid fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  have hab_bnd := hab_4096_bnd hab
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine sepExists_elim fun tail440 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail440.length = 440⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨_, htail440⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 8#64).toNat + 80 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (selfPtr + 8#64) .full s.uc.auth.rootKey ∗ _) ?_
  refine open_byteVec fun rkCap rkPtr hrk_bnd hrk_le hrk_cap hrk_nn hrk_buf => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (selfPtr + 8#64 + 24#64) .full s.uc.auth.macKey ∗ _) ?_
  refine open_byteVec fun mkCap mkPtr hmk_bnd hmk_le hmk_cap hmk_nn hmk_buf => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (selfPtr + 8#64 + 0x30#64) .full s.uc.hdr ∗ _) ?_
  refine open_byteVec fun hdrCap hdrPtr hhdr_bnd hhdr_le hhdr_cap hhdr_nn hhdr_buf => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗ _) ?_
  refine wp_reloc_open (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
    fun decBs Hdec hdec_len hdec_rec => ?_
  let bs480Raw :=
    leBytes64 (BitVec.ofNat 64 rkCap) ++ (leBytes64 rkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
    (leBytes64 (BitVec.ofNat 64 mkCap) ++ (leBytes64 mkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) ++
    (leBytes64 (BitVec.ofNat 64 hdrCap) ++ (leBytes64 hdrPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.hdr.length) ++ (leBytes64 s.uc.epoch ++ decBs)))))))))
  obtain ⟨bs480, hbs480_def⟩ : ∃ b : List (BitVec 8), b = bs480Raw := ⟨_, rfl⟩
  have hbs480_len : bs480.length = 480 := by simp [hbs480_def, bs480Raw, hdec_len]
  have hjoin_any : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
        ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (p + 32#64) .full mkPtr ∗
        ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
        ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (p + 56#64) .full hdrPtr ∗
        ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
        ptsToU64 (p + 72#64) .full s.uc.epoch ∗
        ptsTo (p + 80#64) .full decBs) = ptsTo p .full bs480 := fun p => by
    rw [hbs480_def]; exact join_hdr80_dec p _ _ _ _ _ _ _ _ _ _ decBs hdec_len
  have hjoin_self := hjoin_any (selfPtr + 8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin_self
  simp only [BitVec.add_assoc]
  sep_rw [hjoin_self]
  have _hjt_len := StatesRecvVDecBase.statesRecvJtAtom_bytes_len
  refine Entails.trans
    (by sep_rw [LibsignalBinary.Proofs.Spqr.RelocOwn.ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
        exact Entails.rfl) ?_
  prog_enter
  prog_steps
  have hsym0 : arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 0 =
      pl.atomAddr statesRecvJtAtom.id := rfl
  have hsym1 : arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 1 =
      pl.atomAddr statesRecvAtom.id := rfl
  have hsh6 : (6#64 : BitVec 64) <<< 1 = 12#64 := by decide
  have hjt6 : (statesRecvJtAtom.bytes.drop 12).take 2 = [0x7b#8, 0x01#8] := by decide +kernel
  sep_rw [StatesRecvVDecHelpers3.ptsTo_discarded_subslice
    (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes 12 2 (by omega) (by omega)]
  simp only [hsym0, hsym1, hsh6, hjt6]
  prog_steps
  have hdec6 : ProofLib.V4.Val.decodeLE .w16
      (List.take ProofLib.V4.MemW.w16.bytes (List.drop 0 [0x7b#8, 0x01#8])) =
      .int .w16 0x017b#16 := by decide +kernel
  have hassert6 :
      ProofLib.V4.evalCorePureOp
        (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
        (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.cmp .eq .w64)
        [ProofLib.V4.evalCorePureOp
            (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
            (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.bin .add .w64)
            [.int .w64 (pl.atomAddr statesRecvAtom.id + 136#64),
              ProofLib.V4.evalCorePureOp
                (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
                (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.bin .shl .w64)
                [ProofLib.V4.evalCorePureOp
                    (arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)) ab
                    (arm64V4Arch.tlsBase { tlsBase := 0#64 }) (.zext .w16 .w64)
                    [.int .w16 0x017b#16],
                  .int .w64 2#64]],
          .int .w64 (pl.atomAddr statesRecvAtom.id + 1652#64)] = .bool true := by
    simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp,
      ProofLib.V4.Val.asInt, ProofLib.V4.argAt, BitVec.add_assoc]
    decide
  simp only [hdec6, hsym1, hassert6]
  prog_steps
  -- `blk 51`: `memcpy(ab 0 + 1808, selfPtr + 8, 480)`, then compare `msg.epoch ≤ s.uc.epoch`
  prog_alloca_split (ab 0 + 8#64) into [432, 8, 1360, 480, 1808]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  apply wpOps_call_v5_1_args (nArgs := 3) (abi := memcpyUninitSpec .full bs480)
    (xs := [ab 0 + 1808#64, selfPtr + 8#64, 480#64])
    (Q := ptsToUninit (ab 0 + 1808#64) 480 ∗ ptsTo (selfPtr + 8#64) .full bs480)
  · exact ⟨.full, bs480, rfl⟩
  · rfl
  · rfl
  · dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_intro_left
      ⟨hbs480_len,
       hab_ab_bnd hab 1808 480 (by omega),
       add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 480) (by omega)⟩
      Entails.rfl
  · sep_frame; exact Entails.rfl
  · intro _rvMc
    dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜_rvMc = ab 0 + 1808#64⌝ ∗ _)
      (pure_sepConj_elim_left fun _ => ?_)
    have hep_eq : word64OfBytesLE bs480 72 = s.uc.epoch := by
      rw [← StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bs480 72]
      have htk : AtomSep.Pure.readSlice bs480 72 8 = leBytes64 s.uc.epoch := by
        rw [hbs480_def]; dsimp only [bs480Raw, AtomSep.Pure.readSlice]
        exact List.take_left' (AtomSep.Pure.leBytes64_length _)
      rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
    have hcells := split_bs480_cells (ab 0 + 1808#64) bs480 hbs480_len
    simp only [ptsToCells, bs480Widths, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hcells
    sep_rw [hcells]
    prog_steps
    simp only [hep_eq, ProofLib.V4.Tactics.val_encodeLE_w64,
      StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]
    split
    · rename_i hle
      -- `msg.epoch ≤ s.uc.epoch`: `blk 69 → 70 → 174`
      have hrecv : States.recv K (.headerReceived s) msg =
          .ok { key := none, state := .headerReceived s } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
        exact ite_eq_right_iff.mpr fun hgt => by
          simp only [BitVec.lt_def] at hgt
          simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
      rw [hrecv]
      prog_enter
      prog_alloca_split (ab 0 + 8#64) into [424, 8]
      prog_alloca_split (ab 0 + 448#64) into [8, 8, 464, 880]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
      prog_steps_block
      prog_enter
      prog_steps_block
      rename_i u69 hu69
      obtain ⟨u69, rfl⟩ := StatesRecvVDecHelpers3.val_eq_64 hu69
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 12#64) [0x7b#8, 0x01#8]]
      rw [hep_eq] at hcells
      sep_rw [hcells.symm]
      let Hhr : SepProp :=
        Hdec ∗ ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
        ptsTo mkPtr .full s.uc.auth.macKey ∗
        ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
        ptsTo rkPtr .full s.uc.auth.rootKey ∗
        ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length
      let abHi : SepProp :=
        ptsToUninit (ab 0 + 928#64) 880 ∗ ptsTo (ab 0 + 1808#64) .full bs480 ∗
        ptsToUninit (ab 0 + 2288#64) 1808
      have habHi_recl : abHi ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
        dsimp only [abHi]
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := ab 0 + 1808#64) hbs480_len) ?_)
        prog_alloca_reclaim
      let selfFrame : SepProp :=
        ptsToU64 selfPtr .full 8#64 ∗ ptsTo (selfPtr + 8#64) .full bs480 ∗
        ptsTo (selfPtr + 488#64) .full tail440
      have hself_recl : selfFrame ⊢ |==> ptsToUninit selfPtr 928 := by
        dsimp only [selfFrame]
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := selfPtr + 8#64) hbs480_len) ?_)
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := selfPtr + 488#64) htail440) ?_)
        prog_alloca_reclaim
      refine Entails.trans ?_
        (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
          u69 (word64OfBytesLE bs480 16) 8#64 (word64OfBytesLE bs480 0)
          (word64OfBytesLE bs480 24) (word64OfBytesLE bs480 48)
          (word64OfBytesLE bs480 96) (word64OfBytesLE bs480 120)
          (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472) 18446744073709551615#64
          (word128OfBytesLE bs480 32) (word128OfBytesLE bs480 56) (word128OfBytesLE bs480 80)
          (word128OfBytesLE bs480 104) (word128OfBytesLE bs480 128) (word128OfBytesLE bs480 144)
          (word128OfBytesLE bs480 160) (word128OfBytesLE bs480 176) (word128OfBytesLE bs480 192)
          (word128OfBytesLE bs480 208) (word128OfBytesLE bs480 224) (word128OfBytesLE bs480 240)
          (word128OfBytesLE bs480 256) (word128OfBytesLE bs480 272) (word128OfBytesLE bs480 288)
          (word128OfBytesLE bs480 304) (word128OfBytesLE bs480 320) (word128OfBytesLE bs480 336)
          (word128OfBytesLE bs480 352) (word128OfBytesLE bs480 368) (word128OfBytesLE bs480 384)
          (word128OfBytesLE bs480 400) (word128OfBytesLE bs480 416) (word128OfBytesLE bs480 432)
          (word64OfBytesLE bs480 456) s.uc.epoch
          (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8)
          (word64OfBytesLE b480 0)
          b432 b448 b496 b880
          (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
          abHi selfFrame
          (.headerReceived s) (.ok { key := none, state := .headerReceived s })
          Hhr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
          (Nat.sub_le _ _) (Nat.sub_le _ _)
          (reclaim_ab_probe_432 ab) habHi_recl hself_recl ?_)
      · simp only [Hhr, abHi, selfFrame]
        sep_cancel
      · have hres :
            (ptsTo outPtr .full
                (epilogueSliceBytes u69 8#64
                  (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472)
                  (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 448) (word64OfBytesLE b480 0)
                  bs480 b448 b496 b880 0) ∗
              ptsTo (outPtr + 0x3a0#64) .full
                (leBytes64 18446744073709551615#64 ++
                  (leBytes64 (word64OfBytesLE bs480 472) ++ b432)) ∗ Hhr) ⊢
            StatesRecvResultOwn (F := F) m.Block outPtr .full
              (.ok { key := none, state := .headerReceived s }) := by
          refine pack_epilogue_result_none m.Block outPtr 8#64 480 (.headerReceived s) _ bs480 b432
            Hhr (word64OfBytesLE bs480 472) hout_bnd
            (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs480_len hb432 ?_ ?_
          · have htk := epilogueStateBytes_take488_off 8#64 u69 (word64OfBytesLE b480 0)
              bs480 b448 b496 b880 0 (by omega)
            simpa only [epilogueSliceBytes, Nat.zero_add, List.drop_zero,
              List.take_of_length_le (by omega : bs480.length ≤ 480)] using htk
          · intro tail htail
            dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn, Hhr]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
            rw [← hjoin_any (outPtr + 8#64)]
            have hrk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
              (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
              hrk_le hrk_cap hrk_nn hrk_buf
            have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap
              s.uc.auth.macKey
              (by
                rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
                exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
              hmk_le hmk_cap hmk_nn hmk_buf
            have hhdr_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 0x30#64) hdrPtr hdrCap
              s.uc.hdr
              (by
                rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 0x30#64 = 56#64)]
                exact add_ofNat_bound (ptr := outPtr) (n1 := 56) (n2 := 24) (by omega))
              hhdr_le hhdr_cap hhdr_nn hhdr_buf
            have hdec_p := hdec_rec (outPtr + 0x58#64)
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
            have h488 : BitVec.ofNat 64 (8 + 480) = 488#64 := by decide
            rw [h488]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 80) (by omega))
                (sepConj_mono_left _ (pure_sepConj_intro_left
                  (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) Entails.rfl)))))
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrk_p hmk_p hhdr_p ⊢
            sep_rw [hrk_p, hmk_p, hhdr_p, hdec_p]
            sep_cancel
        simpa only [epilogueSliceBytes, Nat.zero_add, hep_eq] using hres
    · rename_i hle
      -- `s.uc.epoch < msg.epoch`: `blk 52..58`
      have hrecv : States.recv K (.headerReceived s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
        exact ite_eq_left_iff.mpr fun hngt => by
          simp only [BitVec.lt_def] at hngt
          simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
      rw [hrecv]
      rw [hep_eq] at hcells
      sep_rw [hcells.symm]
      prog_enter
      prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
      prog_materialize (outPtr + 9#64)
      intro pad7 hpad7
      prog_materialize (outPtr + 24#64)
      intro pad8 hpad8
      prog_materialize (outPtr + 32#64)
      intro tail928 htail928
      have hsplit_ab := (hjoin_any (ab 0 + 1808#64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit_ab
      sep_rw [hsplit_ab]
      sep_rw [hdec_rec (ab 0 + 1888#64) (hab_ab_bnd hab 1888 400 (by omega))]
      dsimp only [PolyDecoderOwn]
      refine Entails.trans (by simp only [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) ?_
      refine sepExists_elim fun decPad => ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜(ab 0 + 1888#64).toNat + 400 ≤ 2 ^ 64 ∧ s.receiving_ek.pts.length = 16 ∧
            s.receiving_ek.ptsNeeded < 2 ^ 64 ∧ decPad.length = 7⌝ ∗ _)
        (pure_sepConj_elim_left fun ⟨_, hdec_pts16, _, hdec_pad7⟩ => ?_)
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 12#64) [0x7b#8, 0x01#8]]
      refine Entails.trans (by sep_perm) (bupd_elim_left (byteVec_bupd_ready m (ptr := rkPtr) hrk_le hrk_cap) ?_)
      refine Entails.trans (by sep_perm) (bupd_elim_left (byteVec_bupd_ready m (ptr := mkPtr) hmk_le hmk_cap) ?_)
      refine Entails.trans (by sep_perm) (bupd_elim_left (byteVec_bupd_ready m (ptr := hdrPtr) hhdr_le hhdr_cap) ?_)
      prog_steps
      simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
        StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      dsimp only [vecNoneNicheWord] at herr_pack
      have hpts8 : ptsTo (outPtr + 8#64) .full [4#8] = ptsToU8 (outPtr + 8#64) .full 4#8 := rfl
      rw [hpts8]
      sep_rw [herr_pack]
      let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
          (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
        .error (.err (.epochOutOfRange msg.epoch))
      let selfFrame : SepProp :=
        ptsToU64 selfPtr .full 8#64 ∗ ptsTo (selfPtr + 8#64) .full bs480 ∗
        ptsTo (selfPtr + 488#64) .full tail440
      have hself_recl : selfFrame ⊢ |==> ptsToUninit selfPtr 928 := by
        dsimp only [selfFrame]
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := selfPtr + 8#64) hbs480_len) ?_)
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := selfPtr + 488#64) htail440) ?_)
        prog_alloca_reclaim
      obtain ⟨decFlag, hdecFlag⟩ : ∃ b : BitVec 8,
          b = (if s.receiving_ek.isComplete = true then 1#8 else 0#8) := ⟨_, rfl⟩
      rw [← hdecFlag]
      let abTail : SepProp :=
        ptsToU64 (ab 0 + 1888#64 + 384#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
        AtomSep.ptsToU8 (ab 0 + 1888#64 + 392#64) .full decFlag ∗
        ptsTo (ab 0 + 1888#64 + 393#64) .full decPad ∗
        ptsToUninit (ab 0 + 2288#64) 1808
      have habTail_recl : abTail ⊢ |==> ptsToUninit (ab 0 + 2272#64) 1824 := by
        dsimp only [abTail]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsToU64_bupd_uninit (ab 0 + 2272#64)
            (BitVec.ofNat 64 s.receiving_ek.ptsNeeded)) ?_)
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := ab 0 + 2281#64) hdec_pad7) ?_)
        refine Entails.trans (by sep_perm)
          (bupd_elim_left (ptsTo_bupd_uninit_len (addr := ab 0 + 2280#64) (bs := [decFlag]) rfl) ?_)
        prog_alloca_reclaim
      let abLo1888 : SepProp :=
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
        ptsToU64 (ab 0 + 440#64) .full s.uc.epoch ∗ ptsToUninit (ab 0 + 448#64) 1360 ∗
        ptsToU64 (ab 0 + 1808#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (ab 0 + 1816#64) .full rkPtr ∗
        ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
        ptsToU64 (ab 0 + 1832#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (ab 0 + 1840#64) .full mkPtr ∗
        ptsToU64 (ab 0 + 1848#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
        ptsToU64 (ab 0 + 1856#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (ab 0 + 1864#64) .full hdrPtr ∗
        ptsToU64 (ab 0 + 1872#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
        ptsToU64 (ab 0 + 1880#64) .full s.uc.epoch
      have habLo_recl : abLo1888 ⊢ |==> ptsToUninit (ab 0) 1888 := by
        dsimp only [abLo1888]
        prog_alloca_reclaim
      have hblk58 :
          StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
            (.headerReceived s) resErr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail 58 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full resErr ∗
              selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
              SortedSetSliceOwn m.Block (ab 0 + 1888#64) .full s.receiving_ek.pts ∗
              abLo1888 ∗ abTail ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) := by
        dsimp only [StatesRecvReaches]
        prog_enter
        prog_steps
        apply wpOps_call_v5_void_args (nArgs := 1)
          (abi := dropGlueSpec m.Heap (ab 0 + 1888#64) 0x180
            (SortedSetSliceOwn m.Block (ab 0 + 1888#64) .full s.receiving_ek.pts)
            physAvail slotsAvail deps.dropSortedSet16SN)
          (xs := [ab 0 + 1888#64])
          (Q := SortedSetSliceOwn m.Block (ab 0 + 1888#64) .full s.receiving_ek.pts ∗
            m.Heap physAvail slotsAvail)
        · exact ⟨ab 0 + 1888#64, s.receiving_ek.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
        · rfl
        · rfl
        · dsimp only [dropGlueSpec, regsOfGprList]
          exact pure_sepConj_intro_left ⟨rfl, hab_ab_bnd hab 1888 0x180 (by omega)⟩ Entails.rfl
        · sep_frame; exact Entails.rfl
        · dsimp only [dropGlueSpec]
          refine Entails.trans (by simp only [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) ?_
          refine sepExists_elim fun physAfter => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _)
            (pure_sepConj_elim_left fun hpa => ?_)
          prog_steps
          dsimp only [statesRecvIrPost, ProofLib.V4.envGetList]
          refine Entails.trans (by sep_perm) (bupd_elim_left habLo_recl ?_)
          refine Entails.trans (by sep_perm) (bupd_elim_left habTail_recl ?_)
          refine Entails.trans (by sep_perm) (bupd_elim_left hself_recl ?_)
          have hab_merge :
              (ptsToUninit (ab 0) 1888 ∗ ptsToUninit (ab 0 + 1888#64) 384 ∗
                ptsToUninit (ab 0 + 2272#64) 1824) ⊢ |==> ptsToUninit (ab 0) 4096 := by
            prog_alloca_reclaim
          refine Entails.trans (by sep_perm) (bupd_elim_left hab_merge ?_)
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ physAfter))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ slotsAvail))
          refine Entails.trans ?_ (sepConj_mono_right _
            (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩
              Entails.rfl))
          sep_cancel
      have hblk56 :
          StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
            (.headerReceived s) resErr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail 56 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full resErr ∗
              selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
              vecReady m hdrCap hdrPtr ∗
              SortedSetSliceOwn m.Block (ab 0 + 1888#64) .full s.receiving_ek.pts ∗
              abLo1888 ∗ abTail ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) := by
        dsimp only [StatesRecvReaches, abLo1888]
        prog_enter
        prog_steps
        split
        · rename_i hhdr0
          have hz : hdrCap = 0 := cap_eq_zero_of_bv hhdr_cap (beq_iff_eq.mp hhdr0)
          subst hz
          rw [vecReady_zero m hdrPtr]
          refine Entails.trans ?_ hblk58
          dsimp only [abLo1888]; sep_cancel
        · rename_i hhdr0
          have hnz : hdrCap ≠ 0 := fun h => by subst h; simp at hhdr0
          rw [vecReady_nz m hdrPtr hnz]
          prog_enter
          prog_steps
          apply wpOps_call_freeBlockNoRefund hdrPtr hdrCap physAvail slotsAvail hhdr_nn
          · rfl
          · sep_frame; exact Entails.rfl
          · dsimp only [wpOps, wpTerm, ProofLib.V4.envGetList]
            refine Entails.trans ?_ hblk58
            dsimp only [abLo1888]; sep_cancel
      have hblk54 :
          StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
            (.headerReceived s) resErr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail 54 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full resErr ∗
              selfFrame ∗ MessageOwn msgPtr dqMsg msg ∗
              vecReady m mkCap mkPtr ∗ vecReady m hdrCap hdrPtr ∗
              SortedSetSliceOwn m.Block (ab 0 + 1888#64) .full s.receiving_ek.pts ∗
              abLo1888 ∗ abTail ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) := by
        dsimp only [StatesRecvReaches, abLo1888]
        prog_enter
        prog_steps
        split
        · rename_i hmk0
          have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
          subst hz
          rw [vecReady_zero m mkPtr]
          refine Entails.trans ?_ hblk56
          dsimp only [abLo1888]; sep_cancel
        · rename_i hmk0
          have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
          rw [vecReady_nz m mkPtr hnz]
          prog_enter
          prog_steps
          apply wpOps_call_freeBlockNoRefund mkPtr mkCap physAvail slotsAvail hmk_nn
          · rfl
          · sep_frame; exact Entails.rfl
          · dsimp only [wpOps, wpTerm, ProofLib.V4.envGetList]
            refine Entails.trans ?_ hblk56
            dsimp only [abLo1888]; sep_cancel
      split
      · rename_i hrk0
        have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
        subst hz
        rw [vecReady_zero m rkPtr]
        refine Entails.trans ?_ hblk54
        dsimp only [selfFrame, abLo1888, abTail]; sep_cancel
      · rename_i hrk0
        have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
        rw [vecReady_nz m rkPtr hnz]
        prog_enter
        prog_steps
        apply wpOps_call_freeBlockNoRefund rkPtr rkCap physAvail slotsAvail hrk_nn
        · rfl
        · sep_frame; exact Entails.rfl
        · dsimp only [wpOps, wpTerm, ProofLib.V4.envGetList]
          refine Entails.trans ?_ hblk54
          dsimp only [selfFrame, abLo1888, abTail]; sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple
