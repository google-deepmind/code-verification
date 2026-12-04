/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2Sub

/-!
# SPQR v1.6.0 `States::recv` Arm: `ct2Sampled` (`StatesRecvArmSimpleCt2`)

ARM64 separation-logic proof for the `ct2Sampled` (`tagWord = 12`, `0x06f8`) arm of
`States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_add sepConj_mono sepConj_mono_right
  sepExists_sepConj_left sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym AuthenticatorOwn PolyEncoderOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn relocatable_polyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt2SentOwn ChunkedCt2SampledOwn StatesOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff StatesWf
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  ptsTo_merge_off epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists reaches_pure_focus reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn SavedRegsOwn EpilogueStageOwn frameSaved_reclaim
  states_recv_ok_epilogue epilogueStateBytes epilogueStateBytes_length
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  codeCtx_statesRecv ven_statesRecv reaches_of_abiCallOk_frame reaches_subAtom_focus
  stackNeed_ge_frame callee_simple_stack_bounds logFilter_le_two
  savedRegs_align reclaim_prologue_frame merge_epilogue_upper_uninit spF_bounds
  messageOwn_eq pack_recvPostOut_epochErr pack_recvPostOut_ok_none
  states_recv_arm_enter
  Words448OwnOff Words448LdpQOwnOff
  words448_of_bytes words448OwnOff_eq words448OwnOff_reclaim
  words448LdpQOwnOff_eq epilogueStateBytes_eq_448
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2Sub (
  ct2SampledEntrySubAtom ct2SampledEntrySubAtom_ok
  ct2JoinSubAtom ct2JoinSubAtom_ok
  ct2SampledDropSubAtom ct2SampledDropSubAtom_ok
  zeroExtend128_truncate64 readSlice16_pair64 word64_pair64_lo word64_pair64_hi
  epoch_eq_decide take464_of_448 reaches_bind_regs add1_ne_zero_of_lt
  ct2_recv_next_ok_of_nonpanic ct2_next_8a0_reaches
)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  zeroExtend128_truncate64


private theorem ct2_self_ad8_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (rb rJ : MachineRegs) (w1b0 : BitVec 64)
    (spill424 b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : StatesRecvArmSimpleAux.Words448) (bsEnc bsAuth tail : List (BitVec 8)) (Henc Hauth : SepProp)
    (hcode : ctx ⊢ Carbon.ObjLink.CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htail : tail.length = 464) (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct2)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hnot_gt : ¬ (s.uc.epoch < msg.epoch))
    (hrspJ : rJ.sp = rb.sp - 0x10a0#64) (hx19J : rJ.x19 = outPtr) (hx12J : rJ.x12 = outPtr + 0x108#64)
    (hregsJ : StatesRecvArmSimpleAux.Words448InRegs rJ u.w72 u.w8 u) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0xad8#64)
      (ctx ∗ regsOwn rJ ∗ ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗ FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
       ptsToU64 selfPtr .full 12#64 ∗ ptsToUninit outPtr 960 ∗ Words448LdpQOwnOff selfPtr 8 u ∗ Henc ∗ Hauth ∗
       ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
       m.Heap physAvail slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
          (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0) := by
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg
  have hgt_f : ¬ (msg.epoch > s.epoch) := hnot_gt
  have hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .ct2Sampled s } := by
    dsimp only [States.recv]; simp only [hgt_f, ↓reduceIte]
  refine reaches_subAtom_focus statesRecvAtom ct2JoinSubAtom 0xad0 8 hcode rfl ct2JoinSubAtom_ok fun hsubJ _ _ => ?_
  sym_steps 3
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hpc_ep : (shiftAtomPl pl statesRecvAtom.id ct2JoinSubAtom.id 0xad0).atomAddr
      ct2JoinSubAtom.id + 0x21fc#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ep]; sep_rw [Entails.of_eq (words448LdpQOwnOff_eq selfPtr 8 u).symm]
  have hself_rec : (ptsToU64 selfPtr .full 12#64 ∗ Words448OwnOff selfPtr 8 u ∗
      ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928 := by
    have j1 := bupd_uninit_join_off selfPtr (o1 := 456) (o2 := 464) (n1 := 8) (n2 := 464) (n := 472) (bupd_uninit_u64 _ s.uc.epoch) (bupd_uninit_ptsTo _ tail htail)
    have j2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 456) (n1 := 448) (n2 := 472) (n := 920) (words448OwnOff_reclaim selfPtr 8 u) j1
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 12#64) j2
  sep_rw [hself_rec]
  sep_rw [bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (n := 0x1b0) (by simp [hspill])]
  refine Reaches.mono_pre ?_
    (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
      w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390
      (rest := (Henc ∗ Hauth) ∗ ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      hsp16 hsp_bnd hstk (by rw [hrCur]; exact hrspJ) (by rw [hrCur]; exact hx19J)
      (by rw [hrCur]; exact hx12J) hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode (ven_statesRecv hpl 0x2d5c)
      (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
        w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390 (.ct2Sampled s)
        (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAvail slotsAvail
        hrecv (by rw [hrCur]; dsimp only; decide) (Nat.sub_le _ _) (Nat.sub_le _ _) hout_bnd hb1d0 ?_))
  · rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64), hmsg_eq]
    unfold LogFilterOff
    exact Entails.trans (pure_sepConj_intro_left hmsg48 (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_frame)
  · have h448 := epilogueStateBytes_eq_448 rCur w1b0 u.w72 s.uc.epoch u.w8 b1e0 w200 b210 b390 u (by rw [hrCur]; exact hregsJ)
    have hx21_cur : rCur.x21 = 12#64 := by rw [hrCur]; rfl
    have hlen_ep := epilogueStateBytes_length rCur w1b0 u.w72 s.uc.epoch u.w8 b1e0 w200 b210 b390 hb1e0 hb210 hb390
    let pay456 := (bsEnc ++ bsAuth) ++ leBytes64 s.uc.epoch
    refine pack_tagged_statesOwn m.Block outPtr 12#64 456 (.ct2Sampled s) _ pay456 (Henc ∗ Hauth)
      hlen_ep (by decide) (by simp [pay456, hbsEnc, hbsAuth])
      (by rw [h448, hx21_cur]; simp only [List.append_assoc] at *
          simpa only [pay456, ← hu_eq, List.append_assoc] using take464_of_448 12#64 s.uc.epoch u _) ?_
    unfold StatesOwn ChunkedCt2SampledOwn UnchunkedCt2SentOwn; dsimp only [Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro
      (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 464⌝ ∗ ptsToU64 outPtr .full 12#64 ∗
        (⌜(outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗ PolyEncoderOwn m.Block (outPtr + 8#64) .full s.sending_ct2 ∗
         (⌜((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block ((outPtr + 8#64) + 0x190#64) .full s.uc.auth ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s.uc.epoch)) ∗
        ptsTo (outPtr + 0x1d0#64) .full tl)
      ((epilogueStateBytes rCur w1b0 u.w72 s.uc.epoch u.w8 b1e0 w200 b210 b390).drop 464))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
    have hout_split : ptsTo (outPtr + 8#64) .full pay456 =
        (ptsTo (outPtr + 8#64) .full bsEnc ∗ ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth ∗
         ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s.uc.epoch) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; dsimp only [pay456]
      rw [List.append_assoc,
          ← ptsTo_merge_off outPtr 8 408 bsEnc _ (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth]),
          ← ptsTo_merge_off outPtr 408 456 bsAuth _ (by simp [hbsAuth]) (by simp [hbsAuth])]; rfl
    rw [hout_split]
    have he := hrecEnc (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega))
    have ha := hrecAuth ((outPtr + 8#64) + 0x190#64) (by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact add_ofNat_bound (n1 := 408) (n2 := 48) (by omega))
    have hb1 : (outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega)
    have hb2 : ((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64 := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact add_ofNat_bound (n1 := 408) (n2 := 0x38) (by omega)
    have hbuild :
        ((ptsTo (outPtr + 8#64) .full bsEnc ∗ Henc) ∗ (ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth ∗ Hauth) ∗
         ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s.uc.epoch) ⊢
        (⌜(outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗ PolyEncoderOwn m.Block (outPtr + 8#64) .full s.sending_ct2 ∗
         (⌜((outPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block ((outPtr + 8#64) + 0x190#64) .full s.uc.auth ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s.uc.epoch)) :=
      Entails.trans (sepConj_mono he (sepConj_mono ha Entails.rfl))
        (pure_sepConj_intro_left hb1 (sepConj_mono_right _ (pure_sepConj_intro_left hb2 Entails.rfl)))
    change (ptsToU64 outPtr .full 12#64 ∗
        ((ptsTo (outPtr + 8#64) .full bsEnc ∗ ptsTo ((outPtr + 8#64) + 0x190#64) .full bsAuth ∗
          ptsToU64 (((outPtr + 8#64) + 0x190#64) + 0x30#64) .full s.uc.epoch) ∗ (Henc ∗ Hauth)) ∗
        ptsTo (outPtr + 0x1d0#64) .full
          ((epilogueStateBytes rCur w1b0 u.w72 s.uc.epoch u.w8 b1e0 w200 b210 b390).drop 464)) ⊢ _
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono hbuild Entails.rfl)); sep_perm

private theorem ct2_gt_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (rb : MachineRegs)
    (w8 w9 w10 w11 : BitVec 64) (ps0 : PState)
    (spill424 : List (BitVec 8)) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : StatesRecvArmSimpleAux.Words448) (bsEnc bsAuth tail : List (BitVec 8))
    (Henc Hauth : SepProp)
    (hcode : ctx ⊢ Carbon.ObjLink.CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hdropCt2_full : deps.dropCt2SampledSN ≤ statesRecvStackNeed deps contracts)
    (hct2Next_sub : contracts.ct2NextSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hnpanic : (!(States.recv K (.ct2Sampled s) msg).isPanic) = true)
    (hlog_le : logVal.toNat ≤ 1) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htail : tail.length = 464) (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct2)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hgt : s.uc.epoch < msg.epoch) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x06f8#64)
      (Words448LdpQOwnOff selfPtr 8 u ∗
       (ptsToU64 msgPtr dqMsg msg.epoch ∗ StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload) ∗
       ctx ∗
       regsOwn
         { rb with
           x0 := outPtr, x1 := selfPtr, x2 := msgPtr,
           x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := outPtr + 0x108#64,
           x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := 12#64,
           x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr,
           x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x25 := (rb.sp - 0x10a0#64) + 0x3a0#64,
           x26 := (rb.sp - 0x10a0#64) + 0x818#64, x27 := (rb.sp - 0x10a0#64) + 0xa90#64,
           x28 := selfPtr + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
           sp := rb.sp - 0x10a0#64, pstate := ps0 } ∗
       ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
       FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
       ptsToU64 selfPtr .full 12#64 ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail ∗
       (Henc ∗ Hauth) ∗ m.Heap physAvail slotsAvail ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
          (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct2Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct2Sampled s))) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  let msgFull := MessageOwn msgPtr dqMsg msg
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg
  rcases epoch_gt_decide hgt with ⟨hd1, hd2, hd3, hd4⟩
  rcases add1_ne_zero_of_lt hgt with ⟨hcmn_z, _⟩
  refine reaches_subAtom_focus statesRecvAtom ct2SampledEntrySubAtom 0x6f8 0 hcode rfl ct2SampledEntrySubAtom_ok fun hsub _ _ => ?_
  unfold Words448LdpQOwnOff EpilogueStageOwn
  simp only [Nat.reduceAdd]
  sym_steps 10; sym_steps 10; sym_steps 11; sym_steps 3
  by_cases heq1 : msg.epoch = s.uc.epoch + 1#64
  · rcases ct2_recv_next_ok_of_nonpanic s msg hgt heq1 hnpanic with ⟨s', hnext, hrecv⟩
    have hd_log := logFilter_le_two hlog_le
    have hsym_log : pl.symAddr extMaxLogLevelFilterSym =
        (shiftAtomPl pl statesRecvAtom.id ct2SampledEntrySubAtom.id 0x6f8).symAddr
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" := rfl
    rw [heq1, hsym_log]; sym_steps 8; rw [← heq1, ← hsym_log]
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_8a0 : (shiftAtomPl pl statesRecvAtom.id ct2SampledEntrySubAtom.id 0x6f8).atomAddr
        ct2SampledEntrySubAtom.id + 0x1a8#64 = pl.atomAddr statesRecvAtom.id + 0x8a0#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_8a0]
    exact Reaches.mono_pre (by unfold Words448LdpQOwnOff EpilogueStageOwn; sep_frame)
      (ct2_next_8a0_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s s' msg physAvail slotsAvail rb rCur w1b0 spill424 b1d0 b1e0 w200 b210 b390
        u bsEnc bsAuth tail Henc Hauth hcode hpl hstk hct2Next_sub hsp16 hsp_bnd
        hout_al hout_bnd hlog_le hmsg48 htail hspill hb1d0 hb1e0 hb210 hb390
        hbsEnc hbsAuth hu_eq hrecEnc hrecAuth hnext hrecv
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]; exact
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  · have hbeq1 : (msg.epoch == s.epoch + 1#64) = false := beq_false_of_ne heq1
    have hbne1 : (msg.epoch != s.uc.epoch + 1#64) = true := bne_iff_ne.mpr heq1
    have hgt' : msg.epoch > s.epoch := hgt
    have hrecv : States.recv K (.ct2Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      dsimp only [States.recv]; simp only [hgt', hbeq1, Bool.false_eq_true, ↓reduceIte]
    sym_steps 4
    have hpc_1ce0 : (shiftAtomPl pl statesRecvAtom.id ct2SampledEntrySubAtom.id 0x6f8).atomAddr
        ct2SampledEntrySubAtom.id + 0x15e8#64 = pl.atomAddr statesRecvAtom.id + 0x1ce0#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1ce0]
    fold_words448_ldpQ selfPtr 8 u
    have hrec_self :
        (Words448LdpQOwnOff selfPtr 8 u ∗ Henc ∗ Hauth ∗ ptsToU64 (selfPtr + 456#64) .full s.uc.epoch) ⊢
        ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s := by
      rw [← words448LdpQOwnOff_eq selfPtr 8 u, words448OwnOff_eq selfPtr 8 u, ← hu_eq,
          ← ptsTo_merge_off selfPtr 8 408 bsEnc bsAuth (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth])]
      unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have he := hrecEnc (selfPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega))
      have ha := hrecAuth (selfPtr + 408#64) (add_ofNat_bound (n1 := 408) (n2 := 48) (by omega))
      have hb1 : (selfPtr + 8#64).toNat + 456 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 456) (by omega)
      have hb2 : (selfPtr + 408#64).toNat + 56 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 408) (n2 := 56) (by omega)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (selfPtr + 8#64) .full bsEnc ∗ Henc) ∗ (ptsTo (selfPtr + 408#64) .full bsAuth ∗ Hauth) ∗
        ptsToU64 (selfPtr + 456#64) .full s.uc.epoch) ?_
      refine Entails.trans (sepConj_mono he (sepConj_mono ha Entails.rfl)) ?_
      exact pure_sepConj_intro_left hb1 (sepConj_mono_right _ (pure_sepConj_intro_left hb2 Entails.rfl))
    sep_rw [hrec_self]
    sep_rw [bupd_uninit_u64 selfPtr 12#64]
    sep_rw [bupd_uninit_ptsTo (selfPtr + 464#64) tail htail]
    refine reaches_bupd_focus
      (A := ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
         EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
      (reclaim_prologue_frame (rb.sp - 0x10a0#64) spill424 w1b0 u.w72 s.uc.epoch u.w8 b1d0 b1e0 w200 b210 b390
        hspill hb1d0 hb1e0 hb210 hb390) ?_ (by unfold EpilogueStageOwn ptsToU64; sep_frame; try exact Entails.rfl)
    refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
    refine reaches_subAtom_focus statesRecvAtom ct2SampledDropSubAtom 0x1ce0 0 hcode rfl ct2SampledDropSubAtom_ok fun hsubD _ liftAtomD => ?_
    have hven44 : (shiftAtomPl pl statesRecvAtom.id ct2SampledDropSubAtom.id 0x1ce0).veneerAt
        ct2SampledDropSubAtom.id 0x44 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x1d24)
    rcases savedRegs_align hsp16 hsp_bnd with ⟨hsave8, hsave_bnd, hsave16⟩
    unfold FrameSavedOwn SavedRegsOwn
    sym_steps 17; sym_step
    refine reaches_bind_regs fun rPop hrPop => ?_
    refine reaches_bupd_focus
      (A := ptsToUninit (rb.sp - 0x10a0#64) 0x1000 ∗ FrameSavedOwn rb (statesRecvStackNeed deps contracts))
      (frameSaved_reclaim rb (statesRecvStackNeed deps contracts) hsp_bnd hstk) ?_
      (by unfold FrameSavedOwn SavedRegsOwn; sep_frame; try exact Entails.rfl)
    let outDone := ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
      ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
      ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928
    refine Reaches.mono_pre ?_
      (reaches_of_abiCallOk_frame (rb0 := rb) (rb := rPop)
        (liftAtomD (deps.drop_chunked_ct2_sampled_ok (selfPtr + 8#64) s physAvail slotsAvail) (by decide))
        (by rw [hrPop]; exact hsp16) (by rw [hrPop]) (by rw [hrPop])
        (by rw [hrPop]; exact CalleeSavedPreserved.mk
              (d8_eq := by simp) (d9_eq := by simp) (d10_eq := by simp) (d11_eq := by simp)
              (d12_eq := by simp) (d13_eq := by simp) (d14_eq := by simp) (d15_eq := by simp))
        hdropCt2_full
        (F := outDone ∗ ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 464#64) 464 ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗ StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
        Entails.rfl
        (fun _ _ => by
          dsimp only [dropGlueSpec, outDone]
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro physAfter
          rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa_le
          have hm_u : (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗
              ptsToUninit (selfPtr + 464#64) 464) = ptsToUninit selfPtr 928 := by
            have u1 := (ptsToUninit_add (addr := selfPtr + 8#64) (m := 456) (n := 464) (by decide)).symm
            have heq464 : (selfPtr + 8#64) + BitVec.ofNat 64 456 = selfPtr + 464#64 := by
              rw [BitVec.add_assoc]; rfl
            rw [heq464] at u1
            have u2 := (ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)).symm
            rw [u1, u2]
          have hm_fold : (ptsToU64 msgPtr dqMsg msg.epoch ∗
              StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload) ⊢ msgFull := by
            dsimp only [msgFull]; rw [hmsg_eq]; exact pure_sepConj_intro_left hmsg48 Entails.rfl
          have hl_fold : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
              LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
          have hpack_err := pack_recvPostOut_epochErr (F := F) m.Heap m.Block outPtr selfPtr msg.epoch
            pad7 pad8 tail928 msgFull (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAfter slotsAvail
            hrecv (Nat.le_trans (Nat.sub_le _ _) hpa_le) (Nat.sub_le _ _) hout_bnd hp7 hp8 ht928
          sep_rw [hm_fold]; sep_rw [hl_fold]
          refine Entails.trans (by sep_perm : _ ⊢
            ((ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
              ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
              ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928) ∗
             (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗ ptsToUninit (selfPtr + 464#64) 464) ∗
             msgFull ∗ m.Heap physAfter slotsAvail ∗ LogFilterOff pl dqLog logVal)) ?_
          rw [hm_u]; exact hpack_err))
    dsimp only [dropGlueSpec]
    have hx0 : rPop.x0 = selfPtr + 8#64 := by rw [hrPop]
    unfold outDone ptsToU64 ptsToU8 vecNoneNicheWord
    exact Entails.trans (pure_sepConj_intro_left
      (And.intro hx0 (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1c8) (by omega))) Entails.rfl) (by sep_frame)

theorem arm_ct2Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct2Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct2Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct2Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct2Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode := codeCtx_statesRecv hctx
  have hstk := stackNeed_ge_frame deps contracts
  rcases callee_simple_stack_bounds deps contracts with ⟨_, _, _, hdropCt2_full, _, hct2Next_sub, _⟩
  refine states_recv_arm_enter deps contracts outPtr selfPtr msgPtr dqLog logVal
    (.ct2Sampled s) msg (MessageOwn msgPtr dqMsg msg)
    (∃ₛ tail : List (BitVec 8), ⌜tail.length = 464⌝ ∗
      ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗ ptsTo (selfPtr + 0x1d0#64) .full tail)
    12#64 0x06f8#64 physAvail slotsAvail hctx
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))))
    (by
      unfold StatesOwn; apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨_, htl⟩
      exact sepConj_mono_right _ (Entails.trans (pure_sepConj_intro_left htl Entails.rfl)
        (sepExists_intro (fun tl => ⌜tl.length = 464⌝ ∗
          ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗ ptsTo (selfPtr + 0x1d0#64) .full tl) tail))) ?_
  intro rb hsp16 _ hout_al hout_bnd _ hself_al hself_bnd _ hmsg_al hmsg_bnd hnpanic _ _ hlog_le
    w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  refine reaches_open_exists fun tail => ?_
  refine reaches_pure_focus (φ := tail.length = 464) (hperm := by sep_frame; try exact Entails.rfl) fun htail => ?_
  unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  refine reaches_pure_focus (φ := ((selfPtr + 8#64) + 0x190#64).toNat + 0x38 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let msgFull := MessageOwn msgPtr dqMsg msg
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg; sep_rw [Entails.of_eq hmsg_eq]
  refine reaches_pure_focus (φ := msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun hmsg48 => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 8#64) (relocatable_polyEncoderOwn m.Block s.sending_ct2)
    (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsEnc Henc hbsEnc hrecEnc => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 408#64) (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_ofNat_bound (n1 := 408) (n2 := 48) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsAuth Hauth hbsAuth hrecAuth => ?_
  rcases words448_of_bytes (bs := bsEnc ++ bsAuth) (by simp [hbsEnc, hbsAuth]) with ⟨u, hu_eq⟩
  have hm448 : (ptsTo (selfPtr + 8#64) .full bsEnc ∗ ptsTo (selfPtr + 408#64) .full bsAuth) = Words448LdpQOwnOff selfPtr 8 u := by
    rw [ptsTo_merge_off selfPtr 8 408 bsEnc bsAuth (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth]),
        hu_eq, ← words448OwnOff_eq selfPtr 8 u, words448LdpQOwnOff_eq selfPtr 8 u]
  sep_rw [Entails.of_eq hm448]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with heq | hgt | hlt
  · rcases epoch_eq_decide heq with ⟨hd1, hd2, hd3, hd4⟩
    have hnot_gt : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
    refine reaches_subAtom_focus statesRecvAtom ct2SampledEntrySubAtom 0x6f8 0 hcode rfl ct2SampledEntrySubAtom_ok fun hsub _ _ => ?_
    unfold Words448LdpQOwnOff EpilogueStageOwn
    simp only [Nat.reduceAdd]
    sym_steps 10; sym_steps 10; sym_steps 11
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_ad8 : (shiftAtomPl pl statesRecvAtom.id ct2SampledEntrySubAtom.id 0x6f8).atomAddr
        ct2SampledEntrySubAtom.id + 0x3e0#64 = pl.atomAddr statesRecvAtom.id + 0xad8#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ad8]
    exact Reaches.mono_pre (by unfold Words448LdpQOwnOff EpilogueStageOwn; sep_frame)
      (ct2_self_ad8_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail rb rCur w1b0 spill424 b1d0 b1e0 w200 b210 b390
        u bsEnc bsAuth tail Henc Hauth hcode hpl hstk hsp16 hsp_bnd hout_al hout_bnd
        hlog_le hmsg48 htail hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hu_eq hrecEnc hrecAuth
        hnot_gt (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]; exact
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  · exact Reaches.mono_pre (by sep_frame)
      (ct2_gt_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail rb w8 w9 w10 w11 ps0
        spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        u bsEnc bsAuth tail Henc Hauth hcode hpl hstk hdropCt2_full hct2Next_sub
        hsp16 hsp_bnd hout_al hout_bnd hself_bnd hnpanic hlog_le hmsg48
        htail hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hu_eq hrecEnc hrecAuth hgt)
  · rcases epoch_lt_decide hlt with ⟨hd1, hd2, hd3, hd4⟩
    have hnot_gt : ¬ (s.uc.epoch < msg.epoch) := by rw [BitVec.lt_def] at hlt ⊢; omega
    refine reaches_subAtom_focus statesRecvAtom ct2SampledEntrySubAtom 0x6f8 0 hcode rfl ct2SampledEntrySubAtom_ok fun hsub _ _ => ?_
    unfold Words448LdpQOwnOff EpilogueStageOwn
    simp only [Nat.reduceAdd]
    sym_steps 10; sym_steps 10; sym_steps 11
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_ad8 : (shiftAtomPl pl statesRecvAtom.id ct2SampledEntrySubAtom.id 0x6f8).atomAddr
        ct2SampledEntrySubAtom.id + 0x3e0#64 = pl.atomAddr statesRecvAtom.id + 0xad8#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ad8]
    exact Reaches.mono_pre (by unfold Words448LdpQOwnOff EpilogueStageOwn; sep_frame)
      (ct2_self_ad8_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail rb rCur w1b0 spill424 b1d0 b1e0 w200 b210 b390
        u bsEnc bsAuth tail Henc Hauth hcode hpl hstk hsp16 hsp_bnd hout_al hout_bnd
        hlog_le hmsg48 htail hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hu_eq hrecEnc hrecAuth
        hnot_gt (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]; exact
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2
