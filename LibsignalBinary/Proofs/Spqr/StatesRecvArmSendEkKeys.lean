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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeysAux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::KeysSampled` Arm (`StatesRecvArmSendEkKeys`)

Proves `arm_keysSampled_ok` (`tagWord = 3#64`, `0x053c`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeys

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_mono_right sepExists_intro pure_sepConj_intro_left bupd_intro
)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Message MlKem spqrPolyApi spqrAuthApi States StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChunkOwn extMaxLogLevelFilterSym PolyEncoderOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderSentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  sp_sub_add_bnd_al8 leBytes128_append64_simp
  epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 EpilogueStageOwn ValidRecvTagEntry prologue_dispatch_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  keysSampledEntrySubAtom keysSampledEntrySubAtom_ok
  keysSampledTagLogSubAtom keysSampledTagLogSubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  keysSampledPost2SubAtom keysSampledPost2SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words63 bs_words53
  Words53.toBytes_length Words63.toBytes_length
  sendEk_callee_stack_bounds
  epiloguePayload456 epiloguePayload504
  reaches_pure_in logVal_ls2_decide ofPanic_ok_of_not_isPanic
  reaches_msg_epoch reaches_msg_ct1
  keysSampled_ct1Recv_iff reaches_reloc_ct1Recv_words
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB
  w63_s0 w63_s1 w63_s2 w63_s3
  ptsTo_words63_off
  extract_append64_lo extract_append64_hi reaches_refold_words63
  apply_exit_0x05d4 apply_finish_504_none reaches_statesRecv_post
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeysAux (
  word128_off16 keysSampled_ct1_call_ok
)

attribute [local simp]
  Words53.toBytes_length Words63.toBytes_length

attribute [local irreducible]
  PolyEncoderOwn UnchunkedHeaderSentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  StatesRecvResultOwn ChunkOwn MessageOwn

private theorem build_keysSampled_state {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hrec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hpay) ⊢
        (PolyEncoderOwn block dst .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn block (dst + 0x190#64) .full s.uc))
    (tail416 : List (BitVec 8)) (ht416 : tail416.length = 416) :
    (ptsToU64 outPtr .full 3#64 ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
     ptsTo (outPtr + 0x200#64) .full tail416) ⊢ StatesOwn block outPtr .full (.keysSampled s) := by
  unfold StatesOwn
  refine Entails.trans ?_ (sepExists_intro _ tail416)
  refine pure_sepConj_intro_left ⟨by omega, ht416⟩ ?_
  have h0 := hrec (outPtr + 8#64) (add_ofNat_bound (by omega))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h0 ⊢
  exact Entails.trans (sepConj_mono_right _ (Carbon.sepConj_mono_left _ h0)) (by sep_perm)

theorem arm_keysSampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysSampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysSampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysSampled s))
        (statesRecvSlotsNeed deps contracts (.keysSampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven5e8 := hpl.ven_states_recv 0x5e8 (by decide)
  have hven15d4 := hpl.ven_states_recv 0x15d4 (by decide)
  have hven16c4 := hpl.ven_states_recv 0x16c4 (by decide)
  have hven2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  obtain ⟨hstk, _, hdrop_sn, _, hks_sn, _, _, _⟩ := sendEk_callee_stack_bounds deps contracts
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
  refine reaches_statesRecv_post ?_
  refine reaches_pure_in
    (rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !((States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).recv K msg).isPanic ∧
      contracts.keysSampledPN s ≤ physAvail ∧ contracts.keysSampledSlN s ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd,
      _, hmsg_al, hmsg_bnd, hno_panic, hpn, hsln⟩ => ?_
  subst hx0 hx1 hx2
  have hlog_open : LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hlog_open]; exact Entails.rfl) ?_
  refine reaches_pure_in (logVal.toNat ≤ 1) fun hlog_le => ?_
  have hlog_restore : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
      LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
  dsimp only [StatesOwn]
  refine reaches_open_exists (fun selfTail => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (rb.x1.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfTail.length = 416) fun ⟨_, htail⟩ => ?_
  let sAsCt1 : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) :=
    { sending_ek := s.sending_hdr
      uc := { epoch := s.uc.epoch, auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk } }
  have hicf_in : (PolyEncoderOwn m.Block (rb.x1 + 8#64) .full s.sending_hdr ∗
      UnchunkedHeaderSentOwn m.Block (rb.x1 + 0x198#64) .full s.uc) ⊢
      ChunkedCt1ReceivedOwn m.Block (rb.x1 + 8#64) .full sAsCt1 := by
    have h := (keysSampled_ct1Recv_iff m.Block (rb.x1 + 8#64) s (add_ofNat_bound (by omega))).1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  refine Reaches.mono_pre (by
    sep_rw [hicf_in]
    exact Entails.rfl) ?_
  refine reaches_reloc_ct1Recv_words m.Block rb.x1 sAsCt1 hself_bnd fun c Hself hc_ep hself_rec => ?_
  dsimp only [sAsCt1] at hc_ep
  have hc_eta : ({ c with w6 := s.uc.epoch } : Words63) = c := by
    cases c; dsimp only at hc_ep ⊢; subst hc_ep; rfl
  have hks_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full c.toBytes ∗ Hself) ⊢
        (PolyEncoderOwn m.Block dst .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full s.uc) :=
    fun dst hdst => Entails.trans (hself_rec dst hdst) (keysSampled_ct1Recv_iff m.Block dst s hdst).2
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts) 3#64 0x053c#64
      hsp hstk hself_bnd hself_al hcode hjt (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound => ?_)
  rcases bs_words53 hsp424 with ⟨sp53, rfl⟩
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have ha90_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0xa90) (sz := 16)
    (by decide) (by decide) (by decide) (by decide)
  refine reaches_split_uninit_focus (spF + 0xa90#64) 16 0x560 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 2704#64) 16 (fun a90Bs ha90 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_msg_epoch rb.x2 dqMsg msg fun Hmsg hmsg_restore => ?_
  refine reaches_subAtom_in statesRecvAtom keysSampledEntrySubAtom 0x53c 0 hcode rfl
    keysSampledEntrySubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off rb.x1 8 136 264 392 c rfl rfl rfl)]
    exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 35
  refine Reaches.mono_pre (by sep_rw [hmsg_restore]; exact Entails.rfl) ?_
  rw [hc_ep]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with hep_eq | hep_gt | hep_lt
  · -- `=` (`msg.epoch = s.uc.epoch`)
    rw [hep_eq]
    have hle_refl : decide (s.uc.epoch ≤ s.uc.epoch) = true := decide_eq_true (BitVec.le_refl _)
    simp only [hle_refl, ↓reduceIte]
    sym_block 1
    have hpc1408 : (shiftAtomPl pl statesRecvAtom.id keysSampledEntrySubAtom.id 0x53c).atomAddr
        keysSampledEntrySubAtom.id + 0xecc#64 = pl.atomAddr statesRecvAtom.id + 0x1408#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1408]
    refine reaches_msg_ct1 rb.x2 dqMsg msg (fun chunk Hmsg_rest hp_ct1 hmsg_rec1 => ?_)
      (fun tag Hmsg_rest hb5 hnot_ct1 hmsg_rec1 => ?_)
    · -- `.ct1 chunk` -> `keysSampled_ct1_call_ok` at `0x1518`
      have hrecv_eq : (States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          (do let s' ← StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk)
              .ok { key := none, state := .headerSent s' }) := by
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hep_eq, hp_ct1]
      rw [hrecv_eq] at hno_panic ⊢
      have hnp : !(StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk)).isPanic = true := by
        cases h : StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch chunk) with
        | ok _ => rfl
        | error e => cases e <;> simp [h, Bind.bind, Except.bind, StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hno_panic ⊢
      obtain ⟨s', hs'_ok⟩ := ofPanic_ok_of_not_isPanic hnp
      simp only [hs'_ok, StatesResult.ofPanic, Bind.bind, Except.bind]
      rw [hep_eq] at hs'_ok
      refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
        (hk := ?_)
      rw [hc_eta]
      have hself_free : (ptsToU64 rb.x1 .full 3#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
          ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
        have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
          (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
        exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
      refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_subAtom_in statesRecvAtom keysSampledTagLogSubAtom 0x1408 0 hcode rfl
        keysSampledTagLogSubAtom_ok fun _ _ _ => ?_
      rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id keysSampledTagLogSubAtom.id 0x1408 extMaxLogLevelFilterSym]
      sym_block 6
      sym_branch hbr
      · rw [shiftAtomPl_symAddr_apply]
        have hpc1518 : (shiftAtomPl pl statesRecvAtom.id keysSampledTagLogSubAtom.id 0x1408).atomAddr
            keysSampledTagLogSubAtom.id + 0x110#64 = pl.atomAddr statesRecvAtom.id + 0x1518#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc1518]
        refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
        refine Reaches.mono_post ?_
          (keysSampled_ct1_call_ok deps contracts rb physAvail slotsAvail
            rb.x0 rb.x1 rb.x2 dqMsg s chunk s' c.toBytes Hself sp53 b1d0 b1e0 w200 b210 b390
            (postRest := ptsToU64 rb.x2 dqMsg msg.epoch ∗
              Carbon.ptsToU8 (rb.x2 + 8#64) dqMsg 5#8 ∗ Hmsg_rest ∗ LogFilterOff pl dqLog logVal)
            (by unfold EpilogueStageOwn; sep_cancel)
            hsp hsp_bound hstk hks_sn hout_al hout_bnd hmsg_bnd hs'_ok hpn hsln hks_rec
            hb1d0 hb1e0 hb210 hb390 hcode hven15d4 hven16c4 hven2d5c
            (hpay_eq := by
              dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
              set_option linter.unusedSimpArgs false in
              simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
                extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep]))
        intro _
        exact sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ =>
              sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (by sep_rw [hmsg_rec1]; exact Entails.rfl))))))))
      · obtain ⟨hd_le, _⟩ := logVal_ls2_decide hlog_le
        exfalso; rw [hd_le] at hbr; cases hbr
    · -- non-`.ct1` -> `0x1724..0x1738 -> 0x2ccc`
      have hrecv_eq : (States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
          .ok { key := none, state := .keysSampled s } := by
        cases hpay : msg.payload with
        | ct1 c => exact False.elim (hnot_ct1 c hpay)
        | _ => simp [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hep_eq, hpay]
      rw [hrecv_eq]
      refine reaches_subAtom_in statesRecvAtom keysSampledTagLogSubAtom 0x1408 0 hcode rfl
        keysSampledTagLogSubAtom_ok fun _ _ _ => ?_
      sym_block 2
      sym_branch hbr
      · have hpc1724 : (shiftAtomPl pl statesRecvAtom.id keysSampledTagLogSubAtom.id 0x1408).atomAddr
            keysSampledTagLogSubAtom.id + 0x31c#64 = pl.atomAddr statesRecvAtom.id + 0x1724#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc1724]
        refine reaches_subAtom_in statesRecvAtom keysSampledPost2SubAtom 0x16c8 0x5c hcode rfl
          keysSampledPost2SubAtom_ok fun _ _ _ => ?_
        sym_block 6
        have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id keysSampledPost2SubAtom.id 0x16c8).atomAddr
            keysSampledPost2SubAtom.id + 0x1604#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc2ccc]
        refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
          (hk := ?_)
        rw [hc_eta]
        have hself_free : (ptsToU64 rb.x1 .full 3#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
            ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
          have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
            (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
          exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
        refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have hstk0 : ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ⊢ |==> ptsToUninit spF 0x1b0 :=
          bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (by simp)
        refine reaches_bupd_focus hstk0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have ha90_free : ptsTo (spF + 2704#64) .full (leBytes64 c.w4 ++ leBytes64 c.w5) ⊢
            |==> ptsToUninit (spF + 2704#64) 16 :=
          bupd_uninit_ptsTo (spF + 2704#64) _ (by simp)
        refine reaches_bupd_focus ha90_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
        have hstk_hi : (ptsToUninit (spF + 928#64) 0x370 ∗ ptsToUninit (spF + 1808#64) 0x380 ∗
            ptsToUninit (spF + 2704#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560) ⊢
            |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
          have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
            (bupd_intro _) (bupd_intro _)
          have h2 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2704) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
            (bupd_intro _) h1
          exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
            (bupd_intro _) h2
        refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine Reaches.mono_pre (by sep_rw [hmsg_rec1, hlog_restore]; exact Entails.rfl) ?_
        exact apply_finish_504_none deps rb (statesRecvStackNeed deps contracts)
          (physAvail - contracts.keysSampledPN s) (slotsAvail - contracts.keysSampledSlN s) physAvail slotsAvail
          rb.x0 rb.x1 3#64 (.keysSampled s) c.toBytes Hself
          b1d0 b1e0 w200 b210
          (by unfold EpilogueStageOwn; sep_cancel)
          hsp hsp_bound hstk hout_al hout_bnd (Nat.sub_le _ _) (Nat.sub_le _ _)
          (by simp) hb1d0 hb1e0 hb210
          (build_keysSampled_state m.Block rb.x0 s c.toBytes Hself hout_bnd hks_rec)
          hcode hven2d5c
          (hpay_eq := by
            dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
            set_option linter.unusedSimpArgs false in
            simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
              extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr
        have hlt8 := tag.isLt
        have htag : tag.toNat = 5 := by
          have := congrArg BitVec.toNat hbr
          simp at this; omega
        have hbv : tag = 5#8 := BitVec.eq_of_toNat_eq htag
        rw [hbv] at hb5; cases hb5
  · -- `>` (`s.uc.epoch < msg.epoch`) -> `0x05d4`
    have hrecv_eq : (States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hep_gt]
    rw [hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_gt_decide hep_gt
    simp only [hd2, hd3]
    sym_block 3
    have hpc5d4 : (shiftAtomPl pl statesRecvAtom.id keysSampledEntrySubAtom.id 0x53c).atomAddr
        keysSampledEntrySubAtom.id + 0x98#64 = pl.atomAddr statesRecvAtom.id + 0x5d4#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc5d4]
    refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
      (hk := ?_)
    rw [hc_eta]
    have hown := hself_rec (rb.x1 + 8#64) (add_ofNat_bound (by omega))
    refine Reaches.mono_pre (by sep_rw [hown, hlog_restore]; exact Entails.rfl) ?_
    exact apply_exit_0x05d4 deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.keysSampledPN s) (slotsAvail - contracts.keysSampledSlN s) physAvail slotsAvail
      rb.x0 rb.x1 3#64 msg.epoch sAsCt1 selfTail sp53 b1d0 b1e0 w200 b210 b390
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hdrop_sn (Nat.sub_le _ _) (Nat.sub_le _ _)
      hout_al hout_bnd hself_bnd htail hb1d0 hb1e0 hb210 hb390 hcode hven5e8
  · -- `<` (`msg.epoch < s.uc.epoch`) -> `0x1724`
    have hrecv_eq : (States.keysSampled s : States spqrPolyApi (spqrAuthApi F)).recv K msg =
        .ok { key := none, state := .keysSampled s } := by
      have hng : ¬ (msg.epoch > s.uc.epoch) := by
        rw [gt_iff_lt, BitVec.lt_def] at *; omega
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hng, hep_lt]
    rw [hrecv_eq]
    obtain ⟨hd1, hd2, hd3, hd4⟩ := epoch_lt_decide hep_lt
    simp only [hd2, hd3]
    sym_block 3
    have hpc1724 : (shiftAtomPl pl statesRecvAtom.id keysSampledEntrySubAtom.id 0x53c).atomAddr
        keysSampledEntrySubAtom.id + 0x11e8#64 = pl.atomAddr statesRecvAtom.id + 0x1724#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1724]
    refine reaches_subAtom_in statesRecvAtom keysSampledPost2SubAtom 0x16c8 0x5c hcode rfl
      keysSampledPost2SubAtom_ok fun _ _ _ => ?_
    sym_block 6
    have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id keysSampledPost2SubAtom.id 0x16c8).atomAddr
        keysSampledPost2SubAtom.id + 0x1604#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc2ccc]
    refine reaches_refold_words63 rb.x1 8 136 264 392 { c with w6 := s.uc.epoch } rfl rfl rfl
      (hk := ?_)
    rw [hc_eta]
    have hself_free : (ptsToU64 rb.x1 .full 3#64 ∗ ptsTo (rb.x1 + 8#64) .full c.toBytes ∗
        ptsTo (rb.x1 + 512#64) .full selfTail) ⊢ |==> ptsToUninit rb.x1 0x3a0 := by
      have h2 := bupd_uninit_join_off rb.x1 (o1 := 8) (o2 := 512) (n1 := 504) (n2 := 416) (n := 920)
        (bupd_uninit_ptsTo _ c.toBytes (by simp)) (bupd_uninit_ptsTo _ selfTail htail)
      exact bupd_uninit_join_zero rb.x1 (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
    refine reaches_bupd_focus hself_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hstk0 : ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ⊢ |==> ptsToUninit spF 0x1b0 :=
      bupd_uninit_ptsTo spF (leBytes64 0#64 ++ sp53.toBytes) (by simp)
    refine reaches_bupd_focus hstk0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have ha90_free : ptsTo (spF + 2704#64) .full (leBytes64 c.w4 ++ leBytes64 c.w5) ⊢
        |==> ptsToUninit (spF + 2704#64) 16 :=
      bupd_uninit_ptsTo (spF + 2704#64) _ (by simp)
    refine reaches_bupd_focus ha90_free ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hstk_hi : (ptsToUninit (spF + 928#64) 0x370 ∗ ptsToUninit (spF + 1808#64) 0x380 ∗
        ptsToUninit (spF + 2704#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560) ⊢
        |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
      have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
        (bupd_intro _) (bupd_intro _)
      have h2 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2704) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
        (bupd_intro _) h1
      exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
        (bupd_intro _) h2
    refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre (by sep_rw [hlog_restore]; exact Entails.rfl) ?_
    exact apply_finish_504_none deps rb (statesRecvStackNeed deps contracts)
      (physAvail - contracts.keysSampledPN s) (slotsAvail - contracts.keysSampledSlN s) physAvail slotsAvail
      rb.x0 rb.x1 3#64 (.keysSampled s) c.toBytes Hself
      b1d0 b1e0 w200 b210
      (by unfold EpilogueStageOwn; sep_cancel)
      hsp hsp_bound hstk hout_al hout_bnd (Nat.sub_le _ _) (Nat.sub_le _ _)
      (by simp) hb1d0 hb1e0 hb210
      (build_keysSampled_state m.Block rb.x0 s c.toBytes Hself hout_bnd hks_rec)
      hcode hven2d5c
      (hpay_eq := by
        dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
        set_option linter.unusedSimpArgs false in
        simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
          extract_append64_lo, extract_append64_hi, List.append_assoc, hc_ep])

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeys
