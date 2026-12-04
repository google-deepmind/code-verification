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
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleFold

/-!
# SPQR v1.6.0 `States::recv` `ekReceivedCt1Sampled` Core Engine (`StatesRecvArmSimpleEkCore`)

Shared entry (`0x0964`), stale/non-ack self-return join (`0x1ac8`), and epoch-trichotomy engine
(`ekRecv_core_ok`) for both `arm_ekReceivedCt1Sampled_ok` and
`arm_ekReceivedCt1Sampled_ct1Ack_reaches` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkCore

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Message States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn relocatable_polyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn ChunkedEkReceivedCt1SampledOwn StatesOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  leBytes128_length bs_split ptsTo_merge_off
  epoch_trichotomy epoch_gt_decide epoch_lt_decide
  reaches_open_exists reaches_pure_focus reaches_reloc_focus
  reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn states_recv_apply_ret states_recv_ok_epilogue
  epilogueStateBytes epilogueStateBytes_length ValidRecvTagEntry
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  codeCtx_statesRecv ven_statesRecv reaches_subAtom_focus
  stackNeed_ge_frame callee_simple_stack_bounds
  reclaim_prologue_frame merge_epilogue_upper_uninit spF_bounds
  RecvPostOut pack_recvPostOut_epochErr pack_recvPostOut_ok_none
  states_recv_arm_enter
  Words448 Words448LdpQOwnOff Words448InRegs
  words448_of_bytes words448OwnOff_eq words448OwnOff_reclaim
  words448LdpQOwnOff_eq epilogueStateBytes_eq_448
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub (
  ekRecvEntrySubAtom ekRecvEntrySubAtom_ok
  ekRecvAckSelfSubAtom ekRecvAckSelfSubAtom_ok
  readSlice16_pair64 word64_pair64_lo word64_pair64_hi
  epoch_eq_decide reaches_bind_regs split_72_slots take536_of_448
  pack_chunkedEkRecvOwn ekRecv_ack_1858_reaches
)

attribute [local simp] dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Block Theorem: Self-Return Join (`0x1ac8..0x1af0 -> 0x2ccc`) -/

private theorem ekRecv_self_1ac8_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPred msgTail : SepProp)
    (physAvail slotsAvail : Nat)
    (rb rS : MachineRegs)
    (spill424 b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : Words448) (e0 e8 e16 e24 e48 : BitVec 64) (eq32 eq56 : BitVec 128)
    (bsEnc bsAuth bsEs bsEk bsCt1 tail : List (BitVec 8))
    (Henc Hauth Hes Hek Hct1 : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1)
    (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hmsg_eq : msgPred = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail))
    (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hbsEs : bsEs.length = 24) (hbsEk : bsEk.length = 24) (hbsCt1 : bsCt1.length = 24)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (he72_eq : bsEs ++ (bsEk ++ bsCt1) =
      (leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++
      (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56)))
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct1)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hrecEs : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEs ∗ Hes ⊢ SpqrByteVecOwn m.Block d .full s.uc.es)
    (hrecEk : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEk ∗ Hek ⊢ SpqrByteVecOwn m.Block d .full s.uc.ek)
    (hrecCt1 : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsCt1 ∗ Hct1 ⊢ SpqrByteVecOwn m.Block d .full s.uc.ct1)
    (hself_rec_all :
      (ptsToU64 selfPtr .full 10#64 ∗ Words448LdpQOwnOff selfPtr 8 u ∗
       ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
       ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
       ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
       ptsTo (selfPtr + 512#64) .full (leBytes128 eq56) ∗ ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 536#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928)
    (ha90_rec :
      (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
    (hrecv : States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ekReceivedCt1Sampled s })
    (hrsp : rS.sp = rb.sp - 0x10a0#64) (hx1 : rS.x1 = selfPtr) (hx2 : rS.x2 = e48)
    (hx12 : rS.x12 = outPtr + 0x108#64) (hx19 : rS.x19 = outPtr)
    (hx27 : rS.x27 = e24) (hx28 : rS.x28 = e16)
    (hregsS : Words448InRegs rS u.w72 u.w8 u) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1ac8#64)
      (ctx ∗ regsOwn rS ∗ msgTail ∗
        (ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
         EpilogueStageOwn (rb.sp - 0x10a0#64) e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210 b390 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272 ∗
         FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
         ptsToUninit outPtr 960 ∗
         (ptsToU64 selfPtr .full 10#64 ∗ Words448LdpQOwnOff selfPtr 8 u ∗
          ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
          ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
          ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
          ptsTo (selfPtr + 512#64) .full (leBytes128 eq56) ∗ ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
          ptsTo (selfPtr + 536#64) .full tail) ∗
         (Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1) ∗
         ptsToU64 msgPtr dqMsg msg.epoch ∗ m.Heap physAvail slotsAvail ∗
         ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  have hrS_eq :
      rS =
        { rS with
          sp := rb.sp - 0x10a0#64, x1 := selfPtr, x2 := e48,
          x12 := outPtr + 0x108#64, x19 := outPtr, x27 := e24, x28 := e16 } := by
    cases rS; dsimp only at hrsp hx1 hx2 hx12 hx19 hx27 hx28 ⊢
    subst hrsp; subst hx1; subst hx2; subst hx12; subst hx19; subst hx27; subst hx28; rfl
  rw [hrS_eq]
  rcases bs_split (bs := b210) (n1 := 16) (n2 := 360) (by omega) with ⟨b210_a, b210_r, hb210_a, hb210_r, rfl⟩
  rcases bs_split (bs := b210_r) (n1 := 8) (n2 := 352) (by omega) with ⟨b210_b, b210_hi, hb210_b, hb210_hi, rfl⟩
  have hb210_split :
      ptsTo ((rb.sp - 0x10a0#64) + 0x210#64) .full (b210_a ++ (b210_b ++ b210_hi)) =
      (ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full b210_a ∗
       ptsTo ((rb.sp - 0x10a0#64) + 544#64) .full b210_b ∗
       ptsTo ((rb.sp - 0x10a0#64) + 552#64) .full b210_hi) := by
    rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 528 544 b210_a _ (by simp [hb210_a]) (by simp [hb210_a, hb210_b, hb210_hi]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 544 552 b210_b b210_hi (by simp [hb210_b]) (by simp [hb210_b, hb210_hi])]
  unfold EpilogueStageOwn; rw [hb210_split]
  refine reaches_subAtom_focus statesRecvAtom ekRecvAckSelfSubAtom 0x195c 0x16c hcode rfl
    ekRecvAckSelfSubAtom_ok fun hsubS _ _ => ?_
  sym_steps 11
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hpc_ep : (shiftAtomPl pl statesRecvAtom.id ekRecvAckSelfSubAtom.id 0x195c).atomAddr
      ekRecvAckSelfSubAtom.id + 0x1370#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ep]
  let b210' := leBytes128 eq56 ++ (leBytes64 s.uc.epoch ++ b210_hi)
  have hb210'_len : b210'.length = 376 := by simp [b210', hb210_hi]
  have hb210_merge :
      (ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full (leBytes128 eq56) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 544#64) .full (leBytes64 s.uc.epoch) ∗
       ptsTo ((rb.sp - 0x10a0#64) + 552#64) .full b210_hi) =
      ptsTo ((rb.sp - 0x10a0#64) + 0x210#64) .full b210' := by
    dsimp only [b210']
    rw [← ptsTo_merge_off (rb.sp - 0x10a0#64) 528 544 (leBytes128 eq56) _ rfl (by simp [hb210_hi]),
        ← ptsTo_merge_off (rb.sp - 0x10a0#64) 544 552 (leBytes64 s.uc.epoch) b210_hi rfl (by simp [hb210_hi])]
  sep_rw [hself_rec_all]
  sep_rw [ha90_rec]
  sep_rw [bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (n := 0x1b0) (by simp [hspill])]
  let Hall := Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1
  refine Reaches.mono_pre ?_
    (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
      e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210' (leBytes128 eq32)
      (rest := Hall ∗ ptsToUninit selfPtr 928 ∗ msgPred ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      hout_al hout_bnd hb1d0 hb1e0 hb210'_len (leBytes128_length eq32) hcode (ven_statesRecv hpl 0x2d5c)
      (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
        e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210' (leBytes128 eq32) (.ekReceivedCt1Sampled s)
        msgPred (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        physAvail slotsAvail
        hrecv (by rw [hrCur]; dsimp only; decide) (Nat.sub_le _ _) (Nat.sub_le _ _) hout_bnd hb1d0 ?_))
  · have hm_fold : (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail) ⊢ msgPred := by
      rw [hmsg_eq]; exact pure_sepConj_intro_left hmsg48 Entails.rfl
    have hl_fold : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    sep_rw [hm_fold]; sep_rw [hl_fold]
    unfold EpilogueStageOwn
    rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64), ← hb210_merge]
    dsimp only [Hall]; unfold ptsToU64; sep_frame
  · have h448 := epilogueStateBytes_eq_448 rCur e8 u.w72 e0 u.w8 b1e0 w200 b210' (leBytes128 eq32) u
      (by rw [hrCur]; exact hregsS)
    have hx21_cur : rCur.x21 = 10#64 := by rw [hrCur]; rfl
    have hx28_cur : rCur.x28 = e16 := by rw [hrCur]
    have hx20_cur : rCur.x20 = e24 := by rw [hrCur]
    have hx2_cur : rCur.x2 = e48 := by rw [hrCur]
    have hlen_ep := epilogueStateBytes_length rCur e8 u.w72 e0 u.w8 b1e0 w200 b210' (leBytes128 eq32)
      hb1e0 hb210'_len (leBytes128_length eq32)
    let pay528 := (bsEnc ++ bsAuth) ++ ((bsEs ++ (bsEk ++ bsCt1)) ++ leBytes64 s.uc.epoch)
    refine pack_tagged_statesOwn m.Block outPtr 10#64 528 (.ekReceivedCt1Sampled s) _ pay528 Hall
      hlen_ep (by decide) (by simp [pay528, hbsEnc, hbsAuth, hbsEs, hbsEk, hbsCt1])
      (by
        rw [h448, hx21_cur, hx28_cur, hx20_cur, hx2_cur]
        dsimp only [b210']
        simpa only [pay528, ← hu_eq, he72_eq, List.append_assoc] using
          take536_of_448 10#64 e0 e8 e16 e24 e48 s.uc.epoch eq32 eq56 u _)
      ?_
    unfold StatesOwn; dsimp only [Nat.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro
      (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 392⌝ ∗
        ptsToU64 outPtr .full 10#64 ∗
        ChunkedEkReceivedCt1SampledOwn m.Block (outPtr + 8#64) .full s ∗
        ptsTo (outPtr + 0x218#64) .full tl)
      ((epilogueStateBytes rCur e8 u.w72 e0 u.w8 b1e0 w200 b210' (leBytes128 eq32)).drop 536))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
    have hchk := pack_chunkedEkRecvOwn m.Block (outPtr + 8#64) s bsEnc bsAuth bsEs bsEk bsCt1
      Henc Hauth Hes Hek Hct1 (add_ofNat_bound (n1 := 8) (n2 := 528) (by omega))
      hbsEnc hbsAuth hbsEs hbsEk hbsCt1 hrecEnc hrecAuth hrecEs hrecEk hrecCt1
    exact sepConj_mono_right _ (sepConj_mono hchk Entails.rfl)

private theorem ekRecv_gt_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPred msgTail : SepProp) (physAvail slotsAvail : Nat) (rb : MachineRegs)
    (w8 w9 w10 w11 : BitVec 64) (ps0 : PState) (spill424 : List (BitVec 8)) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : Words448) (e0 e8 e16 e24 e48 : BitVec 64) (eq32 eq56 : BitVec 128)
    (bsEnc bsAuth bsEs bsEk bsCt1 tail : List (BitVec 8)) (Henc Hauth Hes Hek Hct1 : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hdropEk_sub : deps.dropEkRecvCt1SampledSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (_hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (_hmsg_al : msgPtr.toNat % 8 = 0) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hlog_le : logVal.toNat ≤ 1)
    (hmsg_eq : msgPred = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail))
    (htail : tail.length = 392) (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32) (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hbsEs : bsEs.length = 24) (hbsEk : bsEk.length = 24) (hbsCt1 : bsCt1.length = 24)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (he72_eq : bsEs ++ (bsEk ++ bsCt1) =
      (leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++ (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56)))
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct1)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hrecEs : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEs ∗ Hes ⊢ SpqrByteVecOwn m.Block d .full s.uc.es)
    (hrecEk : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEk ∗ Hek ⊢ SpqrByteVecOwn m.Block d .full s.uc.ek)
    (hrecCt1 : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsCt1 ∗ Hct1 ⊢ SpqrByteVecOwn m.Block d .full s.uc.ct1)
    (ha90_rec : (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗ ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272) ⊢ |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
    (hgt : s.uc.epoch < msg.epoch) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0964#64)
      ((Words448LdpQOwnOff selfPtr 8 u ∗
        ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
        ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
        ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
        ptsTo (selfPtr + 512#64) .full (leBytes128 eq56)) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3808#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272 ∗
       (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail) ∗ ctx ∗
       regsOwn { rb with
         x0 := outPtr, x1 := selfPtr, x2 := msgPtr, x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := outPtr + 0x108#64,
         x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := 10#64,
         x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr, x24 := (rb.sp - 0x10a0#64) + 0xee0#64,
         x25 := (rb.sp - 0x10a0#64) + 0x3a0#64, x26 := (rb.sp - 0x10a0#64) + 0x818#64,
         x27 := (rb.sp - 0x10a0#64) + 0xa90#64, x28 := selfPtr + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
         sp := rb.sp - 0x10a0#64, pstate := ps0 } ∗
       ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ ptsToU64 selfPtr .full 10#64 ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 536#64) .full tail ∗
       (Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1) ∗ m.Heap physAvail slotsAvail ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  rcases epoch_gt_decide hgt with ⟨hd1, hd2, hd3, hd4⟩
  have hgt' : msg.epoch > s.epoch := hgt
  have hrecv : States.recv K (.ekReceivedCt1Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
    dsimp only [States.recv]; simp only [hgt', ↓reduceIte]
  refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
  refine reaches_subAtom_focus statesRecvAtom ekRecvEntrySubAtom 0x964 0 hcode rfl
    ekRecvEntrySubAtom_ok fun hsub _ liftAtom => ?_
  have hvenB8 : (shiftAtomPl pl statesRecvAtom.id ekRecvEntrySubAtom.id 0x964).veneerAt
      ekRecvEntrySubAtom.id 0xb8 = none := shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0xa1c)
  unfold Words448LdpQOwnOff EpilogueStageOwn FrameSavedOwn
  simp only [Nat.reduceAdd]
  sym_steps 10; sym_steps 10; sym_steps 10; sym_steps 10; sym_steps 6
  fold_words448_ldpQ selfPtr 8 u
  have hm528 :
      (Words448LdpQOwnOff selfPtr 8 u ∗
       ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
       ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
       ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
       ptsTo (selfPtr + 512#64) .full (leBytes128 eq56) ∗ ptsToU64 (selfPtr + 528#64) .full s.uc.epoch) =
      ptsTo (selfPtr + 8#64) .full
        ((bsEnc ++ bsAuth) ++ ((bsEs ++ (bsEk ++ bsCt1)) ++ leBytes64 s.uc.epoch)) := by
    rw [← words448LdpQOwnOff_eq selfPtr 8 u, words448OwnOff_eq selfPtr 8 u, ← hu_eq, he72_eq,
        ← ptsTo_merge_off selfPtr 8 408 bsEnc bsAuth (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth])]
    unfold ptsToU64; simp only [List.append_assoc]
    rw [← ptsTo_merge_off selfPtr 8 408 bsEnc _
          (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth]),
        ← ptsTo_merge_off selfPtr 408 456 bsAuth _
          (by simp [hbsAuth]) (by simp [hbsAuth]),
        ← ptsTo_merge_off selfPtr 456 464 (leBytes64 e0) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 464 472 (leBytes64 e8) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 472 480 (leBytes64 e16) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 480 488 (leBytes64 e24) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 488 504 (leBytes128 eq32) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 504 512 (leBytes64 e48) _ rfl (by simp),
        ← ptsTo_merge_off selfPtr 512 528 (leBytes128 eq56) _ rfl (by simp)]
    simp only [Carbon.sepConj_assoc]
  have hpack_self := pack_chunkedEkRecvOwn m.Block (selfPtr + 8#64) s bsEnc bsAuth bsEs bsEk bsCt1
    Henc Hauth Hes Hek Hct1 (add_ofNat_bound (n1 := 8) (n2 := 528) (by omega))
    hbsEnc hbsAuth hbsEs hbsEk hbsCt1 hrecEnc hrecAuth hrecEs hrecEk hrecCt1
  sep_rw [Entails.of_eq hm528]
  sep_rw [hpack_self]
  sym_call (liftAtom (deps.drop_chunked_ek_recv_ct1_sampled_ok (selfPtr + 8#64) s physAvail slotsAvail) (by decide))
  refine reaches_open_exists fun physAfter => ?_
  refine reaches_pure_focus (φ := physAvail ≤ physAfter)
    (hperm := by sep_frame; try exact Entails.rfl) fun hpa_le => ?_
  sym_steps 1
  have hpc_ret : (shiftAtomPl pl statesRecvAtom.id ekRecvEntrySubAtom.id 0x964).atomAddr
      ekRecvEntrySubAtom.id + 0x2420#64 = pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ret]
  have hself_u_rec :
      (ptsToU64 selfPtr .full 10#64 ∗ ptsToUninit (selfPtr + 8#64) 0x210 ∗
       ptsTo (selfPtr + 536#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928 := by
    have u1 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 536) (n1 := 528) (n2 := 392) (n := 920)
      (bupd_intro _) (bupd_uninit_ptsTo _ tail htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 10#64) u1
  sep_rw [hself_u_rec]
  sep_rw [ha90_rec]
  refine reaches_bupd_focus
    (A := ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
    (reclaim_prologue_frame (rb.sp - 0x10a0#64) spill424 e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210 b390
      hspill hb1d0 hb1e0 hb210 hb390) ?_
    (by unfold EpilogueStageOwn ptsToU64; sep_frame; try exact Entails.rfl)
  have hpack_err := pack_recvPostOut_epochErr (F := F) m.Heap m.Block outPtr selfPtr msg.epoch
    pad7 pad8 tail928 msgPred (LogFilterOff pl dqLog logVal)
    physAvail slotsAvail
    (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
    (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
    physAfter slotsAvail
    hrecv (Nat.le_trans (Nat.sub_le _ _) hpa_le) (Nat.sub_le _ _) hout_bnd hp7 hp8 ht928
  have hpost :
      ((ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
        ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
        ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928) ∗
       ptsToUninit selfPtr 928 ∗ (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail) ∗
       m.Heap physAfter slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
      RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) := by
    have hm_fold : (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail) ⊢ msgPred := by
      rw [hmsg_eq]; exact pure_sepConj_intro_left hmsg48 Entails.rfl
    have hl_fold : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    sep_rw [hm_fold]; sep_rw [hl_fold]
    exact Entails.trans (by sep_perm) hpack_err
  unfold ptsToU64 ptsToU8 vecNoneNicheWord at hpost
  have hb8 : [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64))] = [4#8] := rfl
  exact states_recv_apply_ret rb (statesRecvStackNeed deps contracts) hsp16 hsp_bnd hstk hcode
    (postOut := _) (by rw [hb8]; sep_rw [hpost]; unfold FrameSavedOwn; sep_frame) rfl

private theorem ekRecv_lt_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPred msgTail : SepProp) (physAvail slotsAvail : Nat) (rb : MachineRegs)
    (w8 w9 w10 w11 : BitVec 64) (ps0 : PState) (spill424 : List (BitVec 8)) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (u : Words448) (e0 e8 e16 e24 e48 : BitVec 64) (eq32 eq56 : BitVec 128)
    (bsEnc bsAuth bsEs bsEk bsCt1 tail : List (BitVec 8)) (Henc Hauth Hes Hek Hct1 : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl) (hpl : SpqrRecvPlacement pl)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts) (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64) (hlog_le : logVal.toNat ≤ 1) (hmsg48 : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hmsg_eq : msgPred = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail))
    (hspill : spill424.length = 424)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32) (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hbsEnc : bsEnc.length = 400) (hbsAuth : bsAuth.length = 48)
    (hbsEs : bsEs.length = 24) (hbsEk : bsEk.length = 24) (hbsCt1 : bsCt1.length = 24)
    (hu_eq : bsEnc ++ bsAuth = u.toBytes)
    (he72_eq : bsEs ++ (bsEk ++ bsCt1) =
      (leBytes64 e0 ++ (leBytes64 e8 ++ (leBytes64 e16 ++ leBytes64 e24))) ++ (leBytes128 eq32 ++ (leBytes64 e48 ++ leBytes128 eq56)))
    (hrecEnc : ∀ d, d.toNat + 400 ≤ 2 ^ 64 → ptsTo d .full bsEnc ∗ Henc ⊢ PolyEncoderOwn m.Block d .full s.sending_ct1)
    (hrecAuth : ∀ d, d.toNat + 48 ≤ 2 ^ 64 → ptsTo d .full bsAuth ∗ Hauth ⊢ AuthenticatorOwn m.Block d .full s.uc.auth)
    (hrecEs : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEs ∗ Hes ⊢ SpqrByteVecOwn m.Block d .full s.uc.es)
    (hrecEk : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsEk ∗ Hek ⊢ SpqrByteVecOwn m.Block d .full s.uc.ek)
    (hrecCt1 : ∀ d, d.toNat + 24 ≤ 2 ^ 64 → ptsTo d .full bsCt1 ∗ Hct1 ⊢ SpqrByteVecOwn m.Block d .full s.uc.ct1)
    (hself_rec_all : (ptsToU64 selfPtr .full 10#64 ∗ Words448LdpQOwnOff selfPtr 8 u ∗
       ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
       ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
       ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
       ptsTo (selfPtr + 512#64) .full (leBytes128 eq56) ∗ ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
       ptsTo (selfPtr + 536#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928)
    (ha90_rec : (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗ ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272) ⊢ |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570)
    (hlt : msg.epoch < s.uc.epoch) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0964#64)
      ((Words448LdpQOwnOff selfPtr 8 u ∗
        ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
        ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
        ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
        ptsTo (selfPtr + 512#64) .full (leBytes128 eq56)) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2704#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3808#64) 16 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272 ∗
       (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail) ∗ ctx ∗
       regsOwn { rb with
         x0 := outPtr, x1 := selfPtr, x2 := msgPtr, x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := outPtr + 0x108#64,
         x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := 10#64,
         x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr, x24 := (rb.sp - 0x10a0#64) + 0xee0#64,
         x25 := (rb.sp - 0x10a0#64) + 0x3a0#64, x26 := (rb.sp - 0x10a0#64) + 0x818#64,
         x27 := (rb.sp - 0x10a0#64) + 0xa90#64, x28 := selfPtr + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
         sp := rb.sp - 0x10a0#64, pstate := ps0 } ∗
       ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ ptsToU64 selfPtr .full 10#64 ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 536#64) .full tail ∗
       (Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1) ∗ m.Heap physAvail slotsAvail ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  rcases epoch_lt_decide hlt with ⟨hd1, hd2, hd3, hd4⟩
  have hnot_gt : ¬ (msg.epoch > s.epoch) := by
    change ¬ (s.uc.epoch < msg.epoch); rw [BitVec.lt_def] at hlt ⊢; omega
  have hlt' : msg.epoch < s.epoch := hlt
  have hrecv : States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ekReceivedCt1Sampled s } := by
    dsimp only [States.recv]; simp only [hnot_gt, hlt', ↓reduceIte]
  refine reaches_subAtom_focus statesRecvAtom ekRecvEntrySubAtom 0x964 0 hcode rfl
    ekRecvEntrySubAtom_ok fun hsub _ _ => ?_
  unfold Words448LdpQOwnOff EpilogueStageOwn
  simp only [Nat.reduceAdd]
  sym_steps 10; sym_steps 10; sym_steps 10; sym_steps 11
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hpc_1ac8 : (shiftAtomPl pl statesRecvAtom.id ekRecvEntrySubAtom.id 0x964).atomAddr
      ekRecvEntrySubAtom.id + 0x1164#64 = pl.atomAddr statesRecvAtom.id + 0x1ac8#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_1ac8]
  refine Reaches.mono_pre
    (by unfold Words448LdpQOwnOff EpilogueStageOwn; sep_frame)
    (ekRecv_self_1ac8_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg msgPred msgTail physAvail slotsAvail rb rCur
      spill424 b1d0 b1e0 w200 b210 b390 u e0 e8 e16 e24 e48 eq32 eq56
      bsEnc bsAuth bsEs bsEk bsCt1 tail Henc Hauth Hes Hek Hct1
      hcode hpl hstk hsp16 hsp_bnd
      hout_al hout_bnd hself_bnd hlog_le hmsg48 hmsg_eq
      hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hbsEs hbsEk hbsCt1
      hu_eq he72_eq hrecEnc hrecAuth hrecEs hrecEk hrecCt1
      hself_rec_all ha90_rec hrecv
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
      (by rw [hrCur]; exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-! ## 2. Shared Core Engine (`ekRecv_core_ok`) -/

theorem ekRecv_core_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPred msgTail : SepProp)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (hmsg_split : msgPred = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgTail))
    (hdisp :
      ∀ (rb rEq : MachineRegs) (postGoal : BitVec 64 → SepProp) (invEq : SepProp),
        msg.epoch = s.uc.epoch →
        (!(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic) = true →
        rEq.sp = rb.sp - 0x10a0#64 → rEq.x23 = msgPtr →
        (States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ekReceivedCt1Sampled s } →
          ∀ rS : MachineRegs,
            rS.sp = rEq.sp → rS.x1 = rEq.x1 → rS.x2 = rEq.x2 →
            rS.x12 = rEq.x12 → rS.x19 = rEq.x19 → rS.x27 = rEq.x27 → rS.x28 = rEq.x28 →
            (∀ u, Words448InRegs rEq u.w72 u.w8 u → Words448InRegs rS u.w72 u.w8 u) →
            Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1ac8#64)
              (ctx ∗ regsOwn rS ∗ msgTail ∗ invEq) postGoal) →
        ((match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true →
          ∀ rA : MachineRegs,
            rA.sp = rEq.sp → rA.x2 = rEq.x2 → rA.x19 = rEq.x19 →
            rA.x20 = rEq.x20 → rA.x22 = rEq.x22 → rA.x24 = rEq.x24 →
            rA.x25 = rEq.x25 → rA.x27 = rEq.x27 → rA.x28 = rEq.x28 →
            (∀ u, Words448InRegs rEq u.w72 u.w8 u → Words448InRegs rA u.w72 u.w8 u) →
            Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1858#64)
              (ctx ∗ regsOwn rA ∗ msgTail ∗ invEq) postGoal) →
        Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1838#64)
          (ctx ∗ regsOwn rEq ∗ msgTail ∗ invEq) postGoal) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗ msgPred ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg) msgPred
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) } := by
  have hcode := codeCtx_statesRecv hctx
  have hstk := stackNeed_ge_frame deps contracts
  rcases callee_simple_stack_bounds deps contracts with ⟨_, _, _, _, hdropEk_sub, _, hekAck_sub⟩
  refine states_recv_arm_enter deps contracts outPtr selfPtr msgPtr dqLog logVal
    (.ekReceivedCt1Sampled s) msg msgPred
    (∃ₛ tail : List (BitVec 8), ⌜tail.length = 392⌝ ∗
      ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 0x218#64) .full tail)
    10#64 0x0964#64 physAvail slotsAvail hctx (by unfold ValidRecvTagEntry; decide)
    (by
      unfold StatesOwn; apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨_, htl⟩
      exact sepConj_mono_right _
        (Entails.trans (pure_sepConj_intro_left htl Entails.rfl)
          (sepExists_intro
            (fun tl => ⌜tl.length = 392⌝ ∗
              ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
              ptsTo (selfPtr + 0x218#64) .full tl) tail))) ?_
  intro rb hsp16 _ hout_al hout_bnd _ hself_al hself_bnd
    _ hmsg_al hmsg_bnd hnpanic hphys_le hslots_le hlog_le
    w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  refine reaches_open_exists fun tail => ?_
  refine reaches_pure_focus (φ := tail.length = 392) (hperm := by sep_frame; try exact Entails.rfl) fun htail => ?_
  unfold ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x210 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  refine reaches_pure_focus (φ := ((selfPtr + 8#64) + 0x190#64).toNat + 0x80 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hmsg_eq := hmsg_split; sep_rw [Entails.of_eq hmsg_eq]
  refine reaches_pure_focus (φ := msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hperm := by sep_frame; try exact Entails.rfl) fun hmsg48 => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 8#64) (relocatable_polyEncoderOwn m.Block s.sending_ct1)
    (add_ofNat_bound (n1 := 8) (n2 := 400) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsEnc Henc hbsEnc hrecEnc => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 408#64) (relocatable_authenticatorOwn m.Block s.uc.auth)
    (add_ofNat_bound (n1 := 408) (n2 := 48) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsAuth Hauth hbsAuth hrecAuth => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 456#64) (relocatable_spqrByteVecOwn m.Block s.uc.es)
    (add_ofNat_bound (n1 := 456) (n2 := 24) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsEs Hes hbsEs hrecEs => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 480#64) (relocatable_spqrByteVecOwn m.Block s.uc.ek)
    (add_ofNat_bound (n1 := 480) (n2 := 24) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsEk Hek hbsEk hrecEk => ?_
  refine reaches_reloc_focus (ptr := selfPtr + 504#64) (relocatable_spqrByteVecOwn m.Block s.uc.ct1)
    (add_ofNat_bound (n1 := 504) (n2 := 24) (by omega)) (hperm := by sep_frame; try exact Entails.rfl) fun bsCt1 Hct1 hbsCt1 hrecCt1 => ?_
  rcases words448_of_bytes (bs := bsEnc ++ bsAuth) (by simp [hbsEnc, hbsAuth]) with ⟨u, hu_eq⟩
  rcases split_72_slots (bs := bsEs ++ (bsEk ++ bsCt1)) (by simp [hbsEs, hbsEk, hbsCt1]) with
    ⟨e0, e8, e16, e24, eq32, e48, eq56, he72_eq⟩
  have hm_self :
      (ptsTo (selfPtr + 8#64) .full bsEnc ∗ ptsTo (selfPtr + 408#64) .full bsAuth ∗
       ptsTo (selfPtr + 456#64) .full bsEs ∗ ptsTo (selfPtr + 480#64) .full bsEk ∗
       ptsTo (selfPtr + 504#64) .full bsCt1) =
      (Words448LdpQOwnOff selfPtr 8 u ∗
       ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
       ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
       ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
       ptsTo (selfPtr + 512#64) .full (leBytes128 eq56)) := by
    rw [← words448LdpQOwnOff_eq selfPtr 8 u, words448OwnOff_eq selfPtr 8 u, ← hu_eq,
        ← ptsTo_merge_off selfPtr 8 408 bsEnc bsAuth (by simp [hbsEnc]) (by simp [hbsEnc, hbsAuth])]
    have h72 :
        (ptsTo (selfPtr + 456#64) .full bsEs ∗ ptsTo (selfPtr + 480#64) .full bsEk ∗
         ptsTo (selfPtr + 504#64) .full bsCt1) =
        (ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
         ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
         ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
         ptsTo (selfPtr + 512#64) .full (leBytes128 eq56)) := by
      rw [ptsTo_merge_off selfPtr 480 504 bsEk bsCt1 (by simp [hbsEk]) (by simp [hbsEk, hbsCt1]),
          ptsTo_merge_off selfPtr 456 480 bsEs _ (by simp [hbsEs]) (by simp [hbsEs, hbsEk, hbsCt1]),
          he72_eq]; simp only [List.append_assoc]
      rw [← ptsTo_merge_off selfPtr 456 464 (leBytes64 e0) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 464 472 (leBytes64 e8) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 472 480 (leBytes64 e16) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 480 488 (leBytes64 e24) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 488 504 (leBytes128 eq32) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 504 512 (leBytes64 e48) _ rfl (by simp)]
    rw [Carbon.sepConj_assoc, h72, ← Carbon.sepConj_assoc]
  sep_rw [Entails.of_eq hm_self]
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 2704#64) 16 1376 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (((rb.sp - 0x10a0#64) + 2704#64) + 16#64) 1088 288 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((((rb.sp - 0x10a0#64) + 2704#64) + 16#64) + 1088#64) 16 272 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let Hall := Henc ∗ Hauth ∗ Hes ∗ Hek ∗ Hct1
  let selfSlots :=
    ptsToU64 selfPtr .full 10#64 ∗ Words448LdpQOwnOff selfPtr 8 u ∗
    ptsTo (selfPtr + 456#64) .full (leBytes64 e0) ∗ ptsTo (selfPtr + 464#64) .full (leBytes64 e8) ∗
    ptsTo (selfPtr + 472#64) .full (leBytes64 e16) ∗ ptsTo (selfPtr + 480#64) .full (leBytes64 e24) ∗
    ptsTo (selfPtr + 488#64) .full (leBytes128 eq32) ∗ ptsTo (selfPtr + 504#64) .full (leBytes64 e48) ∗
    ptsTo (selfPtr + 512#64) .full (leBytes128 eq56) ∗ ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
    ptsTo (selfPtr + 536#64) .full tail
  have hself_rec_all : selfSlots ⊢ |==> ptsToUninit selfPtr 928 := by
    dsimp only [selfSlots]; rw [← words448LdpQOwnOff_eq selfPtr 8 u]
    have j0 := bupd_uninit_join_off selfPtr (o1 := 528) (o2 := 536) (n1 := 8) (n2 := 392) (n := 400) (bupd_uninit_u64 _ s.uc.epoch) (bupd_uninit_ptsTo _ tail htail)
    have j1 := bupd_uninit_join_off selfPtr (o1 := 512) (o2 := 528) (n1 := 16) (n2 := 400) (n := 416) (bupd_uninit_ptsTo _ _ (leBytes128_length eq56)) j0
    have j2 := bupd_uninit_join_off selfPtr (o1 := 504) (o2 := 512) (n1 := 8) (n2 := 416) (n := 424) (bupd_uninit_u64 _ e48) j1
    have j3 := bupd_uninit_join_off selfPtr (o1 := 488) (o2 := 504) (n1 := 16) (n2 := 424) (n := 440) (bupd_uninit_ptsTo _ _ (leBytes128_length eq32)) j2
    have j4 := bupd_uninit_join_off selfPtr (o1 := 480) (o2 := 488) (n1 := 8) (n2 := 440) (n := 448) (bupd_uninit_u64 _ e24) j3
    have j5 := bupd_uninit_join_off selfPtr (o1 := 472) (o2 := 480) (n1 := 8) (n2 := 448) (n := 456) (bupd_uninit_u64 _ e16) j4
    have j6 := bupd_uninit_join_off selfPtr (o1 := 464) (o2 := 472) (n1 := 8) (n2 := 456) (n := 464) (bupd_uninit_u64 _ e8) j5
    have j7 := bupd_uninit_join_off selfPtr (o1 := 456) (o2 := 464) (n1 := 8) (n2 := 464) (n := 472) (bupd_uninit_u64 _ e0) j6
    have j8 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 456) (n1 := 448) (n2 := 472) (n := 920) (words448OwnOff_reclaim selfPtr 8 u) j7
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 10#64) j8
  have ha90_rec :
      (ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
       ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272) ⊢
        |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 := by
    have a1 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 3808) (o2 := 3824) (n1 := 16) (n2 := 272) (n := 288)
      (bupd_uninit_ptsTo _ _ (leBytes128_length eq56)) (bupd_intro _)
    have a2 := bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2720) (o2 := 3808) (n1 := 1088) (n2 := 288) (n := 1376)
      (bupd_intro _) a1
    exact bupd_uninit_join_off (rb.sp - 0x10a0#64) (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 1376) (n := 1392)
      (bupd_uninit_ptsTo _ _ (leBytes128_length eq32)) a2
  let invEq :=
    ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
    EpilogueStageOwn (rb.sp - 0x10a0#64) e8 u.w72 e0 u.w8 b1d0 b1e0 w200 b210 b390 ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
    ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes128 eq32) ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 1088 ∗
    ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes128 eq56) ∗
    ptsToUninit ((rb.sp - 0x10a0#64) + 3824#64) 272 ∗
    FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
    ptsToUninit outPtr 960 ∗ selfSlots ∗ Hall ∗
    ptsToU64 msgPtr dqMsg msg.epoch ∗ m.Heap physAvail slotsAvail ∗
    ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal
  rcases epoch_trichotomy msg.epoch s.uc.epoch with heq | hgt | hlt
  · -- Case 1: `msg.epoch = s.uc.epoch` -> `0x1838`
    rcases epoch_eq_decide heq with ⟨hd1, hd2, hd3, hd4⟩
    refine reaches_subAtom_focus statesRecvAtom ekRecvEntrySubAtom 0x964 0 hcode rfl
      ekRecvEntrySubAtom_ok fun hsub _ _ => ?_
    unfold Words448LdpQOwnOff EpilogueStageOwn
    simp only [Nat.reduceAdd]
    sym_steps 10; sym_steps 10; sym_steps 10; sym_steps 9
    refine reaches_bind_regs fun rEq hrEq => ?_
    have hpc_1838 : (shiftAtomPl pl statesRecvAtom.id ekRecvEntrySubAtom.id 0x964).atomAddr
        ekRecvEntrySubAtom.id + 0xed4#64 = pl.atomAddr statesRecvAtom.id + 0x1838#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1838]
    have hregsEq : Words448InRegs rEq u.w72 u.w8 u := by
      rw [hrEq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre
      (by dsimp only [invEq, selfSlots, Hall]; unfold Words448LdpQOwnOff EpilogueStageOwn; sep_frame)
      (hdisp rb rEq _ invEq heq hnpanic (by rw [hrEq]) (by rw [hrEq])
        (fun hrecv rS h1 h2 h3 h4 h5 h6 h7 h8 =>
          ekRecv_self_1ac8_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg msgPred msgTail physAvail slotsAvail rb rS
            spill424 b1d0 b1e0 w200 b210 b390 u e0 e8 e16 e24 e48 eq32 eq56
            bsEnc bsAuth bsEs bsEk bsCt1 tail Henc Hauth Hes Hek Hct1
            hcode hpl hstk hsp16 hsp_bnd
            hout_al hout_bnd hself_bnd hlog_le hmsg48 hmsg_eq
            hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hbsEs hbsEk hbsCt1
            hu_eq he72_eq hrecEnc hrecAuth hrecEs hrecEk hrecCt1
            hself_rec_all ha90_rec hrecv
            (by rw [h1, hrEq]) (by rw [h2, hrEq]) (by rw [h3, hrEq])
            (by rw [h4, hrEq]) (by rw [h5, hrEq]) (by rw [h6, hrEq]) (by rw [h7, hrEq])
            (h8 u hregsEq))
        (fun hack rA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
          ekRecv_ack_1858_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg msgPred msgTail physAvail slotsAvail rb rA
            spill424 b1d0 b1e0 w200 b210 b390 u e0 e8 e16 e24 e48 eq32 eq56
            bsEnc bsAuth bsEs bsEk bsCt1 Henc Hauth Hes Hek Hct1 selfSlots
            hcode hpl hstk hekAck_sub hsp16 hsp_bnd
            hout_al hout_bnd hnpanic hphys_le hslots_le hlog_le hmsg48 hmsg_eq
            hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hbsEs hbsEk hbsCt1
            hu_eq he72_eq hrecEnc hrecAuth hrecEs hrecEk hrecCt1
            hself_rec_all ha90_rec heq hack
            (by rw [h1, hrEq]) (by rw [h2, hrEq]) (by rw [h3, hrEq])
            (by rw [h4, hrEq]) (by rw [h5, hrEq]) (by rw [h6, hrEq])
            (by rw [h7, hrEq]) (by rw [h8, hrEq]) (by rw [h9, hrEq])
            (h10 u hregsEq)))
  · -- Case 2: `s.uc.epoch < msg.epoch` -> `0xa08..0xa20 -> 0x2d84`
    exact Reaches.mono_pre (by sep_frame)
      (ekRecv_gt_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg msgPred msgTail physAvail slotsAvail rb
        w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        u e0 e8 e16 e24 e48 eq32 eq56 bsEnc bsAuth bsEs bsEk bsCt1 tail
        Henc Hauth Hes Hek Hct1 hcode hpl hstk hdropEk_sub hsp16 hsp_bnd
        hout_al hout_bnd hself_al hself_bnd hmsg_al hmsg48 hlog_le hmsg_eq
        htail hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hbsEs hbsEk hbsCt1
        hu_eq he72_eq hrecEnc hrecAuth hrecEs hrecEk hrecCt1 ha90_rec hgt)
  · -- Case 3: `msg.epoch < s.uc.epoch` -> `0xa04 -> 0x1ac8`
    exact Reaches.mono_pre (by sep_frame)
      (ekRecv_lt_reaches deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg msgPred msgTail physAvail slotsAvail rb
        w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        u e0 e8 e16 e24 e48 eq32 eq56 bsEnc bsAuth bsEs bsEk bsCt1 tail
        Henc Hauth Hes Hek Hct1 hcode hpl hstk hsp16 hsp_bnd
        hout_al hout_bnd hself_bnd hlog_le hmsg48 hmsg_eq
        hspill hb1d0 hb1e0 hb210 hb390 hbsEnc hbsAuth hbsEs hbsEk hbsCt1
        hu_eq he72_eq hrecEnc hrecAuth hrecEs hrecEk hrecCt1
        hself_rec_all ha90_rec hlt)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkCore
