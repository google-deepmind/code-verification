/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CBadG2Pure
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyPromReject
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvWhisperCodec
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvWhisperEval
import Symbolic.Proofs.Swarm.CREF.Cli.World.RelCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecPendingAPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.RcvByPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2BranchesPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTRHelpers
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L02GoodExit0Cut
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L04BridgeBQuietFail
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L05BridgeCCaseA
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L06BridgeCCaseB
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L09SlotRecvWCli
import Symbolic.Proofs.Swarm.Leaves.IC12_Stage1MatchedPrefixPure
import Symbolic.Proofs.Swarm.TRREF.HooksOKXTRPure
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.RecvStep
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Swarm.Leaves.IC14_Stage1Trials
import Symbolic.Proofs.Swarm.CREF.Stage1Trials
import Symbolic.Proofs.Swarm.UA.SendCore

/-!
# Whisper Receive Slot Refinement

Proves `slot_recvw_ua_ofM` (parameterized by `UAMode`) and its classical instantiation
`slot_recvw_ua_of : XlateInvSpec -> XlateExcWSpec -> UASlotRecvWSpec`, advancing
`PqTurnSim1A` and `UAInvM`/`UAInv` across whisper-tagged `recv` CLI calls by combining
`MatchesEventsM` cut uniqueness across environment steps with raw decrypt witness lifting.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRecvW

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent EnvEvent CliEvent StateAndMessage)
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step Move VisEntry
  EnvMatches invertEntry
  Explains MatchesEvents MatchesEventsAt BundlePreKeyIds activeBundleIds
  RunRejected Clean callStarts callCount runSteps runTrace runTraceMoves runVis
  setupTrace stepView runWrapped recvRepresentations recvRepresentationsOn RecvCollision
  RecvCollisionOn ReselectCollision ReselectCollisionOn honestSaltsOf honestKeysOf prefixTerms
  principalTerms plaintextTerms MemoCollisionOn whisperTrials PqFromHonest preKeyWire parsePreKeyWire)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CliTurn CliCall DirectorySnapshot InputsFor FilesBounded
  BobCallAllowed StdinBounded PreKeyNoMatch ValidCall coinsLen scrub PqModelRel ModelAgree
  ExternContractsHoldCli runEventOf runInput peerOf cliEntryEvents cliExitEvents ReadCollisionCli
  ModelAcceptsTermAfterAttackerSends SignalMsgAcceptedOnlyViaCollision CollisionAfterExplainedPrefix
  NextEventCollides)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A pqTurnSim1A_caller_after
  toCliCallNone inputsFor_toCliCallNone clean_dirs_caller_eq)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.E2E (PEParams wireWhisper encodeRecordUnderExtras)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (Inputs pqRecvInputs pqRecvWhisperModel pqxdhExpectedOutcome partyAddress
  filesOf encodeDir)
open Symbolic.Swarm.COMPOSED.CompTrace (NetEntry NetE at?_append_cases proj_inj_eq)
open Symbolic.Swarm.CREF (compSemOf compSemOf_ready SemReady CleanBy pureTrSlots)
open Symbolic.Swarm.Leaves.IC12Stage1MP (matchedPrefix_callCount_eq)
open Symbolic.Swarm.CREF.Cli (interpOfParams externContractsHoldCli_interpOfParams
  modelHookBridge_interpOfParams ModelHookBridge caller_pqPartyInv_of_allowed wfPq_of_pqPartyInv
  records_of_pqPartyInv keyToBytes32_bytesToKey32 peerOf_eq_addrE_other
  inputsEquiv_pqRecvInputs exited_eq_pqObserve_iff scrub_filesOf_pqInputs_reject
  scrub_filesOf_pqInputs_accept pqDirInv_after_reject pqDirInv_after_accept_same
  pqPartyInv_of_pqRecvWhisperModel PqPartyInv)
open Symbolic.Swarm.CREF.CliPure (leakRecords_party_eq_of_cliNextCall
  leakRecords_eq_records_of_bobOff_false pureCRecRelH_single coinSplit_callStarts_length_eq)
open Symbolic.Swarm.CREF.TR (PureTRRecordStateInv sentBodies)
open Symbolic.Swarm.CREF.TR.G1 (G1cAttackerBuiltSeedExcl' InstallWitnessTR)
open Symbolic.Swarm.CREF.TR.RecvDecStep (installWitnessTR_of_reachable)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt (RecvAtFacts NoRatchetPkDispatchAtSt)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure (pureTrSlotsPend
  trRecordStateInv_pend_of_aliceInitPending)
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure (PureRcvAcceptCall
  rcv_pending_callEnd_of_pureAccept RecvWireRawWitness SkippedPkDispatchAtKPure
  recvWireStepWitness_of_skipped_branchK recvWireStepWitness_of_noRatchet_branch
  recvWireStepWitness_of_ratchetDH_branch)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure (evalRecvWireWithCoinsW_branch_cases)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli explainsCli_toClean)
open Symbolic.Proofs.Swarm.UA.Defs (UAInv UASlotPost UASlotRecvWSpec XlateInvSpec XlateExcWSpec
  SchedFits callsOf flatEvents)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (UAMode ExplainsM ReadCollisionCliM
  ModelAcceptsTermAfterAttackerSendsM SignalMsgAcceptedOnlyViaCollisionM
  CollisionAfterExplainedPrefixM NextEventCollidesM UAInvM UASlotPostM UASlotRecvWSpecM
  XlateInvSpecM XlateExcWSpecM uaSlotRecvWSpecM_iff uaSlotPostM_iff uaInvM_iff xlateInvSpecM_iff
  xlateExcWSpecM_iff signalMsgExcM_iff repsCollideM_iff collisionAfterM_iff nextEventCollidesM_iff
  modelAcceptsM_iff collisionAtCliM_append)
open Symbolic.Proofs.Swarm.UA.Base (callsOf_append schedFits_of_append
  runSteps_append runTrace_append ghostWF_of_append modelRunWF_of_append)


/-! ## Raw Decrypt Witness and Leaked Record Helpers -/

private theorem recvWireStepWitness_noAcceptCol
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r₀ : ProtocolSetup} (hwf : ProtocolSetupWF r₀) (hik : Symbolic.Swarm.CREF.TR.IkShape interpretation r₀)
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {p : Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool}
    {mid acc : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r₀ S who ok j p records sent accepted opkUsed acc mid rec body sm)
    (g : Ghost) (ms₁ : List Move) (t : _root_.DY.Bytes)
    (hc : CleanBy interpretation r₀ S who ok g ms₁ acc)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hnocol : ¬ RecvCollision interpretation r₀ S g ms₁ t)
    (hnors : ¬ ReselectCollision interpretation r₀ S g ms₁ t)
    (hfresh : Symbolic.Swarm.CREF.TR.TRRecvFreshAll r₀ ms₁)
    (hPkDNR : NoRatchetPkDispatchAtSt interpretation r₀ S g ms₁ acc)
    (hPkDSk : SkippedPkDispatchAtKPure interpretation r₀ S g ms₁ acc)
    (hABS' : G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms₁) :
    RecvWireRawWitness interpretation r₀ S who g ms₁ acc mid p body sm.message := by
  obtain ⟨_, g_rw, coins, _, hwire, hcanon_q, hmid_cases, _, heval⟩ :=
    rcv_pending_callEnd_of_pureAccept interpretation hC
  obtain ⟨m, newPqrState, pqrKey, htry, hrecv_spqr, hbranch⟩ :=
    evalRecvWireWithCoinsW_branch_cases interpretation body mid sm g_rw coins hwire hmid_cases heval
  have ⟨slots, hrsi⟩ : ∃ slots, PureTRRecordStateInv interpretation r₀ S slots g ms₁
      (fun q => if q = p then some rec else none) := by
    rcases pureCRecRelH_single (hC.hrel.recs hc p rec hC.hrec).2.2 hC.hss with hrsi | ⟨hp, hpend⟩
    · exact ⟨pureTrSlots r₀, hrsi⟩
    · exact ⟨pureTrSlotsPend r₀, trRecordStateInv_pend_of_aliceInitPending hp hpend⟩
  have hch := hC.hrel.hist hc
  have hat : RecvAtFacts interpretation r₀ S g ms₁ := ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2, hfresh⟩
  have hrec_p : (fun q => if q = p then some rec else none) p = some rec := by simp
  have hsent : sent = sentBodies acc := (hC.hrel.book hc).1
  have hfit := hC.hrel.sendsFit
  have hIW : InstallWitnessTR r₀ (runTraceMoves r₀ ms₁) :=
    installWitnessTR_of_reachable r₀ ms₁ hc.matched.2.1.2.2.1.1
  have hwho_vis : who[callCount (runVis r₀ ms₁)]? = some p := by
    rw [matchedPrefix_callCount_eq hc.matched, hC.hj]; exact hC.hwho
  rcases hbranch with
    ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hskip_idx⟩ |
    ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hstep_idx⟩ |
    ⟨rngBytes, rfl, hrng_len, rfl, hrc_none⟩
  · exact recvWireStepWitness_of_skipped_branchK interpretation hExt r₀ hwf S hS
      (fun q => if q = p then some rec else none) sent p rec body acc g ms₁ sm g_rw m
      ci rc ck newPqrState pqrKey hc.matched hrsi hat hPkDSk hsent hfit hrec_p hC.hpq
      t ht hnocol hnors hwire hcanon_q htry hrc hrc_key hck hskip_idx hrecv_spqr heval hwho_vis
  · exact recvWireStepWitness_of_noRatchet_branch interpretation hExt r₀ hwf S hS
      (fun q => if q = p then some rec else none) sent p rec body acc g ms₁ sm g_rw m
      ci rc ck newPqrState pqrKey hc.matched hrsi hat hsent hfit hrec_p hC.hpq
      t ht hnocol hnors hwire hcanon_q htry hrc hrc_key hck hstep_idx hrecv_spqr heval hIW hPkDNR hwho_vis
  · exact recvWireStepWitness_of_ratchetDH_branch interpretation hExt r₀ hwf hik S hS
      (fun q => if q = p then some rec else none) sent p rec body rngBytes acc g ms₁ sm g_rw m
      newPqrState pqrKey hc.matched hc.1 hrsi hat hsent hfit hrec_p hC.hpq hC.hstate_lt
      t ht hnocol hwire hcanon_q hrng_len htry hrc_none hrecv_spqr heval hABS' hwho_vis

private theorem leakRecords_alice_eq_after {interp' : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t t_clean t_clean' : CliTurn}
    {accepted accepted' : List HwBytes} {c : CliCall} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted') :
    t_clean'.leakRecords r r.alice =
      (t_clean.after r (toCliCallNone c) code out files).leakRecords r r.alice :=
  _root_.Symbolic.Proofs.Swarm.UA.SendCore.leakRecords_alice_eq_after hwf hsim hsim'

private theorem leakRecords_alice_eq_of_bob_call {interp' : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t t_clean t_clean' : CliTurn}
    {accepted accepted' : List HwBytes} {c : CliCall} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hbob : c.party = r.bob)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted') :
    t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice := by
  rw [leakRecords_alice_eq_after hwf hsim hsim',
    leakRecords_eq_records_of_bobOff_false r hsim.clean_bobOff]
  unfold CliTurn.leakRecords; simp [hwf.1, CliTurn.records, CliTurn.after, toCliCallNone, hbob]

/-! ## Whisper Receive Slot Specification -/

/-- Proves `UASlotRecvWSpecM mode` from `XlateInvSpecM mode` and `XlateExcWSpecM mode`. -/
theorem slot_recvw_ua_ofM {mode : UAMode} (hInv : XlateInvSpecM mode) (hExcW : XlateExcWSpecM mode) :
    UASlotRecvWSpecM mode := by
  rw [uaSlotRecvWSpecM_iff]
  have hInv' := hInv; rw [xlateInvSpecM_iff] at hInv'
  have hExcW' := hExcW; rw [xlateExcWSpecM_iff] at hExcW'
  intro interp P r hext hagree hwf t t_clean c i body code out files accepted evs_pre
    hsim hp hcmd hbun hcoins hstdin hbody_lt hfb hbca hrec_ne hpq hin hRel
  rw [uaSlotPostM_iff]
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let ev := runEventOf c (some (code, out))
  let evs := evs_pre ++ [.run ev]
  have hS : SemReady interp' r S := compSemOf_ready interp' r hwf
  obtain ⟨t_clean', accepted', hsim', hstep_gen⟩ :=
    Symbolic.Swarm.Coinsplit.Lift.L09.slot_recvW_cli_gen
      Symbolic.Swarm.Coinsplit.Lift.L02.outcomeFaithfulCli_of_goodExit0Cut
      Symbolic.Swarm.Coinsplit.Lift.L04.bridgeB_quiet_fail
      Symbolic.Swarm.Coinsplit.Lift.L05.bridgeC_caseA
      Symbolic.Swarm.Coinsplit.Lift.L06.bridgeC_caseB
      interp P r hext hagree hwf (σ_pre := flatEvents evs_pre)
      hsim hp hcmd hbun hcoins hstdin hbody_lt hfb hbca hrec_ne hpq hin hRel
  refine ⟨t_clean', accepted', hsim', fun who ok hfit hinv_pre => ?_⟩
  rw [uaInvM_iff] at hinv_pre ⊢
  rcases hinv_pre with hcol_pre | ⟨hlive_pre, hap_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
  · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
  · by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S evs
    · exact Or.inl hcol
    · obtain ⟨hfit_pre, hwho_pre, hok_pre, hflat_eq⟩ := Symbolic.Proofs.Swarm.UA.RecvStep.schedFits_recv_call hcmd hfit
      let c1 := toCliCallNone c
      have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
      have hb' : ModelHookBridge interp' P := modelHookBridge_interpOfParams hagree
      obtain ⟨hd_eq, hrec_eq, hbca1⟩ := clean_dirs_caller_eq hwf hsim hbca hp
      have hrec_ne1 : t_clean.records r c1.party ≠ none := by
        change t_clean.records r c.party ≠ none; rwa [hrec_eq]
      have hsb1 : StdinBounded c1 := by
        unfold StdinBounded; simp only [c1, toCliCallNone, hcmd, hstdin]
        refine ⟨fun body₀ hb₀ => (List.cons.inj hb₀).2 ▸ hbody_lt,
          fun hnw => absurd (by simp) hnw, fun q hq => ?_,
          fun _ _ _ _ _ _ _ _ _ _ _ hpw => ?_⟩
        · simp [parsePreKeyWire, wireWhisperTag,
            _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hq
        · unfold preKeyWire at hpw; exact absurd (List.cons.inj hpw).1 (by decide)
      have hnext1 : ValidCall interp' r t_clean c1 := by
        refine ⟨by simpa [c1, toCliCallNone, hcmd, coinsLen] using hcoins,
          hsb1, hd_eq.symm ▸ hfb, hbca1, ?_⟩
        dsimp only [c1, toCliCallNone]; rw [hcmd]
        exact ⟨hp, rfl, rfl, Or.inl ⟨hrec_ne1, body, hstdin, hsim.sent_eq.symm ▸ hpq⟩⟩
      have hin1 : InputsFor c1 (t_clean.dirs c1.party) i :=
        hd_eq.symm ▸ inputsFor_toCliCallNone hbun hin
      obtain ⟨hparty_case, st, hinvP⟩ := caller_pqPartyInv_of_allowed hsim.dirInv hbca1 hp
      have hwf_st := wfPq_of_pqPartyInv hinvP (hd_eq.symm ▸ hfb)
      have hrec_st : t_clean.records r c1.party =
          (st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g) := by
        simpa using records_of_pqPartyInv hinvP
      let rc := CryptoGames.HKDF.bytesToKey32 c1.coins
      have hcoins_rc : c1.coins = CryptoGames.HMAC.keyToBytes32 rc := (keyToBytes32_bytesToKey32 hcoins).symm
      have hpeer' : peerOf r c1.party = partyAddress st.party.other := by
        rw [peerOf_eq_addrE_other, ← hinvP.party_eq]
      have hcmd_st : c1.cmd = .recv (partyAddress st.party.other) := hpeer' ▸ hcmd
      have hi' : InputsFor c1 (filesOf (encodeDir P st)) i := by rwa [hinvP.dir_eq] at hin1
      have hstdin_st : c1.stdin = wireWhisper :: body := hstdin
      have heq_in := hstdin_st ▸ inputsEquiv_pqRecvInputs hi' hcmd_st rfl hcoins_rc
      have hobs_eq := (PqModelRel.exited_iff.mp hRel).recvWhisper st body rc hwf_st hbody_lt heq_in
      rcases exited_eq_pqObserve_iff.mp hobs_eq with
          ⟨_, rfl, rfl, rfl⟩ | ⟨st', _, hmod, rfl, rfl, rfl⟩
      ·
        have hscr : scrub (filesOf (pqRecvInputs P st (wireWhisper :: body) rc).files) =
            t_clean.dirs c1.party := by
          rw [hinvP.dir_eq]
          exact scrub_filesOf_pqInputs_reject P st _ [] _ _
            (fun _ h => nomatch h) (fun _ h => nomatch h)
        have hrec_alice : t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice := by
          rw [leakRecords_alice_eq_after hwf hsim hsim',
            leakRecords_eq_records_of_bobOff_false r hsim.clean_bobOff]
          unfold CliTurn.leakRecords
          simp [hwf.1, CliTurn.records]
          by_cases hq : r.alice = c1.party <;> simp [CliTurn.after, c1, hq, hscr]
        have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted' (flatEvents evs) := by
          rw [hflat_eq]
          exact hstep_gen who ok hwho_pre hlive_pre (fun h => nomatch h) hok_pre
        exact (uaInvM_iff (m := mode)).mp
          (Symbolic.Proofs.Swarm.UA.RecvStep.uaInvM_recv_rejected hwf hcmd Nat.one_ne_zero
            (fun _ => by simp [runInput, hcmd, hstdin]) hrec_alice hlive' hap_pre
            ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩)
      ·
        let files_acc := filesOf ((pqRecvInputs P st (wireWhisper :: body) rc).files ++ encodeDir P st')
        obtain ⟨hst', hsub⟩ := pqPartyInv_of_pqRecvWhisperModel hinvP hwf_st hmod
        have hscr : scrub files_acc = filesOf (encodeDir P st') :=
          scrub_filesOf_pqInputs_accept P st st' _ [] _ _
            (fun _ h => nomatch h) (fun _ h => nomatch h) hsub
        have hst'_after : PqPartyInv interp' P r accepted c1.party st'
            ((t_clean.after r c1 0 out files_acc).dirs c1.party) := by
          simpa [CliTurn.after, hscr] using hst'
        have hrec_after : (t_clean.after r c1 0 out files_acc).records r c1.party =
            (st'.session.map fun (x', g') => encodeRecordUnderExtras (fun _ => x') g') := by
          simpa using records_of_pqPartyInv hst'_after
        have hmod_copy := hmod
        unfold pqRecvWhisperModel at hmod_copy
        rcases hsess_st : st.session with _ | ⟨x_st, g_sess_st⟩
        · simp [hsess_st] at hmod_copy
        rw [hsess_st] at hmod_copy
        cases htry_body : SignalMessage.tryFrom protoSignalCodec body with
        | error _ => simp [htry_body] at hmod_copy
        | ok inner =>
          obtain ⟨τ₀, ms₀, _, _, htr₀, _, _, _⟩ := hInv' hwf hS hfit_pre hex₀ hnrc₀
          obtain ⟨t₀, ht₀_mv⟩ :=
            Symbolic.Swarm.CREF.TR.RecvRep.recvRepresentations_nonempty_of_tryFrom
              interp' r S g₀ ms₀ body inner htry_body
          have ht₀_on : t₀ ∈ recvRepresentationsOn interp' S g₀ (runTrace r ss₀) body :=
            Symbolic.Proofs.Swarm.UA.RecvStep.recvRepresentations_eq_of_trace htr₀ ▸ ht₀_mv
          have hev_cmd : ev.cmd = .recv (peerOf r c.party) := hcmd
          have hev_in : ev.input = wireWhisperTag :: body := by
            simp [ev, runEventOf, runInput, hcmd, hstdin]
          have hnc : Symbolic.Swarm.Coinsplit.Lift.L09.RecvWNC interp' r S c 0 out body
              (flatEvents evs_pre) who ok := by
            intro _ τ₁ g₁ ms₁ hex₁ hnrc₁
            have h0 := hExcW' hwf hS hfit hlive_pre hex₀ hnrc₀ hev_cmd rfl hcoins
              ⟨t₀, ht₀_on⟩ (Or.inl ⟨body, hev_in, rfl⟩) hcol τ₁ g₁ ms₁ hex₁ hnrc₁
            simpa [ev, runEventOf, runInput, hcmd, hev_in, hstdin] using h0
          have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted' (flatEvents evs) := by
            rw [hflat_eq]
            exact hstep_gen who ok hwho_pre hlive_pre hnc hok_pre
          have hnexc : ¬ SignalMsgAcceptedOnlyViaCollisionM mode interp' r S g₀ ss₀ evs_pre ev body := by
            intro hexc
            apply hcol
            refine (collisionAfterM_iff (m := mode)).mpr ⟨evs_pre, ev, [], g₀, ss₀, vis₀, rfl, hex₀, ?_⟩
            rw [nextEventCollidesM_iff, hev_cmd, hev_in]
            exact ⟨⟨out, rfl⟩, Or.inl ⟨rfl, hexc⟩⟩
          have hex_clean_w : ∃ g' ss' vis',
              ExplainsM mode interp' r S g' ss' vis' evs_pre ∧
              ¬ ReadCollisionCliM mode interp' r S g' ss' evs_pre ∧
              (∃ t' ∈ recvRepresentationsOn interp' S g' (runTrace r ss') body,
                ¬ RecvCollisionOn interp' r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t' ∧
                ¬ ReselectCollisionOn interp' r S g' (runTrace r ss') vis'
                    (honestSaltsOf r ss') t') ∧
              ¬ ((∃ t ∈ recvRepresentationsOn interp' S g' (runTrace r ss') body,
                    ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs_pre ev t) ∧
                  ∀ t ∈ recvRepresentationsOn interp' S g' (runTrace r ss') body,
                    ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs_pre ev t →
                    RecvCollisionOn interp' r S g' (runTrace r ss') vis'
                      (honestSaltsOf r ss') t) := by
            by_contra hno_w
            apply hnexc
            refine (signalMsgExcM_iff (m := mode)).mpr ⟨⟨t₀, ht₀_on⟩, fun g' ss' vis' hex' hnrc' => ?_⟩
            rw [repsCollideM_iff]
            by_contra hneither
            have hnot1 := fun h1 => hneither (Or.inl h1)
            have hnot2 := fun h2 => hneither (Or.inr h2)
            have hex_t' : ∃ t' ∈ recvRepresentationsOn interp' S g' (runTrace r ss') body,
                ¬ RecvCollisionOn interp' r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t' ∧
                ¬ ReselectCollisionOn interp' r S g' (runTrace r ss') vis'
                    (honestSaltsOf r ss') t' := by
              by_contra hno_t'
              apply hnot1; intro t' ht'
              by_cases hrc_t' : RecvCollisionOn interp' r S g' (runTrace r ss') vis'
                  (honestSaltsOf r ss') t'
              · exact Or.inl hrc_t'
              · exact Or.inr (by by_contra hnrs_t'; exact hno_t' ⟨t', ht', hrc_t', hnrs_t'⟩)
            exact hno_w ⟨g', ss', vis', hex', hnrc', hex_t', hnot2⟩
          obtain ⟨g_star, ss_star, vis_star, hex_star, hnrc_star,
            ⟨t_star, ht_star_on, hnrc_t, hnrs_t⟩, hnot_ac_cli⟩ := hex_clean_w
          obtain ⟨τ_star, ms_star, hex_star_cli, hnrc_star_cli, htr_star, hsalts_star,
            hpref_star, hpt_star⟩ := hInv' hwf hS hfit_pre hex_star hnrc_star
          have hc_star : Clean interp' r S who ok g_star ms_star τ_star :=
            explainsCli_toClean hex_star_cli hnrc_star_cli
          obtain ⟨hrel_star, hopk_star⟩ :=
            hlive_pre.cutRel τ_star ⟨g_star, ms_star, hex_star_cli, hnrc_star_cli⟩
          have hwho_star : who[(callStarts τ_star).length]? = some c.party := by
            rw [coinSplit_callStarts_length_eq hex_star_cli.1]; exact hwho_pre
          have hrec_sync : t_clean.leakRecords r c.party =
              st.session.map (fun xg => encodeRecordUnderExtras (fun _ => xg.1) xg.2) := by
            change t_clean.leakRecords r c1.party = _
            rw [leakRecords_party_eq_of_cliNextCall hnext1, hrec_st]
          have hpq_clean : PqFromHonest t_clean.sent body := hsim.sent_eq.symm ▸ hpq
          have hpre_star : Symbolic.Swarm.CREF.Cli.Slots.WhisperSlotPre interp' P r S who ok
              (callStarts τ_star).length c.party st (t_clean.leakRecords r) t_clean.sent accepted
              (t_clean.opkUsed r) τ_star body :=
            { extCli := hext', bridge := hb', wfR := hwf, semEq := rfl, partyMem := hp,
              partyTag := hinvP.party_eq, wfSt := hwf_st, recSync := hrec_sync,
              bodyLen := hbody_lt, pqHonest := fun _ => hpq_clean, callIdx := rfl,
              whoAt := hwho_star, cleanPre := ⟨g_star, ms_star, hc_star⟩,
              relPre := hrel_star, opkPre := hopk_star }
          obtain ⟨x, g_sess, s', _k, _msg, g_rw, mid₀, coins_eff,
            hsess_eval, hst'_eval, hrec_p, hrec_ne_in, hss, hcanonP, hrec4, hlen31, hlen32_out,
            _, hwrc, htrCanon, _, hmid_cases, _, hwho_grw, hwire_grw, hrcq_grw,
            hcoins_cases, hdco, heval⟩ :=
            Symbolic.Swarm.CREF.Cli.Slots.pqRecvWhisper_accept_eval rc hpre_star hmod
          cases Option.some.inj (hsess_st.symm.trans hsess_eval)
          let rec_in := encodeRecordUnderExtras (fun _ => x_st) g_sess_st
          let rec_out := encodeRecordUnderExtras (fun _ => x_st) { g_sess_st with session := s' }
          let sm : StateAndMessage := ⟨rec_out, out⟩
          have hmid_pure : mid₀ = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid₀ = [.rng rb] := by
            rcases hmid_cases with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨CryptoGames.HMAC.keyToBytes32 rc,
                Symbolic.Swarm.CREF.Cli.Slots.keyToBytes32_length rc, rfl⟩
          have hC_star : PureRcvAcceptCall interp' r S who ok (callStarts τ_star).length c.party
              (t_clean.leakRecords r) t_clean.sent accepted (t_clean.opkUsed r)
              τ_star mid₀ rec_in body sm :=
            { hclean₀ := ⟨g_star, ms_star, hc_star⟩, hrel := hrel_star, hopk := hopk_star,
              hwho := hwho_star, hj := rfl, hp := hp, hrec := hrec_p, hne := hrec_ne_in,
              hss := hss, hlen := by dsimp [rec_in] at hlen31 ⊢; omega, hpq := hpq_clean,
              hcanonP := hcanonP, hrec4 := hrec4, hmid := hmid_pure,
              hstate_lt := by dsimp [sm, rec_out] at hlen32_out ⊢; omega,
              hwc := hwrc, hcanon_out := htrCanon,
              heval := ⟨g_rw, coins_eff, hwho_grw, hwire_grw, hrcq_grw,
                hcoins_cases, hdco, heval⟩ }
          have ht_star_mv : t_star ∈ recvRepresentations interp' r S g_star ms_star body :=
            Symbolic.Proofs.Swarm.UA.RecvStep.recvRepresentations_eq_of_trace htr_star ▸ ht_star_on
          have hnrc_mv : ¬ RecvCollision interp' r S g_star ms_star t_star := fun h =>
            hnrc_t ((Symbolic.Proofs.Swarm.UA.RecvStep.recvCollision_iff_of_xlate htr_star hsalts_star hpref_star hpt_star).mp h)
          have hnrs_mv : ¬ ReselectCollision interp' r S g_star ms_star t_star := fun h =>
            hnrs_t ((Symbolic.Proofs.Swarm.UA.RecvStep.reselectCollision_iff_of_xlate htr_star hsalts_star hpref_star hpt_star).mp h)
          have hik := Symbolic.Proofs.Swarm.TRREF.Pure.rcv_ikShape_of_externCli hext' r
          have hRes_star := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.slot_reselect_pure
            interp' hwf rfl g_star ms_star hc_star
          have hPkDNR_star := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_hPkDNR_of_reselect
            hext'.1 hwf hc_star
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_honestSkelUniq_of_matchedPrefix hc_star.matched)
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_abs_of_matchedPrefix hc_star.matched)
            hRes_star
          have hPkDSk_star := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.skipped_pk_dispatch_atK'
            hext' hwf hc_star
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_skippedNotJunkSeedProvAt_of_notLowAll
              hc_star.matched.2.1.2.2.1.1 (hrel_star.hist hc_star).2.1)
            hRes_star (hrel_star.hist hc_star).2.2.1
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.skippedFreshAliasExclB_of_reach
              interp' hc_star.matched.2.1.2.2.1.1)
          have hw_star := recvWireStepWitness_noAcceptCol hext' hwf hik rfl hC_star
            g_star ms_star t_star hc_star ht_star_mv hnrc_mv hnrs_mv
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_hfresh_of_cleanBy interp' hc_star)
            hPkDNR_star hPkDSk_star
            (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_abs_of_matchedPrefix hc_star.matched)
          have hmid_ev : mid₀ = [] ∨ mid₀ = [.rng ev.coins] := by
            rcases hmid_cases with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (congrArg (fun d => [MachineEvent.rng d]) hcoins_rc.symm)
          obtain ⟨t_m, ht_m_on, hacc_cli_tm⟩ :=
            Symbolic.Proofs.Swarm.UA.RecvStep.acceptsViaCli_whisper_of_rawWitnessM hex_star hc_star.matched htr_star
              hev_cmd rfl hev_in hcoins hmid_ev hw_star
          have hex_good : ∃ t_good ∈ recvRepresentationsOn interp' S g_star (runTrace r ss_star) body,
              ModelAcceptsTermAfterAttackerSendsM mode interp' r S g_star ss_star evs_pre ev t_good ∧
              ¬ RecvCollisionOn interp' r S g_star (runTrace r ss_star) vis_star
                  (honestSaltsOf r ss_star) t_good := by
            by_contra hno_good
            exact hnot_ac_cli ⟨⟨t_m, ht_m_on, hacc_cli_tm⟩, fun t_a ht_a hacc_a => by
              by_contra hnc_a; exact hno_good ⟨t_a, ht_a, hacc_a, hnc_a⟩⟩
          obtain ⟨t_good, _, hacc_good, hnc_good⟩ := hex_good
          obtain ⟨ext_g, m_g, msgIdx_g, g₁_g, vis₁_g,
              hext_g, hm_g, haddr_g, hσ_g, hget_g, hex₁_g⟩ := (modelAcceptsM_iff (m := mode)).mp hacc_good
          have hnrc₁_g := Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.not_readCollisionCliM_of_acceptsViaCli
            (ev := ev) hInv hwf hS hfit_pre hex_star hnrc_star hext_g hm_g haddr_g hσ_g hget_g hnc_good
          have hap_post : ∀ g ss vis, ExplainsM mode interp' r S g ss vis evs →
              ¬ ReadCollisionCliM mode interp' r S g ss evs →
              Symbolic.Proofs.Swarm.UA.Defs.AliceRecordPendingInSession interp' r S g
                (runTrace r ss) (t_clean'.leakRecords r) (activeBundleIds evs) := by
            rcases hp with hp_alice | hp_bob
            · have hrec_alice_out : t_clean'.leakRecords r r.alice = some rec_out := by
                rw [leakRecords_alice_eq_after hwf hsim hsim']
                have hl : (t_clean.after r c1 0 out files_acc).leakRecords r r.alice =
                    (t_clean.after r c1 0 out files_acc).records r c1.party := by
                  unfold CliTurn.leakRecords; simp [hwf.1, c1, toCliCallNone, hp_alice]
                rw [hl, hrec_after, hst'_eval]
                rfl
              intro g ss vis hex_post hnrc_post
              obtain ⟨τ_post, ms_post, hex_post_cli, hnrc_post_cli, htr_post, _, _, _⟩ :=
                hInv' hwf hS hfit hex_post hnrc_post
              have hc_post := explainsCli_toClean hex_post_cli hnrc_post_cli
              have hrole_post : Symbolic.Swarm.CREF.RoleSnapshots r (runTrace r ss) :=
                htr_post ▸ ((hlive'.cutRel τ_post ⟨g, ms_post, hex_post_cli, hnrc_post_cli⟩).1.clean
                  g ms_post hc_post).1.2.2.2
              exact Symbolic.Proofs.Swarm.UA.RecvStep.aliceRecordPendingInSession_of_alice_canonM
                hwf hev_cmd hp_alice rfl hev_in hex_post hrole_post hrec_alice_out hwrc
            · have hrec_alice_bob : t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice :=
                leakRecords_alice_eq_of_bob_call hwf hp_bob hsim hsim'
              exact Symbolic.Proofs.Swarm.UA.RecvStep.aliceRecordPendingInSession_whisper_same_recordM
                hwf hev_cmd (fun ha _ => absurd (ha.symm.trans hp_bob) hwf.1) hrec_alice_bob hap_pre
          exact Or.inr ⟨hlive', hap_post,
            ⟨g₁_g, ss_star ++ ext_g.map Step.network ++ [m_g], vis₁_g, hex₁_g, hnrc₁_g⟩⟩

/-- `UASlotRecvWSpec` parameterized over `XlateInvSpec` and `XlateExcWSpec`. -/
theorem slot_recvw_ua_of (hInv : XlateInvSpec) (hExcW : XlateExcWSpec) : UASlotRecvWSpec :=
  slot_recvw_ua_ofM (mode := .classical) hInv hExcW

end Symbolic.Proofs.Swarm.UA.SlotRecvW
