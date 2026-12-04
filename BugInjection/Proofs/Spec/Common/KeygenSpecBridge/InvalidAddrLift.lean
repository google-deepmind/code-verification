/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network

/-!
# Direct Directory-Opaque `keygen` `SpecHalf` Refutation for Invalid-`addresses` PreKey Sends

Proves `not_explainsKeygen_init_send_invalidAddr` and `specHalfKeygen_init_send_invalidAddr` for
any 2-call `[.run ev₀, .run ev₁]` directory-opaque `keygen` trace where `ev₀` exits `0` and `ev₁`
is an exit-`0` `.send` whose `0x03`-framed `PreKeySignalMessage` stdout `out₁` satisfies
`invalidPreKeySendAddr out₁ = true` and `checkCollisionFreeTraceKg [.run ev₀, .run ev₁] = true`.

Unlike `KeygenSpecBridge.SendLift.specHalfKeygen_of_legacy_noValidRecv`, this refutation does not
depend on concrete `keygen` directories `(rawDirA, rawDirB)`, so it applies directly to open-`(I)`
carriers whose `(S)` lemma quantifies over arbitrary `rawDirA rawDirB : DirectorySnapshot`
(`Cv2fstar26WrongReceiverUks`, `Cv2fstar26WrongSenderUks`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Inputs Outcome)
open DY (Bytes Participant ExecTrace Trace Traceful ExecTraceTypes)
open DY.DiffieHellman (dhPk)
open DY.Spqr (spqrSend)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.TripleRatchet
  (TRState messageVersion trMsgKeys computeMac kdfCk parseTrSignalMsg u32Max)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost Step VisEntry StepsWF decodePreKey preKeyWire ecKey kyberKey
   runSteps stepView encDraws encSendEntry exposures pendingPreKey lastSent gamma
   trWireBytes_canonical gamma_trWireMsg)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot aliceUuid bobUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg ExplainsKeygen FitsCmdKg KeygenBoot
   KeygenSetup MatchesEventsAtKeygen OutputsMatchKeygen RunMatchesKeygen RunRejectedKg
   SendMatchesKeygen nextBobBaseKeyKg nextBundleIdsKg runWrappedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
  (length_le_preKeyWire PreKeyLengthsFit decodePreKey_encode)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (expectedAddrFast expectedAddrField extractPreMacSuffix invalidPreKeySendAddr
   serializeAddresses_alice_bob_eq)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next messageEncrypt_fail_not_ok)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs rnd encSt encMsg encSig parse_encMsg RndE NetE EvT StT)
open Symbolic.Swarm.CREF.TR (gamma_concat gamma_trunc8 gamma_hmac length_hmacWith)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg not_collisionAfterExplainedPrefixKeygen_of_check)

private theorem expectedAddrFast_ne_nil : expectedAddrFast ≠ [] := by decide

private theorem extractPreMacSuffix_eq (A B C : HwBytes) (hC : C.length = 8) :
    extractPreMacSuffix B.length ((A ++ B) ++ C) = B := by
  dsimp only [extractPreMacSuffix]
  have hlen1 : ((A ++ B) ++ C).length - 8 = (A ++ B).length := by
    rw [List.length_append, hC, Nat.add_sub_cancel]
  rw [hlen1, List.take_left]
  have hlen2 : (A ++ B).length - B.length = A.length := by
    rw [List.length_append, Nat.add_sub_cancel]
  rw [hlen2, List.drop_left]

private theorem decodePreKey_preKeyWire_msg {preKeyId : Option (BitVec 32)}
    {spkId kpkId regId : BitVec 32} {ik ek ct msg b : HwBytes}
    (hb : b = preKeyWire preKeyId spkId kpkId regId ik ek ct msg)
    (hlen : b.length < 2 ^ 63) :
    (decodePreKey (b.drop 2)).bind (·.message) = some msg := by
  have ⟨hik_le, hek_le, hct_le, hmsg_le⟩ :=
    length_le_preKeyWire preKeyId spkId kpkId regId ik ek ct msg
  rw [← hb] at hik_le hek_le hct_le hmsg_le
  have hfit : PreKeyLengthsFit
      { registrationId := some regId, preKeyId, signedPreKeyId := some spkId,
        kyberPreKeyId := some kpkId, kyberCiphertext := some (kyberKey ct),
        baseKey := some (ecKey ek), identityKey := some ik, message := some msg } := by
    intro v hv; simp only [Option.some.injEq] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [ecKey, List.length_cons]; omega
    · omega
    · omega
    · simp only [kyberKey, List.length_cons]; omega
  subst hb
  dsimp only [kyberKey, ecKey] at hfit
  simp only [preKeyWire, List.drop_succ_cons, List.drop_zero, decodePreKey_encode _ hfit]
  rfl

private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem at?_append_at {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) {i : Nat}
    (hi : tr.length = i) : (tr.append e).at? i = some e := by
  subst hi; exact Trace.at?_append tr e

private theorem runs_cast {α : Type} {x : Traceful α} {tr t1 t2 : ExecTrace} {a1 a2 : α}
    (h : Runs x tr a1 t1) (ha : a1 = a2) (ht : t1 = t2) : Runs x tr a2 t2 := by
  subst ha; subst ht; exact h

private def encTrGen (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) : ExecTrace :=
  let m := rnd tr.length 32
  let coins := rnd (tr.length + 1) cl
  ((((((tr.append (RndE 32)).append (RndE cl)).append
    (NetE (spqrSend st.spqr coins).2.1)).append
    (EvT (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
    (EvT (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pq st.ns
      st.rIdx stH))).append
    (StT me (encSt st coins))).append
    (NetE (encMsg st coins pq m))

private theorem encTrGen_length (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) : (encTrGen tr me stH cl st pq).length = tr.length + 7 := by
  dsimp only [encTrGen]; simp only [append_len]

private theorem Runs.messageEncryptGen {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st))
    (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1)).at? pqH = some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH) tr (tr.length + 6)
      (encTrGen tr me stH cl st pq) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine Runs.bind (Runs.getLocalState hst) ?_
  refine Runs.bind (Runs.guard _ hns) ?_
  refine Runs.bind (Runs.genRand _ _) ?_
  refine Runs.bind (Runs.genRand _ _) ?_
  refine Runs.bind (Runs.sendMessage _ _) ?_
  have hpq' :
      (((tr.append (RndE 32)).append (RndE cl)).append
        (NetE (spqrSend st.spqr
          (rnd (tr.append (RndE 32)).length cl)).2.1)).at? pqH = some (NetE pq) := by
    rw [append_len]; exact hpq
  refine Runs.bind (Runs.receiveMessage hpq') ?_
  refine Runs.bind (Runs.logEvent _ _) ?_
  refine Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_
  refine runs_cast (Runs.sendMessage _ _) ?_ ?_
  · simp only [NetE, EvT, StT, append_len, Nat.add_assoc]
  · simp only [encTrGen, encSt, encMsg, RndE, NetE, EvT, StT, append_len]
    dsimp only [kdfCk, spqrSend]

private theorem encTrGen_lastSent (tr : ExecTrace) (me : Participant) (stH cl : Nat)
    (st : TRState) (pq : Bytes) :
    lastSent tr (encTrGen tr me stH cl st pq) =
      some (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32)) := by
  unfold lastSent
  rw [encTrGen_length]
  have hlt : tr.length < tr.length + 7 := by omega
  have hsub : tr.length + 7 - 1 = tr.length + 6 := by omega
  simp only [hlt, ↓reduceIte, hsub, DY.Trace.getMessageSentAt_eq_1]
  have hat : ((encTrGen tr me stH cl st pq).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some (NetE (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32))) := by
    dsimp only [encTrGen]
    exact at?_append_at _ _ (by simp only [append_len])
  simp [hat]

private theorem lastSent_messageEncrypt_of_ok {me : Participant} {stH cl pqH : Nat}
    {tr : ExecTrace}
    (hlok : (Step.messageEncrypt me stH cl pqH).LocalOk tr)
    (hok : (Step.messageEncrypt me stH cl pqH).ok tr = true) :
    ∃ st pq,
      lastSent tr ((Step.messageEncrypt me stH cl pqH).next tr) =
        some (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32)) := by
  have hpq_eq : pqH = tr.length + 2 := by
    rcases hlok.2 with h2 | h3
    · exact h2
    · exfalso
      rw [h3] at hok
      dsimp only [DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx] at hok
      rw [messageEncrypt_fail_not_ok] at hok
      cases hok
  subst hpq_eq
  have hok_run := hok
  unfold Step.ok Step.toInput at hok_run
  rw [stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stH, cl, tr.length + 2) tr] at hok_run
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hok_run
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_run
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst] at hok_run
  rcases hst : ((DY.PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 with
    _ | st
  · simp [hst] at hok_run
  · have hat_st : tr.at? stH = some (StT me st) :=
      Symbolic.Swarm.CREF.bks_stored_of_getLocalState hst
    rw [hst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at hok_run
    dsimp only at hok_run
    have hns : st.ns ≠ u32Max := by
      intro hmax
      have hf : ((failure : Traceful Unit).run tr).1 = none := by rw [DY.Traceful.run_failure]
      simp [_root_.guard, hmax, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst, hf] at hok_run
    let pqSalt := (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1
    have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append (NetE pqSalt)).at?
        (tr.length + 2) = some (NetE pqSalt) :=
      at?_append_at _ _ (by simp only [append_len])
    have hruns := Runs.messageEncryptGen hat_st hns hpq_at
    have hnext_eq :
        (Step.messageEncrypt me stH cl (tr.length + 2)).next tr =
          encTrGen tr me stH cl st pqSalt := by
      dsimp only [Step.next, Step.toInput]
      rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        (me, stH, cl, tr.length + 2) tr]
      dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability]
      exact hruns.2
    exact ⟨st, pqSalt, by rw [hnext_eq, encTrGen_lastSent]⟩

private theorem stepsWF_append_right :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF ss (runSteps pre tr)
  | [], _, _, hwf => hwf
  | _ :: pre, _, _, ⟨_, _, hwf⟩ => stepsWF_append_right pre hwf

private theorem matchesEventsAtKeygen_run_peel {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step} {ev : RunEvent}
    {evs : List CliEventKg} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejectedKg ev)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ tr' s ss' v vs,
      s.LocalOk tr' ∧
      StepsWF ss' (s.next tr') ∧
      RunMatchesKeygen interp kemKeyGen ks S g tr' s ev v initIds bobBk ∧
      (∀ w ∈ v, w ∈ visAll) ∧
      (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAtKeygen interp kemKeyGen ks S g (nextBundleIdsKg initIds ev)
        (nextBobBaseKeyKg ks bobBk (.run ev)) (s.next tr') ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 _ hrm hrest =>
    obtain ⟨_, hlok, hwf_tail⟩ := stepsWF_append_right _ hwf
    exact ⟨_, _, _, _, _, hlok, hwf_tail, hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw), hrest⟩

private theorem kind_ne_send_of_mem_encDraws {rs : List (Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ encDraws rs) : v.kind ≠ .send := by
  rcases Symbolic.Proofs.Swarm.UA.XlateSteps.encDraws_kind hv with hk | hk <;> rw [hk] <;> decide

private theorem kind_ne_send_of_mem_exposures {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') : v.kind ≠ .send := by
  rw [Symbolic.Proofs.Swarm.UA.XlateSteps.exposures_kind hv]; decide

private theorem stepView_send_preKeySend_kg {s : Step} {tr : ExecTrace} {v : VisEntry}
    {peer : Address}
    (hfits : FitsCmdKg s (.send peer))
    (hlok : s.LocalOk tr)
    (hok : s.ok tr = true)
    (hv : v ∈ stepView s tr true)
    (hkind : v.kind = .send) :
    ∃ ek ct st coins pq m,
      v = ⟨.send, [ek, ct, encMsg st coins pq m], .preKeySend, none⟩ := by
  cases s with
  | messageEncryptAbort me stH =>
    unfold stepView at hv
    simp only [List.mem_append] at hv
    rcases hv with hv_own | hv_exp
    · by_cases hok' : (Step.messageEncryptAbort me stH).ok tr = true
      · simp only [hok', ↓reduceIte] at hv_own
        exact False.elim (kind_ne_send_of_mem_encDraws hv_own hkind)
      · simp only [hok', Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hv_own
        exact False.elim (kind_ne_send_of_mem_encDraws hv_own.1 hkind)
    · exact False.elim (kind_ne_send_of_mem_exposures hv_exp hkind)
  | messageEncrypt _ stH cl _ =>
    obtain ⟨st, pq, hlast⟩ := lastSent_messageEncrypt_of_ok hlok hok
    unfold stepView at hv
    simp only [hok, ↓reduceIte, List.mem_append] at hv
    rcases hv with (hv_draws | hv_send) | hv_exp
    · exact False.elim (kind_ne_send_of_mem_encDraws hv_draws hkind)
    · unfold encSendEntry at hv_send
      rw [hlast] at hv_send
      rcases hppk : pendingPreKey tr stH with _ | ⟨ek, ct⟩
      · simp [hppk] at hv_send
      · simp only [hppk, List.mem_singleton] at hv_send
        exact ⟨ek, ct, st, rnd (tr.length + 1) cl, pq, rnd tr.length 32, hv_send⟩
    · exact False.elim (kind_ne_send_of_mem_exposures hv_exp hkind)
  | _ => cases hfits

private theorem gamma_computeMac_length (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (mk ikS ikR wire : Bytes) :
    (gamma interp S g (computeMac mk ikS ikR wire)).length = 8 := by
  unfold computeMac
  rw [gamma_trunc8, gamma_hmac, List.length_take, length_hmacWith]
  decide

/-- Parametric refutation of `ExplainsKeygen` on any 2-call `[.run ev₀, .run ev₁]` trace where
`ks.aliceAddr = ⟨aliceUuid, 1⟩`, `ks.bobAddr = ⟨bobUuid, 1⟩`, `ev₀` exits `0`, and `ev₁` is an
exit-`0` `.send` call whose stdout `out₁` satisfies `invalidPreKeySendAddr out₁ = true`. -/
theorem not_explainsKeygen_init_send_invalidAddr {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {ev₀ ev₁ : RunEvent} {peer₁ : Address} {out₀ out₁ : HwBytes}
    (halice : ks.aliceAddr = ⟨aliceUuid, 1⟩)
    (hbob : ks.bobAddr = ⟨bobUuid, 1⟩)
    (hexit₀ : ev₀.exit = some (0, out₀))
    (hcmd₁ : ev₁.cmd = .send peer₁)
    (hexit₁ : ev₁.exit = some (0, out₁))
    (hbad₁ : invalidPreKeySendAddr out₁ = true) :
    ¬ (∃ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis [.run ev₀, .run ev₁]) := by
  unfold invalidPreKeySendAddr at hbad₁
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad₁
  obtain ⟨⟨hhead₁, hlen_wire⟩, hp_bad⟩ := hbad₁
  rcases hdec : (decodePreKey (out₁.drop 2)).bind (·.message) with _ | pMsg
  · rw [hdec] at hp_bad; cases hp_bad
  · rw [hdec, decide_eq_true_eq] at hp_bad
    rintro ⟨g, ss, vis, _, _, hgwf, ⟨_, _, hswf0, _⟩, hm0⟩
    have hnotRej0 : ¬ RunRejectedKg ev₀ := fun h => h out₀ hexit₀
    have hnotRej1 : ¬ RunRejectedKg ev₁ := fun h => h out₁ hexit₁
    obtain ⟨_, _, _, _, _, _, hswf1, _, _, hsub1, hm1⟩ :=
      matchesEventsAtKeygen_run_peel hnotRej0 hswf0 hm0 (fun _ hw => hw)
    obtain ⟨tr1, s1, _, v1, _, hlok1, _, hrm1, hsub_v1, _, _⟩ :=
      matchesEventsAtKeygen_run_peel hnotRej1 hswf1 hm1 hsub1
    obtain ⟨_, _, hfits1, _, hok1, _, hvis1, inp, drs, outs, hv1_split, _, _, hout1, _, _⟩ := hrm1
    have hwrap1 : runWrappedKg ev₁ = true := by
      unfold runWrappedKg
      rw [hcmd₁, hexit₁]
      exact hhead₁
    rw [hwrap1] at hvis1
    rw [hcmd₁] at hfits1
    unfold OutputsMatchKeygen at hout1
    rw [hexit₁, hcmd₁] at hout1
    obtain ⟨v, rfl, hbme⟩ := hout1
    have hv_in_v1 : v ∈ v1 := by
      rw [hv1_split]
      exact List.mem_cons_of_mem inp (List.mem_append_right drs (List.mem_singleton.mpr rfl))
    have hv_in_vis : v ∈ vis := hsub_v1 v hv_in_v1
    have hv_in_stepView : v ∈ stepView s1 tr1 true := hvis1 ▸ hv_in_v1
    obtain ⟨ek, ct, st, coins, pq, m, hv_eq⟩ :=
      stepView_send_preKeySend_kg hfits1 hlok1 hok1 hv_in_stepView hbme.1.symm
    subst hv_eq
    have haddr :
        g.addr (encSig st coins pq m).wire =
          DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr :=
      (hgwf.2.2 _ hv_in_vis rfl).1 rfl ek ct (encMsg st coins pq m) (encSig st coins pq m) rfl
        (parse_encMsg st coins pq m)
    rw [halice, hbob, serializeAddresses_alice_bob_eq] at haddr
    dsimp only [BytesMatchEntryKeygen, SendMatchesKeygen] at hbme
    obtain ⟨_, _, _, _, _, hwire⟩ := hbme
    have hp_msg : pMsg = gamma interp S g (encMsg st coins pq m) := by
      have hdec' := decodePreKey_preKeyWire_msg hwire hlen_wire
      rw [hdec] at hdec'
      injection hdec'
    let keys := trMsgKeys pq (kdfCk st.cks).2
    let wire := (encSig st coins pq m).wire
    let mac := computeMac keys.macKey st.myIk st.peerIk wire
    have henc_eq : encMsg st coins pq m = DY.Concat.concat wire mac := rfl
    have hwire_def :
        wire = DY.TrWire.trWireMsg messageVersion (dhPk st.dhs) st.ns st.pn
          (DY.SymEnc.symEnc keys.cipherKey keys.iv m) (spqrSend st.spqr coins).2.2
          canonicalVariation := rfl
    have hgamma_wire :
        ∃ preBytes, gamma interp S g wire = preBytes ++ expectedAddrField := by
      rw [hwire_def, gamma_trWireMsg, ← hwire_def, haddr, trWireBytes_canonical]
      simp only [expectedAddrFast_ne_nil, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨preBytes, hgw⟩ := hgamma_wire
    have hmac_len : (gamma interp S g mac).length = 8 :=
      gamma_computeMac_length interp S g keys.macKey st.myIk st.peerIk wire
    have hp_msg_split :
        pMsg = (preBytes ++ expectedAddrField) ++ gamma interp S g mac := by
      rw [hp_msg, henc_eq, gamma_concat, hgw]
    have hsuf : extractPreMacSuffix expectedAddrField.length pMsg = expectedAddrField := by
      rw [hp_msg_split]
      exact extractPreMacSuffix_eq preBytes expectedAddrField (gamma interp S g mac) hmac_len
    exact hp_bad hsuf

/-- Turnkey directory-opaque `keygen` `SpecHalf` refutation (independent of `rawDirA`/`rawDirB`)
for any 2-call `[.run ev₀, .run ev₁]` trace whose Call-1 `PreKeySignalMessage` send fails
`invalidPreKeySendAddr` and whose trace passes `checkCollisionFreeTraceKg`. -/
theorem specHalfKeygen_init_send_invalidAddr
    {ks : KeygenSetup}
    {ev₀ ev₁ : RunEvent} {peer₁ : Address} {out₀ out₁ : HwBytes}
    (halice : ks.aliceAddr = ⟨aliceUuid, 1⟩)
    (hbob : ks.bobAddr = ⟨bobUuid, 1⟩)
    (hnA : ks.nA = 0)
    (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hexit₀ : ev₀.exit = some (0, out₀))
    (hcmd₁ : ev₁.cmd = .send peer₁)
    (hexit₁ : ev₁.exit = some (0, out₁))
    (hbad₁ : invalidPreKeySendAddr out₁ = true)
    (hcolFree : checkCollisionFreeTraceKg [.run ev₀, .run ev₁] = true)
    (elf : ElfImage) (rawDirA rawDirB : DirectorySnapshot) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned ks rawDirA rawDirB elf)
      [.run ev₀, .run ev₁] := by
  intro interp r hfit
  obtain ⟨hwf, hks, _, _, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hexpOrCol
  subst hks
  rcases hexpOrCol with hexp | hcol
  · exact not_explainsKeygen_init_send_invalidAddr halice hbob hexit₀ hcmd₁ hexit₁ hbad₁ hexp
  · exact not_collisionAfterExplainedPrefixKeygen_of_check hc hreal hwf hnA hnB hcolFree hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift
