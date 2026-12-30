/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Sem
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.ALaCarte.Ordering
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm

/-!
# `Explains` and Representation Witnesses Across Session Prefixes

Provides symbolic message/pre-key representation witnesses and step-by-step `RunMatches`,
`EnvMatches`, `MatchesEvents`, and `Explains` proofs for every prefix of
`(msExposed, visAt 11, evsExposed)`, using the shared `BytesMatchEntry` checker in `Table.Checkers`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps

open DY.Libsignal.Composed (instHasExecBytes)
open DY.Libsignal.Composed.HasExecBytes (toTRExecBytes)
open DY.Libsignal.Composed.Refinement (newIndices newRandoms receivedPlaintext runWrapped
  sessionHandshakeEvents aliceVis bobVis bobOpkPk encDraws exposures lastSent pqExposureAt trExposureAt
  eventIdx received isAliceDone isBobDone rngEntry aliceDraws kyberCoinEntries)
open DY.Libsignal.TripleRatchet (SessionInfo)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.Composed.Refinement
  (Step VisEventKind VisEntry nextBundleIds sessionHasDecrypted setupTrace secretBytes pubBytes randTerm
   runTrace stepView encSendEntry pendingPreKey decVis bobDoneBaseKeys sessionBaseKeys
   PreKeyFields PreKeyRep parsePreKeyWire BytesMatchEntry ReadsFaithfully OutputsMatch inputKind
   RunMatches EnvMatches MatchesEventsAt MatchesEvents Explains recvRepresentationsOn
   preKeyRepresentationsOn gamma)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob)
open CryptoVerification.SignalSession (publicBundleOf)
open Symbolic.Proofs.DyWP.ComposedWP
  (nil_len append_len at?_mono at?_append_at at?_append_of_lt at?_append_self_proj
   normalizeX25519Key_dhPk)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1 matchesEvents_env)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp myParams myHooks_agree pt0 pt1 ptReply0 pt2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (decEqBytesFast)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (r0Comp r0_eq_comp S0Comp S0_eq_comp myGhostComp myGhost_eq_comp attackerKnows_of_getMessageSentAt)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (btGet btGet_mem lookupBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTrW tTr8 tKemPk tKemEnc tKemSS tSig
   tSInit tSSendSt tSSendK tSSendM tSRecvSt tSChain)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
  (cliTable cliTable_sound)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (recvRepTableBool recvRep_of_tableBool preKeyRepTableBool preKeyRep_of_tableBool
   preKeyHdrBool initIdsOf forall₂_bytesMatchEntry_of_bool forall₂_split_append
   forall₂BytesMatchAtBool bytesMatchEntryGamma bundleSignedKeysMatchGamma)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (encSig encMsg parse_encMsg registerIdentityTr genSignedPrekeyTr genPQPrekeyTr
   aliceTr aliceTrOpt aliceOut aliceOutOpt aliceSt encTr encSt encTr_le bobSt0 ratchetState recvSt recvKey
   exposeCkrTr exposeCksTr RndE NetE EvP EvT EvC StP StT)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB spkNonce pqskB pqNonce o1 keys1 dhsA dhsB1 dhsA2 dhsB2 bh1 kh1 mh1
   t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
   t1_eq t2_eq t3_eq t4_eq t1_length t2_length t3_length t4_length t5_length t6_length t7_length
   t8_length t9_length t10_length t11_length t12_length t13_length t14_length t15_length
   t4_facts t5_stA0_at t8_stB1_at t11_stA4_at t12_ck_sent_at t13_cks_sent_at
   stA0 coins0 key0 pqm0 m0 stA1 coins1 key1 pqm1 m1 stA2 stB00 stB0' cB cB' cB'' stB1 stB2
   seedB0 seedA1 coins2 key2 pqm2 m2 stB3 stA3' cA0 cA1 cA1' stA4 coins3 key3 pqm3 m3 stA5 stB4' stB5)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 S0 myGhost myGhost_compat setupTrace_r0_eq cSend0 cSend1 cSendReply0 cSend2 rc3Bytes rc6Bytes
   rc8Bytes move0_init move1_enc0 move2_enc1 move3_bobStart move4_dec1 move5_encReply0 move6_decReply0
   move7_leakCkr move8_leakCks move9_enc2 move10_dec2 msHonest msExposed move0_next move1_next move2_next
   move3_next move4_next move5_next move6_next move7_next move8_next move9_next move10_next move0_ok
   move1_ok move2_ok move3_ok move4_ok move5_ok move6_ok move7_ok move8_ok move9_ok move10_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04
  (bE_cli pkMsg0 pkMsg1 wire0 wire1 bodyReply0 body2 wireReply0 wire2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces
  (ckrBytes cksBytes runEv0 runEv1 runEv2 runEv3 runEv4 runEv5 runEv6 runEv7 runEv8
   runEv0_input leakEvCkr leakEvCks evsHonest evsExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
  (initPieces msPre3 msPre4 msPre5 msPre6 msPre8 evsPre3 evsPre4 evsPre5 evsPre6 evsPre8
   trAt visBetween encSendBetween visSteps visAt
   runTrace_take_eq modelRunWF_take ghostWF_visAt)

/-! ## Trace Projection, Monotonicity, and Event Helpers -/

private theorem at?_append_proj_none {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : DY.ExecTrace) (e : E1) {i : Nat} (hi : i = tr.length)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option E2) = none := by rfl) :
    ((tr.append e).at? i : Option E2) = none := by
  subst hi; rw [at?_append_self_proj tr e, hnone]

local macro "peel_at?" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat rw [at?_append_of_lt _ _ (by simp only [dylean_trace_simps, $args,*]; decide)]
    first
      | (rw [at?_append_at _ _ (by simp only [dylean_trace_simps, $args,*])]; try simp only [$args,*]; try rfl)
      | (rw [at?_append_proj_none _ _ (by simp only [dylean_trace_simps, $args,*])]; try rfl)))

private theorem getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {m : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE m)) :
    tr.getMessageSentAt i = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1, h]

private theorem getEventAt_eq_map {Ev : Type}
    [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (i : Nat) :
    tr.getEventAt Ev i = ((tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev)) := by
  rw [DY.Trace.getEventAt_eq_1]
  cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

private theorem trExposureAt_eq_none {tr : ExecTrace} {j : Nat} {e : DY.Libsignal.TripleRatchet.TREvent}
    (h : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j = some e)
    (hnot : (match e with
      | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs ..
      | .ExposedCKr .. | .ExposedMK .. | .ExposedSpqr .. => false
      | _ => true) = true) :
    trExposureAt tr j = none := by
  unfold trExposureAt; rw [h]; cases e <;> first | rfl | cases hnot

private theorem trExposureAt_eq_none_of_none {tr : ExecTrace} {j : Nat}
    (h : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j = none) :
    trExposureAt tr j = none := by
  unfold trExposureAt; rw [h]

private theorem t4_le_t5 : t4 ≤ t5 := by dsimp only [t5, aliceTr, aliceTrOpt]; dy_le
private theorem t5_le_t6 : t5 ≤ t6 := encTr_le _ _ _ _ _
private theorem t6_le_t7 : t6 ≤ t7 := encTr_le _ _ _ _ _
private theorem t7_le_t8 : t7 ≤ t8 := by dsimp only [t8]; dy_le
private theorem t8_le_t9 : t8 ≤ t9 := by dsimp only [t9]; dy_le
private theorem t9_le_t10 : t9 ≤ t10 := encTr_le _ _ _ _ _
private theorem t10_le_t11 : t10 ≤ t11 := by dsimp only [t11]; dy_le
private theorem t11_le_t12 : t11 ≤ t12 := by dsimp only [t12, exposeCkrTr]; dy_le
private theorem t12_le_t13 : t12 ≤ t13 := by dsimp only [t13, exposeCksTr]; dy_le
private theorem t13_le_t14 : t13 ≤ t14 := encTr_le _ _ _ _ _

private theorem t5_le_t7 : t5 ≤ t7 := Trace.le_trans _ _ _ t5_le_t6 t6_le_t7
private theorem t6_le_t8 : t6 ≤ t8 := Trace.le_trans _ _ _ t6_le_t7 t7_le_t8
private theorem t5_le_t8 : t5 ≤ t8 := Trace.le_trans _ _ _ t5_le_t6 t6_le_t8
private theorem t8_le_t10 : t8 ≤ t10 := Trace.le_trans _ _ _ t8_le_t9 t9_le_t10
private theorem t11_le_t13 : t11 ≤ t13 := Trace.le_trans _ _ _ t11_le_t12 t12_le_t13

private theorem t5_at_25 : t5.at? 25 = some (NetE o1.ek) := by
  dsimp only [t5, aliceTr, aliceTrOpt, o1]; peel_at? [t4_length]
private theorem t5_at_26 : t5.at? 26 = some (NetE o1.ct) := by
  dsimp only [t5, aliceTr, aliceTrOpt, o1]; peel_at? [t4_length]
private theorem t6_at_37 : t6.at? 37 = some (NetE (encMsg stA0 coins0 key0 m0)) := by
  dsimp only [t6, encTr, m0, coins0]; peel_at? [t5_length]
private theorem t7_at_44 : t7.at? 44 = some (NetE (encMsg stA1 coins1 key1 m1)) := by
  dsimp only [t7, encTr, m1, coins1]; peel_at? [t6_length]
private theorem t10_at_64 : t10.at? 64 = some (NetE (encMsg stB2 coins2 key2 m2)) := by
  dsimp only [t10, encTr, m2, coins2]; peel_at? [t9_length]
private theorem t14_at_82 : t14.at? 82 = some (NetE (encMsg stA4 coins3 key3 m3)) := by
  dsimp only [t14, encTr, m3, coins3]; peel_at? [t13_length]

private theorem t5_msg_25 : t5.getMessageSentAt 25 = some o1.ek := getMessageSentAt_of_at? t5_at_25
private theorem t5_msg_26 : t5.getMessageSentAt 26 = some o1.ct := getMessageSentAt_of_at? t5_at_26
private theorem t6_msg_25 : t6.getMessageSentAt 25 = some o1.ek := getMessageSentAt_of_at? (at?_mono t5_le_t6 t5_at_25)
private theorem t6_msg_26 : t6.getMessageSentAt 26 = some o1.ct := getMessageSentAt_of_at? (at?_mono t5_le_t6 t5_at_26)
private theorem t6_msg_37 : t6.getMessageSentAt 37 = some (encMsg stA0 coins0 key0 m0) := getMessageSentAt_of_at? t6_at_37
private theorem t7_msg_25 : t7.getMessageSentAt 25 = some o1.ek := getMessageSentAt_of_at? (at?_mono t5_le_t7 t5_at_25)
private theorem t7_msg_26 : t7.getMessageSentAt 26 = some o1.ct := getMessageSentAt_of_at? (at?_mono t5_le_t7 t5_at_26)
private theorem t7_msg_37 : t7.getMessageSentAt 37 = some (encMsg stA0 coins0 key0 m0) := getMessageSentAt_of_at? (at?_mono t6_le_t7 t6_at_37)
private theorem t7_msg_44 : t7.getMessageSentAt 44 = some (encMsg stA1 coins1 key1 m1) := getMessageSentAt_of_at? t7_at_44
private theorem t8_msg_25 : t8.getMessageSentAt 25 = some o1.ek := getMessageSentAt_of_at? (at?_mono t5_le_t8 t5_at_25)
private theorem t8_msg_26 : t8.getMessageSentAt 26 = some o1.ct := getMessageSentAt_of_at? (at?_mono t5_le_t8 t5_at_26)
private theorem t8_msg_44 : t8.getMessageSentAt 44 = some (encMsg stA1 coins1 key1 m1) := getMessageSentAt_of_at? (at?_mono t7_le_t8 t7_at_44)
private theorem t10_msg_64 : t10.getMessageSentAt 64 = some (encMsg stB2 coins2 key2 m2) := getMessageSentAt_of_at? t10_at_64
private theorem t14_msg_82 : t14.getMessageSentAt 82 = some (encMsg stA4 coins3 key3 m3) := getMessageSentAt_of_at? t14_at_82

/-! ## Symbolic Terms, Fast Evaluators, and Representation Witnesses -/

@[expose] def ekTerm : DY.Bytes := (t5.getMessageSentAt 25).getD (randTerm 0 0)
@[expose] def ctTerm : DY.Bytes := (t5.getMessageSentAt 26).getD (randTerm 0 0)
@[expose] def msg0Term : DY.Bytes := (t6.getMessageSentAt 37).getD (randTerm 0 0)
@[expose] def msg1Term : DY.Bytes := (t7.getMessageSentAt 44).getD (randTerm 0 0)
@[expose] def msgReply0Term : DY.Bytes := (t10.getMessageSentAt 64).getD (randTerm 0 0)
@[expose] def msg2Term : DY.Bytes := (t14.getMessageSentAt 82).getD (randTerm 0 0)
@[expose] def x3Rep : PreKeyRep := ⟨ekTerm, ctTerm, msg0Term⟩
@[expose] def x4Rep : PreKeyRep := ⟨ekTerm, ctTerm, msg1Term⟩

@[expose] def msg0Sig : TRSignalMsg := encSig stA0 coins0 key0 m0
@[expose] def msg1Sig : TRSignalMsg := encSig stA1 coins1 key1 m1
@[expose] def msgReply0Sig : TRSignalMsg := encSig stB2 coins2 key2 m2
@[expose] def msg2Sig : TRSignalMsg := encSig stA4 coins3 key3 m3

private theorem ekTerm_eq : ekTerm = o1.ek := by unfold ekTerm; rw [t5_msg_25]; rfl
private theorem ctTerm_eq : ctTerm = o1.ct := by unfold ctTerm; rw [t5_msg_26]; rfl
private theorem msg0Term_eq : msg0Term = encMsg stA0 coins0 key0 m0 := by unfold msg0Term; rw [t6_msg_37]; rfl
private theorem msg1Term_eq : msg1Term = encMsg stA1 coins1 key1 m1 := by unfold msg1Term; rw [t7_msg_44]; rfl
private theorem msgReply0Term_eq : msgReply0Term = encMsg stB2 coins2 key2 m2 := by unfold msgReply0Term; rw [t10_msg_64]; rfl
private theorem msg2Term_eq : msg2Term = encMsg stA4 coins3 key3 m3 := by unfold msg2Term; rw [t14_msg_82]; rfl

theorem parse_msg0Term : parseTrSignalMsg msg0Term = some msg0Sig := by
  rw [msg0Term_eq]; exact parse_encMsg stA0 coins0 key0 m0
theorem parse_msg1Term : parseTrSignalMsg msg1Term = some msg1Sig := by
  rw [msg1Term_eq]; exact parse_encMsg stA1 coins1 key1 m1
theorem parse_msgReply0Term : parseTrSignalMsg msgReply0Term = some msgReply0Sig := by
  rw [msgReply0Term_eq]; exact parse_encMsg stB2 coins2 key2 m2
theorem parse_msg2Term : parseTrSignalMsg msg2Term = some msg2Sig := by
  rw [msg2Term_eq]; exact parse_encMsg stA4 coins3 key3 m3

unseal DY.Bytes in
@[expose] def kemDecapFast (sk cipher : DY.Bytes) : Option DY.Bytes :=
  match cipher.view? DY.PQKem.Encap.SubF with
  | some { pk, entropy } =>
    match pk.view? DY.PQKem.Pk.SubF with
    | some { sk := sk' } =>
      if @decide (sk = sk') (decEqBytesFast sk sk') then
        some ({ pk, entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
      else none
    | none => none
  | none => none

unseal DY.Bytes in
theorem kemDecap_eq_fast : (@DY.PQKem.kemDecap DY.Bytes _) = kemDecapFast := by
  funext sk cipher
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes, kemDecapFast]
  cases cipher.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    rcases x with ⟨pk, entropy⟩; dsimp only
    cases pk.view? DY.PQKem.Pk.SubF with
    | none => rfl
    | some y => rcases y with ⟨sk'⟩; dsimp only; cases decEqBytesFast sk sk' <;> simp [*]

unseal DY.Bytes in
@[expose] def symDecFast (key iv ct : DY.Bytes) : Option DY.Bytes :=
  match ct.view? DY.SymEnc.Enc.SubF with
  | some { key := key', iv := iv', msg } =>
    if @decide (key = key') (decEqBytesFast key key') &&
       @decide (iv = iv') (decEqBytesFast iv iv') then some msg else none
  | none => none

unseal DY.Bytes in
theorem symDec_eq_fast : (@DY.SymEnc.symDec DY.Bytes _) = symDecFast := by
  funext key iv ct
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes, symDecFast]
  cases ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    rcases x with ⟨key', iv', msg⟩; dsimp only
    cases decEqBytesFast key key' <;> [simp [*]; (cases decEqBytesFast iv iv' <;> simp [*])]

def decEqSessionInfoFast : DecidableEq (@SessionInfo (@toTRExecBytes instHasExecBytes)) :=
  fun a b =>
    match decEqBytesFast a.sid b.sid,
        (inferInstance : Decidable (a.initiator = b.initiator ∧ a.me = b.me ∧ a.peer = b.peer)) with
    | isTrue h1, isTrue ⟨h2, h3, h4⟩ =>
      isTrue (by cases a; cases b; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg (·.sid) h))
    | _, isFalse h2 =>
      isFalse (fun h => h2 ⟨congrArg (·.initiator) h, congrArg (·.me) h, congrArg (·.peer) h⟩)

theorem ite_sessionInfo_eq_fast {α : Sort _} (a b : @SessionInfo (@toTRExecBytes instHasExecBytes)) (t e : α) :
    @ite α (a = b) (@DY.Libsignal.TripleRatchet.instDecidableEqSessionInfo (@toTRExecBytes instHasExecBytes) a b) t e =
    if (@decide (a = b) (decEqSessionInfoFast a b)) = true then t else e := by
  cases decEqSessionInfoFast a b <;> simp [*]

theorem decide_sessionInfo_eq_fast (a b : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    @decide (a = b) (@DY.Libsignal.TripleRatchet.instDecidableEqSessionInfo (@toTRExecBytes instHasExecBytes) a b) =
    @decide (a = b) (decEqSessionInfoFast a b) := by
  cases decEqSessionInfoFast a b <;> simp [*]

theorem ite_bytes_composed_eq_fast {α : Sort _} (a b : DY.Bytes) (t e : α) :
    @ite α (a = b) (@DY.instDecidableEqBytes DY.Libsignal.Composed.instBytesFunctor_symbolic a b) t e =
    if (@decide (a = b) (decEqBytesFast a b)) = true then t else e := by
  cases decEqBytesFast a b <;> simp [*]

theorem ite_bytes_tr_eq_fast {α : Sort _} (a b : DY.Bytes) (t e : α) :
    @ite α (a = b)
      (@DY.instDecidableEqBytes (@DY.Libsignal.TripleRatchet.HasExecBytes.bytesFunc (@toTRExecBytes instHasExecBytes)) a b) t e =
    if (@decide (a = b) (decEqBytesFast a b)) = true then t else e := by
  cases decEqBytesFast a b <;> simp [*]

theorem setupTrace_r0Comp : setupTrace r0Comp = t4 := by
  rw [← r0_eq_comp]; exact setupTrace_r0_eq

/-! ## Canonical Term Reduction & `cliTable` Gamma Lookups -/

private theorem toUTF8_eq (s : String) (bs : List (BitVec 8))
    (h : (String.ofList s.toList).toByteArray = ⟨(bs.map UInt8.ofBitVec).toArray⟩) :
    s.toUTF8 = ⟨(bs.map UInt8.ofBitVec).toArray⟩ := by
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := s), h]

private theorem utf8_pqxdhInfo :
    "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 =
      ⟨(Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.bPqxdhInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by decide +kernel)

private theorem utf8_ratchetInfo :
    "WhisperRatchet".toUTF8 =
      ⟨(Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.bRatchetInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by decide +kernel)

private theorem utf8_msgKeysInfo :
    "WhisperMessageKeys".toUTF8 =
      ⟨(Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.bMsgKeysInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by decide +kernel)

private theorem le_tRnd {a b sz : Nat} (h : a ≤ b) : tRnd a sz ≤ tRnd b sz := by
  unfold tRnd DY.Random.Random.pack
  have h1 := DY.Random.Random.toRepr_eq ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)
  have h2 := DY.Random.Random.toRepr_eq ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)
  refine (@DY.Bytes.le_pack_combine_empty 12 DY.Libsignal.Composed.SubF.internal _ (0 : Fin 12)
    (inferInstance : DY.BytesFunctor.Has DY.Random.Random) rfl
    ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)
    ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)).id =
          (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)).id
        rw [h1, h2])
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)).as.toArray = #[]
        rw [h1])
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)).as.toArray = #[]
        rw [h2])).mpr ?_
  have hcast : ∀ (t1 t2 : Nat)
      (hi : (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t1, size := sz } : DY.Random.Random DY.Bytes)).id =
            (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).id),
      ((DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := DY.Random.Random)
        (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).id).compare
        (hi ▸ (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t1, size := sz } : DY.Random.Random DY.Bytes)).data)
        (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).data).isLE =
      ((Ord.lex (inferInstance : Ord Nat) (inferInstance : Ord Nat)).compare (t1, sz) (t2, sz)).isLE := by
    intro t1 t2 hi
    simp only [DY.Random.Random.toRepr_eq] at hi ⊢
    exact congrArg Ordering.isLE (DY.Random.Random.ctorDataOrd_compare (t1, sz) (t2, sz))
  refine (hcast a b (by rw [h1, h2])).trans ?_
  simp only [compareLex, compareOn, compare, compareOfLessAndEq]
  split
  · rfl
  · split
    · simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
    · omega

private theorem dh_tRnd_le {a b : Nat} (h : b ≤ a) :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd a 32)) (tRnd b 32) =
      tDh (tDhPk (tRnd a 32)) (tRnd b 32) := by
  have hle : tRnd b 32 ≤ tRnd a 32 := le_tRnd h
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk, tDh, tDhPk,
    DY.BytesView.view_pack, hle, ↓reduceIte]

private theorem dh_tRnd_ge {a b : Nat} (h : a ≤ b) :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd a 32)) (tRnd b 32) =
      tDh (tDhPk (tRnd b 32)) (tRnd a 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_tRnd_le h

private theorem dh_10_0 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 0 32) =
    tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) := dh_tRnd_le (by decide)
private theorem dh_5_22 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 5 32)) (tRnd 22 32) =
    tDh (tDhPk (tRnd 22 32)) (tRnd 5 32) := dh_tRnd_ge (by decide)
private theorem dh_10_22 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 22 32) =
    tDh (tDhPk (tRnd 22 32)) (tRnd 10 32) := dh_tRnd_ge (by decide)
private theorem dh_10_24 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 24 32) =
    tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := dh_tRnd_ge (by decide)
private theorem dh_24_10 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 24 32)) (tRnd 10 32) =
    tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := dh_tRnd_le (by decide)
private theorem dh_24_45 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 24 32)) (tRnd 45 32) =
    tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := dh_tRnd_ge (by decide)
private theorem dh_45_24 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 45 32)) (tRnd 24 32) =
    tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := dh_tRnd_le (by decide)
private theorem dh_45_65 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 45 32)) (tRnd 65 32) =
    tDh (tDhPk (tRnd 65 32)) (tRnd 45 32) := dh_tRnd_ge (by decide)

private theorem spqrHeaded_trunc8 (x : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.spqrHeaded (DY.Trunc.trunc8 x) = false := by
  unfold DY.Libsignal.Composed.Refinement.spqrHeaded
  have h0 : DY.Trunc.trunc8 x = DY.BytesView.pack (SubF := DY.Trunc.Trunc8.SubF) ⟨x⟩ := rfl
  rw [h0,
    DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF,
    DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]
  rfl

private theorem view?_init_sendState (st coins : DY.Bytes) :
    (DY.BytesView.pack (SubF := DY.Spqr.SendState.SubF) ⟨st, coins⟩).view? DY.Spqr.InitState.SubF = none := by
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]

private theorem view?_init_recvState (st msg : DY.Bytes) :
    (DY.BytesView.pack (SubF := DY.Spqr.RecvState.SubF) ⟨st, msg⟩).view? DY.Spqr.InitState.SubF = none := by
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]

private theorem o1_ek_eq : o1.ek = tDhPk (tRnd 22 32) := by
  dsimp only [o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [t4_length]; rfl

private theorem o1_ct_eq : o1.ct = tKemEnc (tKemPk (tRnd 16 64)) (tRnd 23 32) := by
  dsimp only [o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement]
  rw [t4_length]; rfl

private theorem keys1_eq : keys1 =
    DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (tDh (tDhPk (tRnd 10 32)) (tRnd 0 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 5 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 10 32)) none
      (tKemSS (tKemPk (tRnd 16 64)) (tRnd 23 32))) := by
  dsimp only [keys1, o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.agree, ikA, ikB, spkB]
  rw [t4_length]
  simp only [normalizeX25519Key_dhPk]
  change DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
    (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 0 32))
    (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 5 32)) (tRnd 22 32))
    (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 22 32)) none _) = _
  rw [dh_10_0, dh_5_22, dh_10_22]; rfl

private theorem stA0_eq_canon :
    stA0.rk = (DY.Libsignal.TripleRatchet.kdfRk keys1.rk (tDh (tDhPk (tRnd 24 32)) (tRnd 10 32))).1 ∧
    stA0.cks = (DY.Libsignal.TripleRatchet.kdfRk keys1.rk (tDh (tDhPk (tRnd 24 32)) (tRnd 10 32))).2 ∧
    stA0.dhs = tRnd 24 32 ∧
    stA0.myIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 0 32)) ∧
    stA0.peerIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 5 32)) ∧
    stA0.spqr = DY.Spqr.spqrInit keys1.pqr DY.Libsignal.TripleRatchet.spqrA2B ∧
    stA0.ns = 0 ∧ stA0.pn = 0 := by
  have hdh : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkB) dhsA = tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := by
    dsimp only [DY.Libsignal.PQXDH.agree]; rw [normalizeX25519Key_dhPk]; exact dh_10_24
  have hrk : (DY.Libsignal.TripleRatchet.createChain keys1.rk (DY.DiffieHellman.dhPk spkB) dhsA) =
      DY.Libsignal.TripleRatchet.kdfRk keys1.rk (tDh (tDhPk (tRnd 24 32)) (tRnd 10 32)) := by
    dsimp only [DY.Libsignal.TripleRatchet.createChain]; rw [hdh]
  have ho_spk : o1.spk = DY.DiffieHellman.dhPk spkB := rfl
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [stA0, aliceSt]; rw [ho_spk]; exact congrArg Prod.fst hrk
  · dsimp only [stA0, aliceSt]; rw [ho_spk]; exact congrArg Prod.snd hrk

private theorem stB0'_eq_canon :
    stB0'.rk = (DY.Libsignal.TripleRatchet.kdfRk stA0.rk (tDh (tDhPk (tRnd 45 32)) (tRnd 24 32))).1 ∧
    stB0'.cks = (DY.Libsignal.TripleRatchet.kdfRk stA0.rk (tDh (tDhPk (tRnd 45 32)) (tRnd 24 32))).2 ∧
    stB0'.dhs = tRnd 45 32 ∧
    stB0'.myIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 5 32)) ∧
    stB0'.peerIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 0 32)) ∧
    stB0'.spqr = DY.Spqr.spqrInit keys1.pqr DY.Libsignal.TripleRatchet.spqrB2A ∧
    stB0'.ns = 0 ∧ stB0'.pn = 0 := by
  have h1 : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk dhsA) spkB = tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := by
    dsimp only [DY.Libsignal.PQXDH.agree]; rw [normalizeX25519Key_dhPk]; exact dh_24_10
  have h2 : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk dhsA) dhsB1 = tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := by
    dsimp only [DY.Libsignal.PQXDH.agree]; rw [normalizeX25519Key_dhPk]; exact dh_24_45
  have hrk : (DY.Libsignal.TripleRatchet.createChain keys1.rk (DY.DiffieHellman.dhPk dhsA) spkB).1 = stA0.rk := by
    rw [stA0_eq_canon.1]; dsimp only [DY.Libsignal.TripleRatchet.createChain]; rw [h1]
  have hcc : DY.Libsignal.TripleRatchet.createChain stA0.rk (DY.DiffieHellman.dhPk dhsA) dhsB1 =
      DY.Libsignal.TripleRatchet.kdfRk stA0.rk (tDh (tDhPk (tRnd 45 32)) (tRnd 24 32)) := by
    dsimp only [DY.Libsignal.TripleRatchet.createChain]; rw [h2]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [stB0', ratchetState, stB00, bobSt0]; rw [hrk, hcc]
  · dsimp only [stB0', ratchetState, stB00, bobSt0]; rw [hrk, hcc]

private theorem stA4_eq_canon :
    stA4.rk = (DY.Libsignal.TripleRatchet.kdfRk stB0'.rk (tDh (tDhPk (tRnd 65 32)) (tRnd 45 32))).1 ∧
    stA4.cks = (DY.Libsignal.TripleRatchet.kdfRk stB0'.rk (tDh (tDhPk (tRnd 65 32)) (tRnd 45 32))).2 ∧
    stA4.dhs = tRnd 65 32 ∧
    stA4.myIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 0 32)) ∧
    stA4.peerIk = DY.Libsignal.PQXDH.serializedIk (tDhPk (tRnd 5 32)) ∧
    stA4.spqr = recvSt stA2.spqr pqm2 ∧
    stA4.ns = 0 ∧ stA4.pn = 1 := by
  have h1 : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk dhsB1) dhsA = tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := by
    dsimp only [DY.Libsignal.PQXDH.agree]; rw [normalizeX25519Key_dhPk]; exact dh_45_24
  have h2 : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk dhsB1) dhsA2 = tDh (tDhPk (tRnd 65 32)) (tRnd 45 32) := by
    dsimp only [DY.Libsignal.PQXDH.agree]; rw [normalizeX25519Key_dhPk]; exact dh_45_65
  have hrk : (DY.Libsignal.TripleRatchet.createChain stA0.rk (DY.DiffieHellman.dhPk dhsB1) dhsA).1 = stB0'.rk := by
    rw [stB0'_eq_canon.1]; dsimp only [DY.Libsignal.TripleRatchet.createChain]; rw [h1]
  have hcc : DY.Libsignal.TripleRatchet.createChain stB0'.rk (DY.DiffieHellman.dhPk dhsB1) dhsA2 =
      DY.Libsignal.TripleRatchet.kdfRk stB0'.rk (tDh (tDhPk (tRnd 65 32)) (tRnd 45 32)) := by
    dsimp only [DY.Libsignal.TripleRatchet.createChain]; rw [h2]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [stA4, stA3', ratchetState, stA2, stA1, encSt]; rw [stA0_eq_canon.2.2.1]; change (DY.Libsignal.TripleRatchet.createChain (DY.Libsignal.TripleRatchet.createChain stA0.rk (DY.DiffieHellman.dhPk dhsB1) dhsA).1 (DY.DiffieHellman.dhPk dhsB1) dhsA2).1 = _; rw [hrk, hcc]
  · dsimp only [stA4, stA3', ratchetState, stA2, stA1, encSt]; rw [stA0_eq_canon.2.2.1]; change (DY.Libsignal.TripleRatchet.createChain (DY.Libsignal.TripleRatchet.createChain stA0.rk (DY.DiffieHellman.dhPk dhsB1) dhsA).1 (DY.DiffieHellman.dhPk dhsB1) dhsA2).2 = _; rw [hrk, hcc]

private theorem gamma_cli_btGet (id : Nat) (n : Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs.CertNode)
    (t : DY.Bytes) (hget : btGet cliTable.depth cliTable.idTree id = some n) (ht : t = n.term) :
    gamma myInterp S0Comp myGhostComp t = lookupBytes cliTable.depth cliTable.idTree id := by
  unfold lookupBytes; rw [hget, ht]; exact (cliTable_sound n (btGet_mem hget)).2.1.symm

local macro "cli_gamma_rfl" id:num : tactic =>
  `(tactic| exact gamma_cli_btGet $id _ _ rfl rfl)

local macro "cli_gamma_eval" id:num : tactic =>
  `(tactic| (
    refine gamma_cli_btGet $id _ _ rfl ?_
    dsimp only [msg0Sig, msg1Sig, msgReply0Sig, msg2Sig, encSig, encMsg]
    try simp only [stA4_eq_canon.1, stA4_eq_canon.2.1, stA4_eq_canon.2.2.1,
      stA4_eq_canon.2.2.2.1, stA4_eq_canon.2.2.2.2.1, stA4_eq_canon.2.2.2.2.2.1,
      stA4_eq_canon.2.2.2.2.2.2.1, stA4_eq_canon.2.2.2.2.2.2.2,
      stA1, stA2, stB1, stB2, stB3, encSt, recvSt,
      key0, key1, key2, key3, pqm0, pqm1, pqm2, pqm3,
      stB0'_eq_canon.1, stB0'_eq_canon.2.1, stB0'_eq_canon.2.2.1,
      stB0'_eq_canon.2.2.2.1, stB0'_eq_canon.2.2.2.2.1, stB0'_eq_canon.2.2.2.2.2.1,
      stB0'_eq_canon.2.2.2.2.2.2.1, stB0'_eq_canon.2.2.2.2.2.2.2,
      stA0_eq_canon.1, stA0_eq_canon.2.1, stA0_eq_canon.2.2.1, stA0_eq_canon.2.2.2.1,
      stA0_eq_canon.2.2.2.2.1, stA0_eq_canon.2.2.2.2.2.1, stA0_eq_canon.2.2.2.2.2.2.1,
      stA0_eq_canon.2.2.2.2.2.2.2,
      keys1_eq,
      DY.Libsignal.PQXDH.pqxdhKdf, DY.Libsignal.PQXDH.pqxdhIkm,
      DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.PQXDH.discontinuity,
      DY.Libsignal.TripleRatchet.kdfRk, DY.Libsignal.TripleRatchet.kdfCk,
      DY.Libsignal.TripleRatchet.trMsgKeys, DY.Libsignal.TripleRatchet.computeMac,
      DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
      DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.TripleRatchet.lit,
      DY.Libsignal.TripleRatchet.litByte,
      DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.Spqr.InitState.SubF.pack,
      DY.Spqr.SendState.SubF.pack, DY.Spqr.RecvState.SubF.pack,
      DY.BytesView.view_pack, view?_init_sendState, view?_init_recvState,
      utf8_pqxdhInfo, utf8_ratchetInfo, utf8_msgKeysInfo]
    rfl))

private theorem cli_gamma_core :
    gamma myInterp S0Comp myGhostComp (DY.DiffieHellman.dhPk spkB) = lookupBytes cliTable.depth cliTable.idTree 14 ∧
    gamma myInterp S0Comp myGhostComp (DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spkB))) = lookupBytes cliTable.depth cliTable.idTree 199 ∧
    gamma myInterp S0Comp myGhostComp (DY.PQKem.kemPk pqskB) = lookupBytes cliTable.depth cliTable.idTree 21 ∧
    gamma myInterp S0Comp myGhostComp (DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))) = lookupBytes cliTable.depth cliTable.idTree 203 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 22 32) = lookupBytes cliTable.depth cliTable.idTree 16 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 23 32) = lookupBytes cliTable.depth cliTable.idTree 22 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 24 32) = lookupBytes cliTable.depth cliTable.idTree 32 ∧
    gamma myInterp S0Comp myGhostComp o1.ek = lookupBytes cliTable.depth cliTable.idTree 17 ∧
    gamma myInterp S0Comp myGhostComp o1.ct = lookupBytes cliTable.depth cliTable.idTree 127 ∧
    gamma myInterp S0Comp myGhostComp m0 = lookupBytes cliTable.depth cliTable.idTree 140 ∧
    gamma myInterp S0Comp myGhostComp coins0 = lookupBytes cliTable.depth cliTable.idTree 59 ∧
    gamma myInterp S0Comp myGhostComp m1 = lookupBytes cliTable.depth cliTable.idTree 156 ∧
    gamma myInterp S0Comp myGhostComp coins1 = lookupBytes cliTable.depth cliTable.idTree 63 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 45 32) = lookupBytes cliTable.depth cliTable.idTree 65 ∧
    gamma myInterp S0Comp myGhostComp m2 = lookupBytes cliTable.depth cliTable.idTree 172 ∧
    gamma myInterp S0Comp myGhostComp coins2 = lookupBytes cliTable.depth cliTable.idTree 81 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 65 32) = lookupBytes cliTable.depth cliTable.idTree 83 ∧
    gamma myInterp S0Comp myGhostComp m3 = lookupBytes cliTable.depth cliTable.idTree 188 ∧
    gamma myInterp S0Comp myGhostComp coins3 = lookupBytes cliTable.depth cliTable.idTree 95 ∧
    gamma myInterp S0Comp myGhostComp (randTerm 83 32) = lookupBytes cliTable.depth cliTable.idTree 204 ∧
    gamma myInterp S0Comp myGhostComp keys1.ck = lookupBytes cliTable.depth cliTable.idTree 47 ∧
    gamma myInterp S0Comp myGhostComp stA4.cks = lookupBytes cliTable.depth cliTable.idTree 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cli_gamma_rfl 14
  · cli_gamma_rfl 199
  · cli_gamma_rfl 21
  · cli_gamma_rfl 203
  · cli_gamma_rfl 16
  · cli_gamma_rfl 22
  · cli_gamma_rfl 32
  · exact gamma_cli_btGet 17 _ _ rfl o1_ek_eq
  · exact gamma_cli_btGet 127 _ _ rfl o1_ct_eq
  · cli_gamma_rfl 140
  · cli_gamma_rfl 59
  · cli_gamma_rfl 156
  · cli_gamma_rfl 63
  · cli_gamma_rfl 65
  · cli_gamma_rfl 172
  · cli_gamma_rfl 81
  · cli_gamma_rfl 83
  · cli_gamma_rfl 188
  · cli_gamma_rfl 95
  · cli_gamma_rfl 204
  · cli_gamma_eval 47
  · cli_gamma_eval 89

private theorem cli_gamma_msg0 :
    gamma myInterp S0Comp myGhostComp msg0Sig.ratchetKey = lookupBytes cliTable.depth cliTable.idTree 33 ∧
    gamma myInterp S0Comp myGhostComp msg0Sig.ciphertext = lookupBytes cliTable.depth cliTable.idTree 141 ∧
    gamma myInterp S0Comp myGhostComp msg0Sig.pqRatchet = lookupBytes cliTable.depth cliTable.idTree 73 ∧
    gamma myInterp S0Comp myGhostComp msg0Sig.wire = lookupBytes cliTable.depth cliTable.idTree 142 ∧
    gamma myInterp S0Comp myGhostComp msg0Sig.mac = lookupBytes cliTable.depth cliTable.idTree 146 ∧
    gamma myInterp S0Comp myGhostComp (encMsg stA0 coins0 key0 m0) = lookupBytes cliTable.depth cliTable.idTree 147 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cli_gamma_eval 33
  · cli_gamma_eval 141
  · cli_gamma_eval 73
  · cli_gamma_eval 142
  · cli_gamma_eval 146
  · cli_gamma_eval 147

private theorem cli_gamma_msg1 :
    gamma myInterp S0Comp myGhostComp msg1Sig.ratchetKey = lookupBytes cliTable.depth cliTable.idTree 33 ∧
    gamma myInterp S0Comp myGhostComp msg1Sig.ciphertext = lookupBytes cliTable.depth cliTable.idTree 157 ∧
    gamma myInterp S0Comp myGhostComp msg1Sig.pqRatchet = lookupBytes cliTable.depth cliTable.idTree 77 ∧
    gamma myInterp S0Comp myGhostComp msg1Sig.wire = lookupBytes cliTable.depth cliTable.idTree 158 ∧
    gamma myInterp S0Comp myGhostComp msg1Sig.mac = lookupBytes cliTable.depth cliTable.idTree 162 ∧
    gamma myInterp S0Comp myGhostComp (encMsg stA1 coins1 key1 m1) = lookupBytes cliTable.depth cliTable.idTree 163 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cli_gamma_eval 33
  · cli_gamma_eval 157
  · cli_gamma_eval 77
  · cli_gamma_eval 158
  · cli_gamma_eval 162
  · cli_gamma_eval 163

private theorem cli_gamma_msgReply0 :
    gamma myInterp S0Comp myGhostComp msgReply0Sig.ratchetKey = lookupBytes cliTable.depth cliTable.idTree 66 ∧
    gamma myInterp S0Comp myGhostComp msgReply0Sig.ciphertext = lookupBytes cliTable.depth cliTable.idTree 173 ∧
    gamma myInterp S0Comp myGhostComp msgReply0Sig.pqRatchet = lookupBytes cliTable.depth cliTable.idTree 90 ∧
    gamma myInterp S0Comp myGhostComp msgReply0Sig.wire = lookupBytes cliTable.depth cliTable.idTree 174 ∧
    gamma myInterp S0Comp myGhostComp msgReply0Sig.mac = lookupBytes cliTable.depth cliTable.idTree 178 ∧
    gamma myInterp S0Comp myGhostComp (encMsg stB2 coins2 key2 m2) = lookupBytes cliTable.depth cliTable.idTree 179 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cli_gamma_eval 66
  · cli_gamma_eval 173
  · cli_gamma_eval 90
  · cli_gamma_eval 174
  · cli_gamma_eval 178
  · cli_gamma_eval 179

private theorem cli_gamma_msg2 :
    gamma myInterp S0Comp myGhostComp msg2Sig.ratchetKey = lookupBytes cliTable.depth cliTable.idTree 84 ∧
    gamma myInterp S0Comp myGhostComp msg2Sig.ciphertext = lookupBytes cliTable.depth cliTable.idTree 189 ∧
    gamma myInterp S0Comp myGhostComp msg2Sig.pqRatchet = lookupBytes cliTable.depth cliTable.idTree 190 ∧
    gamma myInterp S0Comp myGhostComp msg2Sig.wire = lookupBytes cliTable.depth cliTable.idTree 191 ∧
    gamma myInterp S0Comp myGhostComp msg2Sig.mac = lookupBytes cliTable.depth cliTable.idTree 195 ∧
    gamma myInterp S0Comp myGhostComp (encMsg stA4 coins3 key3 m3) = lookupBytes cliTable.depth cliTable.idTree 196 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cli_gamma_eval 84
  · cli_gamma_eval 189
  · cli_gamma_eval 190
  · cli_gamma_eval 191
  · cli_gamma_eval 195
  · cli_gamma_eval 196

/-! ## `PreKeyWire` & `pubBytes` Helpers -/

private theorem pubBytes_r0Comp_0 :
    pubBytes myInterp (secretBytes r0Comp 0) = pkMsg0.idPub.toList := by
  have hs : secretBytes r0Comp 0 = (List.Vector.replicate 32 1#8).toList := by
    unfold secretBytes
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0Comp (by decide)]
    rfl
  have hag : DY.Libsignal.Composed.Refinement.Cli.ModelAgree myInterp myParams := myHooks_agree
  rw [hs, Symbolic.Swarm.CREF.Cli.pubBytes_eq_keyPairOf_of_modelAgree hag]
  decide +kernel

private theorem parsePreKeyWire_pkMsg0 :
    ∃ inner, parsePreKeyWire (CryptoVerification.E2E.wirePrekey :: pkMsg0.bytes) = some
      { version := 4, preKeyId := pkMsg0.opkId, signedPreKeyId := pkMsg0.spkId,
        kyberPreKeyId := some pkMsg0.kpkId,
        kyberCiphertext := some (CryptoVerification.E2E.kyberKey pkMsg0.kyberCt),
        baseKey := CryptoVerification.E2E.djbKey pkMsg0.baseKey,
        identityKey := CryptoVerification.E2E.djbKey pkMsg0.idPub,
        message := pkMsg0.inner, inner } := by
  have hm := SessionCliModel04.call3_model
  unfold CryptoVerification.SignalSession.pqRecvPrekeyModel at hm
  cases ht : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec pkMsg0.inner with
  | error _ => rw [ht] at hm; cases hm
  | ok inner =>
    refine ⟨inner, ?_⟩
    rw [DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg0 (by decide), ht]

private theorem parsePreKeyWire_pkMsg1 :
    ∃ inner, parsePreKeyWire (CryptoVerification.E2E.wirePrekey :: pkMsg1.bytes) = some
      { version := 4, preKeyId := pkMsg1.opkId, signedPreKeyId := pkMsg1.spkId,
        kyberPreKeyId := some pkMsg1.kpkId,
        kyberCiphertext := some (CryptoVerification.E2E.kyberKey pkMsg1.kyberCt),
        baseKey := CryptoVerification.E2E.djbKey pkMsg1.baseKey,
        identityKey := CryptoVerification.E2E.djbKey pkMsg1.idPub,
        message := pkMsg1.inner, inner } := by
  have hm := SessionCliModel04.call4_model
  unfold CryptoVerification.SignalSession.pqRecvPrekeyModel at hm
  cases ht : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec pkMsg1.inner with
  | error _ => rw [ht] at hm; cases hm
  | ok inner =>
    refine ⟨inner, ?_⟩
    rw [DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg1 (by decide), ht]

private theorem x3Rep_ok :
    preKeyRepTableBool (gamma myInterp S0Comp myGhostComp) (wirePrekeyTag :: pkMsg0.bytes) x3Rep msg0Sig = true := by
  obtain ⟨_, _, _, _, _, _, _, h17, h127, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cli_gamma_core
  obtain ⟨h33, h141, h73, h142, h146, h147⟩ := cli_gamma_msg0
  have hw : wirePrekeyTag = CryptoVerification.E2E.wirePrekey := rfl
  have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded msg0Sig.mac = false := spqrHeaded_trunc8 _
  unfold preKeyRepTableBool x3Rep
  rw [hw, DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg0 (by decide),
    ekTerm_eq, ctTerm_eq, msg0Term_eq, h17, h127, h147, h142, h146, h141, h33, h73, hsp]
  decide +kernel

private theorem x4Rep_ok :
    preKeyRepTableBool (gamma myInterp S0Comp myGhostComp) (wirePrekeyTag :: pkMsg1.bytes) x4Rep msg1Sig = true := by
  obtain ⟨_, _, _, _, _, _, _, h17, h127, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cli_gamma_core
  obtain ⟨h33, h157, h77, h158, h162, h163⟩ := cli_gamma_msg1
  have hw : wirePrekeyTag = CryptoVerification.E2E.wirePrekey := rfl
  have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded msg1Sig.mac = false := spqrHeaded_trunc8 _
  unfold preKeyRepTableBool x4Rep
  rw [hw, DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg1 (by decide),
    ekTerm_eq, ctTerm_eq, msg1Term_eq, h17, h127, h163, h158, h162, h157, h33, h77, hsp]
  decide +kernel

private theorem msg1_ok :
    recvRepTableBool (gamma myInterp S0Comp myGhostComp) pkMsg1.inner msg1Term msg1Sig = true := by
  obtain ⟨h33, h157, h77, h158, h162, h163⟩ := cli_gamma_msg1
  unfold recvRepTableBool; rw [msg1Term_eq, h163, h158, h162, h157, h33, h77]
  have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded msg1Sig.mac = false := spqrHeaded_trunc8 _
  rw [hsp]; decide +kernel

private theorem msgReply0_ok :
    recvRepTableBool (gamma myInterp S0Comp myGhostComp) bodyReply0 msgReply0Term msgReply0Sig = true := by
  obtain ⟨h66, h173, h90, h174, h178, h179⟩ := cli_gamma_msgReply0
  unfold recvRepTableBool; rw [msgReply0Term_eq, h179, h174, h178, h173, h66, h90]
  have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded msgReply0Sig.mac = false := spqrHeaded_trunc8 _
  rw [hsp]; decide +kernel

private theorem msg2_ok :
    recvRepTableBool (gamma myInterp S0Comp myGhostComp) body2 msg2Term msg2Sig = true := by
  obtain ⟨h84, h189, h190, h191, h195, h196⟩ := cli_gamma_msg2
  unfold recvRepTableBool; rw [msg2Term_eq, h196, h191, h195, h189, h84, h190]
  have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded msg2Sig.mac = false := spqrHeaded_trunc8 _
  rw [hsp]; decide +kernel

theorem x3Rep_mem_pre3 : x3Rep ∈ preKeyRepresentationsOn myInterp r0 S0 myGhost (runTrace r0 msPre3)
      (wirePrekeyTag :: pkMsg0.bytes) :=
  preKeyRep_of_tableBool (by rw [S0_eq_comp, myGhost_eq_comp])
    (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) r0_eq_comp)
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 25) (by dsimp only [x3Rep]; rw [ekTerm_eq]; exact t7_msg_25))
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 26) (by dsimp only [x3Rep]; rw [ctTerm_eq]; exact t7_msg_26))
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 37) (by dsimp only [x3Rep]; rw [msg0Term_eq]; exact t7_msg_37))
    parse_msg0Term
    (by obtain ⟨inner, hp⟩ := parsePreKeyWire_pkMsg0
        have hw : wirePrekeyTag = CryptoVerification.E2E.wirePrekey := rfl
        unfold preKeyHdrBool
        rw [r0_eq_comp, hw, hp, pubBytes_r0Comp_0]; dsimp only; clear inner hp hw; decide +kernel)
    x3Rep_ok

theorem x4Rep_mem_pre4 : x4Rep ∈ preKeyRepresentationsOn myInterp r0 S0 myGhost (runTrace r0 msPre4)
      (wirePrekeyTag :: pkMsg1.bytes) :=
  preKeyRep_of_tableBool (by rw [S0_eq_comp, myGhost_eq_comp])
    (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) r0_eq_comp)
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 25) (by dsimp only [x4Rep]; rw [ekTerm_eq]; exact t8_msg_25))
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 26) (by dsimp only [x4Rep]; rw [ctTerm_eq]; exact t8_msg_26))
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 44) (by dsimp only [x4Rep]; rw [msg1Term_eq]; exact t8_msg_44))
    parse_msg1Term
    (by obtain ⟨inner, hp⟩ := parsePreKeyWire_pkMsg1
        have hw : wirePrekeyTag = CryptoVerification.E2E.wirePrekey := rfl
        unfold preKeyHdrBool
        rw [r0_eq_comp, hw, hp, pubBytes_r0Comp_0]; dsimp only; clear inner hp hw; decide +kernel)
    x4Rep_ok

private theorem parse_pkMsg1_message :
    (parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes)).map (·.message) = some pkMsg1.inner := by
  obtain ⟨_, hp⟩ := parsePreKeyWire_pkMsg1
  change (parsePreKeyWire (CryptoVerification.E2E.wirePrekey :: pkMsg1.bytes)).map (·.message) = _
  rw [hp]; rfl

theorem msg1Term_mem_pre4 {p : PreKeyFields} (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes) = some p) :
    msg1Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre4) p.message := by
  have hmsg := parse_pkMsg1_message
  rw [hp] at hmsg; have hmsg' : p.message = pkMsg1.inner := Option.some.inj hmsg; rw [hmsg']
  exact recvRep_of_tableBool (by rw [S0_eq_comp, myGhost_eq_comp])
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 44) (by rw [msg1Term_eq]; exact t8_msg_44))
    parse_msg1Term msg1_ok

theorem msgReply0Term_mem_pre6 :
    msgReply0Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre6) bodyReply0 :=
  recvRep_of_tableBool (by rw [S0_eq_comp, myGhost_eq_comp])
    (runTrace_take_eq 6 ▸ attackerKnows_of_getMessageSentAt (idx := 64) (by rw [msgReply0Term_eq]; exact t10_msg_64))
    parse_msgReply0Term msgReply0_ok

theorem msg2Term_mem_pre8 : msg2Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre8) body2 :=
  recvRep_of_tableBool (by rw [S0_eq_comp, myGhost_eq_comp])
    (runTrace_take_eq 10 ▸ attackerKnows_of_getMessageSentAt (idx := 82) (by rw [msg2Term_eq]; exact t14_msg_82))
    parse_msg2Term msg2_ok

/-! ## `bobDoneBaseKeys`, `sessionHandshakeEvents`, `sessionBaseKeys`, and `pendingPreKey` -/

private theorem bobDoneBaseKeys_nil : bobDoneBaseKeys Trace.nil = [] := by
  unfold bobDoneBaseKeys; rw [nil_len]; rfl

private theorem bobDoneBaseKeys_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (hnone : (tr.append e).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none) :
    bobDoneBaseKeys (tr.append e) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hnone]
  dsimp only; rw [List.append_nil]
  apply filterMap_congr_mem; intro i hi
  have hlt : i < tr.length := List.mem_range.mp hi
  rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hlt]

private theorem bobDoneBaseKeys_append_pqNonBob (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ a b c d e f g h i j, ev ≠ .BobDone a b c d e f g h i j) :
    bobDoneBaseKeys (tr.append (EvP ev)) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hat : (tr.append (EvP ev)).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = some ev := by
    rw [getEventAt_eq_map, at?_append_at _ _ rfl]; rfl
  rw [hat]
  cases ev <;> try exact (hnot _ _ _ _ _ _ _ _ _ _ rfl).elim
  all_goals
    dsimp only; rw [List.append_nil]
    apply filterMap_congr_mem; intro i hi
    have hlt : i < tr.length := List.mem_range.mp hi
    rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hlt]

private theorem bobDoneBaseKeys_append_bobDone (tr : ExecTrace)
    (a b c d e f g ek ct k) :
    bobDoneBaseKeys (tr.append (EvP (.BobDone a b c d e f g ek ct k))) =
      bobDoneBaseKeys tr ++ [ek] := by
  unfold bobDoneBaseKeys
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hat : (tr.append (EvP (.BobDone a b c d e f g ek ct k))).getEventAt
      DY.Libsignal.PQXDH.PQXDHEvent tr.length = some (.BobDone a b c d e f g ek ct k) := by
    rw [getEventAt_eq_map, at?_append_at _ _ rfl]; rfl
  rw [hat]
  congr 1; apply filterMap_congr_mem; intro i hi
  have hlt : i < tr.length := List.mem_range.mp hi
  rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hlt]

local macro "strip_bobDone" : tactic =>
  `(tactic| (
    repeat first
      | rw [bobDoneBaseKeys_append_other _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)]
      | rw [bobDoneBaseKeys_append_bobDone]
      | rw [bobDoneBaseKeys_append_pqNonBob _ _ (by intro _ _ _ _ _ _ _ _ _ _ h; cases h)]))

private theorem bobDoneBaseKeys_t4 : bobDoneBaseKeys t4 = [] := by
  rw [t4_eq, t3_eq, t2_eq, t1_eq]
  dsimp only [genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr]
  strip_bobDone; exact bobDoneBaseKeys_nil

private theorem bobDoneBaseKeys_t7 : bobDoneBaseKeys t7 = [] := by
  dsimp only [t7, t6, encTr, t5, aliceTr, aliceTrOpt]
  strip_bobDone; exact bobDoneBaseKeys_t4

private theorem bobDoneBaseKeys_t8 : bobDoneBaseKeys t8 = [o1.ek] := by
  dsimp only [t8]; strip_bobDone; rw [bobDoneBaseKeys_t7]; rfl

private theorem sessionHandshakeEvents_nil (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    sessionHandshakeEvents Trace.nil s0 = [] := by
  unfold sessionHandshakeEvents; rw [nil_len]; rfl

private theorem sessionHandshakeEvents_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes))
    (hnone : (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent tr.length = none)
    (hbound : ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length) :
    sessionHandshakeEvents (tr.append e) s0 = sessionHandshakeEvents tr s0 := by
  unfold sessionHandshakeEvents
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hnone]
  dsimp only; rw [List.append_nil]
  apply filterMap_congr_mem; intro i hi
  have hlt : i < tr.length := List.mem_range.mp hi
  have hce : (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent i =
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i := by
    rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hlt]
  rw [hce]
  cases hge : tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with
  | none => rfl
  | some ev =>
    rcases ev with ⟨s, d⟩
    have hd := hbound i hlt s d hge
    dsimp only; split
    · rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hd]
    · rfl

private theorem sessionHandshakeEvents_append_hs (tr : ExecTrace)
    (s : @SessionInfo (@toTRExecBytes instHasExecBytes)) (d : Nat)
    (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes))
    (hbound : ∀ i < tr.length, ∀ s' d',
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s' d') → d' < tr.length) :
    sessionHandshakeEvents (tr.append (EvC (.HandshakeSession s d))) s0 =
      sessionHandshakeEvents tr s0 ++
        (if s = s0 then ((tr.append (EvC (.HandshakeSession s d))).getEventAt
          DY.Libsignal.PQXDH.PQXDHEvent d).toList else []) := by
  unfold sessionHandshakeEvents
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hat : (tr.append (EvC (.HandshakeSession s d))).getEventAt
      DY.Libsignal.Composed.ComposedEvent tr.length = some (.HandshakeSession s d) := by
    rw [getEventAt_eq_map, at?_append_at _ _ rfl]; rfl
  rw [hat]; dsimp only
  congr 1
  · apply filterMap_congr_mem; intro i hi
    have hlt : i < tr.length := List.mem_range.mp hi
    have hce : (tr.append (EvC (.HandshakeSession s d))).getEventAt DY.Libsignal.Composed.ComposedEvent i =
        tr.getEventAt DY.Libsignal.Composed.ComposedEvent i := by
      rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hlt]
    rw [hce]
    cases hge : tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rfl
    | some ev =>
      rcases ev with ⟨s', d'⟩
      have hd := hbound i hlt s' d' hge
      dsimp only; split
      · rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt _ _ hd]
      · rfl
  · by_cases hs : s = s0
    · simp only [hs, ↓reduceIte]
      cases (tr.append (EvC (.HandshakeSession s d))).getEventAt DY.Libsignal.PQXDH.PQXDHEvent d <;> rfl
    · simp only [hs, ↓reduceIte]

private theorem ce_none_nil : ∀ i < (Trace.nil : ExecTrace).length,
    (Trace.nil : ExecTrace).getEventAt DY.Libsignal.Composed.ComposedEvent i = none := by
  intro i hi; rw [nil_len] at hi; omega

private theorem ce_none_append {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (htr : ∀ i < tr.length, tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = none)
    (he : (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent tr.length = none) :
    ∀ i < (tr.append e).length, (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent i = none := by
  intro i hi; rw [append_len] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [getEventAt_eq_map, at?_append_of_lt _ _ hlt, ← getEventAt_eq_map]; exact htr i hlt
  · exact he

private theorem ce_bound_of_none {tr : ExecTrace}
    (htr : ∀ i < tr.length, tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = none) :
    ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length := by
  intro i hi s d h; rw [htr i hi] at h; cases h

private theorem ce_bound_append_other {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (htr : ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length)
    (he : (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent tr.length = none) :
    ∀ i < (tr.append e).length, ∀ s d,
      (tr.append e).getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) →
        d < (tr.append e).length := by
  intro i hi s d h; rw [append_len] at hi ⊢
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [getEventAt_eq_map, at?_append_of_lt _ _ hlt, ← getEventAt_eq_map] at h
    exact Nat.lt_succ_of_lt (htr i hlt s d h)
  · rw [he] at h; cases h

private theorem ce_bound_append_hs {tr : ExecTrace}
    {s₀ : @SessionInfo (@toTRExecBytes instHasExecBytes)} {d₀ : Nat}
    (htr : ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length)
    (hd₀ : d₀ < tr.length + 1) :
    ∀ i < (tr.append (EvC (.HandshakeSession s₀ d₀))).length, ∀ s d,
      (tr.append (EvC (.HandshakeSession s₀ d₀))).getEventAt DY.Libsignal.Composed.ComposedEvent i =
        some (.HandshakeSession s d) → d < (tr.append (EvC (.HandshakeSession s₀ d₀))).length := by
  intro i hi s d h; rw [append_len] at hi ⊢
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [getEventAt_eq_map, at?_append_of_lt _ _ hlt, ← getEventAt_eq_map] at h
    exact Nat.lt_succ_of_lt (htr i hlt s d h)
  · rw [getEventAt_eq_map, at?_append_at _ _ rfl] at h
    injection h with heq; injection heq; subst_vars; exact hd₀

private theorem t4_ce_none : ∀ i < t4.length, t4.getEventAt DY.Libsignal.Composed.ComposedEvent i = none := by
  rw [t4_eq, t3_eq, t2_eq, t1_eq]
  dsimp only [genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr]
  repeat apply ce_none_append _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  exact ce_none_nil

private theorem t4_ce_bound : ∀ i < t4.length, ∀ s d,
    t4.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < t4.length :=
  ce_bound_of_none t4_ce_none

private theorem t5_ce_bound : ∀ i < t5.length, ∀ s d,
    t5.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < t5.length := by
  dsimp only [t5, aliceTr, aliceTrOpt]
  apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  apply ce_bound_append_hs _ (by simp only [dylean_trace_simps, t4_length]; decide)
  repeat apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  exact t4_ce_bound

private theorem ce_bound_encTr (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (k : DY.Bytes)
    (h : ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length) :
    ∀ i < (encTr tr me stH st k).length, ∀ s d,
      (encTr tr me stH st k).getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) →
        d < (encTr tr me stH st k).length := by
  dsimp only [encTr]
  repeat apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  exact h

private theorem t6_ce_bound : ∀ i < t6.length, ∀ s d,
    t6.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < t6.length :=
  ce_bound_encTr t5 "alice" 30 stA0 key0 t5_ce_bound

private theorem t7_ce_bound : ∀ i < t7.length, ∀ s d,
    t7.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < t7.length :=
  ce_bound_encTr t6 "alice" 36 stA1 key1 t6_ce_bound

private theorem sessionHandshakeEvents_t4 (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    sessionHandshakeEvents t4 s0 = [] := by
  unfold sessionHandshakeEvents
  have h : ∀ i ∈ List.range t4.length,
      (match t4.getEventAt DY.Libsignal.Composed.ComposedEvent i with
       | some (.HandshakeSession s d) => if s = s0 then t4.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d else none
       | none => none) = none := by
    intro i hi; rw [t4_ce_none i (List.mem_range.mp hi)]
  exact List.filterMap_eq_nil_iff.mpr h

private theorem sessionHandshakeEvents_t5 (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    sessionHandshakeEvents t5 s0 =
      if stA0.sessionInfo "alice" = s0 then
        [.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys]
      else [] := by
  dsimp only [t5, aliceTr, aliceTrOpt]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)]
  · rw [sessionHandshakeEvents_append_hs]
    · have hst : (aliceSt "bob" (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB)
          (DY.PQKem.kemPk pqskB) none) (Shared.Composed.Runs.rnd (t4.length + 2) 32)).sessionInfo "alice" =
          stA0.sessionInfo "alice" := by
        dsimp only [stA0, dhsA, o1, aliceOut]; rw [t4_length]
      have hl : t4.length + 5 = 27 := by rw [t4_length]
      rw [hl, hst]
      have hsub : sessionHandshakeEvents
          (((((((t4.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
            (NetE (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ek)).append
            (NetE (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ct)).append
            (EvP (.AliceDone "alice" "bob"
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ikA
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ikB
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).spk
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).pqpk
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).opk
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ek
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ct
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).keys))).append
            (EvT (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (Shared.Composed.Runs.rnd (t4.length + 2) 32))
              (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).spk))) s0 = [] := by
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
              exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl); exact t4_ce_bound)]
        rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) t4_ce_bound]
        exact sessionHandshakeEvents_t4 s0
      rw [hsub, List.nil_append]
      have h27'' : ((((((((t4.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
          (NetE (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ek)).append
          (NetE (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ct)).append
          (EvP (.AliceDone "alice" "bob"
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ikA
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ikB
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).spk
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).pqpk
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).opk
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ek
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).ct
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).keys))).append
          (EvT (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (Shared.Composed.Runs.rnd (t4.length + 2) 32))
            (aliceOutOpt t4 ikA (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none).spk))).append
          (EvC (.HandshakeSession (stA0.sessionInfo "alice") 27))).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 27 =
          some (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys) := by
        rw [getEventAt_eq_map]; peel_at? [t4_length, EvP]
      rw [h27'']; split <;> rfl
    · repeat apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
      exact t4_ce_bound
  · apply ce_bound_append_hs _ (by simp only [dylean_trace_simps, t4_length]; decide)
    repeat apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    exact t4_ce_bound

private theorem sessionHandshakeEvents_encTr (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (k : DY.Bytes)
    (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes))
    (h : ∀ i < tr.length, ∀ s d,
      tr.getEventAt DY.Libsignal.Composed.ComposedEvent i = some (.HandshakeSession s d) → d < tr.length) :
    sessionHandshakeEvents (encTr tr me stH st k) s0 = sessionHandshakeEvents tr s0 := by
  dsimp only [encTr]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
        exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl); exact h)]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) h]

private theorem sessionHandshakeEvents_t6 (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    sessionHandshakeEvents t6 s0 = sessionHandshakeEvents t5 s0 :=
  sessionHandshakeEvents_encTr t5 "alice" 30 stA0 key0 s0 t5_ce_bound

private theorem sessionHandshakeEvents_t7 (s0 : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    sessionHandshakeEvents t7 s0 = sessionHandshakeEvents t6 s0 :=
  sessionHandshakeEvents_encTr t6 "alice" 36 stA1 key1 s0 t6_ce_bound

private theorem sessionHandshakeEvents_t8_bob :
    sessionHandshakeEvents t8 (stB1.sessionInfo "bob") =
      [.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
        (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1] := by
  have hne : stA0.sessionInfo "alice" ≠ stB1.sessionInfo "bob" := by
    intro h; exact absurd (congrArg (·.me) h) (by decide)
  have htr5_bound : ∀ i < (((((t7.append (RndE 32)).append (NetE key0)).append
      (EvP (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
        (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk dhsA) (DY.DiffieHellman.dhPk dhsB1)))).append
      (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0))).length, ∀ s d,
      (((((t7.append (RndE 32)).append (NetE key0)).append
        (EvP (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
          (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1))).append
        (EvT (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk dhsA) (DY.DiffieHellman.dhPk dhsB1)))).append
        (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0))).getEventAt DY.Libsignal.Composed.ComposedEvent i =
          some (.HandshakeSession s d) → d < (((((t7.append (RndE 32)).append (NetE key0)).append
        (EvP (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
          (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1))).append
        (EvT (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk dhsA) (DY.DiffieHellman.dhPk dhsB1)))).append
        (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0))).length := by
    apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    exact t7_ce_bound
  have hhs_bound := ce_bound_append_hs htr5_bound (s₀ := stB0'.sessionInfo "bob") (d₀ := 47)
    (by simp only [dylean_trace_simps, t7_length]; decide)
  have h1_bound := ce_bound_append_other hhs_bound (e := EvT (.Received "bob" "alice" (DY.DiffieHellman.dhPk dhsA) 0 m0))
    (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  have h2_bound := ce_bound_append_other h1_bound (e := EvT (.MessageKey (stB0'.sessionInfo "bob") .receiver seedB0 key0 0 2 53))
    (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
  dsimp only [t8]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) h2_bound]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) h1_bound]
  rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) hhs_bound]
  rw [sessionHandshakeEvents_append_hs _ _ _ _ htr5_bound]
  have hsub : sessionHandshakeEvents
      (((((t7.append (RndE 32)).append (NetE key0)).append
        (EvP (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
          (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1))).append
        (EvT (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk dhsA) (DY.DiffieHellman.dhPk dhsB1)))).append
        (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0))) (stB1.sessionInfo "bob") = [] := by
    rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
      (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          exact t7_ce_bound)]
    rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
      (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          exact t7_ce_bound)]
    rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
      (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          exact t7_ce_bound)]
    rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
      (by apply ce_bound_append_other _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
          exact t7_ce_bound)]
    rw [sessionHandshakeEvents_append_other _ _ _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl) t7_ce_bound]
    rw [sessionHandshakeEvents_t7, sessionHandshakeEvents_t6, sessionHandshakeEvents_t5]
    simp only [hne, ↓reduceIte]
  rw [hsub, List.nil_append]
  have hsi : stB0'.sessionInfo "bob" = stB1.sessionInfo "bob" := rfl
  simp only [hsi, ↓reduceIte]
  have h47 : ((((((t7.append (RndE 32)).append (NetE key0)).append
      (EvP (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
        (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (DY.DiffieHellman.dhPk dhsA) (DY.DiffieHellman.dhPk dhsB1)))).append
      (EvT (.HonestDH (stB1.sessionInfo "bob") dhsB1 0))).append
      (EvC (.HandshakeSession (stB1.sessionInfo "bob") 47))).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 47 =
      some (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA) (DY.DiffieHellman.dhPk spkB)
        (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1) := by
    rw [getEventAt_eq_map]; peel_at? [t7_length, EvP]
  rw [h47]; rfl

private theorem sessionBaseKeys_t8_53 : sessionBaseKeys t8 53 = [o1.ek] := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
  rw [t8_stB1_at]; dsimp only [StT]; simp only [Option.map_some]
  rw [sessionHandshakeEvents_t8_bob]; rfl

private theorem noRecvMk_nil : ∀ j < (Trace.nil : ExecTrace).length,
    (match (Trace.nil : ExecTrace).getEventAt DY.Libsignal.TripleRatchet.TREvent j with
     | some (.MessageKey _ .receiver ..) => true | _ => false) = false := by
  intro j hj; rw [nil_len] at hj; omega

private theorem noRecvMk_append {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (htr : ∀ j < tr.length,
      (match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
       | some (.MessageKey _ .receiver ..) => true | _ => false) = false)
    (he : (match (tr.append e).getEventAt DY.Libsignal.TripleRatchet.TREvent tr.length with
       | some (.MessageKey _ .receiver ..) => true | _ => false) = false) :
    ∀ j < (tr.append e).length,
      (match (tr.append e).getEventAt DY.Libsignal.TripleRatchet.TREvent j with
       | some (.MessageKey _ .receiver ..) => true | _ => false) = false := by
  intro j hj; rw [append_len] at hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
  · rw [getEventAt_eq_map, at?_append_of_lt _ _ hlt, ← getEventAt_eq_map]; exact htr j hlt
  · exact he

private theorem t6_noRecvMk : ∀ j < t6.length,
    (match t6.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
     | some (.MessageKey _ .receiver ..) => true | _ => false) = false := by
  dsimp only [t6, encTr, t5, aliceTr, aliceTrOpt]
  rw [t4_eq, t3_eq, t2_eq, t1_eq]
  dsimp only [genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr]
  repeat first
    | apply noRecvMk_append _ (by rw [getEventAt_eq_map, at?_append_proj_none _ _ rfl]; rfl)
    | apply noRecvMk_append _ (by rw [getEventAt_eq_map, at?_append_at _ _ rfl]; rfl)
  exact noRecvMk_nil

private theorem sessionHasDecrypted_false_of_noRecvMk {tr : ExecTrace} {s} {k : Nat}
    (h : ∀ j < tr.length,
      (match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
       | some (.MessageKey _ .receiver ..) => true | _ => false) = false)
    (hk : k ≤ tr.length) : sessionHasDecrypted tr s k = false := by
  unfold sessionHasDecrypted
  rw [List.any_eq_false]; intro j hj
  have hlt : j < tr.length := Nat.lt_of_lt_of_le (List.mem_range.mp hj) hk
  have hno := h j hlt
  cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
  | none => simp
  | some ev =>
    rw [hge] at hno
    cases ev with
    | MessageKey s' dir _ _ _ _ _ =>
      cases dir
      · simp
      · cases hno
    | _ => simp

private theorem pendingPreKey_t5_30 : pendingPreKey t5 30 = some (o1.ek, o1.ct) := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [t5_stA0_at]; dsimp only [StT]; simp only [Option.map_some]
  have hno : ∀ j < t5.length,
      (match t5.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
       | some (.MessageKey _ .receiver ..) => true | _ => false) = false := by
    intro j hj
    have hlt6 : j < t6.length := by rw [t5_length] at hj; rw [t6_length]; omega
    have h6 := t6_noRecvMk j hlt6
    cases h5 : t5.getEventAt DY.Libsignal.TripleRatchet.TREvent j with
    | none => rfl
    | some ev =>
      have hat5 : (t5.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)) =
          some ⟨ev⟩ := by
        rw [getEventAt_eq_map] at h5
        cases ha : (t5.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)) with
        | none => rw [ha] at h5; cases h5
        | some x => rw [ha] at h5; rcases x with ⟨ex⟩; injection h5 with heq; subst heq; rfl
      have h6' : t6.getEventAt DY.Libsignal.TripleRatchet.TREvent j = some ev := by
        rw [getEventAt_eq_map, at?_mono t5_le_t6 hat5]; rfl
      rw [h6'] at h6; exact h6
  rw [sessionHasDecrypted_false_of_noRecvMk hno (by rw [t5_length]; decide)]
  simp only [sessionHandshakeEvents_t5, ↓reduceIte]; rfl

private theorem pendingPreKey_t6_36 : pendingPreKey t6 36 = some (o1.ek, o1.ct) := by
  unfold pendingPreKey
  have hst : t6.getLocalStateAt DY.Libsignal.TripleRatchet.TRState 36 = some ⟨"alice", stA1⟩ := by
    unfold DY.ExecTrace.getLocalStateAt; dsimp only [t6, encTr, stA1]; peel_at? [t5_length, StT]
  rw [hst]; dsimp only
  rw [sessionHasDecrypted_false_of_noRecvMk t6_noRecvMk (by rw [t6_length]; decide)]
  have hsi : stA1.sessionInfo "alice" = stA0.sessionInfo "alice" := rfl
  simp only [hsi, sessionHandshakeEvents_t6, sessionHandshakeEvents_t5, ↓reduceIte]; rfl

private theorem pendingPreKey_t9_57 : pendingPreKey t9 57 = none := by
  unfold pendingPreKey
  have hst : t9.getLocalStateAt DY.Libsignal.TripleRatchet.TRState 57 = some ⟨"bob", stB2⟩ := by
    unfold DY.ExecTrace.getLocalStateAt; dsimp only [t9]; peel_at? [t8_length, StT]
  rw [hst]; dsimp only
  have hdec : sessionHasDecrypted t9 (stB2.sessionInfo "bob") 57 = true := by
    unfold sessionHasDecrypted
    refine List.any_eq_true.mpr ⟨52, List.mem_range.mpr (by decide), ?_⟩
    have h52 : t8.at? 52 = some (EvT (.MessageKey (stB0'.sessionInfo "bob") .receiver seedB0 key0 0 2 53)) := by
      dsimp only [t8]; peel_at? [t7_length]
    have h52' : t9.getEventAt DY.Libsignal.TripleRatchet.TREvent 52 =
        some (.MessageKey (stB0'.sessionInfo "bob") .receiver seedB0 key0 0 2 53) := by
      rw [getEventAt_eq_map, at?_mono t8_le_t9 h52]; rfl
    rw [h52']; exact decide_eq_true rfl
  rw [hdec]; rfl

private theorem pendingPreKey_t13_71 : pendingPreKey t13 71 = none := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [at?_mono t11_le_t13 t11_stA4_at]; dsimp only [StT]; simp only [Option.map_some]
  have hdec : sessionHasDecrypted t13 (stA4.sessionInfo "alice") 71 = true := by
    unfold sessionHasDecrypted
    refine List.any_eq_true.mpr ⟨70, List.mem_range.mpr (by decide), ?_⟩
    have h70 : t11.at? 70 = some (EvT (.MessageKey (stA3'.sessionInfo "alice") .receiver seedA1 key2 0 3 43)) := by
      dsimp only [t11]; peel_at? [t10_length]
    have h70' : t13.getEventAt DY.Libsignal.TripleRatchet.TREvent 70 =
        some (.MessageKey (stA3'.sessionInfo "alice") .receiver seedA1 key2 0 3 43) := by
      rw [getEventAt_eq_map, at?_mono t11_le_t13 h70]; rfl
    rw [h70']; exact decide_eq_true rfl
  rw [hdec]; rfl

/-! ## Explicit `visSteps` Evaluations (Steps 0..10) -/

private theorem vis0_eq : visBetween move0_init t4 t5 none false =
    ⟨.recv, [DY.DiffieHellman.dhPk spkB,
      DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spkB)),
      DY.PQKem.kemPk pqskB,
      DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))],
      .bundle, none⟩ ::
    aliceDraws (some 27) [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by
  dsimp only [visBetween, move0_init, aliceVis, bh1, exposures, newRandoms, eventIdx, received,
    newIndices, Option.toList, List.append_nil]
  rw [t4_length, t5_length]
  obtain ⟨_, _, _, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_facts
  have h14 := getMessageSentAt_of_at? hs14
  have h15 := getMessageSentAt_of_at? hs15
  have h20 := getMessageSentAt_of_at? hp20
  have h21 := getMessageSentAt_of_at? hp21
  have hnr : ∀ i, i ∈ [22, 23, 24, 25, 26, 27, 28, 29, 30] →
      (t5.at? i : Option DY.Random.ExecEntryT) =
        if i = 22 ∨ i = 23 ∨ i = 24 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t5, aliceTr, aliceTrOpt]; peel_at? [t4_length])
  have hpq : ∀ i, i ∈ [22, 23, 24, 25, 26, 27, 28, 29, 30] →
      t5.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        if i = 27 then some (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t5, aliceTr, aliceTrOpt, o1, aliceOut]; peel_at? [t4_length])
  have htr : ∀ i, i ∈ [22, 23, 24, 25, 26, 27, 28, 29, 30] →
      t5.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 28 then some (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk dhsA) o1.spk)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t5, aliceTr, aliceTrOpt, o1, aliceOut]; peel_at? [t4_length])
  have hrange : List.range' 22 (31 - 22) = [22, 23, 24, 25, 26, 27, 28, 29, 30] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons, pqExposureAt, trExposureAt,
    h14, h15, h20, h21,
    hnr 22 (by decide), hnr 23 (by decide), hnr 24 (by decide), hnr 25 (by decide), hnr 26 (by decide),
    hnr 27 (by decide), hnr 28 (by decide), hnr 29 (by decide), hnr 30 (by decide),
    hpq 22 (by decide), hpq 23 (by decide), hpq 24 (by decide), hpq 25 (by decide), hpq 26 (by decide),
    hpq 27 (by decide), hpq 28 (by decide), hpq 29 (by decide), hpq 30 (by decide),
    htr 22 (by decide), htr 23 (by decide), htr 24 (by decide), htr 25 (by decide), htr 26 (by decide),
    htr 27 (by decide), htr 28 (by decide), htr 29 (by decide), htr 30 (by decide),
    isAliceDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    List.map_cons, List.map_nil, List.append_nil, ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]

private theorem vis1_eq : visBetween move1_enc0 t5 t6 (some (25, 26)) false =
    [⟨.pt, [m0], .single, none⟩, rngEntry coins0,
     ⟨.send, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeySend, none⟩] := by
  dsimp only [visBetween, move1_enc0, encDraws, encSendBetween, newRandoms, lastSent, exposures, newIndices]
  rw [t5_length, t6_length]
  have hnr : ∀ i, i ∈ [31, 32, 33, 34, 35, 36, 37] →
      (t6.at? i : Option DY.Random.ExecEntryT) = if i = 31 ∨ i = 32 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t6, encTr]; peel_at? [t5_length])
  have hpq : ∀ i, i ∈ [31, 32, 33, 34, 35, 36, 37] →
      t6.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t6, encTr]; peel_at? [t5_length])
  have htr : ∀ i, i ∈ [31, 32, 33, 34, 35, 36, 37] →
      t6.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 34 then some (.Sent "alice" stA0.peer (DY.DiffieHellman.dhPk stA0.dhs) stA0.ns m0)
        else if i = 35 then some (.MessageKey (stA0.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 key0 stA0.ns stA0.rIdx 30)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t6, encTr, m0]; peel_at? [t5_length])
  have hrange : List.range' 31 (38 - 31) = [31, 32, 33, 34, 35, 36, 37] := rfl
  have hsub : (38 - 1 : Nat) = 37 := rfl
  have hlt : (31 < 38 : Prop) := by decide
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, t5_msg_25, t5_msg_26, t6_msg_37,
    hnr 31 (by decide), hnr 32 (by decide), hnr 33 (by decide), hnr 34 (by decide),
    hnr 35 (by decide), hnr 36 (by decide), hnr 37 (by decide),
    hpq 31 (by decide), hpq 32 (by decide), hpq 33 (by decide), hpq 34 (by decide),
    hpq 35 (by decide), hpq 36 (by decide), hpq 37 (by decide),
    htr 31 (by decide), htr 32 (by decide), htr 33 (by decide), htr 34 (by decide),
    htr 35 (by decide), htr 36 (by decide), htr 37 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.cons_append, List.append_nil, ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem vis2_eq : visBetween move2_enc1 t6 t7 (some (25, 26)) false =
    [⟨.pt, [m1], .single, none⟩, rngEntry coins1,
     ⟨.send, [o1.ek, o1.ct, encMsg stA1 coins1 key1 m1], .preKeySend, none⟩] := by
  dsimp only [visBetween, move2_enc1, encDraws, encSendBetween, newRandoms, lastSent, exposures, newIndices]
  rw [t6_length, t7_length]
  have hnr : ∀ i, i ∈ [38, 39, 40, 41, 42, 43, 44] →
      (t7.at? i : Option DY.Random.ExecEntryT) = if i = 38 ∨ i = 39 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t7, encTr]; peel_at? [t6_length])
  have hpq : ∀ i, i ∈ [38, 39, 40, 41, 42, 43, 44] →
      t7.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t7, encTr]; peel_at? [t6_length])
  have htr : ∀ i, i ∈ [38, 39, 40, 41, 42, 43, 44] →
      t7.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 41 then some (.Sent "alice" stA1.peer (DY.DiffieHellman.dhPk stA1.dhs) stA1.ns m1)
        else if i = 42 then some (.MessageKey (stA1.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA1.cks).2 key1 stA1.ns stA1.rIdx 36)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t7, encTr, m1]; peel_at? [t6_length])
  have hrange : List.range' 38 (45 - 38) = [38, 39, 40, 41, 42, 43, 44] := rfl
  have hsub : (45 - 1 : Nat) = 44 := rfl
  have hlt : (38 < 45 : Prop) := by decide
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, t6_msg_25, t6_msg_26, t7_msg_44,
    hnr 38 (by decide), hnr 39 (by decide), hnr 40 (by decide), hnr 41 (by decide),
    hnr 42 (by decide), hnr 43 (by decide), hnr 44 (by decide),
    hpq 38 (by decide), hpq 39 (by decide), hpq 40 (by decide), hpq 41 (by decide),
    hpq 42 (by decide), hpq 43 (by decide), hpq 44 (by decide),
    htr 38 (by decide), htr 39 (by decide), htr 40 (by decide), htr 41 (by decide),
    htr 42 (by decide), htr 43 (by decide), htr 44 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.cons_append, List.append_nil, ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem vis3_eq : visBetween move3_bobStart t7 t8 none false =
    [⟨.recv, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeyRecv, none⟩,
     rngEntry (randTerm 45 32), ⟨.accept, [m0], .single, some 47⟩] := by
  have htr_none : ∀ i ∈ [45, 46, 47, 50, 53], t8.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t8]; peel_at? [t7_length])
  have ⟨_, _, _, _, h48⟩ : ∃ a b c d, t8.getEventAt DY.Libsignal.TripleRatchet.TREvent 48 = some (.DHRatchet a b c d) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t8]; peel_at? [t7_length, EvT]⟩
  have ⟨_, _, _, h49⟩ : ∃ a b c, t8.getEventAt DY.Libsignal.TripleRatchet.TREvent 49 = some (.HonestDH a b c) :=
    ⟨_, _, _, by rw [getEventAt_eq_map]; dsimp only [t8]; peel_at? [t7_length, EvT]⟩
  have ⟨_, _, _, _, h51⟩ : ∃ a b c d, t8.getEventAt DY.Libsignal.TripleRatchet.TREvent 51 = some (.Received a b c d m0) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t8, m0]; peel_at? [t7_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h52⟩ : ∃ a b c d e f g, t8.getEventAt DY.Libsignal.TripleRatchet.TREvent 52 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t8]; peel_at? [t7_length, EvT]⟩
  have hrecv : receivedPlaintext t7 t8 = some m0 := by
    unfold receivedPlaintext newIndices; rw [t7_length, t8_length]
    change List.findSome? _ [45, 46, 47, 48, 49, 50, 51, 52, 53] = some m0
    simp only [List.findSome?_cons, htr_none 45 (by decide), htr_none 46 (by decide),
      htr_none 47 (by decide), h48, h49, htr_none 50 (by decide), h51]
  dsimp only [visBetween, move3_bobStart, bobVis, bobOpkPk, kh1, mh1, exposures, newRandoms,
    received, eventIdx, newIndices, Option.bind, Option.toList, List.append_nil]
  rw [hrecv, t7_length, t8_length]
  have hnr : ∀ i, i ∈ [45, 46, 47, 48, 49, 50, 51, 52, 53] →
      (t8.at? i : Option DY.Random.ExecEntryT) = if i = 45 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t8]; peel_at? [t7_length])
  have hpq : ∀ i, i ∈ [45, 46, 47, 48, 49, 50, 51, 52, 53] →
      t8.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        if i = 47 then some (.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikB) (DY.DiffieHellman.dhPk ikA)
          (DY.DiffieHellman.dhPk spkB) (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1) else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t8]; peel_at? [t7_length])
  have hrange : List.range' 45 (54 - 45) = [45, 46, 47, 48, 49, 50, 51, 52, 53] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons, pqExposureAt,
    t7_msg_25, t7_msg_26, t7_msg_37,
    hnr 45 (by decide), hnr 46 (by decide), hnr 47 (by decide), hnr 48 (by decide), hnr 49 (by decide),
    hnr 50 (by decide), hnr 51 (by decide), hnr 52 (by decide), hnr 53 (by decide),
    hpq 45 (by decide), hpq 46 (by decide), hpq 47 (by decide), hpq 48 (by decide), hpq 49 (by decide),
    hpq 50 (by decide), hpq 51 (by decide), hpq 52 (by decide), hpq 53 (by decide),
    trExposureAt_eq_none_of_none (htr_none 45 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 46 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 47 (by decide)),
    trExposureAt_eq_none h48 rfl, trExposureAt_eq_none h49 rfl,
    trExposureAt_eq_none_of_none (htr_none 50 (by decide)),
    trExposureAt_eq_none h51 rfl, trExposureAt_eq_none h52 rfl,
    trExposureAt_eq_none_of_none (htr_none 53 (by decide)),
    isBobDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.toList,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    ↓reduceIte, Nat.reduceEqDiff]

private theorem vis4_eq : visBetween move4_dec1 t8 t9 none true =
    [⟨.recv, [encMsg stA1 coins1 key1 m1], .preKeyInner [o1.ek], none⟩,
     ⟨.accept, [m1], .single, none⟩] := by
  have htr_none : ∀ i ∈ [54, 57], t9.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t9]; peel_at? [t8_length])
  have ⟨_, _, _, _, h55⟩ : ∃ a b c d, t9.getEventAt DY.Libsignal.TripleRatchet.TREvent 55 = some (.Received a b c d m1) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t9, m1]; peel_at? [t8_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h56⟩ : ∃ a b c d e f g, t9.getEventAt DY.Libsignal.TripleRatchet.TREvent 56 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t9]; peel_at? [t8_length, EvT]⟩
  have hrecv : receivedPlaintext t8 t9 = some m1 := by
    unfold receivedPlaintext newIndices; rw [t8_length, t9_length]
    change List.findSome? _ [54, 55, 56, 57] = some m1
    simp only [List.findSome?_cons, htr_none 54 (by decide), h55]
  dsimp only [visBetween, move4_dec1, decVis, exposures, newRandoms, newIndices]
  rw [t8_msg_44, sessionBaseKeys_t8_53, hrecv, t8_length, t9_length]
  have hnr : ∀ i, i ∈ [54, 55, 56, 57] → (t9.at? i : Option DY.Random.ExecEntryT) = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> (dsimp only [t9]; peel_at? [t8_length])
  have hpq : ∀ i, i ∈ [54, 55, 56, 57] → t9.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t9]; peel_at? [t8_length])
  have hrange : List.range' 54 (58 - 54) = [54, 55, 56, 57] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt,
    hnr 54 (by decide), hnr 55 (by decide), hnr 56 (by decide), hnr 57 (by decide),
    hpq 54 (by decide), hpq 55 (by decide), hpq 56 (by decide), hpq 57 (by decide),
    trExposureAt_eq_none_of_none (htr_none 54 (by decide)),
    trExposureAt_eq_none h55 rfl, trExposureAt_eq_none h56 rfl,
    trExposureAt_eq_none_of_none (htr_none 57 (by decide)),
    Option.map_some, Option.map_none, Option.toList, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    ↓reduceIte]

private theorem vis5_eq : visBetween move5_encReply0 t9 t10 none false =
    [⟨.pt, [m2], .single, none⟩, rngEntry coins2,
     ⟨.send, [encMsg stB2 coins2 key2 m2], .whisper, none⟩] := by
  dsimp only [visBetween, move5_encReply0, encDraws, encSendBetween, newRandoms, lastSent, exposures, newIndices]
  rw [t9_length, t10_length]
  have hnr : ∀ i, i ∈ [58, 59, 60, 61, 62, 63, 64] →
      (t10.at? i : Option DY.Random.ExecEntryT) = if i = 58 ∨ i = 59 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t10, encTr]; peel_at? [t9_length])
  have hpq : ∀ i, i ∈ [58, 59, 60, 61, 62, 63, 64] →
      t10.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t10, encTr]; peel_at? [t9_length])
  have htr : ∀ i, i ∈ [58, 59, 60, 61, 62, 63, 64] →
      t10.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 61 then some (.Sent "bob" stB2.peer (DY.DiffieHellman.dhPk stB2.dhs) stB2.ns m2)
        else if i = 62 then some (.MessageKey (stB2.sessionInfo "bob") .sender (DY.Libsignal.TripleRatchet.kdfCk stB2.cks).2 key2 stB2.ns stB2.rIdx 57)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t10, encTr, m2]; peel_at? [t9_length])
  have hrange : List.range' 58 (65 - 58) = [58, 59, 60, 61, 62, 63, 64] := rfl
  have hsub : (65 - 1 : Nat) = 64 := rfl
  have hlt : (58 < 65 : Prop) := by decide
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, t10_msg_64,
    hnr 58 (by decide), hnr 59 (by decide), hnr 60 (by decide), hnr 61 (by decide),
    hnr 62 (by decide), hnr 63 (by decide), hnr 64 (by decide),
    hpq 58 (by decide), hpq 59 (by decide), hpq 60 (by decide), hpq 61 (by decide),
    hpq 62 (by decide), hpq 63 (by decide), hpq 64 (by decide),
    htr 58 (by decide), htr 59 (by decide), htr 60 (by decide), htr 61 (by decide),
    htr 62 (by decide), htr 63 (by decide), htr 64 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.cons_append, List.append_nil, ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem vis6_eq : visBetween move6_decReply0 t10 t11 none false =
    [⟨.recv, [encMsg stB2 coins2 key2 m2], .whisper, none⟩,
     rngEntry (randTerm 65 32), ⟨.accept, [m2], .single, none⟩] := by
  have htr_none : ∀ i ∈ [65, 66, 71], t11.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t11]; peel_at? [t10_length])
  have ⟨_, _, _, _, h67⟩ : ∃ a b c d, t11.getEventAt DY.Libsignal.TripleRatchet.TREvent 67 = some (.DHRatchet a b c d) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t11]; peel_at? [t10_length, EvT]⟩
  have ⟨_, _, _, h68⟩ : ∃ a b c, t11.getEventAt DY.Libsignal.TripleRatchet.TREvent 68 = some (.HonestDH a b c) :=
    ⟨_, _, _, by rw [getEventAt_eq_map]; dsimp only [t11]; peel_at? [t10_length, EvT]⟩
  have ⟨_, _, _, _, h69⟩ : ∃ a b c d, t11.getEventAt DY.Libsignal.TripleRatchet.TREvent 69 = some (.Received a b c d m2) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t11, m2]; peel_at? [t10_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h70⟩ : ∃ a b c d e f g, t11.getEventAt DY.Libsignal.TripleRatchet.TREvent 70 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t11]; peel_at? [t10_length, EvT]⟩
  have hrecv : receivedPlaintext t10 t11 = some m2 := by
    unfold receivedPlaintext newIndices; rw [t10_length, t11_length]
    change List.findSome? _ [65, 66, 67, 68, 69, 70, 71] = some m2
    simp only [List.findSome?_cons, htr_none 65 (by decide), htr_none 66 (by decide), h67, h68, h69]
  dsimp only [visBetween, move6_decReply0, decVis, exposures, newRandoms, newIndices]
  rw [t10_msg_64, hrecv, t10_length, t11_length]
  have hnr : ∀ i, i ∈ [65, 66, 67, 68, 69, 70, 71] →
      (t11.at? i : Option DY.Random.ExecEntryT) = if i = 65 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [t11]; peel_at? [t10_length])
  have hpq : ∀ i, i ∈ [65, 66, 67, 68, 69, 70, 71] → t11.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t11]; peel_at? [t10_length])
  have hrange : List.range' 65 (72 - 65) = [65, 66, 67, 68, 69, 70, 71] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt,
    hnr 65 (by decide), hnr 66 (by decide), hnr 67 (by decide), hnr 68 (by decide),
    hnr 69 (by decide), hnr 70 (by decide), hnr 71 (by decide),
    hpq 65 (by decide), hpq 66 (by decide), hpq 67 (by decide), hpq 68 (by decide),
    hpq 69 (by decide), hpq 70 (by decide), hpq 71 (by decide),
    trExposureAt_eq_none_of_none (htr_none 65 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 66 (by decide)),
    trExposureAt_eq_none h67 rfl, trExposureAt_eq_none h68 rfl,
    trExposureAt_eq_none h69 rfl, trExposureAt_eq_none h70 rfl,
    trExposureAt_eq_none_of_none (htr_none 71 (by decide)),
    Option.map_some, Option.map_none, Option.toList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]

private theorem vis7_eq : visBetween move7_leakCkr t11 t12 none false =
    [⟨.leak, [keys1.ck], .leakRecord, some 72⟩] := by
  dsimp only [visBetween, move7_leakCkr, exposures, newIndices]
  rw [t11_length, t12_length]
  have hpq72 : t12.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 72 = none := by
    rw [getEventAt_eq_map]; dsimp only [t12, exposeCkrTr]; peel_at? [t11_length]
  have hpq73 : t12.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 73 = none := by
    rw [getEventAt_eq_map]; dsimp only [t12, exposeCkrTr]; peel_at? [t11_length]
  have htr72 : t12.getEventAt DY.Libsignal.TripleRatchet.TREvent 72 =
      some (.ExposedCKr (stA4.sessionInfo "alice") keys1.ck 0 1) := by
    rw [getEventAt_eq_map]; dsimp only [t12, exposeCkrTr, cA0]; peel_at? [t11_length, EvT]
  have htr73 : t12.getEventAt DY.Libsignal.TripleRatchet.TREvent 73 = none := by
    rw [getEventAt_eq_map]; dsimp only [t12, exposeCkrTr]; peel_at? [t11_length]
  have hmsg73 : t12.getMessageSentAt 73 = some keys1.ck :=
    getMessageSentAt_of_at? (by dsimp only [t12, exposeCkrTr, cA0]; peel_at? [t11_length])
  have hrange : List.range' 72 (74 - 72) = [72, 73] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hpq72, hpq73, htr72, htr73, hmsg73, Option.toList, List.nil_append]

private theorem vis8_eq : visBetween move8_leakCks t12 t13 none false =
    [⟨.leak, [stA4.cks], .leakRecord, some 74⟩] := by
  dsimp only [visBetween, move8_leakCks, exposures, newIndices]
  rw [t12_length, t13_length]
  have hpq74 : t13.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 74 = none := by
    rw [getEventAt_eq_map]; dsimp only [t13, exposeCksTr]; peel_at? [t12_length]
  have hpq75 : t13.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 75 = none := by
    rw [getEventAt_eq_map]; dsimp only [t13, exposeCksTr]; peel_at? [t12_length]
  have htr74 : t13.getEventAt DY.Libsignal.TripleRatchet.TREvent 74 =
      some (.ExposedCKs (stA4.sessionInfo "alice") stA4.cks stA4.ns stA4.rIdx) := by
    rw [getEventAt_eq_map]; dsimp only [t13, exposeCksTr]; peel_at? [t12_length, EvT]
  have htr75 : t13.getEventAt DY.Libsignal.TripleRatchet.TREvent 75 = none := by
    rw [getEventAt_eq_map]; dsimp only [t13, exposeCksTr]; peel_at? [t12_length]
  have hmsg75 : t13.getMessageSentAt 75 = some stA4.cks :=
    getMessageSentAt_of_at? (by dsimp only [t13, exposeCksTr]; peel_at? [t12_length])
  have hrange : List.range' 74 (76 - 74) = [74, 75] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hpq74, hpq75, htr74, htr75, hmsg75, Option.toList, List.nil_append]

private theorem vis9_eq : visBetween move9_enc2 t13 t14 none false =
    [⟨.pt, [m3], .single, none⟩, rngEntry coins3,
     ⟨.send, [encMsg stA4 coins3 key3 m3], .whisper, none⟩] := by
  dsimp only [visBetween, move9_enc2, encDraws, encSendBetween, newRandoms, lastSent, exposures, newIndices]
  rw [t13_length, t14_length]
  have hnr : ∀ i, i ∈ [76, 77, 78, 79, 80, 81, 82] →
      (t14.at? i : Option DY.Random.ExecEntryT) = if i = 76 ∨ i = 77 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t14, encTr]; peel_at? [t13_length])
  have hpq : ∀ i, i ∈ [76, 77, 78, 79, 80, 81, 82] →
      t14.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t14, encTr]; peel_at? [t13_length])
  have htr : ∀ i, i ∈ [76, 77, 78, 79, 80, 81, 82] →
      t14.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 79 then some (.Sent "alice" stA4.peer (DY.DiffieHellman.dhPk stA4.dhs) stA4.ns m3)
        else if i = 80 then some (.MessageKey (stA4.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA4.cks).2 key3 stA4.ns stA4.rIdx 71)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t14, encTr, m3]; peel_at? [t13_length])
  have hrange : List.range' 76 (83 - 76) = [76, 77, 78, 79, 80, 81, 82] := rfl
  have hsub : (83 - 1 : Nat) = 82 := rfl
  have hlt : (76 < 83 : Prop) := by decide
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, t14_msg_82,
    hnr 76 (by decide), hnr 77 (by decide), hnr 78 (by decide), hnr 79 (by decide),
    hnr 80 (by decide), hnr 81 (by decide), hnr 82 (by decide),
    hpq 76 (by decide), hpq 77 (by decide), hpq 78 (by decide), hpq 79 (by decide),
    hpq 80 (by decide), hpq 81 (by decide), hpq 82 (by decide),
    htr 76 (by decide), htr 77 (by decide), htr 78 (by decide), htr 79 (by decide),
    htr 80 (by decide), htr 81 (by decide), htr 82 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.cons_append, List.append_nil, ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem vis10_eq : visBetween move10_dec2 t14 t15 none false =
    [⟨.recv, [encMsg stA4 coins3 key3 m3], .whisper, none⟩,
     rngEntry (randTerm 83 32), ⟨.accept, [m3], .single, none⟩] := by
  have htr_none : ∀ i ∈ [83, 84, 89], t15.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t15]; peel_at? [t14_length])
  have ⟨_, _, _, _, h85⟩ : ∃ a b c d, t15.getEventAt DY.Libsignal.TripleRatchet.TREvent 85 = some (.DHRatchet a b c d) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t15]; peel_at? [t14_length, EvT]⟩
  have ⟨_, _, _, h86⟩ : ∃ a b c, t15.getEventAt DY.Libsignal.TripleRatchet.TREvent 86 = some (.HonestDH a b c) :=
    ⟨_, _, _, by rw [getEventAt_eq_map]; dsimp only [t15]; peel_at? [t14_length, EvT]⟩
  have ⟨_, _, _, _, h87⟩ : ∃ a b c d, t15.getEventAt DY.Libsignal.TripleRatchet.TREvent 87 = some (.Received a b c d m3) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t15, m3]; peel_at? [t14_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h88⟩ : ∃ a b c d e f g, t15.getEventAt DY.Libsignal.TripleRatchet.TREvent 88 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t15]; peel_at? [t14_length, EvT]⟩
  have hrecv : receivedPlaintext t14 t15 = some m3 := by
    unfold receivedPlaintext newIndices; rw [t14_length, t15_length]
    change List.findSome? _ [83, 84, 85, 86, 87, 88, 89] = some m3
    simp only [List.findSome?_cons, htr_none 83 (by decide), htr_none 84 (by decide), h85, h86, h87]
  dsimp only [visBetween, move10_dec2, decVis, exposures, newRandoms, newIndices]
  rw [t14_msg_82, hrecv, t14_length, t15_length]
  have hnr : ∀ i, i ∈ [83, 84, 85, 86, 87, 88, 89] →
      (t15.at? i : Option DY.Random.ExecEntryT) = if i = 83 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [t15]; peel_at? [t14_length])
  have hpq : ∀ i, i ∈ [83, 84, 85, 86, 87, 88, 89] → t15.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [getEventAt_eq_map]; dsimp only [t15]; peel_at? [t14_length])
  have hrange : List.range' 83 (90 - 83) = [83, 84, 85, 86, 87, 88, 89] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt,
    hnr 83 (by decide), hnr 84 (by decide), hnr 85 (by decide), hnr 86 (by decide),
    hnr 87 (by decide), hnr 88 (by decide), hnr 89 (by decide),
    hpq 83 (by decide), hpq 84 (by decide), hpq 85 (by decide), hpq 86 (by decide),
    hpq 87 (by decide), hpq 88 (by decide), hpq 89 (by decide),
    trExposureAt_eq_none_of_none (htr_none 83 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 84 (by decide)),
    trExposureAt_eq_none h85 rfl, trExposureAt_eq_none h86 rfl,
    trExposureAt_eq_none h87 rfl, trExposureAt_eq_none h88 rfl,
    trExposureAt_eq_none_of_none (htr_none 89 (by decide)),
    Option.map_some, Option.map_none, Option.toList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]

/-! ## `RunMatches`, `EnvMatches`, `MatchesEvents`, and `Explains` Across Prefixes -/

private abbrev BMatch (kb : VisEventKind × HwBytes) (v : VisEntry) : Prop :=
  BytesMatchEntry myInterp r0 S0 myGhost kb.1 kb.2 v (if kb.1 == .send then some (initIdsOf r0) else none)

private def kbSteps : List (List (VisEventKind × HwBytes)) :=
  [(.recv, bundleBlob (publicBundleOf bE_cli)) :: initPieces.map (.rng, ·),
   [(.pt, pt0), (.rng, cSend0.take 32), (.send, wire0)],
   [(.pt, pt1), (.rng, cSend1.take 32), (.send, wire1)],
   [(.recv, wire0), (.rng, rc3Bytes), (.accept, pt0)],
   [(.recv, wire1), (.accept, pt1)],
   [(.pt, ptReply0), (.rng, cSendReply0.take 32), (.send, wireReply0)],
   [(.recv, wireReply0), (.rng, rc6Bytes), (.accept, ptReply0)],
   [(.leak, ckrBytes)],
   [(.leak, cksBytes)],
   [(.pt, pt2), (.rng, cSend2.take 32), (.send, wire2)],
   [(.recv, wire2), (.rng, rc8Bytes), (.accept, pt2)]]

private theorem forall₂_split_list {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List (List α)} {ys : List (List β)},
      xs.map List.length = ys.map List.length →
      List.Forall₂ R xs.flatten ys.flatten → List.Forall₂ (List.Forall₂ R) xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hf => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨h1, h2⟩ := forall₂_split_append hlen.1 hf
    exact .cons h1 (forall₂_split_list hlen.2 h2)

private theorem wire0_eq_preKeyWire :
    wire0 = DY.Libsignal.PQXDH.Refinement.preKeyWire
      (if r0Comp.withOpk then some r0Comp.opkId else none)
      r0Comp.spkId r0Comp.kpkId r0Comp.regIdA
      (DY.Libsignal.Composed.Refinement.ecKey pkMsg0.idPub.toList)
      (lookupBytes cliTable.depth cliTable.idTree 17)
      (lookupBytes cliTable.depth cliTable.idTree 127)
      (lookupBytes cliTable.depth cliTable.idTree 147) := by
  rw [SessionCliModel04.wire0_eq]
  unfold DY.Libsignal.PQXDH.Refinement.preKeyWire
  dsimp only [CryptoVerification.E2E.PreKeyMessageFields.bytes]
  apply congrArg₂ (· :: ·) rfl
  apply congrArg₂ (· :: ·) (by decide)
  decide +kernel

private theorem wire1_eq_preKeyWire :
    wire1 = DY.Libsignal.PQXDH.Refinement.preKeyWire
      (if r0Comp.withOpk then some r0Comp.opkId else none)
      r0Comp.spkId r0Comp.kpkId r0Comp.regIdA
      (DY.Libsignal.Composed.Refinement.ecKey pkMsg0.idPub.toList)
      (lookupBytes cliTable.depth cliTable.idTree 17)
      (lookupBytes cliTable.depth cliTable.idTree 127)
      (lookupBytes cliTable.depth cliTable.idTree 163) := by
  rw [SessionCliModel04.wire1_eq]
  unfold DY.Libsignal.PQXDH.Refinement.preKeyWire
  dsimp only [CryptoVerification.E2E.PreKeyMessageFields.bytes]
  apply congrArg₂ (· :: ·) rfl
  apply congrArg₂ (· :: ·) (by decide)
  decide +kernel

private theorem bytesMatch_steps : List.Forall₂ (List.Forall₂ BMatch) kbSteps visSteps := by
  have hlen : kbSteps.map List.length = visSteps.map List.length := by
    dsimp only [kbSteps, visSteps]
    rw [vis0_eq, vis1_eq, vis2_eq, vis3_eq, vis4_eq, vis5_eq, vis6_eq, vis7_eq, vis8_eq, vis9_eq, vis10_eq]
    decide +kernel
  refine forall₂_split_list hlen ?_
  unfold BMatch; rw [r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  refine forall₂_bytesMatchEntry_of_bool rfl ?_
  obtain ⟨inner0, hp0⟩ := parsePreKeyWire_pkMsg0
  obtain ⟨inner1, hp1⟩ := parsePreKeyWire_pkMsg1
  obtain ⟨h14, h199, h21, h203, h16, h22, h32, h17, h127, h140, h59, h156, h63, h65,
    h172, h81, h83, h188, h95, h204, h47, h89⟩ := cli_gamma_core
  have h147 := cli_gamma_msg0.2.2.2.2.2
  have h163 := cli_gamma_msg1.2.2.2.2.2
  have h179 := cli_gamma_msgReply0.2.2.2.2.2
  have h196 := cli_gamma_msg2.2.2.2.2.2
  dsimp only [kbSteps, visSteps]
  rw [vis0_eq, vis1_eq, vis2_eq, vis3_eq, vis4_eq, vis5_eq, vis6_eq, vis7_eq, vis8_eq, vis9_eq, vis10_eq]
  simp only [forall₂BytesMatchAtBool, List.flatten_cons, List.flatten_nil,
    initPieces, aliceDraws, kyberCoinEntries, rngEntry, List.range, List.range.loop,
    List.replicate, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.take, List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, bytesMatchEntryGamma, bundleSignedKeysMatchGamma,
    pubBytes_r0Comp_0,
    h14, h199, h21, h203, h16, h22, h32, h17, h127, h140, h59, h156, h63, h65,
    h172, h81, h83, h188, h95, h204, h47, h89, h147, h163, h179, h196,
    ← wire0_eq_preKeyWire, ← wire1_eq_preKeyWire, beq_self_eq_true,
    SessionCliModel04.wire0_eq, SessionCliModel04.wire1_eq, SessionCliModel04.wireReply0_eq,
    SessionCliModel04.wire2_eq, hp0, hp1]
  clear inner0 inner1 hp0 hp1
  decide +kernel

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (k : Nat) (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ hr, k + 1, hx, hy => forall₂_getElem hr k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem peel_k (k : Nat) (hk : k < 11 := by decide) :
    List.Forall₂ BMatch kbSteps[k] visSteps[k] :=
  forall₂_getElem bytesMatch_steps k hk hk

private theorem encSendEntry_eq_between {tr tr' : ExecTrace} {stateIdx : Nat} {ek ct : DY.Bytes}
    (hp : pendingPreKey tr stateIdx = some (ek, ct))
    (hek : tr.getMessageSentAt 25 = some ek) (hct : tr.getMessageSentAt 26 = some ct) :
    encSendBetween tr tr' (some (25, 26)) = encSendEntry tr tr' stateIdx true := by
  unfold encSendEntry encSendBetween; cases lastSent tr tr' with | none => rfl | some _ =>
  dsimp only; rw [hp, hek, hct]

private theorem encSendEntry_eq_between_none {tr tr' : ExecTrace} {stateIdx : Nat}
    (h : pendingPreKey tr stateIdx = none) :
    encSendBetween tr tr' none = encSendEntry tr tr' stateIdx false := by
  unfold encSendEntry encSendBetween; rw [h]; cases lastSent tr tr' <;> rfl

private theorem stepView_direct {s : Step} {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {w : Bool}
    (hnext : s.next tr = tr') (hok : s.ok tr = true)
    (hnotenc : ∀ a b c d, s ≠ .messageEncrypt a b c d := by intro _ _ _ _ h; cases h)
    (hnotabort : ∀ a b, s ≠ .messageEncryptAbort a b := by intro _ _ h; cases h) :
    visBetween s tr tr' wrap w = stepView s tr w := by
  cases s with
  | messageEncrypt a b c d => exact (hnotenc a b c d rfl).elim
  | messageEncryptAbort a b => exact (hnotabort a b rfl).elim
  | _ => unfold stepView visBetween; rw [hnext, hok]; rfl

private theorem stepView_enc_wrap {me : Participant} {stH len pqIdx : Nat} {tr tr' : ExecTrace} {ev : RunEvent}
    {ek ct : DY.Bytes}
    (hnext : (Step.messageEncrypt me stH len pqIdx).next tr = tr')
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true) (hwr : runWrapped ev = true)
    (hp : pendingPreKey tr stH = some (ek, ct))
    (hek : tr.getMessageSentAt 25 = some ek) (hct : tr.getMessageSentAt 26 = some ct) :
    visBetween (.messageEncrypt me stH len pqIdx) tr tr' (some (25, 26)) false =
      stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev) := by
  unfold stepView visBetween; rw [hnext, hok, hwr]; simp only [↓reduceIte, encSendEntry_eq_between hp hek hct]

private theorem stepView_enc_none {me : Participant} {stH len pqIdx : Nat} {tr tr' : ExecTrace} {ev : RunEvent}
    (hnext : (Step.messageEncrypt me stH len pqIdx).next tr = tr')
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true) (hwr : runWrapped ev = false)
    (hp : pendingPreKey tr stH = none) :
    visBetween (.messageEncrypt me stH len pqIdx) tr tr' none false =
      stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev) := by
  unfold stepView visBetween; rw [hnext, hok, hwr]; simp only [↓reduceIte, encSendEntry_eq_between_none hp]

private theorem runMatches_0 : RunMatches myInterp r0 S0 myGhost t4 move0_init runEv0
      (visBetween move0_init t4 t5 none false) := by
  refine ⟨rfl, rfl, trivial, rfl, move0_ok, ⟨_, rfl⟩, stepView_direct move0_next move0_ok, ?_⟩
  have hb0 : List.Forall₂ BMatch ((.recv, bundleBlob (publicBundleOf bE_cli)) :: initPieces.map (.rng, ·))
      (visBetween move0_init t4 t5 none false) := peel_k 0
  rw [vis0_eq] at hb0 ⊢
  obtain ⟨h_inp, h_drs⟩ := List.forall₂_cons.mp hb0
  refine ⟨_, _, [], congrArg (_ :: ·) (List.append_nil _).symm, runEv0_input ▸ h_inp,
    ⟨initPieces, by decide, by rw [show initPieces.flatten = runEv0.coins by decide +kernel],
      (List.forall₂_map_left_iff (R := BMatch) (f := (VisEventKind.rng, ·))).mp h_drs⟩,
    rfl, trivial, fun _ _ => trivial⟩

private theorem runMatches_enc {tr : ExecTrace} {me : Participant} {stH len pqIdx : Nat} {ev : RunEvent}
    {vis : List VisEntry} {peer : CryptoVerification.SignalSession.Address} {out : HwBytes}
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true)
    (hsv : vis = stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev))
    (hpeel : List.Forall₂ BMatch [(.pt, ev.input), (.rng, ev.coins.take 32), (.send, out)] vis)
    (hlay : vis.head?.map (·.layout) = some .single)
    (hp : ev.party = me := by rfl) (hcmd : ev.cmd = .send peer := by rfl)
    (hexit : ev.exit = some (0, out) := by rfl) (hco : ev.coins.take 32 ≠ [] := by decide) :
    RunMatches myInterp r0 S0 myGhost tr (.messageEncrypt me stH len pqIdx) ev vis (some (initIdsOf r0)) := by
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hok, ⟨out, hexit⟩, hsv, ?_⟩
  rcases hpeel with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hlay
  refine ⟨_, [_], [_], rfl, by unfold inputKind; rw [hcmd]; exact h_inp,
    ⟨[ev.coins.take 32], by simp [hco], by simpa using List.take_prefix 32 ev.coins, .cons h_rng .nil⟩,
    by unfold OutputsMatch; rw [hexit, hcmd]; exact ⟨_, rfl, h_out⟩,
    by unfold ReadsFaithfully; rw [hlay]; trivial, fun _ _ => trivial⟩

private theorem runMatches_1 : RunMatches myInterp r0 S0 myGhost t5 move1_enc0 runEv1
      (visBetween move1_enc0 t5 t6 (some (25, 26)) false) (some (initIdsOf r0)) :=
  runMatches_enc move1_ok
    (stepView_enc_wrap move1_next move1_ok
      (by dsimp only [runWrapped, runEv1, SessionTraces.call1]; rw [SessionCliModel04.wire0_eq]; rfl)
      pendingPreKey_t5_30 t5_msg_25 t5_msg_26)
    (peel_k 1) (by rw [vis1_eq]; rfl)

private theorem runMatches_2 : RunMatches myInterp r0 S0 myGhost t6 move2_enc1 runEv2
      (visBetween move2_enc1 t6 t7 (some (25, 26)) false) (some (initIdsOf r0)) :=
  runMatches_enc move2_ok
    (stepView_enc_wrap move2_next move2_ok
      (by dsimp only [runWrapped, runEv2, SessionTraces.call2]; rw [SessionCliModel04.wire1_eq]; rfl)
      pendingPreKey_t6_36 t6_msg_25 t6_msg_26)
    (peel_k 2) (by rw [vis2_eq]; rfl)

private theorem runMatches_3 : RunMatches myInterp r0 S0 myGhost t7 move3_bobStart runEv3
      (visBetween move3_bobStart t7 t8 none false) (some (initIdsOf r0)) := by
  refine ⟨rfl, rfl, trivial, rfl, move3_ok, ⟨_, rfl⟩, stepView_direct move3_next move3_ok, ?_⟩
  have hb3 : List.Forall₂ BMatch [(.recv, wire0), (.rng, rc3Bytes), (.accept, pt0)]
      (visBetween move3_bobStart t7 t8 none false) := peel_k 3
  rw [vis3_eq] at hb3 ⊢
  rcases hb3 with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  refine ⟨_, [_], [_], rfl, h_inp,
    ⟨[rc3Bytes], by decide, by rw [show [rc3Bytes].flatten = runEv3.coins by decide +kernel], .cons h_rng .nil⟩,
    ⟨_, rfl, h_out⟩, ?_, fun _ _ ⟨_, hmem, _⟩ => by rw [bobDoneBaseKeys_t7] at hmem; cases hmem⟩
  change ⟨o1.ek, o1.ct, encMsg stA0 coins0 key0 m0⟩ ∈
    preKeyRepresentationsOn myInterp r0 S0 myGhost t7 (wirePrekeyTag :: pkMsg0.bytes)
  rw [← ekTerm_eq, ← ctTerm_eq, ← msg0Term_eq, ← show runTrace r0 msPre3 = t7 from runTrace_take_eq 3]
  exact x3Rep_mem_pre3

private theorem mem_bobDoneBaseKeys_of_sessionBaseKeys {ek : DY.Bytes}
    (hek : ek ∈ sessionBaseKeys t8 53) : ek ∈ bobDoneBaseKeys t8 := by
  rw [sessionBaseKeys_t8_53] at hek; rw [bobDoneBaseKeys_t8]; exact hek

private theorem runMatches_4 : RunMatches myInterp r0 S0 myGhost t8 move4_dec1 runEv4
      (visBetween move4_dec1 t8 t9 none true) (some (initIdsOf r0)) := by
  refine ⟨rfl, rfl, trivial, trivial, move4_ok, ⟨_, rfl⟩, stepView_direct move4_next move4_ok, ?_⟩
  have hb4 : List.Forall₂ BMatch [(.recv, wire1), (.accept, pt1)]
      (visBetween move4_dec1 t8 t9 none true) := peel_k 4
  rw [vis4_eq] at hb4 ⊢
  rcases hb4 with _ | ⟨h_inp, _ | ⟨h_out, ⟨⟩⟩⟩
  refine ⟨_, [], [_], rfl, h_inp, ⟨[], by simp, List.nil_prefix, List.Forall₂.nil⟩, ⟨_, rfl, h_out⟩, ?_, ?_⟩
  · intro p hp
    rw [← msg1Term_eq, ← show runTrace r0 msPre4 = t8 from runTrace_take_eq 4]; exact msg1Term_mem_pre4 hp
  · intro p hp
    obtain ⟨_, ⟨_, p', _, hp', _, _, ⟨ek, hek, hkey⟩, _⟩⟩ := h_inp
    change parsePreKeyWire wire1 = some p at hp; rw [hp] at hp'; cases hp'
    rw [← sessionBaseKeys_t8_53] at hek
    exact ⟨ek, mem_bobDoneBaseKeys_of_sessionBaseKeys hek, hkey.symm⟩

private theorem runMatches_5 : RunMatches myInterp r0 S0 myGhost t9 move5_encReply0 runEv5
      (visBetween move5_encReply0 t9 t10 none false) (some (initIdsOf r0)) :=
  runMatches_enc move5_ok
    (stepView_enc_none move5_next move5_ok
      (by dsimp only [runWrapped, runEv5, SessionTraces.call5]; rw [SessionCliModel04.wireReply0_eq]; rfl)
      pendingPreKey_t9_57)
    (peel_k 5) (by rw [vis5_eq]; rfl)

private theorem runMatches_dec_whisper {tr tr' : ExecTrace} {me : Participant} {stH mH pqI : Nat}
    {spqrI : UInt32} {ev : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    {rc body pt : HwBytes} {t : DY.Bytes}
    (hnext : (Step.messageDecrypt me stH mH pqI spqrI).next tr = tr')
    (hok : (Step.messageDecrypt me stH mH pqI spqrI).ok tr = true)
    (hin : ev.input = CryptoVerification.E2E.wireWhisper :: body)
    (hpeel : List.Forall₂ BMatch [(.recv, ev.input), (.rng, rc), (.accept, pt)]
      (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false))
    (hrep : t ∈ recvRepresentationsOn myInterp S0 myGhost tr body)
    (hlay : (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false).head?.map (·.layout) =
      some .whisper)
    (hterms : (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false).head?.map (·.terms) =
      some [t])
    (hp : ev.party = me := by rfl) (hcmd : ev.cmd = .recv peer := by rfl)
    (hexit : ev.exit = some (0, pt) := by rfl)
    (hwr : runWrapped ev = false)
    (hco_ne : rc ≠ [] := by decide)
    (hco : [rc].flatten = ev.coins := by decide +kernel) :
    RunMatches myInterp r0 S0 myGhost tr (.messageDecrypt me stH mH pqI spqrI) ev
      (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false) (some (initIdsOf r0)) := by
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hok, ⟨pt, hexit⟩,
    by rw [hwr]; exact stepView_direct hnext hok, ?_⟩
  generalize hv : visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false = vs at hpeel hlay hterms ⊢
  rcases hpeel with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hlay hterms
  refine ⟨_, [_], [_], rfl, by unfold inputKind; rw [hcmd]; exact h_inp,
    ⟨[rc], by simp [hco_ne], by rw [hco], .cons h_rng .nil⟩,
    by unfold OutputsMatch; rw [hexit, hcmd]; exact ⟨_, rfl, h_out⟩,
    by unfold ReadsFaithfully; rw [hlay, hterms, hin]; exact hrep,
    by intro p hp'; rw [hin] at hp'; cases hp'⟩

private theorem runMatches_6 : RunMatches myInterp r0 S0 myGhost t10 move6_decReply0 runEv6
      (visBetween move6_decReply0 t10 t11 none false) (some (initIdsOf r0)) :=
  runMatches_dec_whisper move6_next move6_ok SessionCliModel04.wireReply0_eq (peel_k 6)
    ((show runTrace r0 msPre6 = t10 from runTrace_take_eq 6) ▸ msgReply0Term_mem_pre6)
    (by change (visBetween move6_decReply0 t10 t11 none false).head?.map (·.layout) = _; rw [vis6_eq]; rfl)
    (by change (visBetween move6_decReply0 t10 t11 none false).head?.map (·.terms) = _; rw [vis6_eq, msgReply0Term_eq]; rfl)
    (hwr := by dsimp only [runWrapped, runEv6, SessionTraces.call6]; rw [SessionCliModel04.wireReply0_eq]; rfl)

private theorem envMatches_leak {tr tr' : ExecTrace} {s : Step} {ev : EnvEvent} {b : HwBytes}
    (hnext : s.next tr = tr') (hok : s.ok tr = true)
    (hpeel : List.Forall₂ BMatch [(.leak, b)] (visBetween s tr tr' none false))
    (hp : ev = .leak "alice" b := by rfl) (hlk : s.IsLeak := by trivial)
    (hcls : s.cls = .env := by rfl)
    (hpty : ∀ p, s.party? = some p → p = "alice" := by intro _ h; exact (Option.some.inj h).symm)
    (hnotenc : ∀ a b c d, s ≠ .messageEncrypt a b c d := by intro _ _ _ _ h; cases h)
    (hnotabort : ∀ a b, s ≠ .messageEncryptAbort a b := by intro _ _ h; cases h) :
    EnvMatches myInterp r0 S0 myGhost tr s ev (visBetween s tr tr' none false) := by
  have hsv := stepView_direct (wrap := none) (w := false) hnext hok hnotenc hnotabort
  generalize visBetween s tr tr' none false = vs at hpeel hsv ⊢
  rcases hpeel with _ | ⟨h_leak, ⟨⟩⟩; subst hp
  exact ⟨hcls, hlk, hpty, hsv, ⟨_, rfl, h_leak⟩⟩

theorem envMatches_7 : EnvMatches myInterp r0 S0 myGhost t11 move7_leakCkr leakEvCkr
      (visBetween move7_leakCkr t11 t12 none false) :=
  envMatches_leak move7_next move7_ok (peel_k 7)

private theorem envMatches_8 : EnvMatches myInterp r0 S0 myGhost t12 move8_leakCks leakEvCks
      (visBetween move8_leakCks t12 t13 none false) :=
  envMatches_leak move8_next move8_ok (peel_k 8)

private theorem runMatches_9 : RunMatches myInterp r0 S0 myGhost t13 move9_enc2 runEv7
      (visBetween move9_enc2 t13 t14 none false) (some (initIdsOf r0)) :=
  runMatches_enc move9_ok
    (stepView_enc_none move9_next move9_ok
      (by dsimp only [runWrapped, runEv7, SessionTraces.call7]; rw [SessionCliModel04.wire2_eq]; rfl)
      pendingPreKey_t13_71)
    (peel_k 9) (by rw [vis9_eq]; rfl)

private theorem runMatches_10 : RunMatches myInterp r0 S0 myGhost t14 move10_dec2 runEv8
      (visBetween move10_dec2 t14 t15 none false) (some (initIdsOf r0)) :=
  runMatches_dec_whisper move10_next move10_ok SessionCliModel04.wire2_eq (peel_k 10)
    ((show runTrace r0 msPre8 = t14 from runTrace_take_eq 10) ▸ msg2Term_mem_pre8)
    (by change (visBetween move10_dec2 t14 t15 none false).head?.map (·.layout) = _; rw [vis10_eq]; rfl)
    (by change (visBetween move10_dec2 t14 t15 none false).head?.map (·.terms) = _; rw [vis10_eq, msg2Term_eq]; rfl)
    (hwr := by dsimp only [runWrapped, runEv8, SessionTraces.call8]; rw [SessionCliModel04.wire2_eq]; rfl)

private theorem nextBundleIds_runEv0 : nextBundleIds none runEv0 = some (initIdsOf r0) := by
  have ⟨peer, spk, hcmd⟩ : ∃ peer spk, runEv0.cmd = .init peer spk := ⟨_, _, rfl⟩
  simp only [nextBundleIds, hcmd, runEv0_input, r0_eq_comp, initIdsOf]; decide +kernel

private theorem me_take_aux (j : Nat) (hj : j ≤ 11) : ∀ (m : Nat), m ≤ j →
    MatchesEventsAt myInterp r0 S0 myGhost (if j - m = 0 then none else some (initIdsOf r0))
      (trAt (j - m)) ((msExposed.take j).drop (j - m)) ((evsExposed.take j).drop (j - m))
      ((visSteps.take j).drop (j - m)).flatten
  | 0, _ => by
    simp only [Nat.sub_zero, List.drop_take, Nat.sub_self, List.take_zero, List.flatten_nil]
    exact MatchesEventsAt.nil (fun _ h => nomatch h)
  | m + 1, hm => by
    have ih := me_take_aux j hj m (Nat.le_of_succ_le hm)
    generalize hk : j - (m + 1) = k
    have hlt : k < j := by omega
    rw [show j - m = k + 1 by omega] at ih
    have hd : ∀ {α : Type} (xs : List α) (hlen : j ≤ xs.length),
        (xs.take j).drop k = xs[k]'(by omega) :: (xs.take j).drop (k + 1) := fun xs hlen => by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_take]; omega), List.getElem_take]
    rw [hd msExposed (by change j ≤ 11; omega), hd evsExposed (by change j ≤ 11; omega),
      hd visSteps (by change j ≤ 11; omega), List.flatten_cons]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact matchesEvents_run1 runMatches_0 (nextBundleIds_runEv0.symm ▸ move0_next ▸ ih)
    · exact matchesEvents_run1 runMatches_1 (move1_next ▸ ih)
    · exact matchesEvents_run1 runMatches_2 (move2_next ▸ ih)
    · exact matchesEvents_run1 runMatches_3 (move3_next ▸ ih)
    · exact matchesEvents_run1 runMatches_4 (move4_next ▸ ih)
    · exact matchesEvents_run1 runMatches_5 (move5_next ▸ ih)
    · exact matchesEvents_run1 runMatches_6 (move6_next ▸ ih)
    · exact matchesEvents_env envMatches_7 (move7_next ▸ ih)
    · exact matchesEvents_env envMatches_8 (move8_next ▸ ih)
    · exact matchesEvents_run1 runMatches_9 (move9_next ▸ ih)
    · exact matchesEvents_run1 runMatches_10 (move10_next ▸ ih)
    · omega

theorem matchesEvents_take : ∀ (k : Nat), k ≤ 11 → MatchesEvents myInterp r0 S0 myGhost (setupTrace r0)
      (msExposed.take k) (evsExposed.take k) (visAt k) := by
  intro k hk; rw [setupTrace_r0_eq]
  have h := me_take_aux k hk k (Nat.le_refl k)
  rw [Nat.sub_self] at h
  unfold MatchesEvents visAt; exact h

theorem explains_take (k : Nat) (hk : k ≤ 11) :
    Explains myInterp r0 S0 myGhost (msExposed.take k) (visAt k) (evsExposed.take k) :=
  ⟨myGhost_compat, ghostWF_visAt k, modelRunWF_take k, matchesEvents_take k hk⟩

theorem explains_pre3 : Explains myInterp r0 S0 myGhost msPre3 (visAt 3) evsPre3 := explains_take 3 (by decide)
theorem explains_pre4 : Explains myInterp r0 S0 myGhost msPre4 (visAt 4) evsPre4 := explains_take 4 (by decide)
theorem explains_pre5 : Explains myInterp r0 S0 myGhost msPre5 (visAt 5) evsPre5 := explains_take 5 (by decide)
theorem explains_pre6 : Explains myInterp r0 S0 myGhost msPre6 (visAt 6) evsPre6 := explains_take 6 (by decide)
theorem explains_honest : Explains myInterp r0 S0 myGhost msHonest (visAt 7) evsHonest := explains_take 7 (by decide)
theorem explains_pre8 : Explains myInterp r0 S0 myGhost msPre8 (visAt 10) evsPre8 := explains_take 10 (by decide)
theorem explains_exposed : Explains myInterp r0 S0 myGhost msExposed (visAt 11) evsExposed :=
  explains_take 11 (by decide)

end Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
