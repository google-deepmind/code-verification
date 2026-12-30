/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Sem
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.ALaCarte.Ordering
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm

/-!
# CLI-Level Reachability of `honestHandshakeWithoutOpkTrace` and `honestHandshakeWithOpkTrace`

Combines `cliTraces_handshake` (`HandshakeCliTraces`), `explains_handshake`, and the
collision-excuses dischargers (`PtNoCollision`, `RecvNoCollision`, `HandshakeCollisionsFalse`,
`HandshakeCollisionsTrue`) to close `CliTraceReachableProof` for both PQXDH + Triple Ratchet
handshake traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Handshake

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open CryptoVerification.SignalSession (publicBundleOf)
open DY.Libsignal.Composed.Refinement
  (VisEntry VisEventKind nextBundleIds setupTrace runTrace stepView runWrapped inputKind secretBytes
   pubBytes bobDoneBaseKeys PreKeyRep BytesMatchEntry ReadsFaithfully PathFaithfulAt RunMatches
   MatchesEventsAt MatchesEvents Explains getMessageSentAt_attackerKnows preKeyRepresentationsOn
   newIndices newRandoms received receivedPlaintext lastSent eventIdx isAliceDone isBobDone
   aliceVis bobVis bobOpkPk exposures pqExposureAt trExposureAt encDraws rngEntry kyberCoinEntries
   aliceDraws randTerm gamma)
open DY.Libsignal.Composed.Refinement.Cli
  (peerOf bundleBlob runEventOf ReadCollisionCli CollisionAfterExplainedPrefix)
open Symbolic.Tests.Nonvacuity
  (honestHandshakeWithoutOpkTrace honestHandshakeWithOpkTrace)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB spkNonce pqskB pqNonce opkB o1 keys1 dhsA stA0 coins0 key0 m0
   oOpk keysOpk dhsAOpk stA0Opk coins0Opk key0Opk m0Opk
   t1 t2 t3 t4 t5 t6 t4Opk t5Opk t6Opk t7Opk bh1 bhOpk kh1 khOpk mh1 mhOpk
   t1_eq t2_eq t3_eq t4_eq t1_length t2_length t3_length t4_length t5_length t6_length
   t4Opk_length t5Opk_length t6Opk_length t7Opk_length t4_facts)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (encMsg encSig parse_encMsg aliceTr aliceTrOpk aliceTrOpt aliceOut aliceOutOpt aliceSt encTr
   registerIdentityTr genSignedPrekeyTr genPQPrekeyTr genOneTimePrekeyTr
   RndE NetE EvP EvT EvC StP StT Runs.getKey)
open Symbolic.Proofs.Tests.Nonvacuity (tHandshakeNoOpk)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs
  (CliTraceReachableProof invertsGuarded_of_noInverts matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myInterp myHooks myInterp_total myInterp_contracts myHooks_agree freshBytes pt0 mkRecords mkRecords_wf mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision (not_nextEventCollides_pt)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_collisionAfterExplainedPrefix_of_from not_collision_nil not_collision_step_run not_collision_step_irrelevant
   not_nextEventCollides_accepted_prekey_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
  (tsEk tsDhsA entByte tapeInitBytes cSend0 rcBytes bE_cli wire0 pkMsg0 wire0_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces
  (call1 call2 ev0 ev1 ev2 evsOf call0_runInput cliTraces_handshake)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m1Of m2Of msPrefix2 msOf ghostOf ghostOf_compat mySemComp mySem_eq_comp vis1Comp vis2Comp vis3Comp
   visPrefix2Comp visOfComp visStep visEncStep
   setupTrace_false_eq setupTrace_true_eq m0_next_false m0_next_true m0_ok_false
   m0_ok_true m1_ok_false m1_ok_true m2_ok_false m2_ok_true runTrace_msPrefix2_false
   runTrace_msPrefix2_true runTrace_msOf_false runTrace_msOf_true vis_m0_false vis_m0_true vis_m1_false
   vis_m1_true vis_m2_false vis_m2_true modelRunWF_msOf modelRunWF_msPrefix2 ghostWF_msOf
   ghostWF_msPrefix2)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
  (mkRecords_eq_comp p0Fields parsePreKeyWire_wire0 honestPreKeyRep)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (not_bobStartCollides_false)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (not_bobStartCollides_true)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs (CertNode btGet btGet_mem lookupBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd tDhPk tDh)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake
  (hsTable hsTable_sound hsFalseTable hsTrueTable hsFalse_sound hsTrue_sound)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (preKeyHdrBool preKeyRepTableBool preKeyRep_of_tableBool initIdsOf
   forall₂BytesMatchAtBool forall₂_bytesMatchEntry_of_bool forall₂_split_append)
open Symbolic.Proofs.DyWP.ComposedWP
  (nil_len append_len at?_mono at?_append_at at?_append_self_proj at?_append_of_lt)

/-! ## Trace Lookup, DH Canonicalization, and Table-Backed `gamma` Helpers -/

private theorem getMessageSentAt_of_at? {tr : DY.ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option (DY.Network.ExecEntryT)) = some (NetE b)) :
    tr.getMessageSentAt i = some b := by
  rw [DY.Trace.getMessageSentAt_eq_1, h]

private theorem getEventAt_eq_map {Ev : Type}
    [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : DY.ExecTrace) (i : Nat) :
    tr.getEventAt Ev i = ((tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev)) := by
  rw [DY.Trace.getEventAt_eq_1]
  cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

private theorem at?_append_proj_none {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : DY.ExecTrace) (e : E1) {i : Nat} (hi : i = tr.length)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option E2) = none := by rfl) :
    ((tr.append e).at? i : Option E2) = none := by
  subst hi; rw [at?_append_self_proj tr e, hnone]

private theorem at?_append_eval_lt {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : DY.ExecTrace) (e : E1) {i n : Nat} (hlen : tr.length = n) (hi : i < n) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  at?_append_of_lt tr e (hlen ▸ hi)

private theorem bobDoneBaseKeys_nil : bobDoneBaseKeys DY.Trace.nil = [] := by
  unfold bobDoneBaseKeys; rw [nil_len]; rfl

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

private theorem bobDoneBaseKeys_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : DY.ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by rfl) :
    bobDoneBaseKeys (tr.append e) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (tr.append e).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none := by
    rw [getEventAt_eq_map, at?_append_self_proj tr e, hnone]; rfl
  rw [hlast]; dsimp only; rw [List.append_nil]
  refine filterMap_congr_mem fun i hi => ?_
  rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt tr e (List.mem_range.mp hi)]

private theorem bobDoneBaseKeys_append_pqNonBob {tr : DY.ExecTrace}
    {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hne : (match ev with | .BobDone .. => false | _ => true) = true := by rfl) :
    bobDoneBaseKeys (tr.append (EvP ev)) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (tr.append (EvP ev)).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = some ev := by
    rw [getEventAt_eq_map, at?_append_at tr (EvP ev) rfl]; rfl
  rw [hlast]
  cases ev with
  | BobDone _ _ _ _ _ _ _ _ _ _ => cases hne
  | _ =>
    dsimp only; rw [List.append_nil]
    refine filterMap_congr_mem fun i hi => ?_
    rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt tr (EvP _) (List.mem_range.mp hi)]

local macro "strip_bobDone" : tactic =>
  `(tactic| repeat first
    | rw [bobDoneBaseKeys_append_other]
    | rw [bobDoneBaseKeys_append_pqNonBob]
    | rw [bobDoneBaseKeys_nil])

private theorem bobDoneBaseKeys_t4 : bobDoneBaseKeys t4 = [] := by
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; strip_bobDone
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; strip_bobDone
  rw [t2_eq]; dsimp only [registerIdentityTr]; strip_bobDone
  rw [t1_eq]; dsimp only [registerIdentityTr]; strip_bobDone

private theorem bobDoneBaseKeys_t6 : bobDoneBaseKeys t6 = [] := by
  dsimp only [t6, encTr, t5, aliceTr, aliceTrOpt]; strip_bobDone; exact bobDoneBaseKeys_t4

private theorem bobDoneBaseKeys_t6Opk : bobDoneBaseKeys t6Opk = [] := by
  dsimp only [t6Opk, encTr, t5Opk, aliceTrOpk, aliceTrOpt, t4Opk, genOneTimePrekeyTr]
  strip_bobDone; exact bobDoneBaseKeys_t4

private theorem tHandshakeNoOpk_length : tHandshakeNoOpk.length = 47 := by
  dsimp only [tHandshakeNoOpk]; simp only [dylean_trace_simps, t6_length]

private theorem t5_le_t6 : t5 ≤ t6 := by dsimp only [t6, encTr]; dy_le
private theorem t5Opk_le_t6Opk : t5Opk ≤ t6Opk := by dsimp only [t6Opk, encTr]; dy_le
private theorem t4Opk_le_t5Opk : t4Opk ≤ t5Opk := by dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; dy_le
private theorem t4_le_t4Opk : t4 ≤ t4Opk := by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le

private theorem t6_getMessageSentAt_25 : t6.getMessageSentAt 25 = some o1.ek :=
  getMessageSentAt_of_at? <| at?_mono t5_le_t6 <| by
    dsimp only [t5, aliceTr, aliceTrOpt, o1, aliceOut]; dy_at [t4_length]

private theorem t6_getMessageSentAt_26 : t6.getMessageSentAt 26 = some o1.ct :=
  getMessageSentAt_of_at? <| at?_mono t5_le_t6 <| by
    dsimp only [t5, aliceTr, aliceTrOpt, o1, aliceOut]; dy_at [t4_length]

private theorem t6_getMessageSentAt_37 : t6.getMessageSentAt 37 = some (encMsg stA0 coins0 key0 m0) :=
  getMessageSentAt_of_at? <| by
    dsimp only [t6, encTr, m0, coins0]; rw [t5_length]; dy_at [t5_length]

private theorem t6Opk_getMessageSentAt_29 : t6Opk.getMessageSentAt 29 = some oOpk.ek :=
  getMessageSentAt_of_at? <| at?_mono t5Opk_le_t6Opk <| by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, oOpk]; dy_at [t4Opk_length]

private theorem t6Opk_getMessageSentAt_30 : t6Opk.getMessageSentAt 30 = some oOpk.ct :=
  getMessageSentAt_of_at? <| at?_mono t5Opk_le_t6Opk <| by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, oOpk]; dy_at [t4Opk_length]

private theorem t6Opk_getMessageSentAt_41 :
    t6Opk.getMessageSentAt 41 = some (encMsg stA0Opk coins0Opk key0Opk m0Opk) :=
  getMessageSentAt_of_at? <| by
    dsimp only [t6Opk, encTr, m0Opk, coins0Opk]; rw [t5Opk_length]; dy_at [t5Opk_length]

private theorem bobOpkPk_t6Opk : bobOpkPk "bob" khOpk t6Opk = some (dhPk opkB) := by
  unfold bobOpkPk khOpk
  have hst : t6Opk.at? 24 = some (StP "bob" { kind := .oneTimePrekey, sk := opkB }) :=
    at?_mono (DY.Trace.le_trans _ _ _ t4Opk_le_t5Opk t5Opk_le_t6Opk) <| by
      dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length]
  dsimp only [Option.bind]
  rw [(Runs.getKey hst).1]; rfl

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
    DY.DiffieHellman.dh (dhPk (tRnd a 32)) (tRnd b 32) = tDh (tDhPk (tRnd a 32)) (tRnd b 32) := by
  have hle : tRnd b 32 ≤ tRnd a 32 := le_tRnd h
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk, tDh, tDhPk,
    DY.BytesView.view_pack, hle, ↓reduceIte]

private theorem dh_tRnd_ge {a b : Nat} (h : a ≤ b) :
    DY.DiffieHellman.dh (dhPk (tRnd a 32)) (tRnd b 32) = tDh (tDhPk (tRnd b 32)) (tRnd a 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_tRnd_le h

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

private theorem gamma_hs_btGet (withOpk : Bool) (id : Nat) (t : DY.Bytes) (n : CertNode)
    (hg : btGet (hsTable withOpk).depth (hsTable withOpk).idTree id = some n)
    (ht : t = n.term) :
    gamma myInterp (mySemComp withOpk) (ghostOf withOpk) t =
      lookupBytes (hsTable withOpk).depth (hsTable withOpk).idTree id := by
  unfold lookupBytes; rw [hg, ht]; exact ((hsTable_sound withOpk) n (btGet_mem hg)).2.1.symm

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

private theorem o1_ek_eq : o1.ek = tDhPk (tRnd 22 32) := by
  dsimp only [o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [t4_length]; rfl

private theorem o1_ct_eq : o1.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (tRnd 23 32)).1 := by
  dsimp only [o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement]
  rw [t4_length]; rfl

private theorem keys1_eq : keys1 =
    DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (tDh (tDhPk (tRnd 10 32)) (tRnd 0 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 5 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 10 32))
      none
      (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (tRnd 23 32)).2) := by
  dsimp only [keys1, o1, aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.agree, ikA, ikB, spkB]
  rw [t4_length]
  simp only [Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk]
  change DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
    (DY.DiffieHellman.dh (dhPk (tRnd 10 32)) (tRnd 0 32))
    (DY.DiffieHellman.dh (dhPk (tRnd 5 32)) (tRnd 22 32))
    (DY.DiffieHellman.dh (dhPk (tRnd 10 32)) (tRnd 22 32))
    none _) = _
  rw [dh_tRnd_le (by decide), dh_tRnd_ge (by decide), dh_tRnd_ge (by decide)]; rfl

private theorem stA0_eq_canon :
    stA0 = {
      initiator := true, peer := "bob",
      sid := DY.Concat.concat (dhPk (tRnd 24 32)) keys1.rk,
      myIk := DY.Libsignal.PQXDH.serializedIk (dhPk ikA),
      peerIk := DY.Libsignal.PQXDH.serializedIk (dhPk ikB),
      rk := (DY.Libsignal.TripleRatchet.kdfRk keys1.rk (tDh (tDhPk (tRnd 24 32)) (tRnd 10 32))).1,
      cks := (DY.Libsignal.TripleRatchet.kdfRk keys1.rk (tDh (tDhPk (tRnd 24 32)) (tRnd 10 32))).2,
      dhs := tRnd 24 32, ns := 0, pn := 0, rIdx := 1,
      recv := [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }],
      spqr := DY.Spqr.spqrInit keys1.pqr DY.Libsignal.TripleRatchet.spqrA2B } := by
  unfold stA0 aliceSt
  dsimp only [DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.PQXDH.agree, dhsA, spkB]
  have ho_spk : o1.spk = dhPk (tRnd 10 32) := rfl
  have ho_ikA : o1.ikA = dhPk ikA := rfl
  have ho_ikB : o1.ikB = dhPk ikB := rfl
  rw [ho_spk, ho_ikA, ho_ikB, Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk]
  have h24 : Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd 24 32 = tRnd 24 32 := rfl
  rw [h24, dh_tRnd_ge (a := 10) (b := 24) (by decide)]; rfl

private theorem oOpk_ek_eq : oOpk.ek = tDhPk (tRnd 26 32) := by
  dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [t4Opk_length]; rfl

private theorem oOpk_ct_eq : oOpk.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (tRnd 27 32)).1 := by
  dsimp only [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement]
  rw [t4Opk_length]; rfl

private theorem keysOpk_eq : keysOpk =
    DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (tDh (tDhPk (tRnd 10 32)) (tRnd 0 32))
      (tDh (tDhPk (tRnd 26 32)) (tRnd 5 32))
      (tDh (tDhPk (tRnd 26 32)) (tRnd 10 32))
      (some (tDh (tDhPk (tRnd 26 32)) (tRnd 22 32)))
      (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (tRnd 27 32)).2) := by
  dsimp only [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement, Option.map, DY.Libsignal.PQXDH.agree, ikA, ikB, spkB, opkB]
  rw [t4Opk_length]
  simp only [Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk]
  change DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
    (DY.DiffieHellman.dh (dhPk (tRnd 10 32)) (tRnd 0 32))
    (DY.DiffieHellman.dh (dhPk (tRnd 5 32)) (tRnd 26 32))
    (DY.DiffieHellman.dh (dhPk (tRnd 10 32)) (tRnd 26 32))
    (some (DY.DiffieHellman.dh (dhPk (tRnd 22 32)) (tRnd 26 32))) _) = _
  rw [dh_tRnd_le (by decide), dh_tRnd_ge (by decide), dh_tRnd_ge (by decide), dh_tRnd_ge (by decide)]; rfl

private theorem stA0Opk_eq_canon :
    stA0Opk = {
      initiator := true, peer := "bob",
      sid := DY.Concat.concat (dhPk (tRnd 28 32)) keysOpk.rk,
      myIk := DY.Libsignal.PQXDH.serializedIk (dhPk ikA),
      peerIk := DY.Libsignal.PQXDH.serializedIk (dhPk ikB),
      rk := (DY.Libsignal.TripleRatchet.kdfRk keysOpk.rk (tDh (tDhPk (tRnd 28 32)) (tRnd 10 32))).1,
      cks := (DY.Libsignal.TripleRatchet.kdfRk keysOpk.rk (tDh (tDhPk (tRnd 28 32)) (tRnd 10 32))).2,
      dhs := tRnd 28 32, ns := 0, pn := 0, rIdx := 1,
      recv := [{ ratchetKey := dhPk spkB, chainKey := keysOpk.ck, index := 0, rIdx := 1 }],
      spqr := DY.Spqr.spqrInit keysOpk.pqr DY.Libsignal.TripleRatchet.spqrA2B } := by
  unfold stA0Opk aliceSt
  dsimp only [DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.PQXDH.agree, dhsAOpk, spkB]
  have ho_spk : oOpk.spk = dhPk (tRnd 10 32) := rfl
  have ho_ikA : oOpk.ikA = dhPk ikA := rfl
  have ho_ikB : oOpk.ikB = dhPk ikB := rfl
  rw [ho_spk, ho_ikA, ho_ikB, Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk]
  have h28 : Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd 28 32 = tRnd 28 32 := rfl
  rw [h28, dh_tRnd_ge (a := 10) (b := 28) (by decide)]; rfl

local macro "hs_gamma_rfl" w:term "," id:num : tactic =>
  `(tactic| exact gamma_hs_btGet $w $id _ _ rfl rfl)

local macro "hs_gamma_enc" w:term "," id:num : tactic =>
  `(tactic| (
    refine gamma_hs_btGet $w $id _ _ rfl ?_
    simp only [o1_ek_eq, o1_ct_eq, oOpk_ek_eq, oOpk_ct_eq,
      encMsg, encSig, key0, key0Opk, stA0_eq_canon, stA0Opk_eq_canon, keys1_eq, keysOpk_eq,
      DY.Libsignal.PQXDH.pqxdhKdf, DY.Libsignal.PQXDH.pqxdhIkm, DY.Libsignal.PQXDH.serializedIk,
      DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.PQXDH.discontinuity,
      DY.Libsignal.TripleRatchet.kdfRk, DY.Libsignal.TripleRatchet.kdfCk,
      DY.Libsignal.TripleRatchet.trMsgKeys, DY.Libsignal.TripleRatchet.computeMac,
      DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
      DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.TripleRatchet.lit,
      DY.Libsignal.TripleRatchet.litByte,
      DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.Spqr.InitState.SubF.pack, DY.BytesView.view_pack,
      utf8_pqxdhInfo, utf8_ratchetInfo, utf8_msgKeysInfo]
    rfl))

local macro "peel_at?" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat rw [at?_append_of_lt _ _ (by simp only [dylean_trace_simps, $args,*]; decide)]
    first
      | (rw [at?_append_at _ _ (by simp only [dylean_trace_simps, $args,*])]; try simp only [$args,*]; rfl)
      | (rw [at?_append_proj_none _ _ (by simp only [dylean_trace_simps, $args,*])]; rfl)))

private theorem vis1Comp_false_eq : vis1Comp false =
    ⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
      DY.PQKem.kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))],
      .bundle, none⟩ ::
    aliceDraws (some 27) [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by
  simp only [vis1Comp, visStep, m0Of, Bool.false_eq_true, ↓reduceIte]
  dsimp only [aliceVis, bh1, exposures, newRandoms, eventIdx, received,
    newIndices, pqExposureAt, trExposureAt, Option.toList, List.append_nil]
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
        if i = 28 then some (.InitSession "alice" "bob" (dhPk dhsA) o1.spk)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t5, aliceTr, aliceTrOpt, o1, aliceOut]; peel_at? [t4_length])
  have hrange : List.range' 22 (31 - 22) = [22, 23, 24, 25, 26, 27, 28, 29, 30] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons, 
    pqExposureAt, trExposureAt,
    h14, h15, h20, h21,
    hnr 22 (by decide), hnr 23 (by decide), hnr 24 (by decide), hnr 25 (by decide), hnr 26 (by decide),
    hnr 27 (by decide), hnr 28 (by decide), hnr 29 (by decide), hnr 30 (by decide),
    hpq 22 (by decide), hpq 23 (by decide), hpq 24 (by decide), hpq 25 (by decide), hpq 26 (by decide),
    hpq 27 (by decide), hpq 28 (by decide), hpq 29 (by decide), hpq 30 (by decide),
    htr 22 (by decide), htr 23 (by decide), htr 24 (by decide), htr 25 (by decide), htr 26 (by decide),
    htr 27 (by decide), htr 28 (by decide), htr 29 (by decide), htr 30 (by decide),
    isAliceDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    List.map_cons, List.map_nil, List.append_nil,
    ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]

private theorem vis1Comp_true_eq : vis1Comp true =
    ⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
      DY.PQKem.kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB)),
      dhPk opkB], .bundle, none⟩ ::
    aliceDraws (some 31) [randTerm 26 32, randTerm 27 32, randTerm 28 32] := by
  simp only [vis1Comp, visStep, m0Of, ↓reduceIte]
  dsimp only [aliceVis, bhOpk, exposures, newRandoms, eventIdx, received,
    newIndices, pqExposureAt, trExposureAt, Option.toList, List.cons_append, List.nil_append]
  rw [t4Opk_length, t5Opk_length]
  obtain ⟨_, _, _, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_facts
  have h14 := getMessageSentAt_of_at? (at?_mono t4_le_t4Opk hs14)
  have h15 := getMessageSentAt_of_at? (at?_mono t4_le_t4Opk hs15)
  have h20 := getMessageSentAt_of_at? (at?_mono t4_le_t4Opk hp20)
  have h21 := getMessageSentAt_of_at? (at?_mono t4_le_t4Opk hp21)
  have h25 : t4Opk.getMessageSentAt 25 = some (dhPk opkB) :=
    getMessageSentAt_of_at? <| by dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length]
  have hnr : ∀ i, i ∈ [26, 27, 28, 29, 30, 31, 32, 33, 34] →
      (t5Opk.at? i : Option DY.Random.ExecEntryT) =
        if i = 26 ∨ i = 27 ∨ i = 28 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; peel_at? [t4Opk_length])
  have hpq : ∀ i, i ∈ [26, 27, 28, 29, 30, 31, 32, 33, 34] →
      t5Opk.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        if i = 31 then some (.AliceDone "alice" "bob" oOpk.ikA oOpk.ikB oOpk.spk oOpk.pqpk oOpk.opk oOpk.ek oOpk.ct oOpk.keys)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, oOpk]; peel_at? [t4Opk_length])
  have htr : ∀ i, i ∈ [26, 27, 28, 29, 30, 31, 32, 33, 34] →
      t5Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 32 then some (.InitSession "alice" "bob" (dhPk dhsAOpk) oOpk.spk)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t5Opk, aliceTrOpk, aliceTrOpt, oOpk]; peel_at? [t4Opk_length])
  have hrange : List.range' 26 (35 - 26) = [26, 27, 28, 29, 30, 31, 32, 33, 34] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons, 
    pqExposureAt, trExposureAt,
    h14, h15, h20, h21, h25,
    hnr 26 (by decide), hnr 27 (by decide), hnr 28 (by decide), hnr 29 (by decide), hnr 30 (by decide),
    hnr 31 (by decide), hnr 32 (by decide), hnr 33 (by decide), hnr 34 (by decide),
    hpq 26 (by decide), hpq 27 (by decide), hpq 28 (by decide), hpq 29 (by decide), hpq 30 (by decide),
    hpq 31 (by decide), hpq 32 (by decide), hpq 33 (by decide), hpq 34 (by decide),
    htr 26 (by decide), htr 27 (by decide), htr 28 (by decide), htr 29 (by decide), htr 30 (by decide),
    htr 31 (by decide), htr 32 (by decide), htr 33 (by decide), htr 34 (by decide),
    isAliceDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
    List.map_cons, List.map_nil, List.append_nil,
    ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]

private theorem vis2Comp_false_eq : vis2Comp false =
    [⟨.pt, [m0], .single, none⟩, rngEntry coins0,
     ⟨.send, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeySend, none⟩] := by
  simp only [vis2Comp, Bool.false_eq_true, ↓reduceIte]
  dsimp only [visEncStep, encDraws, newRandoms, lastSent, exposures, newIndices,
    pqExposureAt, trExposureAt]
  rw [t5_length, t6_length]
  have hnr : ∀ i, i ∈ [31, 32, 33, 34, 35, 36, 37] →
      (t6.at? i : Option DY.Random.ExecEntryT) =
        if i = 31 ∨ i = 32 then some ⟨32⟩ else none := by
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
        if i = 34 then some (.Sent "alice" stA0.peer (dhPk stA0.dhs) stA0.ns m0)
        else if i = 35 then some (.MessageKey (stA0.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 key0 stA0.ns stA0.rIdx 30)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t6, encTr, m0]; peel_at? [t5_length])
  have hrange : List.range' 31 (38 - 31) = [31, 32, 33, 34, 35, 36, 37] := rfl
  rw [hrange]
  have hsub : (38 - 1 : Nat) = 37 := rfl
  have hlt : (31 < 38 : Prop) := by decide
  have hbne : (32 != 0) = true := rfl
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, hbne, t6_getMessageSentAt_37,
    hnr 31 (by decide), hnr 32 (by decide), hnr 33 (by decide), hnr 34 (by decide),
    hnr 35 (by decide), hnr 36 (by decide), hnr 37 (by decide),
    hpq 31 (by decide), hpq 32 (by decide), hpq 33 (by decide), hpq 34 (by decide),
    hpq 35 (by decide), hpq 36 (by decide), hpq 37 (by decide),
    htr 31 (by decide), htr 32 (by decide), htr 33 (by decide), htr 34 (by decide),
    htr 35 (by decide), htr 36 (by decide), htr 37 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem vis2Comp_true_eq : vis2Comp true =
    [⟨.pt, [m0Opk], .single, none⟩, rngEntry coins0Opk,
     ⟨.send, [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk], .preKeySend, none⟩] := by
  simp only [vis2Comp, ↓reduceIte]
  dsimp only [visEncStep, encDraws, newRandoms, lastSent, exposures, newIndices,
    pqExposureAt, trExposureAt]
  rw [t5Opk_length, t6Opk_length]
  have hnr : ∀ i, i ∈ [35, 36, 37, 38, 39, 40, 41] →
      (t6Opk.at? i : Option DY.Random.ExecEntryT) =
        if i = 35 ∨ i = 36 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t6Opk, encTr]; peel_at? [t5Opk_length])
  have hpq : ∀ i, i ∈ [35, 36, 37, 38, 39, 40, 41] →
      t6Opk.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t6Opk, encTr]; peel_at? [t5Opk_length])
  have htr : ∀ i, i ∈ [35, 36, 37, 38, 39, 40, 41] →
      t6Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        if i = 38 then some (.Sent "alice" stA0Opk.peer (dhPk stA0Opk.dhs) stA0Opk.ns m0Opk)
        else if i = 39 then some (.MessageKey (stA0Opk.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2 key0Opk stA0Opk.ns stA0Opk.rIdx 34)
        else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t6Opk, encTr, m0Opk]; peel_at? [t5Opk_length])
  have hrange : List.range' 35 (42 - 35) = [35, 36, 37, 38, 39, 40, 41] := rfl
  rw [hrange]
  have hsub : (42 - 1 : Nat) = 41 := rfl
  have hlt : (35 < 42 : Prop) := by decide
  have hbne : (36 != 0) = true := rfl
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hsub, hlt, t6Opk_getMessageSentAt_41,
    hnr 35 (by decide), hnr 36 (by decide), hnr 37 (by decide), hnr 38 (by decide),
    hnr 39 (by decide), hnr 40 (by decide), hnr 41 (by decide),
    hpq 35 (by decide), hpq 36 (by decide), hpq 37 (by decide), hpq 38 (by decide),
    hpq 39 (by decide), hpq 40 (by decide), hpq 41 (by decide),
    htr 35 (by decide), htr 36 (by decide), htr 37 (by decide), htr 38 (by decide),
    htr 39 (by decide), htr 40 (by decide), htr 41 (by decide),
    Option.map_some, Option.map_none, List.filter_cons, List.filter_nil,
    List.cons_append, List.append_nil,
    ↓reduceIte, or_true, or_false, Nat.reduceEqDiff]; rfl

private theorem trExposureAt_eq_none {tr : DY.ExecTrace} {j : Nat} {e : DY.Libsignal.TripleRatchet.TREvent}
    (h : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j = some e)
    (hnot : (match e with
      | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs ..
      | .ExposedCKr .. | .ExposedMK .. | .ExposedSpqr .. => false
      | _ => true) = true) :
    trExposureAt tr j = none := by
  unfold trExposureAt; rw [h]; cases e <;> first | rfl | cases hnot

private theorem trExposureAt_eq_none_of_none {tr : DY.ExecTrace} {j : Nat}
    (h : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent j = none) :
    trExposureAt tr j = none := by
  unfold trExposureAt; rw [h]

private theorem vis3Comp_false_eq : vis3Comp false =
    [⟨.recv, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeyRecv, none⟩,
     rngEntry (randTerm 38 32), ⟨.accept, [m0], .single, some 40⟩] := by
  simp only [vis3Comp, visStep, m2Of, Bool.false_eq_true, ↓reduceIte]
  have htr_none : ∀ i ∈ [38, 39, 40, 43, 46], tHandshakeNoOpk.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk]; peel_at? [t6_length])
  have ⟨_, _, _, _, h41⟩ : ∃ a b c d, tHandshakeNoOpk.getEventAt DY.Libsignal.TripleRatchet.TREvent 41 = some (.DHRatchet a b c d) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk]; peel_at? [t6_length, EvT]⟩
  have ⟨_, _, _, h42⟩ : ∃ a b c, tHandshakeNoOpk.getEventAt DY.Libsignal.TripleRatchet.TREvent 42 = some (.HonestDH a b c) :=
    ⟨_, _, _, by rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk]; peel_at? [t6_length, EvT]⟩
  have ⟨_, _, _, _, h44⟩ : ∃ a b c d, tHandshakeNoOpk.getEventAt DY.Libsignal.TripleRatchet.TREvent 44 = some (.Received a b c d m0) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk, m0]; peel_at? [t6_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h45⟩ : ∃ a b c d e f g, tHandshakeNoOpk.getEventAt DY.Libsignal.TripleRatchet.TREvent 45 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk]; peel_at? [t6_length, EvT]⟩
  have hrecv : receivedPlaintext t6 tHandshakeNoOpk = some m0 := by
    unfold receivedPlaintext newIndices; rw [t6_length, tHandshakeNoOpk_length]
    change List.findSome? _ [38, 39, 40, 41, 42, 43, 44, 45, 46] = some m0
    simp only [List.findSome?_cons, htr_none 38 (by decide), htr_none 39 (by decide),
      htr_none 40 (by decide), h41, h42, htr_none 43 (by decide), h44]
  dsimp only [bobVis, bobOpkPk, kh1, mh1, exposures, newRandoms,
    received, eventIdx, newIndices, Option.bind, Option.toList, List.append_nil]
  rw [hrecv, t6_length, tHandshakeNoOpk_length]
  have hnr : ∀ i, i ∈ [38, 39, 40, 41, 42, 43, 44, 45, 46] →
      (tHandshakeNoOpk.at? i : Option DY.Random.ExecEntryT) =
        if i = 38 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [tHandshakeNoOpk]; peel_at? [t6_length])
  have hpq : ∀ i, i ∈ [38, 39, 40, 41, 42, 43, 44, 45, 46] →
      tHandshakeNoOpk.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        if i = 40 then some (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
          (DY.PQKem.kemPk pqskB) none o1.ek o1.ct keys1) else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [tHandshakeNoOpk]; peel_at? [t6_length])
  have hrange : List.range' 38 (47 - 38) = [38, 39, 40, 41, 42, 43, 44, 45, 46] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons,
    pqExposureAt, t6_getMessageSentAt_25, t6_getMessageSentAt_26, t6_getMessageSentAt_37,
    hnr 38 (by decide), hnr 39 (by decide), hnr 40 (by decide), hnr 41 (by decide), hnr 42 (by decide),
    hnr 43 (by decide), hnr 44 (by decide), hnr 45 (by decide), hnr 46 (by decide),
    hpq 38 (by decide), hpq 39 (by decide), hpq 40 (by decide), hpq 41 (by decide), hpq 42 (by decide),
    hpq 43 (by decide), hpq 44 (by decide), hpq 45 (by decide), hpq 46 (by decide),
    trExposureAt_eq_none_of_none (htr_none 38 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 39 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 40 (by decide)),
    trExposureAt_eq_none h41 rfl, trExposureAt_eq_none h42 rfl,
    trExposureAt_eq_none_of_none (htr_none 43 (by decide)),
    trExposureAt_eq_none h44 rfl, trExposureAt_eq_none h45 rfl,
    trExposureAt_eq_none_of_none (htr_none 46 (by decide)),
    isBobDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.toList,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    ↓reduceIte, Nat.reduceEqDiff]

private theorem vis3Comp_true_eq : vis3Comp true =
    [⟨.recv, [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk, dhPk opkB], .preKeyRecv, none⟩,
     rngEntry (randTerm 42 32), ⟨.accept, [m0Opk], .single, some 45⟩] := by
  simp only [vis3Comp, visStep, m2Of, ↓reduceIte]
  rw [bobOpkPk_t6Opk]
  have htr_none : ∀ i ∈ [42, 43, 44, 45, 48, 51], t7Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent i = none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t7Opk]; peel_at? [t6Opk_length])
  have ⟨_, _, _, _, h46⟩ : ∃ a b c d, t7Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent 46 = some (.DHRatchet a b c d) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t7Opk]; peel_at? [t6Opk_length, EvT]⟩
  have ⟨_, _, _, h47⟩ : ∃ a b c, t7Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent 47 = some (.HonestDH a b c) :=
    ⟨_, _, _, by rw [getEventAt_eq_map]; dsimp only [t7Opk]; peel_at? [t6Opk_length, EvT]⟩
  have ⟨_, _, _, _, h49⟩ : ∃ a b c d, t7Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent 49 = some (.Received a b c d m0Opk) :=
    ⟨_, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t7Opk, m0Opk]; peel_at? [t6Opk_length, EvT]⟩
  have ⟨_, _, _, _, _, _, _, h50⟩ : ∃ a b c d e f g, t7Opk.getEventAt DY.Libsignal.TripleRatchet.TREvent 50 = some (.MessageKey a b c d e f g) :=
    ⟨_, _, _, _, _, _, _, by rw [getEventAt_eq_map]; dsimp only [t7Opk]; peel_at? [t6Opk_length, EvT]⟩
  have hrecv : receivedPlaintext t6Opk t7Opk = some m0Opk := by
    unfold receivedPlaintext newIndices; rw [t6Opk_length, t7Opk_length]
    change List.findSome? _ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51] = some m0Opk
    simp only [List.findSome?_cons, htr_none 42 (by decide), htr_none 43 (by decide),
      htr_none 44 (by decide), htr_none 45 (by decide), h46, h47, htr_none 48 (by decide), h49]
  dsimp only [bobVis, mhOpk, exposures, newRandoms, received, eventIdx, newIndices, Option.toList]
  rw [hrecv, t6Opk_length, t7Opk_length]
  have hnr : ∀ i, i ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51] →
      (t7Opk.at? i : Option DY.Random.ExecEntryT) =
        if i = 42 then some ⟨32⟩ else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t7Opk]; peel_at? [t6Opk_length])
  have hpq : ∀ i, i ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51] →
      t7Opk.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        if i = 44 then some (.OPKUsed "bob" (dhPk opkB))
        else if i = 45 then some (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
          (DY.PQKem.kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) else none := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [getEventAt_eq_map]; dsimp only [t7Opk]; peel_at? [t6Opk_length])
  have hrange : List.range' 42 (52 - 42) = [42, 43, 44, 45, 46, 47, 48, 49, 50, 51] := rfl
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?_cons,
    pqExposureAt, t6Opk_getMessageSentAt_29, t6Opk_getMessageSentAt_30, t6Opk_getMessageSentAt_41,
    hnr 42 (by decide), hnr 43 (by decide), hnr 44 (by decide), hnr 45 (by decide), hnr 46 (by decide),
    hnr 47 (by decide), hnr 48 (by decide), hnr 49 (by decide), hnr 50 (by decide), hnr 51 (by decide),
    hpq 42 (by decide), hpq 43 (by decide), hpq 44 (by decide), hpq 45 (by decide), hpq 46 (by decide),
    hpq 47 (by decide), hpq 48 (by decide), hpq 49 (by decide), hpq 50 (by decide), hpq 51 (by decide),
    trExposureAt_eq_none_of_none (htr_none 42 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 43 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 44 (by decide)),
    trExposureAt_eq_none_of_none (htr_none 45 (by decide)),
    trExposureAt_eq_none h46 rfl, trExposureAt_eq_none h47 rfl,
    trExposureAt_eq_none_of_none (htr_none 48 (by decide)),
    trExposureAt_eq_none h49 rfl, trExposureAt_eq_none h50 rfl,
    trExposureAt_eq_none_of_none (htr_none 51 (by decide)),
    isBobDone, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.toList,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    ↓reduceIte, Nat.reduceEqDiff]

/-! ## Table-Evaluated `PreKeyRep` and `BytesMatchEntry` Checkers -/

private theorem hs_gamma_false_eq :
      gamma myInterp (mySemComp false) (ghostOf false) (dhPk spkB) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 1 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB))) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 6 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (DY.PQKem.kemPk pqskB) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 8 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 12 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (randTerm 22 32) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 13 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (randTerm 23 32) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 14 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (randTerm 24 32) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 15 ∧
      gamma myInterp (mySemComp false) (ghostOf false) m0 = lookupBytes hsFalseTable.depth hsFalseTable.idTree 16 ∧
      gamma myInterp (mySemComp false) (ghostOf false) coins0 = lookupBytes hsFalseTable.depth hsFalseTable.idTree 17 ∧
      gamma myInterp (mySemComp false) (ghostOf false) o1.ek = lookupBytes hsFalseTable.depth hsFalseTable.idTree 18 ∧
      gamma myInterp (mySemComp false) (ghostOf false) o1.ct = lookupBytes hsFalseTable.depth hsFalseTable.idTree 19 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encSig stA0 coins0 key0 m0).ratchetKey = lookupBytes hsFalseTable.depth hsFalseTable.idTree 20 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encSig stA0 coins0 key0 m0).ciphertext = lookupBytes hsFalseTable.depth hsFalseTable.idTree 67 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encSig stA0 coins0 key0 m0).pqRatchet = lookupBytes hsFalseTable.depth hsFalseTable.idTree 69 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encSig stA0 coins0 key0 m0).wire = lookupBytes hsFalseTable.depth hsFalseTable.idTree 70 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encSig stA0 coins0 key0 m0).mac = lookupBytes hsFalseTable.depth hsFalseTable.idTree 78 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (encMsg stA0 coins0 key0 m0) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 79 ∧
      gamma myInterp (mySemComp false) (ghostOf false) (randTerm 38 32) = lookupBytes hsFalseTable.depth hsFalseTable.idTree 80 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · hs_gamma_rfl false, 1
  · hs_gamma_rfl false, 6
  · hs_gamma_rfl false, 8
  · hs_gamma_rfl false, 12
  · hs_gamma_rfl false, 13
  · hs_gamma_rfl false, 14
  · hs_gamma_rfl false, 15
  · hs_gamma_rfl false, 16
  · hs_gamma_rfl false, 17
  · exact gamma_hs_btGet false 18 _ _ rfl o1_ek_eq
  · exact gamma_hs_btGet false 19 _ _ rfl o1_ct_eq
  · hs_gamma_rfl false, 20
  · hs_gamma_enc false, 67
  · hs_gamma_enc false, 69
  · hs_gamma_enc false, 70
  · hs_gamma_enc false, 78
  · hs_gamma_enc false, 79
  · hs_gamma_rfl false, 80

private theorem hs_gamma_true_eq :
      gamma myInterp (mySemComp true) (ghostOf true) (dhPk spkB) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 1 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB))) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 6 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (DY.PQKem.kemPk pqskB) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 8 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 12 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (dhPk opkB) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 14 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (randTerm 26 32) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 15 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (randTerm 27 32) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 16 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (randTerm 28 32) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 17 ∧
      gamma myInterp (mySemComp true) (ghostOf true) m0Opk = lookupBytes hsTrueTable.depth hsTrueTable.idTree 18 ∧
      gamma myInterp (mySemComp true) (ghostOf true) coins0Opk = lookupBytes hsTrueTable.depth hsTrueTable.idTree 19 ∧
      gamma myInterp (mySemComp true) (ghostOf true) oOpk.ek = lookupBytes hsTrueTable.depth hsTrueTable.idTree 20 ∧
      gamma myInterp (mySemComp true) (ghostOf true) oOpk.ct = lookupBytes hsTrueTable.depth hsTrueTable.idTree 21 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encSig stA0Opk coins0Opk key0Opk m0Opk).ratchetKey = lookupBytes hsTrueTable.depth hsTrueTable.idTree 22 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encSig stA0Opk coins0Opk key0Opk m0Opk).ciphertext = lookupBytes hsTrueTable.depth hsTrueTable.idTree 71 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encSig stA0Opk coins0Opk key0Opk m0Opk).pqRatchet = lookupBytes hsTrueTable.depth hsTrueTable.idTree 73 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encSig stA0Opk coins0Opk key0Opk m0Opk).wire = lookupBytes hsTrueTable.depth hsTrueTable.idTree 74 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encSig stA0Opk coins0Opk key0Opk m0Opk).mac = lookupBytes hsTrueTable.depth hsTrueTable.idTree 82 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (encMsg stA0Opk coins0Opk key0Opk m0Opk) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 83 ∧
      gamma myInterp (mySemComp true) (ghostOf true) (randTerm 42 32) = lookupBytes hsTrueTable.depth hsTrueTable.idTree 84 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · hs_gamma_rfl true, 1
  · hs_gamma_rfl true, 6
  · hs_gamma_rfl true, 8
  · hs_gamma_rfl true, 12
  · hs_gamma_rfl true, 14
  · hs_gamma_rfl true, 15
  · hs_gamma_rfl true, 16
  · hs_gamma_rfl true, 17
  · hs_gamma_rfl true, 18
  · hs_gamma_rfl true, 19
  · exact gamma_hs_btGet true 20 _ _ rfl oOpk_ek_eq
  · exact gamma_hs_btGet true 21 _ _ rfl oOpk_ct_eq
  · hs_gamma_rfl true, 22
  · hs_gamma_enc true, 71
  · hs_gamma_enc true, 73
  · hs_gamma_enc true, 74
  · hs_gamma_enc true, 82
  · hs_gamma_enc true, 83
  · hs_gamma_rfl true, 84

private theorem pubBytes_sec0_eq (withOpk : Bool) :
    pubBytes myInterp (secretBytes (HandshakeEval.mkRecordsComp withOpk) 0) =
      (pkMsg0 withOpk).idPub.toList := by
  have hs : secretBytes (HandshakeEval.mkRecordsComp withOpk) 0 =
      (List.Vector.replicate 32 1#8).toList := by
    unfold secretBytes
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (HandshakeEval.mkRecordsComp withOpk) (by cases withOpk <;> decide)]
    cases withOpk <;> rfl
  have hag : DY.Libsignal.Composed.Refinement.Cli.ModelAgree myInterp
      Symbolic.Proofs.Tests.CliNonvacuity.Witness.myParams :=
    Symbolic.Proofs.Tests.CliNonvacuity.Witness.myHooks_agree
  rw [hs, Symbolic.Swarm.CREF.Cli.pubBytes_eq_keyPairOf_of_modelAgree hag]
  cases withOpk <;> decide +kernel

private theorem p0Fields_eq (withOpk : Bool) :
    ∃ inner, p0Fields withOpk =
      { version := 4, preKeyId := (pkMsg0 withOpk).opkId,
        signedPreKeyId := (pkMsg0 withOpk).spkId,
        kyberPreKeyId := some (pkMsg0 withOpk).kpkId,
        kyberCiphertext := some (CryptoVerification.E2E.kyberKey (pkMsg0 withOpk).kyberCt),
        baseKey := CryptoVerification.E2E.djbKey (pkMsg0 withOpk).baseKey,
        identityKey := CryptoVerification.E2E.djbKey (pkMsg0 withOpk).idPub,
        message := (pkMsg0 withOpk).inner, inner } := by
  have hp := parsePreKeyWire_wire0 withOpk
  rw [wire0_eq, DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE
    (pkMsg0 withOpk) (by cases withOpk <;> decide)] at hp
  cases ht : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec (pkMsg0 withOpk).inner with
  | error _ => rw [ht] at hp; cases hp
  | ok inner => rw [ht] at hp; exact ⟨inner, (Option.some.inj hp).symm⟩

private theorem p0Fields_preKeyId (w : Bool) : (p0Fields w).preKeyId = (pkMsg0 w).opkId := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_signedPreKeyId (w : Bool) : (p0Fields w).signedPreKeyId = (pkMsg0 w).spkId := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_kyberPreKeyId (w : Bool) : (p0Fields w).kyberPreKeyId = some (pkMsg0 w).kpkId := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_kyberCiphertext (w : Bool) :
    (p0Fields w).kyberCiphertext = some (CryptoVerification.E2E.kyberKey (pkMsg0 w).kyberCt) := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_baseKey (w : Bool) :
    (p0Fields w).baseKey = CryptoVerification.E2E.djbKey (pkMsg0 w).baseKey := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_identityKey (w : Bool) :
    (p0Fields w).identityKey = CryptoVerification.E2E.djbKey (pkMsg0 w).idPub := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]
private theorem p0Fields_message (w : Bool) : (p0Fields w).message = (pkMsg0 w).inner := by
  obtain ⟨_, h⟩ := p0Fields_eq w; rw [h]

theorem honestPreKeyRep_mem_prefix2 (withOpk : Bool) : honestPreKeyRep withOpk ∈
      preKeyRepresentationsOn myInterp (mkRecords withOpk) (mySem withOpk)
        (ghostOf withOpk) (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (wire0 withOpk) := by
  cases withOpk
  · obtain ⟨_, _, _, _, _, _, _, _, _, h18, h19, h20, h67, h69, h70, h78, h79, _⟩ := hs_gamma_false_eq
    refine preKeyRep_of_tableBool (congrArg (gamma myInterp · (ghostOf false)) (mySem_eq_comp false))
      (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) (mkRecords_eq_comp false))
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 25) t6_getMessageSentAt_25)
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 26) t6_getMessageSentAt_26)
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 37) t6_getMessageSentAt_37)
      (parse_encMsg stA0 coins0 key0 m0)
      (by unfold preKeyHdrBool
          simp only [mkRecords_eq_comp, parsePreKeyWire_wire0, pubBytes_sec0_eq,
            p0Fields_preKeyId, p0Fields_signedPreKeyId, p0Fields_kyberPreKeyId, p0Fields_identityKey]
          decide +kernel)
      (by unfold preKeyRepTableBool honestPreKeyRep
          simp only [parsePreKeyWire_wire0, Bool.false_eq_true, ↓reduceIte,
            p0Fields_baseKey, p0Fields_kyberCiphertext, p0Fields_message]
          rw [h18, h19, h79, h70, h78, h67, h20, h69]
          have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded (encSig stA0 coins0 key0 m0).mac = false :=
            spqrHeaded_trunc8 _
          rw [hsp]; decide +kernel)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h20, h21, h22, h71, h73, h74, h82, h83, _⟩ := hs_gamma_true_eq
    refine preKeyRep_of_tableBool (congrArg (gamma myInterp · (ghostOf true)) (mySem_eq_comp true))
      (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) (mkRecords_eq_comp true))
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 29) t6Opk_getMessageSentAt_29)
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 30) t6Opk_getMessageSentAt_30)
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 41) t6Opk_getMessageSentAt_41)
      (parse_encMsg stA0Opk coins0Opk key0Opk m0Opk)
      (by unfold preKeyHdrBool
          simp only [mkRecords_eq_comp, parsePreKeyWire_wire0, pubBytes_sec0_eq,
            p0Fields_preKeyId, p0Fields_signedPreKeyId, p0Fields_kyberPreKeyId, p0Fields_identityKey]
          decide +kernel)
      (by unfold preKeyRepTableBool honestPreKeyRep
          simp only [parsePreKeyWire_wire0, ↓reduceIte,
            p0Fields_baseKey, p0Fields_kyberCiphertext, p0Fields_message]
          rw [h20, h21, h83, h74, h82, h71, h22, h73]
          have hsp : DY.Libsignal.Composed.Refinement.spqrHeaded (encSig stA0Opk coins0Opk key0Opk m0Opk).mac = false :=
            spqrHeaded_trunc8 _
          rw [hsp]; decide +kernel)

private def initRngPieces (withOpk : Bool) : List HwBytes :=
  [freshBytes (tsEk withOpk) 32] ++ List.replicate 32 (List.replicate 4 (entByte withOpk)) ++
    [freshBytes (tsDhsA withOpk) 32]

private def kbs1 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  (.recv, bundleBlob (publicBundleOf (bE_cli withOpk))) :: (initRngPieces withOpk).map (.rng, ·)

private def kbs2 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  [(.pt, pt0), (.rng, cSend0.take 32), (.send, wire0 withOpk)]

private def kbs3 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  [(.recv, wire0 withOpk), (.rng, rcBytes withOpk), (.accept, pt0)]

private def kbsAll (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  (kbs1 withOpk ++ kbs2 withOpk) ++ kbs3 withOpk

private abbrev HsBMatch (withOpk : Bool) (kb : VisEventKind × HwBytes) (v : VisEntry) : Prop :=
  BytesMatchEntry myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk) kb.1 kb.2 v
    (if kb.1 == .send then some (initIdsOf (mkRecords withOpk)) else none)

private theorem bytesMatch_handshake (withOpk : Bool) :
    List.Forall₂ (HsBMatch withOpk) (kbsAll withOpk) (visOfComp withOpk) := by
  unfold HsBMatch; rw [mySem_eq_comp, mkRecords_eq_comp]
  refine forall₂_bytesMatchEntry_of_bool rfl ?_
  cases withOpk
  · obtain ⟨h1, h6, h8, h12, h13, h14, h15, h16, h17, h18, h19, _, _, _, _, _, h79, h80⟩ := hs_gamma_false_eq
    dsimp only [visOfComp, visPrefix2Comp]
    rw [vis1Comp_false_eq, vis2Comp_false_eq, vis3Comp_false_eq]
    simp only [forall₂BytesMatchAtBool, kbsAll, kbs1, kbs2, kbs3, initRngPieces,
      aliceDraws, kyberCoinEntries, rngEntry, List.range, List.range.loop,
      List.replicate, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.take, List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil,
      Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers.bytesMatchEntryGamma,
      Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers.bundleSignedKeysMatchGamma,
      parsePreKeyWire_wire0, pubBytes_sec0_eq,
      p0Fields_preKeyId, p0Fields_signedPreKeyId, p0Fields_kyberPreKeyId,
      p0Fields_kyberCiphertext, p0Fields_baseKey, p0Fields_identityKey, p0Fields_message,
      h1, h6, h8, h12, h13, h14, h15, h16, h17, h18, h19, h79, h80, beq_self_eq_true]
    decide +kernel
  · obtain ⟨h1, h6, h8, h12, h14, h15, h16, h17, h18, h19, h20, h21, _, _, _, _, _, h83, h84⟩ := hs_gamma_true_eq
    dsimp only [visOfComp, visPrefix2Comp]
    rw [vis1Comp_true_eq, vis2Comp_true_eq, vis3Comp_true_eq]
    simp only [forall₂BytesMatchAtBool, kbsAll, kbs1, kbs2, kbs3, initRngPieces,
      aliceDraws, kyberCoinEntries, rngEntry, List.range, List.range.loop,
      List.replicate, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.take, List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil,
      Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers.bytesMatchEntryGamma,
      Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers.bundleSignedKeysMatchGamma,
      parsePreKeyWire_wire0, pubBytes_sec0_eq,
      p0Fields_preKeyId, p0Fields_signedPreKeyId, p0Fields_kyberPreKeyId,
      p0Fields_kyberCiphertext, p0Fields_baseKey, p0Fields_identityKey, p0Fields_message,
      h1, h6, h8, h12, h14, h15, h16, h17, h18, h19, h20, h21, h83, h84, beq_self_eq_true]
    decide +kernel

/-! ## `RunMatches` and `Explains` Proofs -/

private theorem bytesMatch_steps (withOpk : Bool) :
    List.Forall₂ (HsBMatch withOpk) (kbs1 withOpk) (vis1Comp withOpk) ∧
    List.Forall₂ (HsBMatch withOpk) (kbs2 withOpk) (vis2Comp withOpk) ∧
    List.Forall₂ (HsBMatch withOpk) (kbs3 withOpk) (vis3Comp withOpk) := by
  have hlen12 : (kbs1 withOpk ++ kbs2 withOpk).length = (visPrefix2Comp withOpk).length := by
    cases withOpk <;> dsimp only [visPrefix2Comp] <;>
      [rw [vis1Comp_false_eq, vis2Comp_false_eq]; rw [vis1Comp_true_eq, vis2Comp_true_eq]] <;> decide +kernel
  have hlen1 : (kbs1 withOpk).length = (vis1Comp withOpk).length := by
    cases withOpk <;> [rw [vis1Comp_false_eq]; rw [vis1Comp_true_eq]] <;> decide +kernel
  obtain ⟨hpre, h3⟩ := forall₂_split_append hlen12 (bytesMatch_handshake withOpk)
  obtain ⟨h1, h2⟩ := forall₂_split_append hlen1 hpre
  exact ⟨h1, h2, h3⟩

private theorem forall₂_cons_left {α β : Type} {R : α → β → Prop} {a : α} {as : List α} {bs : List β}
    (h : List.Forall₂ R (a :: as) bs) : ∃ b bs', bs = b :: bs' ∧ R a b ∧ List.Forall₂ R as bs' := by
  cases h with | cons hab hrs => exact ⟨_, _, rfl, hab, hrs⟩

private theorem forall₂_triple_left {α β : Type} {R : α → β → Prop} {a₁ a₂ a₃ : α} {bs : List β}
    (h : List.Forall₂ R [a₁, a₂, a₃] bs) : ∃ b₁ b₂ b₃, bs = [b₁, b₂, b₃] ∧ R a₁ b₁ ∧ R a₂ b₂ ∧ R a₃ b₃ := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩; exact ⟨_, _, _, rfl, h1, h2, h3⟩

private theorem runMatches_ev0 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (setupTrace (mkRecords withOpk)) (m0Of withOpk) (ev0 withOpk) (vis1Comp withOpk) := by
  have hbm1 := (bytesMatch_steps withOpk).1; unfold kbs1 at hbm1
  obtain ⟨inp0, drs0, hvis1, hinp0, hdrs0⟩ := forall₂_cons_left hbm1
  have hlay : inp0.layout = .bundle := by
    have hb : (vis1Comp withOpk).head?.map (·.layout) = some .bundle := by
      cases withOpk <;> [rw [vis1Comp_false_eq]; rw [vis1Comp_true_eq]] <;> rfl
    rw [hvis1] at hb; injection hb
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> rfl,
    by cases withOpk <;> [exact setupTrace_false_eq ▸ m0_ok_false; exact setupTrace_true_eq ▸ m0_ok_true], ⟨[], rfl⟩,
    by cases withOpk <;> [rw [setupTrace_false_eq, vis_m0_false]; rw [setupTrace_true_eq, vis_m0_true]] <;> rfl,
    inp0, drs0, [], by simp [hvis1],
    by rw [show inputKind (ev0 withOpk) = .recv by cases withOpk <;> rfl,
        show (ev0 withOpk).input = _ from call0_runInput withOpk]; exact hinp0,
    ⟨initRngPieces withOpk, by cases withOpk <;> decide,
      ⟨[], by rw [List.append_nil, show (initRngPieces withOpk).flatten = tapeInitBytes withOpk by cases withOpk <;> decide]; rfl⟩,
      (List.forall₂_map_left_iff (R := HsBMatch withOpk) (f := (VisEventKind.rng, ·))).mp hdrs0⟩,
    rfl, by unfold ReadsFaithfully; rw [hlay]; trivial, fun _ _ => trivial⟩

private theorem ev1_vis (withOpk : Bool) : vis2Comp withOpk =
    stepView (m1Of withOpk) ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) (runWrapped (ev1 withOpk)) := by
  have hw : runWrapped (ev1 withOpk) = true := by dsimp only [ev1, runEventOf, call1, runWrapped]; rw [wire0_eq]; rfl
  rw [hw]; cases withOpk
  · rw [setupTrace_false_eq, m0_next_false, vis_m1_false]; rfl
  · rw [setupTrace_true_eq, m0_next_true, vis_m1_true]; rfl

private theorem ev1_ok (withOpk : Bool) : (m1Of withOpk).ok ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) = true := by
  cases withOpk
  · rw [setupTrace_false_eq, m0_next_false]; exact m1_ok_false
  · rw [setupTrace_true_eq, m0_next_true]; exact m1_ok_true

private theorem ev1_head_layout (withOpk : Bool) : (vis2Comp withOpk).head?.map (·.layout) = some .single := by
  cases withOpk <;> [rw [vis2Comp_false_eq]; rw [vis2Comp_true_eq]] <;> rfl

private theorem runMatches_ev1 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) (m1Of withOpk) (ev1 withOpk) (vis2Comp withOpk)
      (some (initIdsOf (mkRecords withOpk))) := by
  have hbm2 := (bytesMatch_steps withOpk).2.1; unfold kbs2 at hbm2
  obtain ⟨inp1, dr1, out1, hvis2, hinp1, hdr1, hout1⟩ := forall₂_triple_left hbm2
  have hlay : inp1.layout = .single := by
    have hb := ev1_head_layout withOpk; rw [hvis2] at hb; injection hb
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> trivial,
    ev1_ok withOpk, ⟨wire0 withOpk, rfl⟩, ev1_vis withOpk,
    inp1, [dr1], [out1], hvis2, hinp1,
    ⟨[cSend0.take 32], by decide, ⟨cSend0.drop 32, by cases withOpk <;> decide⟩, .cons hdr1 .nil⟩,
    ⟨out1, rfl, hout1⟩, by unfold ReadsFaithfully; rw [hlay]; trivial, by cases withOpk <;> exact fun _ _ => trivial⟩

private theorem runMatches_ev2 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (m2Of withOpk) (ev2 withOpk) (vis3Comp withOpk)
      (some (initIdsOf (mkRecords withOpk))) := by
  have hbm3 := (bytesMatch_steps withOpk).2.2; unfold kbs3 at hbm3
  obtain ⟨inp2, dr2, out2, hvis3, hinp2, hdr2, hout2⟩ := forall₂_triple_left hbm3
  have hrf : ReadsFaithfully myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) inp2 (ev2 withOpk).input := by
    cases withOpk
    · have hh : (vis3Comp false).head? = some ⟨.recv, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeyRecv, none⟩ := by
        rw [vis3Comp_false_eq]; rfl
      rw [hvis3] at hh; injection hh with heq; rw [heq]; exact honestPreKeyRep_mem_prefix2 false
    · have hh : (vis3Comp true).head? = some ⟨.recv, [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk, dhPk opkB], .preKeyRecv, none⟩ := by
        rw [vis3Comp_true_eq]; rfl
      rw [hvis3] at hh; injection hh with heq; rw [heq]; exact honestPreKeyRep_mem_prefix2 true
  have hpf : PathFaithfulAt myInterp (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (m2Of withOpk) (ev2 withOpk).input := fun _ _ => by
    have hnil : bobDoneBaseKeys (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) = [] := by
      cases withOpk
      · rw [runTrace_msPrefix2_false]; exact bobDoneBaseKeys_t6
      · rw [runTrace_msPrefix2_true]; exact bobDoneBaseKeys_t6Opk
    cases withOpk <;> (simp only [m2Of, Bool.false_eq_true, ↓reduceIte, hnil]; rintro ⟨_, h, _⟩; cases h)
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> rfl,
    by cases withOpk <;> [exact runTrace_msPrefix2_false ▸ m2_ok_false; exact runTrace_msPrefix2_true ▸ m2_ok_true],
    ⟨pt0, rfl⟩,
    by cases withOpk <;> [rw [runTrace_msPrefix2_false, vis_m2_false]; rw [runTrace_msPrefix2_true, vis_m2_true]] <;> rfl,
    inp2, [dr2], [out2], hvis3, hinp2,
    ⟨[rcBytes withOpk], by cases withOpk <;> decide, ⟨[], by simp [ev2, runEventOf, call2]⟩, .cons hdr2 .nil⟩,
    ⟨out2, rfl, hout2⟩, hrf, hpf⟩

private theorem nextBundleIds_ev0 (withOpk : Bool) :
    nextBundleIds none (ev0 withOpk) = some (initIdsOf (mkRecords withOpk)) := by
  have ⟨peer, spk, hcmd⟩ : ∃ peer spk, (ev0 withOpk).cmd = .init peer spk := by cases withOpk <;> exact ⟨_, _, rfl⟩
  simp only [nextBundleIds, hcmd, mkRecords_eq_comp, initIdsOf]
  cases withOpk <;> decide +kernel

private theorem matchesEvents_prefix2 (withOpk : Bool) {ss evs vs}
    (htail : MatchesEventsAt myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (some (initIdsOf (mkRecords withOpk)))
      ((m1Of withOpk).next ((m0Of withOpk).next (setupTrace (mkRecords withOpk)))) ss evs vs) :
    MatchesEvents myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (setupTrace (mkRecords withOpk)) (msPrefix2 withOpk ++ ss)
      ([.run (ev0 withOpk), .run (ev1 withOpk)] ++ evs) (visPrefix2Comp withOpk ++ vs) := by
  have h1 := matchesEvents_run1 (runMatches_ev1 withOpk) (by cases withOpk <;> exact htail)
  rw [← nextBundleIds_ev0 withOpk] at h1
  simpa only [msPrefix2, visPrefix2Comp, List.cons_append, List.nil_append, List.append_assoc] using
    matchesEvents_run1 (runMatches_ev0 withOpk) h1

theorem explains_prefix2 (withOpk : Bool) : Explains myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (msPrefix2 withOpk) (visPrefix2Comp withOpk) [.run (ev0 withOpk), .run (ev1 withOpk)] :=
  ⟨ghostOf_compat withOpk, ghostWF_msPrefix2 withOpk, modelRunWF_msPrefix2 withOpk, by
    simpa only [List.append_nil] using
      matchesEvents_prefix2 withOpk (MatchesEventsAt.nil (ss := []) (fun _ h => nomatch h))⟩

theorem explains_handshake (withOpk : Bool) : Explains myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (msOf withOpk) (visOfComp withOpk) (evsOf withOpk) :=
  ⟨ghostOf_compat withOpk, ghostWF_msOf withOpk, modelRunWF_msOf withOpk, by
    have h2 := matchesEvents_run1 (runMatches_ev2 withOpk)
      (MatchesEventsAt.nil (ss := []) (initIds := nextBundleIds (some (initIdsOf (mkRecords withOpk))) (ev2 withOpk))
        (fun _ h => nomatch h))
    rw [List.append_nil] at h2
    exact matchesEvents_prefix2 withOpk h2⟩

private theorem not_readCollisionCli_prefix2 (withOpk : Bool) :
    ¬ ReadCollisionCli myInterp (mkRecords withOpk) (mySem withOpk)
        (ghostOf withOpk) (msPrefix2 withOpk) [.run (ev0 withOpk), .run (ev1 withOpk)] := by
  rintro ⟨_, _, _, _, _, m, _, _, _, hss, _, _, _, hcol⟩
  have hm : m ∈ msPrefix2 withOpk := hss ▸ by simp
  simp only [msPrefix2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> cases withOpk <;> exact hcol

theorem not_collisionAfterExplainedPrefix_handshake (withOpk : Bool) :
    ¬ CollisionAfterExplainedPrefix myInterp (mkRecords withOpk) (mySem withOpk) (evsOf withOpk) :=
  not_collisionAfterExplainedPrefix_of_from <|
    not_collision_step_irrelevant (by cases withOpk <;> rfl) <|
    not_collision_step_run (fun _ _ _ hExp =>
      not_nextEventCollides_pt (by cases withOpk <;> rfl) (by cases withOpk <;> decide)
        (by cases withOpk <;> decide) (by cases withOpk <;> decide) hExp) <|
    not_collision_step_run (fun _ _ _ hOuterExp =>
      not_nextEventCollides_accepted_prekey_no_recv (peer := peerOf (mkRecords withOpk) "bob")
        (body := (pkMsg0 withOpk).bytes) (p := p0Fields withOpk) rfl (wire0_eq withOpk) hOuterExp
        (by cases withOpk <;> rfl) (wire0_eq withOpk ▸ parsePreKeyWire_wire0 withOpk) (explains_prefix2 withOpk)
        (not_readCollisionCli_prefix2 withOpk) (wire0_eq withOpk ▸ honestPreKeyRep_mem_prefix2 withOpk)
        (by cases withOpk <;> [exact not_bobStartCollides_false; exact not_bobStartCollides_true]))
    not_collision_nil

private theorem evsOf_exit_zero (withOpk : Bool) :
    ∀ ev : RunEvent, .run ev ∈ evsOf withOpk → ∃ out, ev.exit = some (0, out) := by
  intro ev h; simp only [evsOf, List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem cliReachable_handshake (withOpk : Bool) {tr : DY.ExecTrace}
    (htr : runTrace (mkRecords withOpk) (msOf withOpk) = tr) :
    CliTraceReachableProof tr :=
  ⟨myInterp, myHooks, mkRecords withOpk, mySem withOpk, evsOf withOpk, ghostOf withOpk,
    msOf withOpk, visOfComp withOpk, cliTraces_handshake withOpk, evsOf_exit_zero withOpk,
    explains_handshake withOpk, htr, myInterp_total, myInterp_contracts, myHooks_agree,
    mkRecords_wf withOpk, invertsGuarded_of_noInverts rfl,
    by unfold DY.Libsignal.Composed.Refinement.Cli.CoinsFresh
         DY.Libsignal.Composed.Refinement.Cli.setupDHSecrets DY.Libsignal.Composed.Refinement.secretBytes
       rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq _ (mkRecords_wf withOpk).1]
       cases withOpk <;> decide +kernel,
    not_collisionAfterExplainedPrefix_handshake withOpk⟩

theorem cliReachable_honestHandshakeWithoutOpkTrace : CliTraceReachableProof honestHandshakeWithoutOpkTrace :=
  cliReachable_handshake false runTrace_msOf_false

theorem cliReachable_honestHandshakeWithOpkTrace : CliTraceReachableProof honestHandshakeWithOpkTrace :=
  cliReachable_handshake true runTrace_msOf_true

end Symbolic.Proofs.Tests.CliNonvacuity.Handshake
