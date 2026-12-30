/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.Comparse.Basic
import DyLeanLemmas.Comparse.Formats.Basic
import DyLeanLemmas.Comparse.Formats.Derived
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake

/-!
# Bob Session-Start Non-Collision for `withoutOpk`

Discharges `¬ BobSessionStartCollidesOrImplicitRejectsOn` for the `withOpk = false` PQXDH + Triple
Ratchet handshake trace via certified table checkers and `decide +kernel`, and provides shared
symbolic tag, serialization, and trace-reduction helpers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

open DY.Libsignal.Composed.Refinement (ProtocolSetup assumedInjective ofByteArray randTerm)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (RecvChain TREvent spqrA2B)
open DY.PersistentLocalState (LocalState storeLocalState)
open Symbolic.Swarm.CREF
  (b1_setupTrace_eq b1_setupRandomsAt_eq b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_setupTr5
   b1_NetE b1_RndE b1_EvE b1_StE)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_append_of_lt)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open _root_.Comparse (concatPrefixes)
open _root_.Comparse.NonExtensibleMessageFormat (bool slowNat slowBytes slowString uint32)
open _root_.Comparse.ExtensibleMessageFormat (list)
open DY.Literal (literalToBytes)
open DY.Concat (concat)
open DY.DiffieHellman (dhPk)
open DY.KdfExtract (kdfExtract)
open DY.SymEnc (symEnc)
open DY.Trunc (trunc8)
open DY.PQKem (kemPk kemEncap kemRejKey)
open DY.Signature (vk sign)
open DY.Spqr (spqrInit spqrChainKey spqrSend spqrRecv)
open DY.TrWire (trWireMsg)
open DY.Libsignal.TripleRatchet (TRState parseTrSignalMsg computeMac spqrB2A)
open DY.Libsignal.Composed.Refinement
  (setupPublic setupSecret setupSent setupRandoms storedStates storedSecrets bobTrials trialTerms
   runTrace honestSaltsOf BobSessionStartCollidesOrImplicitRejectsOn
   prefixTerms principalTerms plaintextTerms newIndices newRandoms lastSent exposures)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB keys1 dhsA o1 stA0 stA1 coins0 key0 m0 t4 t5 t6 t4_length t5_length recv8)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (encSig encMsg parse_encMsg aliceTr aliceTrOpt encTr NetE RndE StP StT EvP EvT EvC)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp mkRecords mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (Trie emptyTrie trieBucket trieInsert trieToList foldl_memoTrie_mem
   forceTrieOnce forceTrieOnce_eq withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (stateAnchorPair trStateProxyRoots serialize_localTR_memo suffix_drop_eq firstTwoBytesKey)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (noMemoEntryPairCollides noMemoCollisionBool noMacForgeryBool noUnknownSeedMacGuessBool
   noTruncatedMacSeedCollisionBool noBobStartCollisionBool
   not_bobSessionStartCollidesOrImplicitRejectsOn_check)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (msPrefix2 mySem_eq_comp ghostOf visPrefix2Comp vis1Comp vis2Comp visStep visEncStep
   setupTrace_false_eq runTrace_msPrefix2_false aliceVis_kind_of_mem exposures_kind_eq_leak)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
  (p0Fields honestPreKeyRep p0_pkId_false p0_spqrIdx_false honestSalts_msPrefix2_false
   bobCtxOf bobTrialTermsOf bobTrials_honest_or_nil bobTrialTermsOf_eq storedSecretsBase)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tVar
   tKemPk tKemEnc tKemSS tVk tSig
   tSInit tSSendSt tSSendK tSSendM tSRecvSt tSRecvK tSChain tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (BinTree NodeSkel CertNode CertTable MemoRec IdTreeSound SeenSound
   btGet btToList btGet_mem btMapTerm btMapSkelTerm btMapTerm_eq_imp
   skelTerm lookupTerm lookupBytes collectFromId seenSound_empty collectFromId_sound)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
  (b00 b01 b02 b03 b05 b08 bU32_0 bU32_1 bZ32 bFF32 bAlice bBob bPqxdhInfo bRatchetInfo bMsgKeysInfo)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07 (dh_10_0 dh_5_22 dh_10_22 dh_10_24)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake
  (hsFalseTable hsFalse_idTree hsFalse_wire hsFalse_sound)

/-! ## Private Trace-Filter Helpers -/

private theorem filterMap_congr_aux {α β : Type} :
    ∀ (l : List α) (f₁ f₂ : α → Option β), (∀ i ∈ l, f₁ i = f₂ i) → l.filterMap f₁ = l.filterMap f₂
  | [], _, _, _ => rfl
  | x :: xs, f₁, f₂, h => by
    simp only [List.filterMap_cons, h x (.head _), filterMap_congr_aux xs f₁ f₂ fun i hi => h i (.tail _ hi)]

private theorem filterMap_range_append {T E α : Type} [DY.ExecTraceTypes.Has T] [DY.ExecTraceTypes.Has E]
    (f : Nat → T → α) (tr : DY.ExecTrace) (e : E) :
    (List.range (tr.append e).length).filterMap (fun i => ((tr.append e).at? i : Option T).map (f i)) =
      (List.range tr.length).filterMap (fun i => (tr.at? i : Option T).map (f i)) ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option T).map
          (f tr.length)).toList := by
  rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2, List.range_succ, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, ← DY.Trace.append_eq_1]
  congr 1
  · refine filterMap_congr_aux _ _ _ fun i hi => ?_
    rw [at?_append_of_lt tr e (List.mem_range.mp hi)]
  · simp only [DY.Trace.at?, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.lt_succ_self,
      ↓reduceDIte, DY.Trace.at_eq_2]
    cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option T) <;> rfl

private theorem filterMap_newIndices_append {T E α : Type} [DY.ExecTraceTypes.Has T] [DY.ExecTraceTypes.Has E]
    (f : Nat → T → α) (tr0 tr : DY.ExecTrace) (e : E) (hle : tr0.length ≤ tr.length) :
    (newIndices tr0 (tr.append e)).filterMap (fun i => ((tr.append e).at? i : Option T).map (f i)) =
      (newIndices tr0 tr).filterMap (fun i => (tr.at? i : Option T).map (f i)) ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option T).map
          (f tr.length)).toList := by
  unfold newIndices
  rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2, ← DY.Trace.append_eq_1,
    show tr.length + 1 - tr0.length = (tr.length - tr0.length) + 1 by omega,
    List.range'_concat, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    show tr0.length + 1 * (tr.length - tr0.length) = tr.length by omega]
  congr 1
  · refine filterMap_congr_aux _ _ _ fun i hi => ?_
    have hlt : i < tr.length := by have := List.mem_range'_1.mp hi; omega
    rw [at?_append_of_lt tr e hlt]
  · simp only [DY.Trace.at?, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.lt_succ_self,
      ↓reduceDIte, DY.Trace.at_eq_2]
    cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) : Option T) <;> rfl

private theorem setupSent_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupSent r =
      [dhPk (randTerm 0 32), vk (randTerm 0 32), dhPk (randTerm 5 32), vk (randTerm 5 32),
       dhPk (randTerm 10 32),
       sign (randTerm 5 32) (randTerm 11 64) (DY.Libsignal.PQXDH.encodeEC (dhPk (randTerm 10 32))),
       kemPk (randTerm 16 64),
       sign (randTerm 5 32) (randTerm 17 64) (DY.Libsignal.PQXDH.encodeKEM (kemPk (randTerm 16 64)))] ++
        (if r.withOpk then [dhPk (randTerm 22 32)] else []) := by
  let netList (tr : DY.ExecTrace) : List DY.Bytes :=
    (newIndices DY.Trace.nil tr).filterMap fun i => (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg)
  have hgm : ∀ (tr : DY.ExecTrace) i,
      tr.getMessageSentAt i = (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg) := fun tr i => by
    rw [DY.Trace.getMessageSentAt_eq_1]; cases (tr.at? i : Option DY.Network.ExecEntryT) <;> rfl
  have hnil : netList DY.Trace.nil = [] := by simp [netList, newIndices, DY.Trace.length_eq_1]
  have h0le : ∀ tr : DY.ExecTrace, (DY.Trace.nil : DY.ExecTrace).length ≤ tr.length :=
    fun _ => by rw [DY.Trace.length_eq_1]; exact Nat.zero_le _
  have hnet : ∀ tr m, netList (tr.append (b1_NetE m)) = netList tr ++ [m] := fun tr m =>
    filterMap_newIndices_append (T := DY.Network.ExecEntryT) (fun _ x => x.msg) DY.Trace.nil tr (b1_NetE m) (h0le tr)
  have hrnd : ∀ tr n, netList (tr.append (b1_RndE n)) = netList tr := fun tr n =>
    (filterMap_newIndices_append (T := DY.Network.ExecEntryT) (fun _ x => x.msg) DY.Trace.nil tr (b1_RndE n) (h0le tr)).trans (List.append_nil _)
  have hev : ∀ tr ev, netList (tr.append (b1_EvE ev)) = netList tr := fun tr ev =>
    (filterMap_newIndices_append (T := DY.Network.ExecEntryT) (fun _ x => x.msg) DY.Trace.nil tr (b1_EvE ev) (h0le tr)).trans (List.append_nil _)
  have hst : ∀ tr me s, netList (tr.append (b1_StE me s)) = netList tr := fun tr me s =>
    (filterMap_newIndices_append (T := DY.Network.ExecEntryT) (fun _ x => x.msg) DY.Trace.nil tr (b1_StE me s) (h0le tr)).trans (List.append_nil _)
  rw [setupSent, b1_setupTrace_eq r hNe]
  simp only [hgm]
  change netList _ = _
  cases r.withOpk <;>
    simp only [Bool.false_eq_true, ↓reduceIte, b1_setupTr5, b1_setupTr4, b1_setupTr3, b1_setupTr2, b1_setupTr1,
      hnet, hrnd, hev, hst, hnil, List.nil_append, List.cons_append, List.append_nil]

private theorem setupRandoms_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupRandoms r =
      (if r.withOpk then
        [randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 11 64, randTerm 16 64, randTerm 17 64, randTerm 22 32]
      else
        [randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 11 64, randTerm 16 64, randTerm 17 64]) := by
  have hmap : setupRandoms r =
      (DY.Libsignal.Composed.Refinement.setupRandomsAt r).map fun p => randTerm p.1 p.2 := by
    unfold setupRandoms newRandoms DY.Libsignal.Composed.Refinement.setupRandomsAt
    rw [List.map_filterMap, List.map_filterMap]
    refine filterMap_congr_aux _ _ _ fun i _ => ?_
    cases ((DY.Libsignal.Composed.Refinement.setupTrace r).at? i : Option DY.Random.ExecEntryT) <;> rfl
  rw [hmap, b1_setupRandomsAt_eq r hNe]
  cases r.withOpk <;> rfl

private theorem bobTrials_false_or_nil (tr : DY.ExecTrace) :
    bobTrials (mkRecords false) tr (p0Fields false) (honestPreKeyRep false) (encSig stA0 coins0 key0 m0) = [] ∨
    bobTrials (mkRecords false) tr (p0Fields false) (honestPreKeyRep false)
      (encSig stA0 coins0 key0 m0) = [bobCtxOf keys1 stA0 key0] := by
  have hNe : (mkRecords false).alice ≠ (mkRecords false).bob := by show "alice" ≠ "bob"; decide
  exact bobTrials_honest_or_nil (dhsA := dhsA) (ekTs := 22) (entTs := 23) (opk := none) p0_spqrIdx_false
    (by rw [setupPublic, setupSent_eq _ hNe]; rfl)
    (by rw [setupPublic, setupSent_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [p0_pkId_false])
    (by simp [honestPreKeyRep, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4_length]; rfl)
    (by simp [honestPreKeyRep, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4_length]; rfl)
    (by simp [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement, t4_length]; rfl)
    rfl rfl rfl rfl recv8

/-! ## Private Pure-`Nat` Table-ID Collision Checker -/

private def skelAssumedInjective : NodeSkel → Bool
  | .rnd _ sz => sz != 0
  | .dhPk _ | .dh _ _ | .kdf _ _ | .sym _ _ _ | .tr8 _ | .kemEnc _ _ | .kemSS _ _ => true
  | _ => false

private theorem skelAssumedInjective_eq (tOf : Nat → DY.Bytes) (sk : NodeSkel) :
    assumedInjective (skelTerm tOf sk) = skelAssumedInjective sk := by
  cases sk <;> simp only [skelTerm, skelAssumedInjective, assumedInjective,
    tRnd, tLit, tCat, tDhPk, tDh, tKdf, tSym, tTr8, tVar,
    tKemPk, tKemEnc, tKemSS, tVk, tSig,
    tSInit, tSSendSt, tSSendK, tSSendM, tSRecvSt, tSRecvK, tSChain, tTrW,
    DY.Libsignal.Composed.Refinement.litOf,
    DY.Random.Random.pack, DY.Literal.Literal.SubF.pack, DY.Concat.Concat.SubF.pack,
    DY.DiffieHellman.DhPk.SubF.pack, DY.DiffieHellman.Dh.SubF.pack,
    DY.KdfExtract.KdfExtract.SubF.pack, DY.SymEnc.Enc.SubF.pack,
    DY.Trunc.Trunc8.SubF.pack, DY.X25519.Variant.SubF.pack,
    DY.PQKem.Pk.SubF.pack, DY.PQKem.Encap.SubF.pack, DY.PQKem.SharedSecret.SubF.pack,
    DY.Signature.Vk.SubF.pack, DY.Signature.Sign.SubF.pack,
    DY.Spqr.InitState.SubF.pack, DY.Spqr.SendState.SubF.pack,
    DY.Spqr.SendKey.SubF.pack, DY.Spqr.SendMsg.SubF.pack,
    DY.Spqr.RecvState.SubF.pack, DY.Spqr.RecvKey.SubF.pack,
    DY.Spqr.ChainKey.SubF.pack, DY.TrWire.TrWireMsg.SubF.pack,
    DY.BytesView.view_pack, DY.Bytes.view?_pack_cross] <;>
    first | rfl | (change (_ || false || false || false || false || false || false || false) = _; simp)

private def collectFromIds (ct : CertTable) :
    List Nat → Trie Nat × List MemoRec → Option (Trie Nat × List MemoRec)
  | [], st => some st
  | id :: rest, st =>
    let st' := collectFromId ct.depth ct.idTree 128 st id
    if (trieBucket st'.1 id).any (Nat.beq id) then collectFromIds ct rest st' else none

private theorem collectFromIds_sound {i : CryptoProofLib.Refinement.ExternInterpretation}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost} {ct : CertTable}
    (hfull : IdTreeSound i S g ct.depth ct.idTree) :
    ∀ {ids : List Nat} {st st' : Trie Nat × List MemoRec},
      SeenSound i S g ct.depth ct.idTree st.1 st.2 →
      collectFromIds ct ids st = some st' →
      SeenSound i S g ct.depth ct.idTree st'.1 st'.2 ∧ (∀ r ∈ st.2, r ∈ st'.2) ∧
      (∀ id ∈ ids, ∀ m ∈ (DY.Libsignal.Composed.Refinement.gamma' i S g (lookupTerm ct.depth ct.idTree id)).memo,
        ∃ r ∈ st'.2, (r.term, (DY.Libsignal.Composed.Refinement.gamma' i S g r.term).shape, r.bytes) = m)
  | [], _, _, hst, hres => by cases hres; exact ⟨hst, fun _ => id, fun _ h => nomatch h⟩
  | id :: rest, st, st', hst, hres => by
    dsimp only [collectFromIds] at hres
    set st1 := collectFromId ct.depth ct.idTree 128 st id
    split at hres; swap; · cases hres
    next hin =>
    obtain ⟨hs1, _, hrm1⟩ := collectFromId_sound hfull 128 st id hst
    obtain ⟨hs2, hrm2, hall2⟩ := collectFromIds_sound hfull hs1 hres
    refine ⟨hs2, fun r hr => hrm2 r (hrm1 r hr), fun id0 hid0 m hm => ?_⟩
    rcases List.mem_cons.mp hid0 with rfl | hid0'
    · obtain ⟨_, hbuck, heq⟩ := List.any_eq_true.mp hin
      have hmem : id0 ∈ trieToList st1.1 :=
        Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket_mem_toList st1.1 id0
          (Nat.beq_eq.mp heq ▸ hbuck)
      obtain ⟨r, hr, hrm⟩ := hs1.2 id0 hmem m hm
      exact ⟨r, hrm2 r hr, hrm⟩
    · exact hall2 id0 hid0' m hm

private def idAssumedInjective (d : Nat) (full : BinTree CertNode) (id : Nat) : Bool :=
  match btGet d full id with
  | some n => skelAssumedInjective n.skel
  | none => true

private theorem idAssumedInjective_eq {d : Nat} {full : BinTree CertNode}
    (hwire : btMapTerm full = btMapSkelTerm d full full) {id : Nat} {t : DY.Bytes}
    (ht : lookupTerm d full id = t) (hget : (btGet d full id).isSome = true) :
    idAssumedInjective d full id = assumedInjective t := by
  unfold idAssumedInjective
  cases hg : btGet d full id with
  | none => rw [hg] at hget; cases hget
  | some n =>
    have hnt : n.term = skelTerm (lookupTerm d full) n.skel :=
      btMapTerm_eq_imp d full full hwire n (btGet_mem hg)
    have hlt : t = n.term := by simp [lookupTerm, hg] at ht; exact ht.symm
    rw [hlt, hnt, skelAssumedInjective_eq]

private def noMemoPairByIdBool (d : Nat) (full : BinTree CertNode) (ptsIds : List Nat)
    (r₁ r₂ : MemoRec) : Bool :=
  let hasPt := fun id : Nat => ptsIds.any (Nat.beq id)
  Nat.beq r₁.id r₂.id || !(r₁.bytes == r₂.bytes) ||
  (!(idAssumedInjective d full r₁.id) && !(idAssumedInjective d full r₂.id)) ||
  (hasPt r₁.id && (hasPt r₂.id || !(idAssumedInjective d full r₂.id))) ||
  (hasPt r₂.id && (hasPt r₁.id || !(idAssumedInjective d full r₁.id)))

private def noMemoCollisionIdsBool (ct : CertTable) (anchorIds : List (Nat × Nat))
    (ptsIds prefIds newIds : List Nat) : Bool :=
  match collectFromIds ct newIds (emptyTrie 9, []) with
  | none => false
  | some stNew =>
    match collectFromIds ct prefIds stNew with
    | none => false
    | some stAll =>
      withForcedList stNew.2 [] fun newMemos =>
      forceTrieOnce (stAll.2.foldl
        (fun mt r => trieInsert mt (firstTwoBytesKey r.bytes) r) (emptyTrie 8)) fun memoTrie =>
      let sfxs := anchorIds.map fun p => lookupBytes ct.depth ct.idTree p.1 ++ lookupBytes ct.depth ct.idTree p.2
      (newMemos.all fun r₁ =>
        (btGet ct.depth ct.idTree r₁.id).isSome &&
        (!idAssumedInjective ct.depth ct.idTree r₁.id || sfxs.all fun sfx =>
          !(decide (sfx.length ≤ r₁.bytes.length) &&
            (r₁.bytes.drop (r₁.bytes.length - sfx.length) == sfx)))) &&
      (stAll.2.all fun r => (btGet ct.depth ct.idTree r.id).isSome) &&
      (newMemos.all fun r₁ =>
        (trieBucket memoTrie (firstTwoBytesKey r₁.bytes)).all fun r₂ =>
          noMemoPairByIdBool ct.depth ct.idTree ptsIds r₁ r₂)

private theorem noMemoCollisionBool_of_idsBool
    {interp : CryptoProofLib.Refinement.ExternInterpretation} {r : ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost} {ct : CertTable}
    {tr : DY.ExecTrace} {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    {sts : List (LocalState TRState)} {sends secrets visPts newTerms : List DY.Bytes}
    {anchorIds : List (Nat × Nat)} {ptsIds prefIds newIds : List Nat}
    (hc : IdTreeSound interp S g ct.depth ct.idTree)
    (hwire : btMapTerm ct.idTree = btMapSkelTerm ct.depth ct.idTree ct.idTree)
    (hsts : storedStates r tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr = secrets)
    (hpts : plaintextTerms vis = visPts)
    (hptsIds : ∀ id ∈ ptsIds, lookupTerm ct.depth ct.idTree id ∈ visPts)
    (hancIds : ∀ ls ∈ sts, ∃ p ∈ anchorIds,
      (∃ na, btGet ct.depth ct.idTree p.1 = some na ∧ na.term = (stateAnchorPair ls).1) ∧
      (∃ ns, btGet ct.depth ct.idTree p.2 = some ns ∧ ns.term = (stateAnchorPair ls).2))
    (hprefIds : ∀ t ∈ sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts,
      ∃ id ∈ prefIds, lookupTerm ct.depth ct.idTree id = t)
    (hnewIds : ∀ t ∈ newTerms, ∃ id ∈ newIds, lookupTerm ct.depth ct.idTree id = t)
    (hb : noMemoCollisionIdsBool ct anchorIds ptsIds prefIds newIds = true) :
    noMemoCollisionBool interp r S g tr vis newTerms [] = true := by
  unfold noMemoCollisionIdsBool at hb; dsimp only at hb
  rcases hresNew : collectFromIds ct newIds (emptyTrie 9, []) with _ | stNew <;>
    rw [hresNew] at hb; · cases hb
  dsimp only at hb
  rcases hresAll : collectFromIds ct prefIds stNew with _ | stAll <;>
    rw [hresAll] at hb; · cases hb
  dsimp only at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append, forceTrieOnce_eq,
    Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨hAnchor, hallGet⟩, hallPairs⟩ := hb
  obtain ⟨hsNew, _, hinNew⟩ := collectFromIds_sound hc (seenSound_empty interp S g ct.depth ct.idTree 9) hresNew
  obtain ⟨hsAll, hsub, hinAll⟩ := collectFromIds_sound hc hsNew hresAll
  have hmem_pt : ∀ {rec : MemoRec}, rec ∈ stAll.2 → ptsIds.any (Nat.beq rec.id) = true →
      rec.term ∈ plaintextTerms vis ++ [] := by
    intro rec hrec hany
    obtain ⟨pid, hpid, heq⟩ := List.any_eq_true.mp hany
    have heq' : rec.id = pid := Nat.beq_eq.mp heq
    have hlt := (hsAll.1 rec hrec).1
    rw [heq'] at hlt
    rw [hpts, List.append_nil, ← hlt]
    exact hptsIds pid hpid
  have hpair : ∀ {r₁ r₂ : MemoRec}, r₁ ∈ stNew.2 → r₂ ∈ stAll.2 →
      noMemoEntryPairCollides (plaintextTerms vis ++ [])
        (r₁.term, (DY.Libsignal.Composed.Refinement.gamma' interp S g r₁.term).shape, r₁.bytes)
        (r₂.term, (DY.Libsignal.Composed.Refinement.gamma' interp S g r₂.term).shape, r₂.bytes) = true := by
    intro r₁ r₂ hr₁ hr₂
    by_cases hbytes : r₁.bytes = r₂.bytes
    · have hbuck : r₂ ∈ trieBucket
          (stAll.2.foldl (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
          (firstTwoBytesKey r₁.bytes) := by
        rw [hbytes]; exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) r₂ (.inl hr₂)
      have hp := List.all_eq_true.mp (List.all_eq_true.mp hallPairs r₁ hr₁) r₂ hbuck
      have hai₁ : idAssumedInjective ct.depth ct.idTree r₁.id = assumedInjective r₁.term :=
        idAssumedInjective_eq hwire (hsNew.1 r₁ hr₁).1 (List.all_eq_true.mp hallGet r₁ (hsub r₁ hr₁))
      have hai₂ : idAssumedInjective ct.depth ct.idTree r₂.id = assumedInjective r₂.term :=
        idAssumedInjective_eq hwire (hsAll.1 r₂ hr₂).1 (List.all_eq_true.mp hallGet r₂ hr₂)
      unfold noMemoPairByIdBool at hp; unfold noMemoEntryPairCollides
      rw [hai₁, hai₂] at hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hp ⊢
      rcases hp with ((((hid | h1) | h3) | ⟨h4, h5 | h5⟩) | ⟨h6, h7 | h7⟩)
      · exact .inl (.inl (.inl (.inr (by rw [← (hsNew.1 r₁ hr₁).1, ← (hsAll.1 r₂ hr₂).1, Nat.beq_eq.mp hid]))))
      · exact .inl (.inl (.inl (.inl h1)))
      · exact .inl (.inl (.inr h3))
      · exact .inl (.inr ⟨hmem_pt (hsub r₁ hr₁) h4, .inl (hmem_pt hr₂ h5)⟩)
      · exact .inl (.inr ⟨hmem_pt (hsub r₁ hr₁) h4, .inr h5⟩)
      · exact .inr ⟨hmem_pt hr₂ h6, .inl (hmem_pt (hsub r₁ hr₁) h7)⟩
      · exact .inr ⟨hmem_pt hr₂ h6, .inr h7⟩
    · unfold noMemoEntryPairCollides; simp [hbytes]
  unfold noMemoCollisionBool
  refine List.all_eq_true.mpr fun x₁ hx₁_raw => List.all_eq_true.mpr fun x₂ hx₂_raw => ?_
  obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
  obtain ⟨id₁, hid₁, rfl⟩ := hnewIds t₁ ht₁
  obtain ⟨r₁, hr₁, rfl⟩ := hinNew id₁ hid₁ x₁ hmx₁
  rcases List.mem_append.mp hx₂_raw with hx₂_pref | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
    dsimp only [prefixTerms, principalTerms] at ht₂; rw [hsts, hsends, hsec, hpts] at ht₂
    simp only [List.mem_append, List.mem_map] at ht₂
    rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
    · obtain ⟨id₂, hid₂, rfl⟩ := hprefIds t₂ (by simp [hsend])
      obtain ⟨r₂, hr₂, rfl⟩ := hinAll id₂ hid₂ x₂ hmx₂; exact hpair hr₁ hr₂
    · rcases serialize_localTR_memo interp S g ls hmx₂ with ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
      · obtain ⟨id₂, hid₂, rfl⟩ := hprefIds p (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨ls, hls, hp⟩)))
        obtain ⟨r₂, hr₂, rfl⟩ := hinAll id₂ hid₂ x₂ hmxp; exact hpair hr₁ hr₂
      · cases hinj₁ : assumedInjective r₁.term
        · unfold noMemoEntryPairCollides; simp [hinj₁, hinj₂]
        · have hanc₁ := List.all_eq_true.mp hAnchor r₁ hr₁
          rw [Bool.and_eq_true] at hanc₁
          have hai₁ := idAssumedInjective_eq hwire (hsNew.1 r₁ hr₁).1 hanc₁.1
          rw [hai₁, hinj₁] at hanc₁
          simp only [Bool.not_true, Bool.false_or] at hanc₁
          obtain ⟨⟨pa, ps⟩, hp_in, ⟨na, hga, hna⟩, ⟨ns, hgs, hns⟩⟩ := hancIds ls hls
          have hno_sfx := List.all_eq_true.mp hanc₁.2
            (lookupBytes ct.depth ct.idTree pa ++ lookupBytes ct.depth ct.idTree ps)
            (List.mem_map_of_mem hp_in)
          have hba : lookupBytes ct.depth ct.idTree pa = DY.Libsignal.Composed.Refinement.gamma interp S g (stateAnchorPair ls).1 := by
            simp only [lookupBytes, hga, Option.map_some, Option.getD_some, ← hna]
            exact (hc na (btGet_mem hga)).2.1
          have hbs : lookupBytes ct.depth ct.idTree ps = DY.Libsignal.Composed.Refinement.gamma interp S g (stateAnchorPair ls).2 := by
            simp only [lookupBytes, hgs, Option.map_some, Option.getD_some, ← hns]
            exact (hc ns (btGet_mem hgs)).2.1
          have hne : r₁.bytes ≠ x₂.2.2 := fun heq => by
            rw [← hba, ← hbs, ← heq] at hsfx₂; obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsfx₂
            simp only [hlen, hdrop, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true] at hno_sfx
            cases hno_sfx
          unfold noMemoEntryPairCollides; simp [hne]
    · obtain ⟨id₂, hid₂, rfl⟩ := hprefIds t₂ (by simp [hsec'])
      obtain ⟨r₂, hr₂, rfl⟩ := hinAll id₂ hid₂ x₂ hmx₂; exact hpair hr₁ hr₂
    · obtain ⟨id₂, hid₂, rfl⟩ := hprefIds t₂ (by simp [hpt])
      obtain ⟨r₂, hr₂, rfl⟩ := hinAll id₂ hid₂ x₂ hmx₂; exact hpair hr₁ hr₂
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
    obtain ⟨id₂, hid₂, rfl⟩ := hnewIds t₂ ht₂
    obtain ⟨r₂, hr₂, rfl⟩ := hinNew id₂ hid₂ x₂ hmx₂; exact hpair hr₁ (hsub r₂ hr₂)

private theorem noMacForgeryBool_singleton (i : CryptoProofLib.Refinement.ExternInterpretation)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics) (g : DY.Libsignal.Composed.Refinement.Ghost)
    (k0 salt : DY.Bytes) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (peerIk myIk : DY.Bytes) (extra : List DY.Bytes) (seed : DY.Bytes) :
    noMacForgeryBool i S g [k0, salt] msg
      [{ peerIk, myIk, extra, ownSalts := [salt], seed? := some seed }] = true := by
  simp only [noMacForgeryBool, noUnknownSeedMacGuessBool, noTruncatedMacSeedCollisionBool,
    List.all_cons, List.all_nil, List.any_cons, beq_self_eq_true,
    Bool.and_self, Bool.or_true, Bool.true_or, Bool.and_true]

private theorem toUTF8_eq (s : String) (bs : List (BitVec 8))
    (h : (String.ofList s.toList).toByteArray = ⟨(bs.map UInt8.ofBitVec).toArray⟩) :
    s.toUTF8 = ⟨(bs.map UInt8.ofBitVec).toArray⟩ := by
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := s), h]

private theorem hPqxdh : "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 =
    ⟨(bPqxdhInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)
private theorem hRatchet : "WhisperRatchet".toUTF8 = ⟨(bRatchetInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)
private theorem hMsgKeys : "WhisperMessageKeys".toUTF8 = ⟨(bMsgKeysInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)
private theorem hAlice : "alice".toUTF8 = ⟨(bAlice.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)
private theorem hBob : "bob".toUTF8 = ⟨(bBob.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)
private theorem hZ32 : ByteArray.mk (Array.replicate 32 0) = ⟨(bZ32.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hFF32 : ByteArray.mk (Array.replicate 32 0xFF) = ⟨(bFF32.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hB00 : (⟨#[0]⟩ : ByteArray) = ⟨(b00.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hB01 : (⟨#[1]⟩ : ByteArray) = ⟨(b01.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hU32_0 : (⟨#[0, 0, 0, 0]⟩ : ByteArray) = ⟨(bU32_0.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hU32_1 : (⟨#[1, 0, 0, 0]⟩ : ByteArray) = ⟨(bU32_1.map UInt8.ofBitVec).toArray⟩ := by decide
private theorem hEmptyBA : ByteArray.empty = ⟨(([] : List (BitVec 8)).map UInt8.ofBitVec).toArray⟩ := by decide

private theorem agree_dhPk (a b : DY.Bytes) :
    DY.X25519.agree (dhPk a) b = DY.DiffieHellman.dh (dhPk a) b := by
  unfold DY.X25519.agree; rw [Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk]

private theorem storedStates_t6 :
    storedStates (mkRecords false) t6 =
      [{ participant := "alice", state := stA0 }, { participant := "alice", state := stA1 }] := by
  let stList (tr : DY.ExecTrace) : List (LocalState TRState) :=
    (newIndices t4 tr).filterMap fun i =>
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))).map (·.st)
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : DY.ExecTrace) (e : E),
      t4.length ≤ tr.length →
      stList (tr.append e) = stList tr ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))).map (·.st)).toList :=
    fun tr e hle => filterMap_newIndices_append
      (T := DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState)) (fun _ x => x.st) t4 tr e hle
  have hnil : stList t4 = [] := by simp [stList, newIndices]
  have hlen : ∀ (tr : DY.ExecTrace) {E : Type} [DY.ExecTraceTypes.Has E] (e : E),
      t4.length ≤ tr.length → t4.length ≤ (tr.append e).length := fun tr _ _ e h => by
    rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  have hrnd : ∀ tr n, t4.length ≤ tr.length → stList (tr.append (RndE n)) = stList tr :=
    fun tr n h => (hstep tr (RndE n) h).trans (List.append_nil _)
  have hnet : ∀ tr m, t4.length ≤ tr.length → stList (tr.append (NetE m)) = stList tr :=
    fun tr m h => (hstep tr (NetE m) h).trans (List.append_nil _)
  have hevp : ∀ tr ev, t4.length ≤ tr.length → stList (tr.append (EvP ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvP ev) h).trans (List.append_nil _)
  have hevt : ∀ tr ev, t4.length ≤ tr.length → stList (tr.append (EvT ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvT ev) h).trans (List.append_nil _)
  have hevc : ∀ tr ev, t4.length ≤ tr.length → stList (tr.append (EvC ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvC ev) h).trans (List.append_nil _)
  have hstt : ∀ tr p s, t4.length ≤ tr.length →
      stList (tr.append (StT p s)) = stList tr ++ [{ participant := p, state := s }] :=
    fun tr p s h => hstep tr (StT p s) h
  rw [storedStates, setupTrace_false_eq]
  change stList t6 = _
  unfold t6 encTr; dsimp only
  simp only [t5_length]
  unfold t5 aliceTr aliceTrOpt; dsimp only
  simp (disch := repeat (first | exact Nat.le_refl _ | apply hlen)) only
    [hrnd, hnet, hevp, hevt, hevc, hstt, hnil, List.nil_append, List.cons_append]
  simp only [stA0, stA1, dhsA, coins0, t4_length]

private theorem storedSecrets_t6 : storedSecrets t6 = storedSecretsBase := by
  let pqList (tr : DY.ExecTrace) : List DY.Bytes :=
    (List.range tr.length).filterMap fun i =>
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))).map
        (fun x => DY.Comparse.serialize x.st)
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : DY.ExecTrace) (e : E),
      pqList (tr.append e) = pqList tr ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))).map
          (fun x => DY.Comparse.serialize x.st)).toList :=
    fun tr e => filterMap_range_append
      (T := DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))
      (fun _ x => DY.Comparse.serialize x.st) tr e
  have hnil : pqList DY.Trace.nil = [] := by simp [pqList, DY.Trace.length_eq_1]
  have hrnd : ∀ tr n, pqList (tr.append (RndE n)) = pqList tr := fun tr n => (hstep tr (RndE n)).trans (List.append_nil _)
  have hnet : ∀ tr m, pqList (tr.append (NetE m)) = pqList tr := fun tr m => (hstep tr (NetE m)).trans (List.append_nil _)
  have hevp : ∀ tr ev, pqList (tr.append (EvP ev)) = pqList tr := fun tr ev => (hstep tr (EvP ev)).trans (List.append_nil _)
  have hevt : ∀ tr ev, pqList (tr.append (EvT ev)) = pqList tr := fun tr ev => (hstep tr (EvT ev)).trans (List.append_nil _)
  have hevc : ∀ tr ev, pqList (tr.append (EvC ev)) = pqList tr := fun tr ev => (hstep tr (EvC ev)).trans (List.append_nil _)
  have hstt : ∀ tr p s, pqList (tr.append (StT p s)) = pqList tr := fun tr p s => (hstep tr (StT p s)).trans (List.append_nil _)
  have hbrnd : ∀ tr n, pqList (tr.append (b1_RndE n)) = pqList tr := fun tr n => (hstep tr (b1_RndE n)).trans (List.append_nil _)
  have hbnet : ∀ tr m, pqList (tr.append (b1_NetE m)) = pqList tr := fun tr m => (hstep tr (b1_NetE m)).trans (List.append_nil _)
  have hbev : ∀ tr ev, pqList (tr.append (b1_EvE ev)) = pqList tr := fun tr ev => (hstep tr (b1_EvE ev)).trans (List.append_nil _)
  have hbst : ∀ tr p s, pqList (tr.append (b1_StE p s)) = pqList tr ++ [DY.Comparse.serialize ({ participant := p, state := s } : LocalState PQXDHState)] :=
    fun tr p s => hstep tr (b1_StE p s)
  have ht4 : t4 = b1_setupTr4 "alice" "bob" := by
    have h := setupTrace_false_eq.symm.trans (b1_setupTrace_eq (mkRecords false) (by show "alice" ≠ "bob"; decide))
    simpa [mkRecords] using h
  have heq : storedSecrets t6 = pqList t6 := by
    unfold storedSecrets DY.ExecTrace.getLocalStateAt pqList
    refine filterMap_congr_aux _ _ _ fun i _ => ?_
    cases (t6.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))) <;> rfl
  rw [heq]; unfold t6 encTr t5 aliceTr aliceTrOpt; dsimp only; rw [ht4]
  simp only [b1_setupTr4, b1_setupTr3, b1_setupTr2, b1_setupTr1,
    hrnd, hnet, hevp, hevt, hevc, hstt, hbst, hnil,
    List.nil_append, List.cons_append]
  rfl

private theorem visPrefix2_false_sends_pts :
    ((visPrefix2Comp false).filter (·.kind == .send)).flatMap (·.terms) =
      [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0] ∧
    plaintextTerms (visPrefix2Comp false) = [m0] := by
  have hlast : lastSent t5 t6 = some (encMsg stA0 coins0 key0 m0) := by
    unfold lastSent
    have hl6 : t6.length = t5.length + 7 := by
      unfold t6 encTr; dsimp only
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hl6, ite_eq_left_iff.mpr (fun h => absurd (by omega) h), show t5.length + 7 - 1 = t5.length + 6 by omega,
      DY.Trace.getMessageSentAt_eq_1]
    let trPre : DY.ExecTrace := ((((((t5.append (RndE 32)).append (RndE 32)).append (NetE key0)).append
        (EvT (.Sent "alice" stA0.peer (dhPk stA0.dhs) stA0.ns m0))).append
        (EvT (.MessageKey (stA0.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2
          key0 stA0.ns stA0.rIdx 30))).append (StT "alice" stA1))
    have hpre : trPre.length = t5.length + 6 := by
      dsimp only [trPre]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have ht6 : t6 = trPre.append (NetE (encMsg stA0 coins0 key0 m0)) := by
      unfold t6 encTr; dsimp only [trPre]
      simp only [key0, m0, coins0, stA1, t5_length]
    rw [ht6, ← hpre, DY.Trace.at?_append trPre (NetE (encMsg stA0 coins0 key0 m0))]
  have hnr : newRandoms t5 t6 = [(m0, 32), (coins0, 32)] := by
    let nrList (tr : DY.ExecTrace) : List (DY.Bytes × Nat) :=
      (newIndices t5 tr).filterMap fun i =>
        (tr.at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length)
    have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : DY.ExecTrace) (e : E),
        t5.length ≤ tr.length →
        nrList (tr.append e) = nrList tr ++
          ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
            Option DY.Random.ExecEntryT).map fun r => (randTerm tr.length r.length, r.length)).toList :=
      fun tr e hle => filterMap_newIndices_append (T := DY.Random.ExecEntryT)
        (fun i r => (randTerm i r.length, r.length)) t5 tr e hle
    have hlen : ∀ (tr : DY.ExecTrace) {E : Type} [DY.ExecTraceTypes.Has E] (e : E),
        t5.length ≤ tr.length → t5.length ≤ (tr.append e).length := fun tr _ _ e h => by
      rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    have hnil : nrList t5 = [] := by simp [nrList, newIndices]
    have hrnd : ∀ tr n, t5.length ≤ tr.length → nrList (tr.append (RndE n)) = nrList tr ++ [(randTerm tr.length n, n)] :=
      fun tr n h => hstep tr (RndE n) h
    have hnet : ∀ tr m, t5.length ≤ tr.length → nrList (tr.append (NetE m)) = nrList tr :=
      fun tr m h => (hstep tr (NetE m) h).trans (List.append_nil _)
    have hevt : ∀ tr ev, t5.length ≤ tr.length → nrList (tr.append (EvT ev)) = nrList tr :=
      fun tr ev h => (hstep tr (EvT ev) h).trans (List.append_nil _)
    have hstt : ∀ tr p s, t5.length ≤ tr.length → nrList (tr.append (StT p s)) = nrList tr :=
      fun tr p s h => (hstep tr (StT p s) h).trans (List.append_nil _)
    change nrList t6 = _
    unfold t6 encTr; dsimp only
    simp (disch := repeat (first | exact Nat.le_refl _ | apply hlen)) only
      [hrnd, hnet, hevt, hstt, hnil, List.nil_append, List.cons_append]
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t5_length]
    rfl
  have h1_nosend : ((vis1Comp false).filter (·.kind == .send)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases aliceVis_kind_of_mem hv with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  have h1_nopt : ((vis1Comp false).filter (·.kind == .pt)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases aliceVis_kind_of_mem hv with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  have hexp_nosend : ((exposures t5 t6).filter (·.kind == .send)) = [] := by
    rw [List.filter_eq_nil_iff]; intro v hv; rw [exposures_kind_eq_leak hv]; decide
  have hexp_nopt : ((exposures t5 t6).filter (·.kind == .pt)) = [] := by
    rw [List.filter_eq_nil_iff]; intro v hv; rw [exposures_kind_eq_leak hv]; decide
  constructor
  · simp only [visPrefix2Comp, List.filter_append, h1_nosend, List.nil_append,
      vis2Comp, Bool.false_eq_true, ↓reduceIte, visEncStep, hnr, hlast, hexp_nosend,
      List.append_nil]
    rfl
  · simp only [plaintextTerms, visPrefix2Comp, List.filter_append, h1_nopt, List.nil_append,
      vis2Comp, Bool.false_eq_true, ↓reduceIte, visEncStep, hnr, hlast, hexp_nopt,
      List.append_nil]
    rfl

private def hsFalsePrefIds : List Nat :=
  [18, 19, 79,
   34, 45, 81, 82, 72, 74, 52, 15, 55, 89, 83, 46, 84, 68, 90, 85, 40, 88, 1,
   99, 106, 113, 120,
   16]

private def hsFalseNewIds0 : List Nat := [18, 19, 79]

private def hsFalseNewIds1 : List Nat :=
  [18, 19, 79, 36, 40, 44, 55, 89, 122, 124, 126, 128, 60, 63, 66, 78, 16]

private theorem hsFalse_ids_check0 :
    noMemoCollisionIdsBool hsFalseTable [(40, 88)] [16] hsFalsePrefIds hsFalseNewIds0 = true := by
  decide +kernel

private theorem hsFalse_ids_check1 :
    noMemoCollisionIdsBool hsFalseTable [(40, 88)] [16] hsFalsePrefIds hsFalseNewIds1 = true := by
  decide +kernel

private theorem lookupTerm_skel {d : Nat} {full : BinTree CertNode}
    (hwire : btMapTerm full = btMapSkelTerm d full full) {id : Nat} {sk : NodeSkel}
    (h : (btGet d full id).map (·.skel) = some sk) :
    lookupTerm d full id = skelTerm (lookupTerm d full) sk := by
  cases hg : btGet d full id with
  | none => rw [hg] at h; cases h
  | some n =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [lookupTerm, hg] using btMapTerm_eq_imp d full full hwire n (btGet_mem hg)

private theorem lt_false (id : Nat) (sk : NodeSkel)
    (h : (btGet 8 hsFalse_idTree id).map (·.skel) = some sk := by rfl) :
    lookupTerm 8 hsFalse_idTree id = skelTerm (lookupTerm 8 hsFalse_idTree) sk :=
  lookupTerm_skel hsFalse_wire h

private theorem mem_append_elim {α : Type} {P : α → Prop} {xs ys : List α}
    (hx : ∀ x ∈ xs, P x) (hy : ∀ x ∈ ys, P x) : ∀ x ∈ xs ++ ys, P x :=
  fun x h => (List.mem_append.mp h).elim (hx x) (hy x)

private theorem mem_cons_elim {α : Type} {P : α → Prop} {a : α} {xs : List α}
    (ha : P a) (hx : ∀ x ∈ xs, P x) : ∀ x ∈ a :: xs, P x :=
  fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hx x)

private theorem mem_nil_elim {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

theorem not_bobStartCollides_false :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn myInterp (mkRecords false) (mySem false)
        (ghostOf false) (runTrace (mkRecords false) (msPrefix2 false)) (visPrefix2Comp false)
        (honestSaltsOf (mkRecords false) (msPrefix2 false)) (p0Fields false) (honestPreKeyRep false) :=
  not_bobSessionStartCollidesOrImplicitRejectsOn_check <| by
    unfold noBobStartCollisionBool
    rw [runTrace_msPrefix2_false, honestSalts_msPrefix2_false,
      show parseTrSignalMsg (honestPreKeyRep false).msg = some (encSig stA0 coins0 key0 m0) from parse_encMsg stA0 coins0 key0 m0,
      mySem_eq_comp false]
    dsimp only
    let lt := lookupTerm 8 hsFalse_idTree
    have hdh10_0 : DY.DiffieHellman.dh (dhPk spkB) ikA = tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) := dh_10_0
    have hdh5_22 : DY.DiffieHellman.dh (dhPk ikB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32) =
        tDh (tDhPk (tRnd 22 32)) (tRnd 5 32) := dh_5_22
    have hdh10_22 : DY.DiffieHellman.dh (dhPk spkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32) =
        tDh (tDhPk (tRnd 22 32)) (tRnd 10 32) := dh_10_22
    have hdh10_24 : DY.DiffieHellman.dh (dhPk spkB) dhsA = tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := dh_10_24
    have h_0 : lt 0 = spkB := lt_false 0 (.rnd 10 32)
    have h_1 : lt 1 = dhPk spkB := by rw [show lt 1 = tDhPk (lt 0) from lt_false 1 (.dhPk 0), h_0]; rfl
    have h_2 : lt 2 = ikB := lt_false 2 (.rnd 5 32)
    have h_4 : lt 4 = DY.Libsignal.TripleRatchet.litByte 5 := lt_false 4 (.lit b05)
    have h_7 : lt 7 = pqskB := lt_false 7 (.rnd 16 64)
    have h_8 : lt 8 = kemPk pqskB := by rw [show lt 8 = tKemPk (lt 7) from lt_false 8 (.kemPk 7), h_7]; rfl
    have h_13 : lt 13 = Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32 := lt_false 13 (.rnd 22 32)
    have h_14 : lt 14 = Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 23 32 := lt_false 14 (.rnd 23 32)
    have h_15 : lt 15 = dhsA := lt_false 15 (.rnd 24 32)
    have h_16 : lt 16 = m0 := lt_false 16 (.rnd 31 32)
    have h_17 : lt 17 = coins0 := lt_false 17 (.rnd 32 32)
    have h_18 : lt 18 = o1.ek := by
      rw [show lt 18 = tDhPk (lt 13) from lt_false 18 (.dhPk 13), h_13]
      simp [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4_length]; rfl
    have h_19 : lt 19 = o1.ct := by
      rw [show lt 19 = tKemEnc (lt 8) (lt 14) from lt_false 19 (.kemEnc 8 14), h_8, h_14]
      simp [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4_length]; rfl
    have h_20 : lt 20 = dhPk dhsA := by rw [show lt 20 = tDhPk (lt 15) from lt_false 20 (.dhPk 15), h_15]; rfl
    have h_21 : lt 21 = DY.Libsignal.TripleRatchet.zeroSalt := by
      rw [show lt 21 = tLit bZ32 from lt_false 21 (.lit bZ32)]
      simp only [DY.Libsignal.TripleRatchet.zeroSalt, hZ32]; rfl
    have h_22 : lt 22 = DY.Libsignal.PQXDH.discontinuity := by
      rw [show lt 22 = tLit bFF32 from lt_false 22 (.lit bFF32)]
      simp only [DY.Libsignal.PQXDH.discontinuity, hFF32]; rfl
    have h_23 : lt 23 = ikA := lt_false 23 (.rnd 0 32)
    have h_33 : lt 33 = DY.Libsignal.PQXDH.pqxdhLabel := by
      rw [show lt 33 = tLit bPqxdhInfo from lt_false 33 (.lit bPqxdhInfo)]
      simp only [DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.TripleRatchet.lit, hPqxdh]; rfl
    have h_34 : lt 34 = DY.Libsignal.TripleRatchet.litByte 1 := lt_false 34 (.lit b01)
    have h_37 : lt 37 = DY.Libsignal.TripleRatchet.litByte 2 := lt_false 37 (.lit b02)
    have h_41 : lt 41 = DY.Libsignal.TripleRatchet.litByte 3 := lt_false 41 (.lit b03)
    have h_45 : lt 45 = DY.Libsignal.TripleRatchet.litByte 0 := lt_false 45 (.lit b00)
    have h_46 : lt 46 = DY.Spqr.encodeSpqrIndexTerm 1 := by
      rw [show lt 46 = tLit bU32_1 from lt_false 46 (.lit bU32_1)]
      simp only [DY.Spqr.encodeSpqrIndexTerm]; rfl
    have h_50 : lt 50 = DY.Libsignal.TripleRatchet.lit "WhisperRatchet" := by
      rw [show lt 50 = tLit bRatchetInfo from lt_false 50 (.lit bRatchetInfo)]
      simp only [DY.Libsignal.TripleRatchet.lit, hRatchet]; rfl
    have h_58 : lt 58 = DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys" := by
      rw [show lt 58 = tLit bMsgKeysInfo from lt_false 58 (.lit bMsgKeysInfo)]
      simp only [DY.Libsignal.TripleRatchet.lit, hMsgKeys]; rfl
    have h_32 : lt 32 = kdfExtract DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.X25519.agree (dhPk spkB) ikA)
          (DY.X25519.agree (dhPk ikB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32))
          (DY.X25519.agree (dhPk spkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32))
          none
          (kemEncap (kemPk pqskB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 23 32)).2) := by
      rw [show lt 32 = tKdf (lt 21) (lt 31) from lt_false 32 (.kdf 21 31),
        show lt 31 = tCat (lt 22) (lt 30) from lt_false 31 (.cat 22 30),
        show lt 30 = tCat (lt 24) (lt 29) from lt_false 30 (.cat 24 29),
        show lt 29 = tCat (lt 25) (lt 28) from lt_false 29 (.cat 25 28),
        show lt 28 = tCat (lt 26) (lt 27) from lt_false 28 (.cat 26 27),
        show lt 24 = tDh (lt 1) (lt 23) from lt_false 24 (.dh 1 23),
        show lt 25 = tDh (lt 18) (lt 2) from lt_false 25 (.dh 18 2),
        show lt 26 = tDh (lt 18) (lt 0) from lt_false 26 (.dh 18 0),
        show lt 27 = tKemSS (lt 8) (lt 14) from lt_false 27 (.kemSS 8 14),
        show lt 18 = tDhPk (lt 13) from lt_false 18 (.dhPk 13),
        h_21, h_22, h_1, h_23, h_13, h_2, h_0, h_8, h_14]
      simp only [DY.Libsignal.PQXDH.pqxdhIkm, agree_dhPk, hdh10_0, hdh5_22, hdh10_22]; rfl
    have h_rk : lt 36 = keys1.rk := by
      rw [show lt 36 = tKdf (lt 32) (lt 35) from lt_false 36 (.kdf 32 35),
        show lt 35 = tCat (lt 33) (lt 34) from lt_false 35 (.cat 33 34), h_32, h_33, h_34]
      simp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac,
        t4_length]; rfl
    have h_ck : lt 40 = keys1.ck := by
      rw [show lt 40 = tKdf (lt 32) (lt 39) from lt_false 40 (.kdf 32 39),
        show lt 39 = tCat (lt 36) (lt 38) from lt_false 39 (.cat 36 38),
        show lt 38 = tCat (lt 33) (lt 37) from lt_false 38 (.cat 33 37),
        h_32, h_rk, h_33, h_37]
      simp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hmac, t4_length]; rfl
    have h_pqr : lt 44 = keys1.pqr := by
      rw [show lt 44 = tKdf (lt 32) (lt 43) from lt_false 44 (.kdf 32 43),
        show lt 43 = tCat (lt 40) (lt 42) from lt_false 43 (.cat 40 42),
        show lt 42 = tCat (lt 33) (lt 41) from lt_false 42 (.cat 33 41),
        h_32, h_ck, h_33, h_41]
      simp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
        t4_length]; rfl
    have h_49 : lt 49 = kdfExtract keys1.rk (DY.X25519.agree (dhPk spkB) dhsA) := by
      rw [show lt 49 = tKdf (lt 36) (lt 48) from lt_false 49 (.kdf 36 48),
        show lt 48 = tDh (lt 20) (lt 0) from lt_false 48 (.dh 20 0), h_rk, h_20, h_0,
        agree_dhPk, hdh10_24]; rfl
    have h_stA0_rk : lt 52 = stA0.rk := by
      rw [show lt 52 = tKdf (lt 49) (lt 51) from lt_false 52 (.kdf 49 51),
        show lt 51 = tCat (lt 50) (lt 34) from lt_false 51 (.cat 50 34), h_49, h_50, h_34]
      simp only [stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.TripleRatchet.kdfRk,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac]; rfl
    have h_stA0_cks : lt 55 = stA0.cks := by
      rw [show lt 55 = tKdf (lt 49) (lt 54) from lt_false 55 (.kdf 49 54),
        show lt 54 = tCat (lt 52) (lt 53) from lt_false 54 (.cat 52 53),
        show lt 53 = tCat (lt 50) (lt 37) from lt_false 53 (.cat 50 37),
        h_49, h_stA0_rk, h_50, h_37]
      simp only [stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.TripleRatchet.kdfRk,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hmac]; rfl
    have h_cks1 : lt 89 = (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).1 := by
      rw [show lt 89 = tKdf (lt 55) (lt 37) from lt_false 89 (.kdf 55 37), h_stA0_cks, h_37]; rfl
    have h_56 : lt 56 = (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 := by
      rw [show lt 56 = tKdf (lt 55) (lt 34) from lt_false 56 (.kdf 55 34), h_stA0_cks, h_34]; rfl
    have h_spqr0 : lt 68 = stA0.spqr := by
      rw [show lt 68 = tSInit (lt 44) (lt 45) from lt_false 68 (.sInit 44 45), h_pqr, h_45]; rfl
    have h_spqr1 : lt 90 = stA1.spqr := by
      rw [show lt 90 = tSSendSt (lt 68) (lt 17) from lt_false 90 (.sSendSt 68 17), h_spqr0, h_17]; rfl
    have h_key0 : lt 47 = key0 := by
      rw [show lt 47 = tSChain (lt 44) (lt 45) (lt 46) from lt_false 47 (.sChain 44 45 46),
        h_pqr, h_45, h_46]
      simp only [key0, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        spqrSend, spqrInit, DY.BytesView.view_pack, spqrA2B]; rfl
    have h_57 : lt 57 = kdfExtract key0 (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 := by
      rw [show lt 57 = tKdf (lt 47) (lt 56) from lt_false 57 (.kdf 47 56), h_key0, h_56]; rfl
    have h_59 : lt 59 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 1) := by
      rw [show lt 59 = tCat (lt 58) (lt 34) from lt_false 59 (.cat 58 34), h_58, h_34]; rfl
    have h_61 : lt 61 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 2) := by
      rw [show lt 61 = tCat (lt 58) (lt 37) from lt_false 61 (.cat 58 37), h_58, h_37]; rfl
    have h_64 : lt 64 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 3) := by
      rw [show lt 64 = tCat (lt 58) (lt 41) from lt_false 64 (.cat 58 41), h_58, h_41]; rfl
    have h_60 : lt 60 = (DY.Libsignal.TripleRatchet.trMsgKeys key0 (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).cipherKey := by
      rw [show lt 60 = tKdf (lt 57) (lt 59) from lt_false 60 (.kdf 57 59), h_57, h_59]; rfl
    have h_63 : lt 63 = (DY.Libsignal.TripleRatchet.trMsgKeys key0 (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).macKey := by
      rw [show lt 63 = tKdf (lt 57) (lt 62) from lt_false 63 (.kdf 57 62),
        show lt 62 = tCat (lt 60) (lt 61) from lt_false 62 (.cat 60 61), h_57, h_60, h_61]; rfl
    have h_66 : lt 66 = (DY.Libsignal.TripleRatchet.trMsgKeys key0 (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).iv := by
      rw [show lt 66 = tKdf (lt 57) (lt 65) from lt_false 66 (.kdf 57 65),
        show lt 65 = tCat (lt 63) (lt 64) from lt_false 65 (.cat 63 64), h_57, h_63, h_64]; rfl
    have h_wire : lt 70 = (encSig stA0 coins0 key0 m0).wire := by
      rw [show lt 70 = tTrW 4 (lt 20) 0 0 (lt 67) (lt 69) DY.TrWire.canonicalVariation from
          lt_false 70 (.trW 4 20 0 0 67 69 DY.TrWire.canonicalVariation),
        show lt 67 = tSym (lt 60) (lt 66) (lt 16) from lt_false 67 (.sym 60 66 16),
        show lt 69 = tSSendM (lt 68) (lt 17) from lt_false 69 (.sSendM 68 17),
        h_20, h_60, h_66, h_16, h_spqr0, h_17]; rfl
    have h_72 : lt 72 = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) := by
      rw [show lt 72 = tCat (lt 4) (lt 71) from lt_false 72 (.cat 4 71),
        show lt 71 = tDhPk (lt 23) from lt_false 71 (.dhPk 23), h_4, h_23]; rfl
    have h_74 : lt 74 = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) := by
      rw [show lt 74 = tCat (lt 4) (lt 73) from lt_false 74 (.cat 4 73),
        show lt 73 = tDhPk (lt 2) from lt_false 73 (.dhPk 2), h_4, h_2]; rfl
    have h_76 : lt 76 = concat (DY.Libsignal.PQXDH.serializedIk (dhPk ikA))
        (concat (DY.Libsignal.PQXDH.serializedIk (dhPk ikB)) (encSig stA0 coins0 key0 m0).wire) := by
      rw [show lt 76 = tCat (lt 72) (lt 75) from lt_false 76 (.cat 72 75),
        show lt 75 = tCat (lt 74) (lt 70) from lt_false 75 (.cat 74 70), h_72, h_74, h_wire]; rfl
    have h_78 : lt 78 = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys key0 (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).macKey
        (DY.Libsignal.PQXDH.serializedIk (dhPk ikA)) (DY.Libsignal.PQXDH.serializedIk (dhPk ikB))
        (encSig stA0 coins0 key0 m0).wire := by
      rw [show lt 78 = tTr8 (lt 77) from lt_false 78 (.tr8 77),
        show lt 77 = tKdf (lt 63) (lt 76) from lt_false 77 (.kdf 63 76), h_63, h_76]; rfl
    have h_encMsg : lt 79 = encMsg stA0 coins0 key0 m0 := by
      rw [show lt 79 = tCat (lt 70) (lt 78) from lt_false 79 (.cat 70 78), h_wire, h_78]; rfl
    have h_sid : lt 84 = stA0.sid := by
      rw [show lt 84 = tCat (lt 20) (lt 36) from lt_false 84 (.cat 20 36), h_20, h_rk]; rfl
    have h_81 : lt 81 = literalToBytes "alice".toUTF8 := by
      rw [show lt 81 = tLit bAlice from lt_false 81 (.lit bAlice), hAlice]; rfl
    have h_82 : lt 82 = literalToBytes "bob".toUTF8 := by
      rw [show lt 82 = tLit bBob from lt_false 82 (.lit bBob), hBob]; rfl
    have h_boolT : (bool (Bytes := DY.Bytes)).serialize true = [lt 34] := by
      rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray, h_34]; rfl
    have h_boolF : (bool (Bytes := DY.Bytes)).serialize false = [lt 45] := by
      rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray, h_45]; rfl
    have h_u32_0 : (uint32 (Bytes := DY.Bytes)).serialize 0 = [lt 83] := by
      rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray,
        show lt 83 = tLit bU32_0 from lt_false 83 (.lit bU32_0)]
      change [literalToBytes ⟨#[0, 0, 0, 0]⟩] = _; rw [hU32_0]; rfl
    have h_u32_1 : (uint32 (Bytes := DY.Bytes)).serialize 1 = [lt 46] := by
      rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray,
        show lt 46 = tLit bU32_1 from lt_false 46 (.lit bU32_1)]
      change [literalToBytes ⟨#[1, 0, 0, 0]⟩] = _; rw [hU32_1]; rfl
    have h_empty : (Comparse.BytesLike.empty : DY.Bytes) = lt 85 := by
      rw [DY.Comparse.bytesLike_empty, show lt 85 = tLit [] from lt_false 85 (.lit []), hEmptyBA]; rfl
    have h_tail : Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm
        { ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 } = lt 88 := by
      unfold Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm
      rw [h_u32_0, Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF, h_empty,
        show lt 88 = tCat (lt 83) (lt 87) from lt_false 88 (.cat 83 87),
        show lt 87 = tCat (lt 34) (lt 86) from lt_false 87 (.cat 34 86),
        show lt 86 = tCat (lt 45) (lt 85) from lt_false 86 (.cat 45 85)]
      simp only [Comparse.concatPrefixes_eq_1, List.cons_append, List.nil_append,
        List.foldr_cons, List.foldr_nil, DY.Comparse.bytesLike_concat]; rfl
    have h_strA : (slowString (Bytes := DY.Bytes)).serialize "alice" =
        [lt 34, lt 34, lt 34, lt 34, lt 34, lt 45, lt 81] := by
      rw [Comparse.NonExtensibleMessageFormat.slowString_serialize, DY.Comparse.bytesLike_fromByteArray,
        ← String.toUTF8_eq_toByteArray, ← h_81, show "alice".utf8ByteSize = 5 by decide]
      simp only [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]; rfl
    have h_strB : (slowString (Bytes := DY.Bytes)).serialize "bob" =
        [lt 34, lt 34, lt 34, lt 45, lt 82] := by
      rw [Comparse.NonExtensibleMessageFormat.slowString_serialize, DY.Comparse.bytesLike_fromByteArray,
        ← String.toUTF8_eq_toByteArray, ← h_82, show "bob".utf8ByteSize = 3 by decide]
      simp only [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]; rfl
    have h_sec : storedSecretsBase = [lt 99, lt 106, lt 113, lt 120] := by
      have hpq : ∀ ls : LocalState PQXDHState, (DY.Comparse.serialize ls : DY.Bytes) =
          concatPrefixes (slowString.serialize ls.participant ++
            (bool.serialize ls.state.kind.toBits.1 ++ bool.serialize ls.state.kind.toBits.2)) ls.state.sk := by
        intro ls
        rw [DY.PersistentLocalState.LocalState.serialize_eq, DY.Comparse.serialize_eq_1]
        simp only [DY.Comparse.ParseableSerializeable.mf,
          Comparse.ExtensibleMessageFormat.triviallyIsomorphic_serialize,
          Comparse.ExtensibleMessageFormat.prod_serialize,
          Comparse.ExtensibleMessageFormat.bytes_serialize,
          Comparse.concatPrefixes_eq_1, List.foldr_append]
      have hs99 : lt 99 = concat (lt 34) (concat (lt 34) (concat (lt 34) (concat (lt 34) (concat (lt 34)
          (concat (lt 45) (concat (lt 81) (concat (lt 45) (concat (lt 45) ikA)))))))) := by
        rw [show lt 99 = tCat (lt 34) (lt 98) from lt_false 99 (.cat 34 98),
          show lt 98 = tCat (lt 34) (lt 97) from lt_false 98 (.cat 34 97),
          show lt 97 = tCat (lt 34) (lt 96) from lt_false 97 (.cat 34 96),
          show lt 96 = tCat (lt 34) (lt 95) from lt_false 96 (.cat 34 95),
          show lt 95 = tCat (lt 34) (lt 94) from lt_false 95 (.cat 34 94),
          show lt 94 = tCat (lt 45) (lt 93) from lt_false 94 (.cat 45 93),
          show lt 93 = tCat (lt 81) (lt 92) from lt_false 93 (.cat 81 92),
          show lt 92 = tCat (lt 45) (lt 91) from lt_false 92 (.cat 45 91),
          show lt 91 = tCat (lt 45) (lt 23) from lt_false 91 (.cat 45 23), h_23]; rfl
      have hs106 : lt 106 = concat (lt 34) (concat (lt 34) (concat (lt 34)
          (concat (lt 45) (concat (lt 82) (concat (lt 45) (concat (lt 45) ikB)))))) := by
        rw [show lt 106 = tCat (lt 34) (lt 105) from lt_false 106 (.cat 34 105),
          show lt 105 = tCat (lt 34) (lt 104) from lt_false 105 (.cat 34 104),
          show lt 104 = tCat (lt 34) (lt 103) from lt_false 104 (.cat 34 103),
          show lt 103 = tCat (lt 45) (lt 102) from lt_false 103 (.cat 45 102),
          show lt 102 = tCat (lt 82) (lt 101) from lt_false 102 (.cat 82 101),
          show lt 101 = tCat (lt 45) (lt 100) from lt_false 101 (.cat 45 100),
          show lt 100 = tCat (lt 45) (lt 2) from lt_false 100 (.cat 45 2), h_2]; rfl
      have hs113 : lt 113 = concat (lt 34) (concat (lt 34) (concat (lt 34)
          (concat (lt 45) (concat (lt 82) (concat (lt 45) (concat (lt 34) spkB)))))) := by
        rw [show lt 113 = tCat (lt 34) (lt 112) from lt_false 113 (.cat 34 112),
          show lt 112 = tCat (lt 34) (lt 111) from lt_false 112 (.cat 34 111),
          show lt 111 = tCat (lt 34) (lt 110) from lt_false 111 (.cat 34 110),
          show lt 110 = tCat (lt 45) (lt 109) from lt_false 110 (.cat 45 109),
          show lt 109 = tCat (lt 82) (lt 108) from lt_false 109 (.cat 82 108),
          show lt 108 = tCat (lt 45) (lt 107) from lt_false 108 (.cat 45 107),
          show lt 107 = tCat (lt 34) (lt 0) from lt_false 107 (.cat 34 0), h_0]; rfl
      have hs120 : lt 120 = concat (lt 34) (concat (lt 34) (concat (lt 34)
          (concat (lt 45) (concat (lt 82) (concat (lt 34) (concat (lt 45) pqskB)))))) := by
        rw [show lt 120 = tCat (lt 34) (lt 119) from lt_false 120 (.cat 34 119),
          show lt 119 = tCat (lt 34) (lt 118) from lt_false 119 (.cat 34 118),
          show lt 118 = tCat (lt 34) (lt 117) from lt_false 118 (.cat 34 117),
          show lt 117 = tCat (lt 45) (lt 116) from lt_false 117 (.cat 45 116),
          show lt 116 = tCat (lt 82) (lt 115) from lt_false 116 (.cat 82 115),
          show lt 115 = tCat (lt 34) (lt 114) from lt_false 115 (.cat 34 114),
          show lt 114 = tCat (lt 45) (lt 7) from lt_false 114 (.cat 45 7), h_7]; rfl
      unfold storedSecretsBase
      simp only [hpq, DY.Libsignal.PQXDH.KeyKind.toBits, h_strA, h_strB, h_boolT, h_boolF,
        Comparse.concatPrefixes_eq_1, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil,
        DY.Comparse.bytesLike_concat, hs99, hs106, hs113, hs120]
    have h_in : ∀ (id : Nat), hsFalsePrefIds.any (Nat.beq id) = true →
        ∃ id' ∈ hsFalsePrefIds, lt id' = lt id := by
      intro id h
      obtain ⟨id', hid', heq⟩ := List.any_eq_true.mp h
      exact ⟨id', hid', by rw [Nat.beq_eq.mp heq]⟩
    have h_in_eq : ∀ (id : Nat) {t : DY.Bytes}, hsFalsePrefIds.any (Nat.beq id) = true → lt id = t →
        ∃ id' ∈ hsFalsePrefIds, lt id' = t := fun id _ h heq =>
      let ⟨id', hid', hl⟩ := h_in id h; ⟨id', hid', hl.trans heq⟩
    have h_pref_roots : ∀ ls : LocalState TRState,
        ls = { participant := "alice", state := stA0 } ∨ ls = { participant := "alice", state := stA1 } →
        ∀ t ∈ trStateProxyRoots ls, ∃ id ∈ hsFalsePrefIds, lt id = t := by
      have h_bT : ∀ t ∈ (bool (Bytes := DY.Bytes)).serialize true, ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_boolT]; exact mem_cons_elim (h_in 34 (by decide)) mem_nil_elim
      have h_bF : ∀ t ∈ (bool (Bytes := DY.Bytes)).serialize false, ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_boolF]; exact mem_cons_elim (h_in 45 (by decide)) mem_nil_elim
      have h_sA : ∀ t ∈ (slowString (Bytes := DY.Bytes)).serialize "alice", ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_strA]; repeat (first | exact mem_nil_elim | refine mem_cons_elim (h_in _ (by decide)) ?_)
      have h_sB : ∀ t ∈ (slowString (Bytes := DY.Bytes)).serialize "bob", ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_strB]; repeat (first | exact mem_nil_elim | refine mem_cons_elim (h_in _ (by decide)) ?_)
      have h_u0 : ∀ t ∈ (uint32 (Bytes := DY.Bytes)).serialize 0, ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_u32_0]; exact mem_cons_elim (h_in 83 (by decide)) mem_nil_elim
      have h_u1 : ∀ t ∈ (uint32 (Bytes := DY.Bytes)).serialize 1, ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [h_u32_1]; exact mem_cons_elim (h_in 46 (by decide)) mem_nil_elim
      have h_sn1 : ∀ t ∈ (slowNat (Bytes := DY.Bytes)).serialize 1, ∃ id ∈ hsFalsePrefIds, lt id = t := by
        rw [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
          Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]
        exact mem_cons_elim (h_in 34 (by decide)) (mem_cons_elim (h_in 45 (by decide)) mem_nil_elim)
      intro ls hls
      rcases hls with rfl | rfl <;> (
        unfold trStateProxyRoots stateAnchorPair
        simp only [show stA0.recv = [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }] from rfl,
          show stA1.recv = [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }] from rfl,
          List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, h_tail,
          show stA0.peer = "bob" from rfl, show stA1.peer = "bob" from rfl,
          show stA0.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) from rfl,
          show stA1.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) from rfl,
          show stA0.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) from rfl,
          show stA1.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) from rfl,
          show stA1.rk = stA0.rk from rfl, show stA0.dhs = dhsA from rfl, show stA1.dhs = dhsA from rfl,
          show stA1.cks = (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).1 from rfl,
          show stA0.ns = 0 from rfl, show stA1.ns = 1 from rfl,
          show stA0.pn = 0 from rfl, show stA1.pn = 0 from rfl,
          show stA1.sid = stA0.sid from rfl,
          show stA0.rIdx = 1 from rfl, show stA1.rIdx = 1 from rfl]
        repeat (first
          | exact h_bT | exact h_bF | exact h_sA | exact h_sB | exact h_u0 | exact h_u1 | exact h_sn1
          | exact mem_nil_elim
          | refine mem_append_elim ?_ ?_
          | refine mem_cons_elim (h_in_eq 72 (by decide) h_72) ?_
          | refine mem_cons_elim (h_in_eq 74 (by decide) h_74) ?_
          | refine mem_cons_elim (h_in_eq 52 (by decide) h_stA0_rk) ?_
          | refine mem_cons_elim (h_in_eq 15 (by decide) h_15) ?_
          | refine mem_cons_elim (h_in_eq 55 (by decide) h_stA0_cks) ?_
          | refine mem_cons_elim (h_in_eq 89 (by decide) h_cks1) ?_
          | refine mem_cons_elim (h_in_eq 84 (by decide) h_sid) ?_
          | refine mem_cons_elim (h_in_eq 68 (by decide) h_spqr0) ?_
          | refine mem_cons_elim (h_in_eq 90 (by decide) h_spqr1) ?_
          | refine mem_cons_elim (h_in_eq 85 (by decide) h_empty.symm) ?_
          | refine mem_cons_elim (h_in_eq 40 (by decide) h_ck) ?_
          | refine mem_cons_elim (h_in 88 (by decide)) ?_
          | refine mem_cons_elim (h_in_eq 1 (by decide) h_1) ?_))
    have h_prefIds : ∀ t ∈ [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0] ++
        ([{ participant := "alice", state := stA0 }, { participant := "alice", state := stA1 }].flatMap
          trStateProxyRoots) ++ storedSecretsBase ++ [m0],
        ∃ id ∈ hsFalsePrefIds, lt id = t := by
      rw [h_sec]
      refine mem_append_elim (mem_append_elim (mem_append_elim ?_ ?_) ?_) ?_
      · exact mem_cons_elim (h_in_eq 18 (by decide) h_18)
          (mem_cons_elim (h_in_eq 19 (by decide) h_19)
            (mem_cons_elim (h_in_eq 79 (by decide) h_encMsg) mem_nil_elim))
      · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact mem_append_elim (h_pref_roots _ (.inl rfl)) (h_pref_roots _ (.inr rfl))
      · exact mem_cons_elim (h_in 99 (by decide))
          (mem_cons_elim (h_in 106 (by decide))
            (mem_cons_elim (h_in 113 (by decide))
              (mem_cons_elim (h_in 120 (by decide)) mem_nil_elim)))
      · exact mem_cons_elim (h_in_eq 16 (by decide) h_16) mem_nil_elim
    have hget_eq : ∀ {id : Nat} {t : DY.Bytes}, lt id = t →
        (btGet 8 hsFalse_idTree id).isSome = true →
        ∃ n, btGet 8 hsFalse_idTree id = some n ∧ n.term = t := by
      intro id t hlt his
      cases hg : btGet 8 hsFalse_idTree id with
      | none => rw [hg] at his; cases his
      | some n => exact ⟨n, rfl, by simpa [lt, lookupTerm, hg] using hlt⟩
    have h_ancIds : ∀ ls ∈ ([{ participant := "alice", state := stA0 }, { participant := "alice", state := stA1 }] : List (LocalState TRState)),
        ∃ p ∈ ([(40, 88)] : List (Nat × Nat)),
          (∃ na, btGet 8 hsFalse_idTree p.1 = some na ∧ na.term = (stateAnchorPair ls).1) ∧
          (∃ ns, btGet 8 hsFalse_idTree p.2 = some ns ∧ ns.term = (stateAnchorPair ls).2) := by
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl <;>
        exact ⟨(40, 88), List.mem_cons_self,
          hget_eq h_ck (by decide), hget_eq h_tail.symm (by decide)⟩
    have h_ptsIds : ∀ id ∈ ([16] : List Nat), lt id ∈ [m0] := by
      intro id hid; simp only [List.mem_singleton] at hid; subst hid; exact List.mem_singleton.mpr h_16
    rcases bobTrials_false_or_nil t6 with hbt | hbt
    · rw [hbt, Bool.and_eq_true, List.flatMap_nil, List.append_nil]
      refine ⟨noMemoCollisionBool_of_idsBool hsFalse_sound hsFalse_wire storedStates_t6
        visPrefix2_false_sends_pts.1 storedSecrets_t6 visPrefix2_false_sends_pts.2
        h_ptsIds h_ancIds h_prefIds (fun t ht => ?_) hsFalse_ids_check0, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨18, by decide, h_18⟩
      · exact ⟨19, by decide, h_19⟩
      · exact ⟨79, by decide, h_encMsg⟩
    · rw [hbt, Bool.and_eq_true,
        show [bobCtxOf keys1 stA0 key0].flatMap (trialTerms [DY.Spqr.zeroKey, key0] (encSig stA0 coins0 key0 m0)) =
          bobTrialTermsOf keys1 stA0 coins0 key0 m0 from bobTrialTermsOf_eq keys1 stA0 coins0 m0]
      refine ⟨noMemoCollisionBool_of_idsBool hsFalse_sound hsFalse_wire storedStates_t6
        visPrefix2_false_sends_pts.1 storedSecrets_t6 visPrefix2_false_sends_pts.2
        h_ptsIds h_ancIds h_prefIds (fun t ht => ?_) hsFalse_ids_check1,
        noMacForgeryBool_singleton _ _ _ _ _ _ _ _ _ _⟩
      have h_121 : lt 121 = kdfExtract DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 := by
        rw [show lt 121 = tKdf (lt 21) (lt 56) from lt_false 121 (.kdf 21 56), h_21, h_56]; rfl
      have h_122 : lt 122 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).cipherKey := by
        rw [show lt 122 = tKdf (lt 121) (lt 59) from lt_false 122 (.kdf 121 59), h_121, h_59]; rfl
      have h_124 : lt 124 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).macKey := by
        rw [show lt 124 = tKdf (lt 121) (lt 123) from lt_false 124 (.kdf 121 123),
          show lt 123 = tCat (lt 122) (lt 61) from lt_false 123 (.cat 122 61), h_121, h_122, h_61]; rfl
      have h_126 : lt 126 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).iv := by
        rw [show lt 126 = tKdf (lt 121) (lt 125) from lt_false 126 (.kdf 121 125),
          show lt 125 = tCat (lt 124) (lt 64) from lt_false 125 (.cat 124 64), h_121, h_124, h_64]; rfl
      have h_128 : lt 128 = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2).macKey
          (DY.Libsignal.PQXDH.serializedIk (dhPk ikA)) (DY.Libsignal.PQXDH.serializedIk (dhPk ikB))
          (encSig stA0 coins0 key0 m0).wire := by
        rw [show lt 128 = tTr8 (lt 127) from lt_false 128 (.tr8 127),
          show lt 127 = tKdf (lt 124) (lt 76) from lt_false 127 (.kdf 124 76), h_124, h_76]; rfl
      simp only [bobTrialTermsOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨18, by decide, h_18⟩
      · exact ⟨19, by decide, h_19⟩
      · exact ⟨79, by decide, h_encMsg⟩
      · exact ⟨36, by decide, h_rk⟩
      · exact ⟨40, by decide, h_ck⟩
      · exact ⟨44, by decide, h_pqr⟩
      · exact ⟨55, by decide, h_stA0_cks⟩
      · exact ⟨89, by decide, h_cks1⟩
      · exact ⟨122, by decide, h_122⟩
      · exact ⟨124, by decide, h_124⟩
      · exact ⟨126, by decide, h_126⟩
      · exact ⟨128, by decide, h_128⟩
      · exact ⟨60, by decide, h_60⟩
      · exact ⟨63, by decide, h_63⟩
      · exact ⟨66, by decide, h_66⟩
      · exact ⟨78, by decide, h_78⟩
      · exact ⟨16, by decide, h_16⟩

@[expose] def bytesTag (b : DY.Bytes) : Nat :=
  if (b.view? DY.Random.Random).isSome then 0
  else if (b.view? DY.Literal.Literal.SubF).isSome then 1
  else if (b.view? DY.Concat.Concat.SubF).isSome then 2
  else if (b.view? DY.DiffieHellman.DhPk.SubF).isSome then 3
  else if (b.view? DY.DiffieHellman.Dh.SubF).isSome then 4
  else if (b.view? DY.KdfExtract.KdfExtract.SubF).isSome then 5
  else if (b.view? DY.SymEnc.Enc.SubF).isSome then 6
  else if (b.view? DY.Trunc.Trunc8.SubF).isSome then 7
  else if (b.view? DY.X25519.Variant.SubF).isSome then 9
  else if (b.view? DY.PQKem.Pk.SubF).isSome then 10
  else if (b.view? DY.PQKem.Encap.SubF).isSome then 11
  else if (b.view? DY.PQKem.SharedSecret.SubF).isSome then 12
  else if (b.view? DY.Signature.Vk.SubF).isSome then 13
  else if (b.view? DY.Signature.Sign.SubF).isSome then 14
  else if (b.view? DY.Spqr.InitState.SubF).isSome then 15
  else if (b.view? DY.Spqr.ChainKey.SubF).isSome then 16
  else if (b.view? DY.Spqr.SendState.SubF).isSome then 17
  else if (b.view? DY.Spqr.SendKey.SubF).isSome then 18
  else if (b.view? DY.Spqr.SendMsg.SubF).isSome then 19
  else if (b.view? DY.Spqr.RecvState.SubF).isSome then 20
  else if (b.view? DY.Spqr.RecvKey.SubF).isSome then 21
  else if (b.view? DY.TrWire.TrWireMsg.SubF).isSome then 22
  else if (b.view? DY.PQKem.RejKey.SubF).isSome then 23
  else 24

class SubBytesTag (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F] where
  tag : Nat
  tag_pack : ∀ x : DY.BytesView F, bytesTag x.pack = tag

instance : SubBytesTag DY.Random.Random :=
  ⟨0, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Literal.Literal.SubF :=
  ⟨1, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Concat.Concat.SubF :=
  ⟨2, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.DiffieHellman.DhPk.SubF :=
  ⟨3, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.DiffieHellman.Dh.SubF :=
  ⟨4, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.KdfExtract.KdfExtract.SubF :=
  ⟨5, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.SymEnc.Enc.SubF :=
  ⟨6, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Trunc.Trunc8.SubF :=
  ⟨7, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.X25519.Variant.SubF :=
  ⟨9, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.PQKem.Pk.SubF :=
  ⟨10, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.PQKem.Encap.SubF :=
  ⟨11, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.PQKem.SharedSecret.SubF :=
  ⟨12, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Signature.Vk.SubF :=
  ⟨13, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Signature.Sign.SubF :=
  ⟨14, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.InitState.SubF :=
  ⟨15, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.ChainKey.SubF :=
  ⟨16, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.SendState.SubF :=
  ⟨17, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.SendKey.SubF :=
  ⟨18, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.SendMsg.SubF :=
  ⟨19, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.RecvState.SubF :=
  ⟨20, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.Spqr.RecvKey.SubF :=
  ⟨21, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.TrWire.TrWireMsg.SubF :=
  ⟨22, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩
instance : SubBytesTag DY.PQKem.RejKey.SubF :=
  ⟨23, fun _ => by simp only [bytesTag, DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl⟩

@[simp] theorem bytesTag_pack {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    [SubBytesTag F] (x : DY.BytesView F) : bytesTag x.pack = SubBytesTag.tag F :=
  SubBytesTag.tag_pack x

theorem pack_ne_pack {F₁ F₂ : Type → Type} [DY.SubBytesFunctor F₁] [DY.BytesFunctor.Has F₁] [SubBytesTag F₁]
    [DY.SubBytesFunctor F₂] [DY.BytesFunctor.Has F₂] [SubBytesTag F₂] (x : DY.BytesView F₁) (y : DY.BytesView F₂)
    (hne : SubBytesTag.tag F₁ ≠ SubBytesTag.tag F₂ := by decide) :
    x.pack ≠ y.pack :=
  fun h => hne (by rw [← bytesTag_pack x, ← bytesTag_pack y, h])

theorem view_pack_none {F₁ F₂ : Type → Type} [DY.SubBytesFunctor F₁] [DY.BytesFunctor.Has F₁] [SubBytesTag F₁]
    [DY.SubBytesFunctor F₂] [DY.BytesFunctor.Has F₂] [SubBytesTag F₂] (x : DY.BytesView F₁)
    (hne : SubBytesTag.tag F₁ ≠ SubBytesTag.tag F₂ := by decide) :
    (x.pack).view? F₂ = none := by
  have hp := DY.Bytes.pack_view? F₂ x.pack
  cases hv : (x.pack).view? F₂ with
  | none => rfl
  | some y => rw [hv] at hp; exact absurd hp.symm (pack_ne_pack x y hne)

@[simp] theorem bytesTag_randTerm (idx sz : Nat) : bytesTag (randTerm idx sz) = 0 :=
  bytesTag_pack ({ timestamp := idx, size := sz } : DY.Random.Random DY.Bytes)
@[simp] theorem bytesTag_lit (bs : ByteArray) : bytesTag (literalToBytes bs) = 1 :=
  bytesTag_pack ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes)
@[simp] theorem bytesTag_concat (a b : DY.Bytes) : bytesTag (concat a b) = 2 :=
  bytesTag_pack ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes)
@[simp] theorem bytesTag_dhPk (sk : DY.Bytes) : bytesTag (dhPk sk) = 3 :=
  bytesTag_pack ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
@[simp] theorem bytesTag_kdf (s m : DY.Bytes) : bytesTag (kdfExtract s m) = 5 :=
  bytesTag_pack ({ salt := s, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)
@[simp] theorem bytesTag_symEnc (k iv m : DY.Bytes) : bytesTag (symEnc k iv m) = 6 :=
  bytesTag_pack ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes)
@[simp] theorem bytesTag_trunc8 (a : DY.Bytes) : bytesTag (trunc8 a) = 7 :=
  bytesTag_pack ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes)
@[simp] theorem bytesTag_kemPk (sk : DY.Bytes) : bytesTag (kemPk sk) = 10 :=
  bytesTag_pack ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes)
@[simp] theorem bytesTag_kemEncap_fst (pk e : DY.Bytes) : bytesTag (kemEncap pk e).1 = 11 :=
  bytesTag_pack ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes)
@[simp] theorem bytesTag_kemEncap_snd (pk e : DY.Bytes) : bytesTag (kemEncap pk e).2 = 12 :=
  bytesTag_pack ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes)
@[simp] theorem bytesTag_vk (sk : DY.Bytes) : bytesTag (vk sk) = 13 :=
  bytesTag_pack ({ sk := sk } : DY.Signature.Vk.SubF DY.Bytes)
@[simp] theorem bytesTag_sign (sk n m : DY.Bytes) : bytesTag (sign sk n m) = 14 :=
  bytesTag_pack ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes)
@[simp] theorem bytesTag_spqrInit (a p : DY.Bytes) : bytesTag (spqrInit a p) = 15 :=
  bytesTag_pack ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes)
@[simp] theorem bytesTag_spqrChainKey (a p i : DY.Bytes) : bytesTag (spqrChainKey a p i) = 16 :=
  bytesTag_pack ({ authKey := a, params := p, idx := i } : DY.Spqr.ChainKey.SubF DY.Bytes)
@[simp] theorem bytesTag_spqrSendState (st c : DY.Bytes) : bytesTag (spqrSend st c).1 = 17 :=
  bytesTag_pack ({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes)
@[simp] theorem bytesTag_spqrSendMsg (st c : DY.Bytes) : bytesTag (spqrSend st c).2.2 = 19 :=
  bytesTag_pack ({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes)
@[simp] theorem bytesTag_trWireMsg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) : bytesTag (trWireMsg v rk c pc ct pq ev) = 22 := by
  unfold trWireMsg; exact bytesTag_pack _
@[simp] theorem bytesTag_kemRejKey (sk ct : DY.Bytes) : bytesTag (kemRejKey sk ct) = 23 :=
  bytesTag_pack ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes)

theorem ai_lit_eq (bs : ByteArray) : assumedInjective (literalToBytes bs) = false := by
  simp only [assumedInjective, literalToBytes, DY.Literal.Literal.SubF.pack, DY.Bytes.view?_pack_cross]; rfl
theorem ai_lit_pack_eq (b : ByteArray) :
    assumedInjective (({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack) = false :=
  ai_lit_eq b
theorem ai_concat_eq (a c : DY.Bytes) : assumedInjective (concat a c) = false := by
  simp only [assumedInjective, concat, DY.Concat.Concat.SubF.pack, DY.Bytes.view?_pack_cross]; rfl
theorem ai_trWire_eq (ver : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) : assumedInjective (trWireMsg ver rk c pc ct pq ev) = false := by
  simp only [assumedInjective, trWireMsg, DY.TrWire.TrWireMsg.SubF.pack, DY.Bytes.view?_pack_cross]; rfl
theorem ai_trWire_pack_eq (w : DY.TrWire.TrWireMsg.SubF DY.Bytes) : assumedInjective w.pack = false := by
  simp only [assumedInjective, DY.TrWire.TrWireMsg.SubF.pack, DY.Bytes.view?_pack_cross]; rfl
theorem ai_kdfExtract_eq (k m : DY.Bytes) : assumedInjective (kdfExtract k m) = true := by
  simp only [assumedInjective, kdfExtract, DY.KdfExtract.KdfExtract.SubF.pack,
    DY.BytesView.view_pack, DY.Bytes.view?_pack_cross]; rfl
theorem x25519Key_dhPk_eq (sk : DY.Bytes) : DY.X25519.normalizeX25519Key (dhPk sk) = dhPk sk :=
  Symbolic.Proofs.DyWP.ComposedWP.normalizeX25519Key_dhPk sk
theorem length_hmac_symbolic_bridge (k m : DY.Bytes) : (DY.Libsignal.TripleRatchet.hmac k m).length = 32 := by
  simp only [DY.Libsignal.TripleRatchet.hmac, kdfExtract]
  rw [DY.Bytes.length.eq, DY.KdfExtract.KdfExtract.SubF.length_eq_1]
theorem trunc8Length_eq_8 : DY.Trunc.trunc8Length = 8 := by rfl
theorem spqrHeaded_computeMac_bridge (mk ikS ikR wire : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.spqrHeaded (computeMac mk ikS ikR wire) = false := by
  simp only [DY.Libsignal.Composed.Refinement.spqrHeaded, computeMac, trunc8,
    DY.Trunc.Trunc8.SubF.pack, DY.Bytes.view?_pack_cross]; rfl
theorem canonicalVariation_eq : DY.TrWire.canonicalVariation =
    ⟨4, [], 0, 0, [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0]⟩ := by rfl

@[simp] theorem concatPrefixes_nil (s : DY.Bytes) : concatPrefixes [] s = s := by
  rw [Comparse.concatPrefixes_eq_1]; rfl
@[simp] theorem concatPrefixes_cons (p : DY.Bytes) (ps : List DY.Bytes) (s : DY.Bytes) :
    concatPrefixes (p :: ps) s = concat p (concatPrefixes ps s) := by
  rw [Comparse.concatPrefixes_eq_1, List.foldr_cons, ← Comparse.concatPrefixes_eq_1,
    DY.Comparse.bytesLike_concat]
theorem concatPrefixes_append_eq : ∀ (ps₁ ps₂ : List DY.Bytes) (s : DY.Bytes),
    concatPrefixes ps₁ (concatPrefixes ps₂ s) = concatPrefixes (ps₁ ++ ps₂) s
  | [], _, _ => by simp only [List.nil_append, concatPrefixes_nil]
  | p :: ps₁, ps₂, s => by
    simp only [List.cons_append, concatPrefixes_cons, concatPrefixes_append_eq ps₁ ps₂ s]

theorem bool_serialize_singleton (b : Bool) : ∃ ba : ByteArray, ba.size = 1 ∧
      (bool (Bytes := DY.Bytes)).serialize b = [literalToBytes ba] := by
  refine ⟨if b then ⟨#[1]⟩ else ⟨#[0]⟩, by cases b <;> rfl, ?_⟩
  rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray]
theorem slowNat_serialize_zero :
    (slowNat (Bytes := DY.Bytes)).serialize 0 = (bool (Bytes := DY.Bytes)).serialize false :=
  Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero
theorem slowNat_serialize_succ (n : Nat) :
    (slowNat (Bytes := DY.Bytes)).serialize (n + 1) =
      (bool (Bytes := DY.Bytes)).serialize true ++ (slowNat (Bytes := DY.Bytes)).serialize n :=
  Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ n
theorem slowBytes_serialize_eq (b : DY.Bytes) :
    (slowBytes (Bytes := DY.Bytes)).serialize b =
      (slowNat (Bytes := DY.Bytes)).serialize (_root_.Comparse.BytesLike.length b) ++ [b] :=
  Comparse.NonExtensibleMessageFormat.slowBytes_serialize b
theorem slowString_serialize_eq (s : String) :
    (slowString (Bytes := DY.Bytes)).serialize s =
      (slowNat (Bytes := DY.Bytes)).serialize s.utf8ByteSize ++ [literalToBytes s.toUTF8] := by
  rw [Comparse.NonExtensibleMessageFormat.slowString_serialize, DY.Comparse.bytesLike_fromByteArray,
    String.toUTF8_eq_toByteArray]
theorem uint32_serialize_singleton (x : UInt32) : ∃ b : ByteArray, b.size = 4 ∧
      (uint32 (Bytes := DY.Bytes)).serialize x = [literalToBytes b] := by
  refine ⟨⟨#[UInt8.ofNat (x.toNat % 256), UInt8.ofNat ((x.toNat / 256) % 256),
    UInt8.ofNat ((x.toNat / 256 / 256) % 256), UInt8.ofNat ((x.toNat / 256 / 256 / 256) % 256)]⟩, rfl, ?_⟩
  rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray]
theorem recvChain_serialize_eq (c : RecvChain) :
    (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize c =
      slowBytes.serialize c.ratchetKey ++ (slowBytes.serialize c.chainKey ++
        (uint32.serialize c.index ++ slowNat.serialize c.rIdx)) := by
  simp only [DY.Comparse.ParseableSerializeableNE.mf,
    Comparse.NonExtensibleMessageFormat.triviallyIsomorphic_serialize,
    Comparse.NonExtensibleMessageFormat.prod_serialize]
theorem recvList_serialize_nil :
    (list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize [] = literalToBytes .empty := by
  rw [Comparse.ExtensibleMessageFormat.list_serialize_nil, DY.Comparse.bytesLike_empty]
theorem recvList_serialize_cons (d : RecvChain) (cs : List RecvChain) :
    (list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize (d :: cs) =
      concatPrefixes ((DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize d)
        ((list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs) :=
  Comparse.ExtensibleMessageFormat.list_serialize_cons _ d cs
theorem serialize_local_pqxdh_eq_bridge (ls : LocalState PQXDHState) : (DY.Comparse.serialize ls : DY.Bytes) =
      concatPrefixes (slowString.serialize ls.participant ++
        (bool.serialize ls.state.kind.toBits.1 ++ bool.serialize ls.state.kind.toBits.2)) ls.state.sk := by
  rw [DY.PersistentLocalState.LocalState.serialize_eq, DY.Comparse.serialize_eq_1]
  simp only [DY.Comparse.ParseableSerializeable.mf,
    Comparse.ExtensibleMessageFormat.triviallyIsomorphic_serialize,
    Comparse.ExtensibleMessageFormat.prod_serialize,
    Comparse.ExtensibleMessageFormat.bytes_serialize,
    concatPrefixes_append_eq]
theorem serialize_local_tr_eq_bridge (ls : LocalState TRState) :
    (DY.Comparse.serialize ls : DY.Bytes) = concatPrefixes
        (slowString.serialize ls.participant ++ (slowString.serialize ls.state.peer ++
          (slowBytes.serialize ls.state.myIk ++ (slowBytes.serialize ls.state.peerIk ++
            (slowBytes.serialize ls.state.rk ++ (slowBytes.serialize ls.state.dhs ++
              (slowBytes.serialize ls.state.cks ++ (uint32.serialize ls.state.ns ++
                (uint32.serialize ls.state.pn ++ (slowBytes.serialize ls.state.sid ++
                  (bool.serialize ls.state.initiator ++ (slowNat.serialize ls.state.rIdx ++
                    slowBytes.serialize ls.state.spqr))))))))))))
        ((list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv) := by
  rw [DY.PersistentLocalState.LocalState.serialize_eq, DY.Comparse.serialize_eq_1]
  simp only [DY.Comparse.ParseableSerializeable.mf,
    Comparse.ExtensibleMessageFormat.triviallyIsomorphic_serialize,
    Comparse.ExtensibleMessageFormat.prod_serialize,
    concatPrefixes_append_eq]

theorem alice_utf8_sizes : "alice".utf8ByteSize = 5 ∧ "alice".toUTF8.size = 5 := by decide
theorem bob_utf8_sizes : "bob".utf8ByteSize = 3 ∧ "bob".toUTF8.size = 3 := by decide

theorem ofByteArray_pqxdhLabel_props :
    (ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8).head? = some 0x57#8 ∧
    (ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8).length ≠ 64 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem ofByteArray_whisperRatchet_props :
    (ofByteArray "WhisperRatchet".toUTF8).head? = some 0x57#8 ∧
    (ofByteArray "WhisperRatchet".toUTF8).length ≠ 64 := ⟨by decide +kernel, by decide +kernel⟩

theorem ofByteArray_whisperMessageKeys_props :
    (ofByteArray "WhisperMessageKeys".toUTF8).head? = some 0x57#8 ∧
    (ofByteArray "WhisperMessageKeys".toUTF8).length ≠ 64 := ⟨by decide +kernel, by decide +kernel⟩

theorem setupPublic_0_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 0 = dhPk (randTerm 0 32) := by rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_1_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 1 = vk (randTerm 0 32) := by rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_2_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 2 = dhPk (randTerm 5 32) := by rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_3_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 3 = vk (randTerm 5 32) := by rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_4_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 4 = dhPk (randTerm 10 32) := by rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_5_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 5 = sign (randTerm 5 32) (randTerm 11 64) (DY.Libsignal.PQXDH.encodeEC (dhPk (randTerm 10 32))) := by
  rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl
theorem setupPublic_6_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 6 = kemPk (randTerm 16 64) := Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe
theorem setupPublic_7_bridge (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 7 = sign (randTerm 5 32) (randTerm 17 64) (DY.Libsignal.PQXDH.encodeKEM (kemPk (randTerm 16 64))) := by
  rw [setupPublic, setupSent_eq r hNe]; cases r.withOpk <;> rfl

theorem spqrSend_spqrInit_key_eq (a p coins : DY.Bytes) :
    (spqrSend (spqrInit a p) coins).2.1 = spqrChainKey a p (DY.Spqr.encodeSpqrIndexTerm 1) := by
  simp [spqrSend, spqrInit, DY.BytesView.view_pack]
theorem spqrSend_after_send_key_eq (st c c' : DY.Bytes) :
    (spqrSend (spqrSend st c).1 c').2.1 = ({ st := (spqrSend st c).1, coins := c' } : DY.Spqr.SendKey.SubF DY.Bytes).pack := by
  dsimp only [spqrSend]
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _]
theorem spqrRecv_spqrInit_spqrB2A_eq_bridge {pqr pq st' own : DY.Bytes} {idx : UInt32}
    (h : spqrRecv (spqrInit pqr spqrB2A) pq idx = some (st', own)) :
    own = if idx = 0 then DY.Spqr.zeroKey else spqrChainKey pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm idx) := by
  have hdir : DY.Spqr.spqrParamsDir? spqrB2A = some .b2a := by
    simp [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams,
      DY.Spqr.Direction.toByte, DY.Literal.bytesToLiteral, DY.Literal.literalToBytes, DY.BytesView.view_pack]
  simp only [spqrRecv, spqrInit, DY.BytesView.view_pack, hdir] at h
  split at h
  · contradiction
  · injection h with hpair; injection hpair with _ hown; exact hown.symm

@[simp] theorem length_nil_eq : (DY.Trace.nil : DY.ExecTrace).length = 0 := DY.Trace.length_eq_1
@[simp] theorem length_append_entry_eq {T : Type} [DY.ExecTraceTypes.Has T]
    (tr : DY.ExecTrace) (x : T) : (tr.append x).length = tr.length + 1 := by
  rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
theorem not_eventLoggedAt_nil {E : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    {ev : E} {j : Nat} (h : (DY.Trace.nil : DY.ExecTrace).EventLoggedAt ev j) : False := by
  rw [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?] at h
  simp only [DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h
theorem getMessageSentAt_eq_at? (tr : DY.ExecTrace) (i : Nat) : tr.getMessageSentAt i =
      match (tr.at? i : Option DY.Network.ExecEntryT) with
      | some ⟨m⟩ => some m
      | none => none := by
  rw [DY.Trace.getMessageSentAt_eq_1]
  rcases (tr.at? i : Option DY.Network.ExecEntryT) with _ | ⟨m⟩ <;> rfl
theorem eventLoggedAt_eq_at? {E : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (tr : DY.ExecTrace) (ev : E) (j : Nat) :
    tr.EventLoggedAt ev j = ((tr.at? j : Option (DY.ProtocolEvent.ExecEntryT E)) = some ⟨ev⟩) :=
  DY.Trace.EventLoggedAt_eq_1 ev j tr
theorem eventLoggedAt_iff_at? (E : Type) [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (tr : DY.ExecTrace) (ev : E) (j : Nat) :
    tr.EventLoggedAt ev j ↔ (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT E)) = some ⟨ev⟩ :=
  (DY.Trace.EventLoggedAt_eq_1 ev j tr).to_iff
theorem getEventAt_eq_at? (E : Type) [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (tr : DY.ExecTrace) (j : Nat) :
    tr.getEventAt E j =
      match (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT E)) with
      | some ⟨ev⟩ => some ev
      | none => none := by
  rw [DY.Trace.getEventAt_eq_1]
  rcases (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT E)) with _ | ⟨ev⟩ <;> rfl
theorem traceful_run_bind_snd {α β : Type} (x : DY.Traceful α) (f : α → DY.Traceful β) (tr : DY.ExecTrace) :
    ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val
      | none => (x.run tr).2.val := by
  rw [DY.Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl
@[simp] theorem traceful_run_pure_fst {α : Type} (a : α) (tr : DY.ExecTrace) :
    ((pure a : DY.Traceful α).run tr).1 = some a := by
  rw [DY.Traceful.run_pure]
@[simp] theorem traceful_run_pure_snd {α : Type} (a : α) (tr : DY.ExecTrace) :
    ((pure a : DY.Traceful α).run tr).2.val = tr := by
  rw [DY.Traceful.run_pure]
@[simp] theorem traceful_run_failure_fst {α : Type} (tr : DY.ExecTrace) :
    ((failure : DY.Traceful α).run tr).1 = none := by
  rw [DY.Traceful.run_failure]
@[simp] theorem traceful_run_failure_snd {α : Type} (tr : DY.ExecTrace) :
    ((failure : DY.Traceful α).run tr).2.val = tr := by
  rw [DY.Traceful.run_failure]
@[simp] theorem monadLift_err_fst_eq {α : Type} (x : DY.Err α) (tr : DY.ExecTrace) :
    ((liftM x : DY.Traceful α).run tr).1 = DY.Libsignal.PQXDH.errToOption x := by
  rw [DY.Traceful.run_monadLift_err]; cases x <;> rfl
@[simp] theorem monadLift_err_snd_eq {α : Type} (x : DY.Err α) (tr : DY.ExecTrace) :
    ((liftM x : DY.Traceful α).run tr).2.val = tr := by
  rw [DY.Traceful.run_monadLift_err]
theorem storeLocalState_tr_snd_eq (p : DY.Participant) (st : DY.Libsignal.TripleRatchet.TRState) (tr : DY.ExecTrace) :
    ((storeLocalState p st).run tr).2.val =
      tr.append (⟨({ participant := p, state := st } : LocalState DY.Libsignal.TripleRatchet.TRState)⟩ :
        DY.PersistentGlobalState.State.ExecEntryT (LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
theorem storeLocalState_pq_snd_eq (p : DY.Participant) (st : PQXDHState) (tr : DY.ExecTrace) :
    ((storeLocalState p st).run tr).2.val = tr.append (⟨({ participant := p, state := st } : LocalState PQXDHState)⟩ :
        DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState)) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
theorem aliceStart_cont_run_snd_eq (tr : DY.ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    ((do
      let dhsA ← DY.Random.genRand 32
      let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
      let stA : DY.Libsignal.TripleRatchet.TRState := {
        peer := b, myIk := DY.Libsignal.PQXDH.serializedIk o.ikA,
        peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB, rk := rkA, dhs := dhsA,
        cks := cksA, ns := 0, pn := 0,
        sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
        initiator := true, rIdx := 1,
        recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
        spqr := DY.Spqr.spqrInit o.keys.pqr spqrA2B }
      let _ ← DY.Network.sendMessage o.ek
      let _ ← DY.Network.sendMessage o.ct
      let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
      DY.ProtocolEvent.logEvent
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
      DY.ProtocolEvent.logEvent
        (DY.Libsignal.TripleRatchet.TREvent.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk)
      DY.ProtocolEvent.logEvent (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
      storeLocalState a stA).run
      ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨32⟩ : DY.Random.ExecEntryT))).2.val =
    let dhsA := randTerm (tr.length + 2) 32
    let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
    let stA : DY.Libsignal.TripleRatchet.TRState := {
      peer := b, myIk := DY.Libsignal.PQXDH.serializedIk o.ikA,
      peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB, rk := rkA, dhs := dhsA,
      cks := cksA, ns := 0, pn := 0,
      sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
      initiator := true, rIdx := 1,
      recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
      spqr := DY.Spqr.spqrInit o.keys.pqr spqrA2B }
    ((((((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨o.ek⟩ : DY.Network.ExecEntryT)).append
      (⟨o.ct⟩ : DY.Network.ExecEntryT)).append
      (⟨DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩ :
        DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)).append
      (⟨DY.Libsignal.TripleRatchet.TREvent.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent)).append
      (⟨DY.Libsignal.Composed.ComposedEvent.HandshakeSession (stA.sessionInfo a) (tr.length + 5)⟩ :
        DY.ProtocolEvent.ExecEntryT DY.Libsignal.Composed.ComposedEvent)).append
      (⟨{ participant := a, state := stA }⟩ : DY.PersistentGlobalState.State.ExecEntryT
          (LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  simp only [DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1,
    DY.Libsignal.TripleRatchet.traceLength,
    DY.ProtocolEvent.logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure,
    DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rfl
theorem logEvent_snd_eq {E : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (ev : E) (tr : DY.ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
theorem getEntry_run_eq (E : Type) [DY.ExecTraceTypes.Has E] (idx : Nat) (tr : DY.ExecTrace) :
    ((DY.getEntry idx : DY.Traceful E).run tr).1 = (tr.at? idx : Option E) ∧
    ((DY.getEntry idx : DY.Traceful E).run tr).2.val = tr := by
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk, and_self]
theorem receiveMessage_fst_eq (idx : Nat) (tr : DY.ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 = tr.getMessageSentAt idx := by
  rw [DY.Network.receiveMessage_eq_1, DY.Trace.getMessageSentAt_eq_1, DY.Traceful.run_bind,
    DY.getEntry_eq_1, DY.Traceful.run_mk]
  rcases (tr.at? idx : Option DY.Network.ExecEntryT) with _ | ⟨t⟩ <;> simp [DY.Traceful.run_pure]
theorem requireTracePredicate_run_eq (P : DY.ExecTrace → Bool) (tr : DY.ExecTrace) :
    ((DY.Libsignal.PQXDH.guardTrace P).run tr).1 = (if P tr then some () else none) ∧
    ((DY.Libsignal.PQXDH.guardTrace P).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace
  simp only [DY.Traceful.run_mk, and_self]
theorem getGlobalState_snd_eq {StateT : Type}
    [DY.ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT StateT)] (i : Nat) (tr : DY.ExecTrace) :
    (((DY.PersistentGlobalState.getGlobalState i : DY.Traceful StateT)).run tr).2.val = tr := by
  rw [DY.PersistentGlobalState.getGlobalState_eq_1, traceful_run_bind_snd,
    (getEntry_run_eq (DY.PersistentGlobalState.State.ExecEntryT StateT) i tr).2]
  split <;> simp [DY.Traceful.run_pure]
theorem getLocalState_snd_eq {StateT : Type} [DY.ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT StateT)]
    (me : DY.Participant) (i : Nat) (tr : DY.ExecTrace) :
    (((DY.PersistentLocalState.getLocalState me i : DY.Traceful StateT)).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, traceful_run_bind_snd, getGlobalState_snd_eq]
  split
  · rw [traceful_run_bind_snd]
    unfold _root_.guard
    split
    · rw [DY.Traceful.run_pure]; dsimp only
      split <;> simp [DY.Traceful.run_pure, DY.Traceful.run_failure]
    · split <;> simp [DY.Traceful.run_pure, DY.Traceful.run_failure]
  · rfl
theorem genRand_snd_eq (n : Nat) (tr : DY.ExecTrace) : ((DY.Random.genRand n : DY.Traceful DY.Bytes).run tr).2.val =
      tr.append (⟨n⟩ : DY.Random.ExecEntryT) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]

theorem run_sendMessage_bind_snd {α : Type} (msg : DY.Bytes) (f : Nat → DY.Traceful α) (tr : DY.ExecTrace) :
    ((DY.Network.sendMessage msg >>= f).run tr).2.val =
      ((f tr.length).run (tr.append (⟨msg⟩ : DY.Network.ExecEntryT))).2.val := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk]

theorem messageEncrypt_cont_run_snd_eq (tr₂ : DY.ExecTrace) (me : DY.Participant)
    (sIdx : Nat) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) (pqSalt : DY.Bytes) :
    let m := randTerm tr₂.length 32
    let coins := randTerm (tr₂.length + 1) cl
    let spqr' := (DY.Spqr.spqrSend stA.spqr coins).1
    let key := (DY.Spqr.spqrSend stA.spqr coins).2.1
    let pqMsg := (DY.Spqr.spqrSend stA.spqr coins).2.2
    let trPre := ((tr₂.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨cl⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : DY.Network.ExecEntryT)
    let cks' := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).1
    let seed := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
    let keys := DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed
    let ct := DY.SymEnc.symEnc keys.cipherKey keys.iv m
    let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk stA.dhs) stA.ns stA.pn ct pqMsg
    let mac := DY.Libsignal.TripleRatchet.computeMac keys.macKey stA.myIk stA.peerIk wire
    let out := DY.Concat.concat wire mac
    let stA' : DY.Libsignal.TripleRatchet.TRState :=
      { stA with cks := cks', ns := stA.ns + 1, spqr := spqr' }
    ((do
      DY.ProtocolEvent.logEvent
        (DY.Libsignal.TripleRatchet.TREvent.Sent me stA.peer (DY.DiffieHellman.dhPk stA.dhs) stA.ns m)
      let _ ← DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (stA.sessionInfo me) .sender
        seed pqSalt stA.ns stA.rIdx sIdx stA'
      DY.Network.sendMessage (DY.Concat.concat wire mac)).run trPre).2.val =
    (((trPre.append (⟨DY.Libsignal.TripleRatchet.TREvent.Sent me stA.peer (DY.DiffieHellman.dhPk stA.dhs) stA.ns m⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent)).append
      (⟨DY.Libsignal.TripleRatchet.TREvent.MessageKey (stA.sessionInfo me) .sender seed pqSalt stA.ns stA.rIdx sIdx⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent)).append
      (⟨{ participant := me, state := stA' }⟩ : DY.PersistentGlobalState.State.ExecEntryT
          (LocalState DY.Libsignal.TripleRatchet.TRState))).append
      (⟨out⟩ : DY.Network.ExecEntryT) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.Libsignal.TripleRatchet.logMessageKeyAndStore,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
