/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.ALaCarte.Ordering
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.Comparse.Basic
import DyLeanLemmas.Comparse.Formats.Basic
import DyLeanLemmas.Comparse.Formats.Derived
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake

/-!
# Bob Session-Start Non-Collision for `withOpk`

Discharges `¬ BobSessionStartCollidesOrImplicitRejectsOn` for the `withOpk = true` PQXDH + Triple
Ratchet handshake trace via certified table checkers and `decide +kernel`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

open DY.Libsignal.Composed.Refinement (ProtocolSetup assumedInjective randTerm)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.PersistentLocalState (LocalState)
open Symbolic.Swarm.CREF
  (b1_setupTrace_eq b1_setupRandomsAt_eq b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_setupTr5
   b1_NetE b1_RndE b1_EvE b1_StE)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_append_of_lt)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open _root_.Comparse (concatPrefixes)
open _root_.Comparse.NonExtensibleMessageFormat (bool slowNat slowString uint32)
open DY.Literal (literalToBytes)
open DY.Concat (concat)
open DY.DiffieHellman (dhPk)
open DY.KdfExtract (kdfExtract)
open DY.SymEnc (symEnc symDec)
open DY.Trunc (trunc8)
open DY.X25519 (x25519TorsionVariant normalizeX25519Key)
open DY.PQKem (kemPk kemEncap kemDecap)
open DY.Signature (vk sign)
open DY.Spqr (spqrInit spqrChainKey spqrSend spqrRecv)
open DY.Libsignal.TripleRatchet (TRState parseTrSignalMsg computeMac spqrA2B)
open DY.Libsignal.Composed.Refinement
  (setupPublic setupSecret setupSent setupRandoms storedStates storedSecrets bobTrials trialTerms
   runTrace honestSaltsOf BobSessionStartCollidesOrImplicitRejectsOn
   prefixTerms principalTerms plaintextTerms newIndices newRandoms lastSent exposures)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB keysOpk dhsAOpk oOpk stA0Opk stA1Opk coins0Opk key0Opk m0Opk
   t4Opk t5Opk t6Opk t4Opk_length t5Opk_length recv7Opk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (encSig encMsg parse_encMsg aliceTrOpk aliceTrOpt encTr NetE RndE StT EvP EvT EvC)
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
  (msPrefix2 mySem_eq_comp ghostOf visPrefix2Comp vis1Comp vis2Comp visEncStep
   setupTrace_true_eq runTrace_msPrefix2_true aliceVis_kind_of_mem exposures_kind_eq_leak)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
  (p0Fields honestPreKeyRep p0_pkId_true p0_spqrIdx_true honestSalts_msPrefix2_true
   bobCtxOf bobTrialTermsOf bobTrials_honest_or_nil bobTrialTermsOf_eq storedSecretsBase)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tVar
   tKemPk tKemEnc tKemSS tVk tSig
   tSInit tSSendSt tSSendK tSSendM tSRecvSt tSRecvK tSChain tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (BinTree NodeSkel CertNode CertTable MemoRec IdTreeSound SeenSound
   btGet btGet_mem btMapTerm btMapSkelTerm btMapTerm_eq_imp
   skelTerm lookupTerm lookupBytes collectFromId seenSound_empty collectFromId_sound)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
  (b00 b01 b02 b03 b05 bU32_0 bU32_1 bZ32 bFF32 bAlice bBob bPqxdhInfo bRatchetInfo bMsgKeysInfo)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07 (dh_10_0)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake
  (hsTrueTable hsTrue_idTree hsTrue_wire hsTrue_sound)

/-! ## Private Trace-Filter & Ordering Helpers -/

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

private theorem bobTrials_true_or_nil (tr : DY.ExecTrace) :
    bobTrials (mkRecords true) tr (p0Fields true) (honestPreKeyRep true) (encSig stA0Opk coins0Opk key0Opk m0Opk) = [] ∨
    bobTrials (mkRecords true) tr (p0Fields true) (honestPreKeyRep true)
      (encSig stA0Opk coins0Opk key0Opk m0Opk) = [bobCtxOf keysOpk stA0Opk key0Opk] := by
  have hNe : (mkRecords true).alice ≠ (mkRecords true).bob := by show "alice" ≠ "bob"; decide
  exact bobTrials_honest_or_nil (dhsA := dhsAOpk) (ekTs := 26) (entTs := 27) (opk := some opkB) p0_spqrIdx_true
    (by rw [setupPublic, setupSent_eq _ hNe]; rfl)
    (by rw [setupPublic, setupSent_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by rw [p0_pkId_true]; unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.opkSecTerm
        rw [setupSecret, setupRandoms_eq _ hNe]; rfl)
    (by simp [honestPreKeyRep, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4Opk_length]; rfl)
    (by simp [honestPreKeyRep, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4Opk_length]; rfl)
    (by simp [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, t4Opk_length]; rfl)
    rfl rfl rfl rfl recv7Opk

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

private theorem dh_of_le {a b : DY.Bytes} (h : b ≤ a) :
    DY.DiffieHellman.dh (dhPk a) b = tDh (tDhPk a) b := by
  simp only [DY.DiffieHellman.dh, dhPk, tDh, tDhPk, DY.BytesView.view_pack, h, ↓reduceIte]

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

private theorem storedStates_t6Opk :
    storedStates (mkRecords true) t6Opk =
      [{ participant := "alice", state := stA0Opk }, { participant := "alice", state := stA1Opk }] := by
  let stList (tr : DY.ExecTrace) : List (LocalState TRState) :=
    (newIndices t4Opk tr).filterMap fun i =>
      (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))).map (·.st)
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : DY.ExecTrace) (e : E),
      t4Opk.length ≤ tr.length →
      stList (tr.append e) = stList tr ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))).map (·.st)).toList :=
    fun tr e hle => filterMap_newIndices_append
      (T := DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState)) (fun _ x => x.st) t4Opk tr e hle
  have hnil : stList t4Opk = [] := by simp [stList, newIndices]
  have hlen : ∀ (tr : DY.ExecTrace) {E : Type} [DY.ExecTraceTypes.Has E] (e : E),
      t4Opk.length ≤ tr.length → t4Opk.length ≤ (tr.append e).length := fun tr _ _ e h => by
    rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  have hrnd : ∀ tr n, t4Opk.length ≤ tr.length → stList (tr.append (RndE n)) = stList tr :=
    fun tr n h => (hstep tr (RndE n) h).trans (List.append_nil _)
  have hnet : ∀ tr m, t4Opk.length ≤ tr.length → stList (tr.append (NetE m)) = stList tr :=
    fun tr m h => (hstep tr (NetE m) h).trans (List.append_nil _)
  have hevp : ∀ tr ev, t4Opk.length ≤ tr.length → stList (tr.append (EvP ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvP ev) h).trans (List.append_nil _)
  have hevt : ∀ tr ev, t4Opk.length ≤ tr.length → stList (tr.append (EvT ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvT ev) h).trans (List.append_nil _)
  have hevc : ∀ tr ev, t4Opk.length ≤ tr.length → stList (tr.append (EvC ev)) = stList tr :=
    fun tr ev h => (hstep tr (EvC ev) h).trans (List.append_nil _)
  have hstt : ∀ tr p s, t4Opk.length ≤ tr.length →
      stList (tr.append (StT p s)) = stList tr ++ [{ participant := p, state := s }] :=
    fun tr p s h => hstep tr (StT p s) h
  rw [storedStates, setupTrace_true_eq]
  change stList t6Opk = _
  unfold t6Opk encTr; dsimp only
  simp only [t5Opk_length]
  unfold t5Opk aliceTrOpk aliceTrOpt; dsimp only
  simp (disch := repeat (first | exact Nat.le_refl _ | apply hlen)) only
    [hrnd, hnet, hevp, hevt, hevc, hstt, hnil, List.nil_append, List.cons_append]
  simp only [stA0Opk, stA1Opk, dhsAOpk, coins0Opk, t4Opk_length]

private theorem storedSecrets_t6Opk :
    storedSecrets t6Opk = storedSecretsBase ++
      [DY.Comparse.serialize ({ participant := "bob", state := { kind := .oneTimePrekey, sk := opkB } } :
        LocalState PQXDHState)] := by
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
  have ht4Opk : t4Opk = b1_setupTr5 "alice" "bob" := by
    have h := setupTrace_true_eq.symm.trans (b1_setupTrace_eq (mkRecords true) (by show "alice" ≠ "bob"; decide))
    simpa [mkRecords] using h
  have heq : storedSecrets t6Opk = pqList t6Opk := by
    unfold storedSecrets DY.ExecTrace.getLocalStateAt pqList
    refine filterMap_congr_aux _ _ _ fun i _ => ?_
    cases (t6Opk.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))) <;> rfl
  rw [heq]; unfold t6Opk encTr t5Opk aliceTrOpk aliceTrOpt; dsimp only; rw [ht4Opk]
  simp only [b1_setupTr5, b1_setupTr4, b1_setupTr3, b1_setupTr2, b1_setupTr1,
    hrnd, hnet, hevp, hevt, hevc, hstt, hbst, hnil,
    List.nil_append, List.cons_append]
  rfl

private theorem visPrefix2_true_sends_pts :
    ((visPrefix2Comp true).filter (·.kind == .send)).flatMap (·.terms) =
      [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk] ∧
    plaintextTerms (visPrefix2Comp true) = [m0Opk] := by
  have hlast : lastSent t5Opk t6Opk = some (encMsg stA0Opk coins0Opk key0Opk m0Opk) := by
    unfold lastSent
    have hl6 : t6Opk.length = t5Opk.length + 7 := by
      unfold t6Opk encTr; dsimp only
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hl6, ite_eq_left_iff.mpr (fun h => absurd (by omega) h), show t5Opk.length + 7 - 1 = t5Opk.length + 6 by omega,
      DY.Trace.getMessageSentAt_eq_1]
    let trPre : DY.ExecTrace := ((((((t5Opk.append (RndE 32)).append (RndE 32)).append (NetE key0Opk)).append
        (EvT (.Sent "alice" stA0Opk.peer (dhPk stA0Opk.dhs) stA0Opk.ns m0Opk))).append
        (EvT (.MessageKey (stA0Opk.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2
          key0Opk stA0Opk.ns stA0Opk.rIdx 34))).append (StT "alice" stA1Opk))
    have hpre : trPre.length = t5Opk.length + 6 := by
      dsimp only [trPre]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have ht6 : t6Opk = trPre.append (NetE (encMsg stA0Opk coins0Opk key0Opk m0Opk)) := by
      unfold t6Opk encTr; dsimp only [trPre]
      simp only [key0Opk, m0Opk, coins0Opk, stA1Opk, t5Opk_length]
    rw [ht6, ← hpre, DY.Trace.at?_append trPre (NetE (encMsg stA0Opk coins0Opk key0Opk m0Opk))]
  have hnr : newRandoms t5Opk t6Opk = [(m0Opk, 32), (coins0Opk, 32)] := by
    let nrList (tr : DY.ExecTrace) : List (DY.Bytes × Nat) :=
      (newIndices t5Opk tr).filterMap fun i =>
        (tr.at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length)
    have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : DY.ExecTrace) (e : E),
        t5Opk.length ≤ tr.length →
        nrList (tr.append e) = nrList tr ++
          ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
            Option DY.Random.ExecEntryT).map fun r => (randTerm tr.length r.length, r.length)).toList :=
      fun tr e hle => filterMap_newIndices_append (T := DY.Random.ExecEntryT)
        (fun i r => (randTerm i r.length, r.length)) t5Opk tr e hle
    have hlen : ∀ (tr : DY.ExecTrace) {E : Type} [DY.ExecTraceTypes.Has E] (e : E),
        t5Opk.length ≤ tr.length → t5Opk.length ≤ (tr.append e).length := fun tr _ _ e h => by
      rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    have hnil : nrList t5Opk = [] := by simp [nrList, newIndices]
    have hrnd : ∀ tr n, t5Opk.length ≤ tr.length → nrList (tr.append (RndE n)) = nrList tr ++ [(randTerm tr.length n, n)] :=
      fun tr n h => hstep tr (RndE n) h
    have hnet : ∀ tr m, t5Opk.length ≤ tr.length → nrList (tr.append (NetE m)) = nrList tr :=
      fun tr m h => (hstep tr (NetE m) h).trans (List.append_nil _)
    have hevt : ∀ tr ev, t5Opk.length ≤ tr.length → nrList (tr.append (EvT ev)) = nrList tr :=
      fun tr ev h => (hstep tr (EvT ev) h).trans (List.append_nil _)
    have hstt : ∀ tr p s, t5Opk.length ≤ tr.length → nrList (tr.append (StT p s)) = nrList tr :=
      fun tr p s h => (hstep tr (StT p s) h).trans (List.append_nil _)
    change nrList t6Opk = _
    unfold t6Opk encTr; dsimp only
    simp (disch := repeat (first | exact Nat.le_refl _ | apply hlen)) only
      [hrnd, hnet, hevt, hstt, hnil, List.nil_append, List.cons_append]
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t5Opk_length]
    rfl
  have h1_nosend : ((vis1Comp true).filter (·.kind == .send)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases aliceVis_kind_of_mem hv with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  have h1_nopt : ((vis1Comp true).filter (·.kind == .pt)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases aliceVis_kind_of_mem hv with h | h | ⟨h, _⟩ <;> rw [h] <;> decide
  have hexp_nosend : ((exposures t5Opk t6Opk).filter (·.kind == .send)) = [] := by
    rw [List.filter_eq_nil_iff]; intro v hv; rw [exposures_kind_eq_leak hv]; decide
  have hexp_nopt : ((exposures t5Opk t6Opk).filter (·.kind == .pt)) = [] := by
    rw [List.filter_eq_nil_iff]; intro v hv; rw [exposures_kind_eq_leak hv]; decide
  constructor
  · simp only [visPrefix2Comp, List.filter_append, h1_nosend, List.nil_append,
      vis2Comp, ↓reduceIte, visEncStep, hnr, hlast, hexp_nosend, List.append_nil]
    rfl
  · simp only [plaintextTerms, visPrefix2Comp, List.filter_append, h1_nopt, List.nil_append,
      vis2Comp, ↓reduceIte, visEncStep, hnr, hlast, hexp_nopt, List.append_nil]
    rfl

private def hsTruePrefIds : List Nat :=
  [20, 21, 83,
   38, 49, 85, 86, 76, 78, 56, 17, 59, 93, 87, 50, 88, 72, 94, 89, 44, 92, 1,
   103, 110, 117, 124, 131,
   18]

private def hsTrueNewIds0 : List Nat := [20, 21, 83]

private def hsTrueNewIds1 : List Nat :=
  [20, 21, 83, 40, 44, 48, 59, 93, 133, 135, 137, 139, 64, 67, 70, 82, 18]

private theorem hsTrue_ids_check0 :
    noMemoCollisionIdsBool hsTrueTable [(44, 92)] [18] hsTruePrefIds hsTrueNewIds0 = true := by
  decide +kernel

private theorem hsTrue_ids_check1 :
    noMemoCollisionIdsBool hsTrueTable [(44, 92)] [18] hsTruePrefIds hsTrueNewIds1 = true := by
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

private theorem lt_true (id : Nat) (sk : NodeSkel)
    (h : (btGet 8 hsTrue_idTree id).map (·.skel) = some sk := by rfl) :
    lookupTerm 8 hsTrue_idTree id = skelTerm (lookupTerm 8 hsTrue_idTree) sk :=
  lookupTerm_skel hsTrue_wire h

private theorem mem_append_elim {α : Type} {P : α → Prop} {xs ys : List α}
    (hx : ∀ x ∈ xs, P x) (hy : ∀ x ∈ ys, P x) : ∀ x ∈ xs ++ ys, P x :=
  fun x h => (List.mem_append.mp h).elim (hx x) (hy x)

private theorem mem_cons_elim {α : Type} {P : α → Prop} {a : α} {xs : List α}
    (ha : P a) (hx : ∀ x ∈ xs, P x) : ∀ x ∈ a :: xs, P x :=
  fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hx x)

private theorem mem_nil_elim {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

theorem not_bobStartCollides_true :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn myInterp (mkRecords true) (mySem true)
        (ghostOf true) (runTrace (mkRecords true) (msPrefix2 true)) (visPrefix2Comp true)
        (honestSaltsOf (mkRecords true) (msPrefix2 true)) (p0Fields true) (honestPreKeyRep true) :=
  not_bobSessionStartCollidesOrImplicitRejectsOn_check <| by
    unfold noBobStartCollisionBool
    rw [runTrace_msPrefix2_true, honestSalts_msPrefix2_true,
      show parseTrSignalMsg (honestPreKeyRep true).msg = some (encSig stA0Opk coins0Opk key0Opk m0Opk) from
        parse_encMsg stA0Opk coins0Opk key0Opk m0Opk,
      mySem_eq_comp true]
    dsimp only
    let lt := lookupTerm 8 hsTrue_idTree
    have hdh10_0 : DY.DiffieHellman.dh (dhPk spkB) ikA = tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) := dh_10_0
    have hdh5_26 : DY.DiffieHellman.dh (dhPk ikB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32) =
        tDh (tDhPk (tRnd 26 32)) (tRnd 5 32) := by
      rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le (le_tRnd (by decide))
    have hdh10_26 : DY.DiffieHellman.dh (dhPk spkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32) =
        tDh (tDhPk (tRnd 26 32)) (tRnd 10 32) := by
      rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le (le_tRnd (by decide))
    have hdh22_26 : DY.DiffieHellman.dh (dhPk opkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32) =
        tDh (tDhPk (tRnd 26 32)) (tRnd 22 32) := by
      rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le (le_tRnd (by decide))
    have hdh10_28 : DY.DiffieHellman.dh (dhPk spkB) dhsAOpk = tDh (tDhPk (tRnd 28 32)) (tRnd 10 32) := by
      rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le (le_tRnd (by decide))
    have h_0 : lt 0 = spkB := lt_true 0 (.rnd 10 32)
    have h_1 : lt 1 = dhPk spkB := by rw [show lt 1 = tDhPk (lt 0) from lt_true 1 (.dhPk 0), h_0]; rfl
    have h_2 : lt 2 = ikB := lt_true 2 (.rnd 5 32)
    have h_4 : lt 4 = DY.Libsignal.TripleRatchet.litByte 5 := lt_true 4 (.lit b05)
    have h_7 : lt 7 = pqskB := lt_true 7 (.rnd 16 64)
    have h_8 : lt 8 = kemPk pqskB := by rw [show lt 8 = tKemPk (lt 7) from lt_true 8 (.kemPk 7), h_7]; rfl
    have h_13 : lt 13 = opkB := lt_true 13 (.rnd 22 32)
    have h_15 : lt 15 = Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32 := lt_true 15 (.rnd 26 32)
    have h_16 : lt 16 = Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 27 32 := lt_true 16 (.rnd 27 32)
    have h_17 : lt 17 = dhsAOpk := lt_true 17 (.rnd 28 32)
    have h_18 : lt 18 = m0Opk := lt_true 18 (.rnd 35 32)
    have h_19 : lt 19 = coins0Opk := lt_true 19 (.rnd 36 32)
    have h_20 : lt 20 = oOpk.ek := by
      rw [show lt 20 = tDhPk (lt 15) from lt_true 20 (.dhPk 15), h_15]
      simp [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4Opk_length]; rfl
    have h_21 : lt 21 = oOpk.ct := by
      rw [show lt 21 = tKemEnc (lt 8) (lt 16) from lt_true 21 (.kemEnc 8 16), h_8, h_16]
      simp [oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, t4Opk_length]; rfl
    have h_22 : lt 22 = dhPk dhsAOpk := by rw [show lt 22 = tDhPk (lt 17) from lt_true 22 (.dhPk 17), h_17]; rfl
    have h_23 : lt 23 = DY.Libsignal.TripleRatchet.zeroSalt := by
      rw [show lt 23 = tLit bZ32 from lt_true 23 (.lit bZ32)]
      simp only [DY.Libsignal.TripleRatchet.zeroSalt, hZ32]; rfl
    have h_24 : lt 24 = DY.Libsignal.PQXDH.discontinuity := by
      rw [show lt 24 = tLit bFF32 from lt_true 24 (.lit bFF32)]
      simp only [DY.Libsignal.PQXDH.discontinuity, hFF32]; rfl
    have h_25 : lt 25 = ikA := lt_true 25 (.rnd 0 32)
    have h_37 : lt 37 = DY.Libsignal.PQXDH.pqxdhLabel := by
      rw [show lt 37 = tLit bPqxdhInfo from lt_true 37 (.lit bPqxdhInfo)]
      simp only [DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.TripleRatchet.lit, hPqxdh]; rfl
    have h_38 : lt 38 = DY.Libsignal.TripleRatchet.litByte 1 := lt_true 38 (.lit b01)
    have h_41 : lt 41 = DY.Libsignal.TripleRatchet.litByte 2 := lt_true 41 (.lit b02)
    have h_45 : lt 45 = DY.Libsignal.TripleRatchet.litByte 3 := lt_true 45 (.lit b03)
    have h_49 : lt 49 = DY.Libsignal.TripleRatchet.litByte 0 := lt_true 49 (.lit b00)
    have h_50 : lt 50 = DY.Spqr.encodeSpqrIndexTerm 1 := by
      rw [show lt 50 = tLit bU32_1 from lt_true 50 (.lit bU32_1)]
      simp only [DY.Spqr.encodeSpqrIndexTerm]; rfl
    have h_54 : lt 54 = DY.Libsignal.TripleRatchet.lit "WhisperRatchet" := by
      rw [show lt 54 = tLit bRatchetInfo from lt_true 54 (.lit bRatchetInfo)]
      simp only [DY.Libsignal.TripleRatchet.lit, hRatchet]; rfl
    have h_62 : lt 62 = DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys" := by
      rw [show lt 62 = tLit bMsgKeysInfo from lt_true 62 (.lit bMsgKeysInfo)]
      simp only [DY.Libsignal.TripleRatchet.lit, hMsgKeys]; rfl
    have h_36 : lt 36 = kdfExtract DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.X25519.agree (dhPk spkB) ikA)
          (DY.X25519.agree (dhPk ikB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32))
          (DY.X25519.agree (dhPk spkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32))
          (some (DY.X25519.agree (dhPk opkB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 26 32)))
          (kemEncap (kemPk pqskB) (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 27 32)).2) := by
      rw [show lt 36 = tKdf (lt 23) (lt 35) from lt_true 36 (.kdf 23 35),
        show lt 35 = tCat (lt 24) (lt 34) from lt_true 35 (.cat 24 34),
        show lt 34 = tCat (lt 26) (lt 33) from lt_true 34 (.cat 26 33),
        show lt 33 = tCat (lt 27) (lt 32) from lt_true 33 (.cat 27 32),
        show lt 32 = tCat (lt 28) (lt 31) from lt_true 32 (.cat 28 31),
        show lt 31 = tCat (lt 29) (lt 30) from lt_true 31 (.cat 29 30),
        show lt 26 = tDh (lt 1) (lt 25) from lt_true 26 (.dh 1 25),
        show lt 27 = tDh (lt 20) (lt 2) from lt_true 27 (.dh 20 2),
        show lt 28 = tDh (lt 20) (lt 0) from lt_true 28 (.dh 20 0),
        show lt 29 = tDh (lt 20) (lt 13) from lt_true 29 (.dh 20 13),
        show lt 30 = tKemSS (lt 8) (lt 16) from lt_true 30 (.kemSS 8 16),
        show lt 20 = tDhPk (lt 15) from lt_true 20 (.dhPk 15),
        h_23, h_24, h_1, h_25, h_15, h_2, h_0, h_13, h_8, h_16]
      simp only [DY.Libsignal.PQXDH.pqxdhIkm, agree_dhPk, hdh10_0, hdh5_26, hdh10_26, hdh22_26]; rfl
    have h_rk : lt 40 = keysOpk.rk := by
      rw [show lt 40 = tKdf (lt 36) (lt 39) from lt_true 40 (.kdf 36 39),
        show lt 39 = tCat (lt 37) (lt 38) from lt_true 39 (.cat 37 38), h_36, h_37, h_38]
      simp only [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac,
        t4Opk_length]; rfl
    have h_ck : lt 44 = keysOpk.ck := by
      rw [show lt 44 = tKdf (lt 36) (lt 43) from lt_true 44 (.kdf 36 43),
        show lt 43 = tCat (lt 40) (lt 42) from lt_true 43 (.cat 40 42),
        show lt 42 = tCat (lt 37) (lt 41) from lt_true 42 (.cat 37 41),
        h_36, h_rk, h_37, h_41]
      simp only [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hmac, t4Opk_length]; rfl
    have h_pqr : lt 48 = keysOpk.pqr := by
      rw [show lt 48 = tKdf (lt 36) (lt 47) from lt_true 48 (.kdf 36 47),
        show lt 47 = tCat (lt 44) (lt 46) from lt_true 47 (.cat 44 46),
        show lt 46 = tCat (lt 37) (lt 45) from lt_true 46 (.cat 37 45),
        h_36, h_ck, h_37, h_45]
      simp only [keysOpk, oOpk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
        t4Opk_length]; rfl
    have h_53 : lt 53 = kdfExtract keysOpk.rk (DY.X25519.agree (dhPk spkB) dhsAOpk) := by
      rw [show lt 53 = tKdf (lt 40) (lt 52) from lt_true 53 (.kdf 40 52),
        show lt 52 = tDh (lt 22) (lt 0) from lt_true 52 (.dh 22 0), h_rk, h_22, h_0,
        agree_dhPk, hdh10_28]; rfl
    have h_stA0_rk : lt 56 = stA0Opk.rk := by
      rw [show lt 56 = tKdf (lt 53) (lt 55) from lt_true 56 (.kdf 53 55),
        show lt 55 = tCat (lt 54) (lt 38) from lt_true 55 (.cat 54 38), h_53, h_54, h_38]
      simp only [stA0Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.TripleRatchet.kdfRk,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac]; rfl
    have h_stA0_cks : lt 59 = stA0Opk.cks := by
      rw [show lt 59 = tKdf (lt 53) (lt 58) from lt_true 59 (.kdf 53 58),
        show lt 58 = tCat (lt 56) (lt 57) from lt_true 58 (.cat 56 57),
        show lt 57 = tCat (lt 54) (lt 41) from lt_true 57 (.cat 54 41),
        h_53, h_stA0_rk, h_54, h_41]
      simp only [stA0Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.TripleRatchet.kdfRk,
        DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
        DY.Libsignal.TripleRatchet.hmac]; rfl
    have h_cks1 : lt 93 = (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).1 := by
      rw [show lt 93 = tKdf (lt 59) (lt 41) from lt_true 93 (.kdf 59 41), h_stA0_cks, h_41]; rfl
    have h_60 : lt 60 = (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2 := by
      rw [show lt 60 = tKdf (lt 59) (lt 38) from lt_true 60 (.kdf 59 38), h_stA0_cks, h_38]; rfl
    have h_spqr0 : lt 72 = stA0Opk.spqr := by
      rw [show lt 72 = tSInit (lt 48) (lt 49) from lt_true 72 (.sInit 48 49), h_pqr, h_49]; rfl
    have h_spqr1 : lt 94 = stA1Opk.spqr := by
      rw [show lt 94 = tSSendSt (lt 72) (lt 19) from lt_true 94 (.sSendSt 72 19), h_spqr0, h_19]; rfl
    have h_key0 : lt 51 = key0Opk := by
      rw [show lt 51 = tSChain (lt 48) (lt 49) (lt 50) from lt_true 51 (.sChain 48 49 50),
        h_pqr, h_49, h_50]
      simp only [key0Opk, stA0Opk, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        spqrSend, spqrInit, DY.BytesView.view_pack, spqrA2B]; rfl
    have h_61 : lt 61 = kdfExtract key0Opk (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2 := by
      rw [show lt 61 = tKdf (lt 51) (lt 60) from lt_true 61 (.kdf 51 60), h_key0, h_60]; rfl
    have h_63 : lt 63 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 1) := by
      rw [show lt 63 = tCat (lt 62) (lt 38) from lt_true 63 (.cat 62 38), h_62, h_38]; rfl
    have h_65 : lt 65 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 2) := by
      rw [show lt 65 = tCat (lt 62) (lt 41) from lt_true 65 (.cat 62 41), h_62, h_41]; rfl
    have h_68 : lt 68 = concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") (DY.Libsignal.TripleRatchet.litByte 3) := by
      rw [show lt 68 = tCat (lt 62) (lt 45) from lt_true 68 (.cat 62 45), h_62, h_45]; rfl
    have h_64 : lt 64 = (DY.Libsignal.TripleRatchet.trMsgKeys key0Opk (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).cipherKey := by
      rw [show lt 64 = tKdf (lt 61) (lt 63) from lt_true 64 (.kdf 61 63), h_61, h_63]; rfl
    have h_67 : lt 67 = (DY.Libsignal.TripleRatchet.trMsgKeys key0Opk (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).macKey := by
      rw [show lt 67 = tKdf (lt 61) (lt 66) from lt_true 67 (.kdf 61 66),
        show lt 66 = tCat (lt 64) (lt 65) from lt_true 66 (.cat 64 65), h_61, h_64, h_65]; rfl
    have h_70 : lt 70 = (DY.Libsignal.TripleRatchet.trMsgKeys key0Opk (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).iv := by
      rw [show lt 70 = tKdf (lt 61) (lt 69) from lt_true 70 (.kdf 61 69),
        show lt 69 = tCat (lt 67) (lt 68) from lt_true 69 (.cat 67 68), h_61, h_67, h_68]; rfl
    have h_wire : lt 74 = (encSig stA0Opk coins0Opk key0Opk m0Opk).wire := by
      rw [show lt 74 = tTrW 4 (lt 22) 0 0 (lt 71) (lt 73) DY.TrWire.canonicalVariation from
          lt_true 74 (.trW 4 22 0 0 71 73 DY.TrWire.canonicalVariation),
        show lt 71 = tSym (lt 64) (lt 70) (lt 18) from lt_true 71 (.sym 64 70 18),
        show lt 73 = tSSendM (lt 72) (lt 19) from lt_true 73 (.sSendM 72 19),
        h_22, h_64, h_70, h_18, h_spqr0, h_19]; rfl
    have h_76 : lt 76 = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) := by
      rw [show lt 76 = tCat (lt 4) (lt 75) from lt_true 76 (.cat 4 75),
        show lt 75 = tDhPk (lt 25) from lt_true 75 (.dhPk 25), h_4, h_25]; rfl
    have h_78 : lt 78 = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) := by
      rw [show lt 78 = tCat (lt 4) (lt 77) from lt_true 78 (.cat 4 77),
        show lt 77 = tDhPk (lt 2) from lt_true 77 (.dhPk 2), h_4, h_2]; rfl
    have h_80 : lt 80 = concat (DY.Libsignal.PQXDH.serializedIk (dhPk ikA))
        (concat (DY.Libsignal.PQXDH.serializedIk (dhPk ikB)) (encSig stA0Opk coins0Opk key0Opk m0Opk).wire) := by
      rw [show lt 80 = tCat (lt 76) (lt 79) from lt_true 80 (.cat 76 79),
        show lt 79 = tCat (lt 78) (lt 74) from lt_true 79 (.cat 78 74), h_76, h_78, h_wire]; rfl
    have h_82 : lt 82 = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys key0Opk (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).macKey
        (DY.Libsignal.PQXDH.serializedIk (dhPk ikA)) (DY.Libsignal.PQXDH.serializedIk (dhPk ikB))
        (encSig stA0Opk coins0Opk key0Opk m0Opk).wire := by
      rw [show lt 82 = tTr8 (lt 81) from lt_true 82 (.tr8 81),
        show lt 81 = tKdf (lt 67) (lt 80) from lt_true 81 (.kdf 67 80), h_67, h_80]; rfl
    have h_encMsg : lt 83 = encMsg stA0Opk coins0Opk key0Opk m0Opk := by
      rw [show lt 83 = tCat (lt 74) (lt 82) from lt_true 83 (.cat 74 82), h_wire, h_82]; rfl
    have h_sid : lt 88 = stA0Opk.sid := by
      rw [show lt 88 = tCat (lt 22) (lt 40) from lt_true 88 (.cat 22 40), h_22, h_rk]; rfl
    have h_85 : lt 85 = literalToBytes "alice".toUTF8 := by
      rw [show lt 85 = tLit bAlice from lt_true 85 (.lit bAlice), hAlice]; rfl
    have h_86 : lt 86 = literalToBytes "bob".toUTF8 := by
      rw [show lt 86 = tLit bBob from lt_true 86 (.lit bBob), hBob]; rfl
    have h_boolT : (bool (Bytes := DY.Bytes)).serialize true = [lt 38] := by
      rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray, h_38]; rfl
    have h_boolF : (bool (Bytes := DY.Bytes)).serialize false = [lt 49] := by
      rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray, h_49]; rfl
    have h_u32_0 : (uint32 (Bytes := DY.Bytes)).serialize 0 = [lt 87] := by
      rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray,
        show lt 87 = tLit bU32_0 from lt_true 87 (.lit bU32_0)]
      change [literalToBytes ⟨#[0, 0, 0, 0]⟩] = _; rw [hU32_0]; rfl
    have h_u32_1 : (uint32 (Bytes := DY.Bytes)).serialize 1 = [lt 50] := by
      rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray,
        show lt 50 = tLit bU32_1 from lt_true 50 (.lit bU32_1)]
      change [literalToBytes ⟨#[1, 0, 0, 0]⟩] = _; rw [hU32_1]; rfl
    have h_empty : (Comparse.BytesLike.empty : DY.Bytes) = lt 89 := by
      rw [DY.Comparse.bytesLike_empty, show lt 89 = tLit [] from lt_true 89 (.lit []), hEmptyBA]; rfl
    have h_tail : Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm
        { ratchetKey := dhPk spkB, chainKey := keysOpk.ck, index := 0, rIdx := 1 } = lt 92 := by
      unfold Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.recvTailTerm
      rw [h_u32_0, Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF, h_empty,
        show lt 92 = tCat (lt 87) (lt 91) from lt_true 92 (.cat 87 91),
        show lt 91 = tCat (lt 38) (lt 90) from lt_true 91 (.cat 38 90),
        show lt 90 = tCat (lt 49) (lt 89) from lt_true 90 (.cat 49 89)]
      simp only [Comparse.concatPrefixes_eq_1, List.cons_append, List.nil_append,
        List.foldr_cons, List.foldr_nil, DY.Comparse.bytesLike_concat]; rfl
    have h_strA : (slowString (Bytes := DY.Bytes)).serialize "alice" =
        [lt 38, lt 38, lt 38, lt 38, lt 38, lt 49, lt 85] := by
      rw [Comparse.NonExtensibleMessageFormat.slowString_serialize, DY.Comparse.bytesLike_fromByteArray,
        ← String.toUTF8_eq_toByteArray, ← h_85, show "alice".utf8ByteSize = 5 by decide]
      simp only [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]; rfl
    have h_strB : (slowString (Bytes := DY.Bytes)).serialize "bob" =
        [lt 38, lt 38, lt 38, lt 49, lt 86] := by
      rw [Comparse.NonExtensibleMessageFormat.slowString_serialize, DY.Comparse.bytesLike_fromByteArray,
        ← String.toUTF8_eq_toByteArray, ← h_86, show "bob".utf8ByteSize = 3 by decide]
      simp only [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
        Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]; rfl
    have h_sec : storedSecretsBase ++
        [DY.Comparse.serialize ({ participant := "bob", state := { kind := .oneTimePrekey, sk := opkB } } :
          LocalState PQXDHState)] =
        [lt 103, lt 110, lt 117, lt 124, lt 131] := by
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
      have hs103 : lt 103 = concat (lt 38) (concat (lt 38) (concat (lt 38) (concat (lt 38) (concat (lt 38)
          (concat (lt 49) (concat (lt 85) (concat (lt 49) (concat (lt 49) ikA)))))))) := by
        rw [show lt 103 = tCat (lt 38) (lt 102) from lt_true 103 (.cat 38 102),
          show lt 102 = tCat (lt 38) (lt 101) from lt_true 102 (.cat 38 101),
          show lt 101 = tCat (lt 38) (lt 100) from lt_true 101 (.cat 38 100),
          show lt 100 = tCat (lt 38) (lt 99) from lt_true 100 (.cat 38 99),
          show lt 99 = tCat (lt 38) (lt 98) from lt_true 99 (.cat 38 98),
          show lt 98 = tCat (lt 49) (lt 97) from lt_true 98 (.cat 49 97),
          show lt 97 = tCat (lt 85) (lt 96) from lt_true 97 (.cat 85 96),
          show lt 96 = tCat (lt 49) (lt 95) from lt_true 96 (.cat 49 95),
          show lt 95 = tCat (lt 49) (lt 25) from lt_true 95 (.cat 49 25), h_25]; rfl
      have hs110 : lt 110 = concat (lt 38) (concat (lt 38) (concat (lt 38)
          (concat (lt 49) (concat (lt 86) (concat (lt 49) (concat (lt 49) ikB)))))) := by
        rw [show lt 110 = tCat (lt 38) (lt 109) from lt_true 110 (.cat 38 109),
          show lt 109 = tCat (lt 38) (lt 108) from lt_true 109 (.cat 38 108),
          show lt 108 = tCat (lt 38) (lt 107) from lt_true 108 (.cat 38 107),
          show lt 107 = tCat (lt 49) (lt 106) from lt_true 107 (.cat 49 106),
          show lt 106 = tCat (lt 86) (lt 105) from lt_true 106 (.cat 86 105),
          show lt 105 = tCat (lt 49) (lt 104) from lt_true 105 (.cat 49 104),
          show lt 104 = tCat (lt 49) (lt 2) from lt_true 104 (.cat 49 2), h_2]; rfl
      have hs117 : lt 117 = concat (lt 38) (concat (lt 38) (concat (lt 38)
          (concat (lt 49) (concat (lt 86) (concat (lt 49) (concat (lt 38) spkB)))))) := by
        rw [show lt 117 = tCat (lt 38) (lt 116) from lt_true 117 (.cat 38 116),
          show lt 116 = tCat (lt 38) (lt 115) from lt_true 116 (.cat 38 115),
          show lt 115 = tCat (lt 38) (lt 114) from lt_true 115 (.cat 38 114),
          show lt 114 = tCat (lt 49) (lt 113) from lt_true 114 (.cat 49 113),
          show lt 113 = tCat (lt 86) (lt 112) from lt_true 113 (.cat 86 112),
          show lt 112 = tCat (lt 49) (lt 111) from lt_true 112 (.cat 49 111),
          show lt 111 = tCat (lt 38) (lt 0) from lt_true 111 (.cat 38 0), h_0]; rfl
      have hs124 : lt 124 = concat (lt 38) (concat (lt 38) (concat (lt 38)
          (concat (lt 49) (concat (lt 86) (concat (lt 38) (concat (lt 49) pqskB)))))) := by
        rw [show lt 124 = tCat (lt 38) (lt 123) from lt_true 124 (.cat 38 123),
          show lt 123 = tCat (lt 38) (lt 122) from lt_true 123 (.cat 38 122),
          show lt 122 = tCat (lt 38) (lt 121) from lt_true 122 (.cat 38 121),
          show lt 121 = tCat (lt 49) (lt 120) from lt_true 121 (.cat 49 120),
          show lt 120 = tCat (lt 86) (lt 119) from lt_true 120 (.cat 86 119),
          show lt 119 = tCat (lt 38) (lt 118) from lt_true 119 (.cat 38 118),
          show lt 118 = tCat (lt 49) (lt 7) from lt_true 118 (.cat 49 7), h_7]; rfl
      have hs131 : lt 131 = concat (lt 38) (concat (lt 38) (concat (lt 38)
          (concat (lt 49) (concat (lt 86) (concat (lt 38) (concat (lt 38) opkB)))))) := by
        rw [show lt 131 = tCat (lt 38) (lt 130) from lt_true 131 (.cat 38 130),
          show lt 130 = tCat (lt 38) (lt 129) from lt_true 130 (.cat 38 129),
          show lt 129 = tCat (lt 38) (lt 128) from lt_true 129 (.cat 38 128),
          show lt 128 = tCat (lt 49) (lt 127) from lt_true 128 (.cat 49 127),
          show lt 127 = tCat (lt 86) (lt 126) from lt_true 127 (.cat 86 126),
          show lt 126 = tCat (lt 38) (lt 125) from lt_true 126 (.cat 38 125),
          show lt 125 = tCat (lt 38) (lt 13) from lt_true 125 (.cat 38 13), h_13]; rfl
      unfold storedSecretsBase
      simp only [hpq, DY.Libsignal.PQXDH.KeyKind.toBits, h_strA, h_strB, h_boolT, h_boolF,
        Comparse.concatPrefixes_eq_1, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil,
        DY.Comparse.bytesLike_concat, hs103, hs110, hs117, hs124, hs131]
    have h_in : ∀ (id : Nat), hsTruePrefIds.any (Nat.beq id) = true →
        ∃ id' ∈ hsTruePrefIds, lt id' = lt id := by
      intro id h
      obtain ⟨id', hid', heq⟩ := List.any_eq_true.mp h
      exact ⟨id', hid', by rw [Nat.beq_eq.mp heq]⟩
    have h_in_eq : ∀ (id : Nat) {t : DY.Bytes}, hsTruePrefIds.any (Nat.beq id) = true → lt id = t →
        ∃ id' ∈ hsTruePrefIds, lt id' = t := fun id _ h heq =>
      let ⟨id', hid', hl⟩ := h_in id h; ⟨id', hid', hl.trans heq⟩
    have h_pref_roots : ∀ ls : LocalState TRState,
        ls = { participant := "alice", state := stA0Opk } ∨ ls = { participant := "alice", state := stA1Opk } →
        ∀ t ∈ trStateProxyRoots ls, ∃ id ∈ hsTruePrefIds, lt id = t := by
      have h_bT : ∀ t ∈ (bool (Bytes := DY.Bytes)).serialize true, ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_boolT]; exact mem_cons_elim (h_in 38 (by decide)) mem_nil_elim
      have h_bF : ∀ t ∈ (bool (Bytes := DY.Bytes)).serialize false, ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_boolF]; exact mem_cons_elim (h_in 49 (by decide)) mem_nil_elim
      have h_sA : ∀ t ∈ (slowString (Bytes := DY.Bytes)).serialize "alice", ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_strA]; repeat (first | exact mem_nil_elim | refine mem_cons_elim (h_in _ (by decide)) ?_)
      have h_sB : ∀ t ∈ (slowString (Bytes := DY.Bytes)).serialize "bob", ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_strB]; repeat (first | exact mem_nil_elim | refine mem_cons_elim (h_in _ (by decide)) ?_)
      have h_u0 : ∀ t ∈ (uint32 (Bytes := DY.Bytes)).serialize 0, ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_u32_0]; exact mem_cons_elim (h_in 87 (by decide)) mem_nil_elim
      have h_u1 : ∀ t ∈ (uint32 (Bytes := DY.Bytes)).serialize 1, ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [h_u32_1]; exact mem_cons_elim (h_in 50 (by decide)) mem_nil_elim
      have h_sn1 : ∀ t ∈ (slowNat (Bytes := DY.Bytes)).serialize 1, ∃ id ∈ hsTruePrefIds, lt id = t := by
        rw [Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
          Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero, h_boolT, h_boolF]
        exact mem_cons_elim (h_in 38 (by decide)) (mem_cons_elim (h_in 49 (by decide)) mem_nil_elim)
      intro ls hls
      rcases hls with rfl | rfl <;> (
        unfold trStateProxyRoots stateAnchorPair
        simp only [show stA0Opk.recv = [{ ratchetKey := dhPk spkB, chainKey := keysOpk.ck, index := 0, rIdx := 1 }] from rfl,
          show stA1Opk.recv = [{ ratchetKey := dhPk spkB, chainKey := keysOpk.ck, index := 0, rIdx := 1 }] from rfl,
          List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, h_tail,
          show stA0Opk.peer = "bob" from rfl, show stA1Opk.peer = "bob" from rfl,
          show stA0Opk.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) from rfl,
          show stA1Opk.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikA) from rfl,
          show stA0Opk.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) from rfl,
          show stA1Opk.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk ikB) from rfl,
          show stA1Opk.rk = stA0Opk.rk from rfl, show stA0Opk.dhs = dhsAOpk from rfl, show stA1Opk.dhs = dhsAOpk from rfl,
          show stA1Opk.cks = (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).1 from rfl,
          show stA0Opk.ns = 0 from rfl, show stA1Opk.ns = 1 from rfl,
          show stA0Opk.pn = 0 from rfl, show stA1Opk.pn = 0 from rfl,
          show stA1Opk.sid = stA0Opk.sid from rfl,
          show stA0Opk.rIdx = 1 from rfl, show stA1Opk.rIdx = 1 from rfl]
        repeat (first
          | exact h_bT | exact h_bF | exact h_sA | exact h_sB | exact h_u0 | exact h_u1 | exact h_sn1
          | exact mem_nil_elim
          | refine mem_append_elim ?_ ?_
          | refine mem_cons_elim (h_in_eq 76 (by decide) h_76) ?_
          | refine mem_cons_elim (h_in_eq 78 (by decide) h_78) ?_
          | refine mem_cons_elim (h_in_eq 56 (by decide) h_stA0_rk) ?_
          | refine mem_cons_elim (h_in_eq 17 (by decide) h_17) ?_
          | refine mem_cons_elim (h_in_eq 59 (by decide) h_stA0_cks) ?_
          | refine mem_cons_elim (h_in_eq 93 (by decide) h_cks1) ?_
          | refine mem_cons_elim (h_in_eq 88 (by decide) h_sid) ?_
          | refine mem_cons_elim (h_in_eq 72 (by decide) h_spqr0) ?_
          | refine mem_cons_elim (h_in_eq 94 (by decide) h_spqr1) ?_
          | refine mem_cons_elim (h_in_eq 89 (by decide) h_empty.symm) ?_
          | refine mem_cons_elim (h_in_eq 44 (by decide) h_ck) ?_
          | refine mem_cons_elim (h_in 92 (by decide)) ?_
          | refine mem_cons_elim (h_in_eq 1 (by decide) h_1) ?_))
    have h_prefIds : ∀ t ∈ [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk] ++
        ([{ participant := "alice", state := stA0Opk }, { participant := "alice", state := stA1Opk }].flatMap
          trStateProxyRoots) ++
        (storedSecretsBase ++
          [DY.Comparse.serialize ({ participant := "bob", state := { kind := .oneTimePrekey, sk := opkB } } :
            LocalState PQXDHState)]) ++ [m0Opk],
        ∃ id ∈ hsTruePrefIds, lt id = t := by
      rw [h_sec]
      refine mem_append_elim (mem_append_elim (mem_append_elim ?_ ?_) ?_) ?_
      · exact mem_cons_elim (h_in_eq 20 (by decide) h_20)
          (mem_cons_elim (h_in_eq 21 (by decide) h_21)
            (mem_cons_elim (h_in_eq 83 (by decide) h_encMsg) mem_nil_elim))
      · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact mem_append_elim (h_pref_roots _ (.inl rfl)) (h_pref_roots _ (.inr rfl))
      · exact mem_cons_elim (h_in 103 (by decide))
          (mem_cons_elim (h_in 110 (by decide))
            (mem_cons_elim (h_in 117 (by decide))
              (mem_cons_elim (h_in 124 (by decide))
                (mem_cons_elim (h_in 131 (by decide)) mem_nil_elim))))
      · exact mem_cons_elim (h_in_eq 18 (by decide) h_18) mem_nil_elim
    have hget_eq : ∀ {id : Nat} {t : DY.Bytes}, lt id = t →
        (btGet 8 hsTrue_idTree id).isSome = true →
        ∃ n, btGet 8 hsTrue_idTree id = some n ∧ n.term = t := by
      intro id t hlt his
      cases hg : btGet 8 hsTrue_idTree id with
      | none => rw [hg] at his; cases his
      | some n => exact ⟨n, rfl, by simpa [lt, lookupTerm, hg] using hlt⟩
    have h_ancIds : ∀ ls ∈ ([{ participant := "alice", state := stA0Opk }, { participant := "alice", state := stA1Opk }] : List (LocalState TRState)),
        ∃ p ∈ ([(44, 92)] : List (Nat × Nat)),
          (∃ na, btGet 8 hsTrue_idTree p.1 = some na ∧ na.term = (stateAnchorPair ls).1) ∧
          (∃ ns, btGet 8 hsTrue_idTree p.2 = some ns ∧ ns.term = (stateAnchorPair ls).2) := by
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl <;>
        exact ⟨(44, 92), List.mem_cons_self,
          hget_eq h_ck (by decide), hget_eq h_tail.symm (by decide)⟩
    have h_ptsIds : ∀ id ∈ ([18] : List Nat), lt id ∈ [m0Opk] := by
      intro id hid; simp only [List.mem_singleton] at hid; subst hid; exact List.mem_singleton.mpr h_18
    rcases bobTrials_true_or_nil t6Opk with hbt | hbt
    · rw [hbt, Bool.and_eq_true, List.flatMap_nil, List.append_nil]
      refine ⟨noMemoCollisionBool_of_idsBool hsTrue_sound hsTrue_wire storedStates_t6Opk
        visPrefix2_true_sends_pts.1 storedSecrets_t6Opk visPrefix2_true_sends_pts.2
        h_ptsIds h_ancIds h_prefIds (fun t ht => ?_) hsTrue_ids_check0, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨20, by decide, h_20⟩
      · exact ⟨21, by decide, h_21⟩
      · exact ⟨83, by decide, h_encMsg⟩
    · rw [hbt, Bool.and_eq_true,
        show [bobCtxOf keysOpk stA0Opk key0Opk].flatMap (trialTerms [DY.Spqr.zeroKey, key0Opk] (encSig stA0Opk coins0Opk key0Opk m0Opk)) =
          bobTrialTermsOf keysOpk stA0Opk coins0Opk key0Opk m0Opk from bobTrialTermsOf_eq keysOpk stA0Opk coins0Opk m0Opk]
      refine ⟨noMemoCollisionBool_of_idsBool hsTrue_sound hsTrue_wire storedStates_t6Opk
        visPrefix2_true_sends_pts.1 storedSecrets_t6Opk visPrefix2_true_sends_pts.2
        h_ptsIds h_ancIds h_prefIds (fun t ht => ?_) hsTrue_ids_check1,
        noMacForgeryBool_singleton _ _ _ _ _ _ _ _ _ _⟩
      have h_132 : lt 132 = kdfExtract DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2 := by
        rw [show lt 132 = tKdf (lt 23) (lt 60) from lt_true 132 (.kdf 23 60), h_23, h_60]; rfl
      have h_133 : lt 133 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).cipherKey := by
        rw [show lt 133 = tKdf (lt 132) (lt 63) from lt_true 133 (.kdf 132 63), h_132, h_63]; rfl
      have h_135 : lt 135 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).macKey := by
        rw [show lt 135 = tKdf (lt 132) (lt 134) from lt_true 135 (.kdf 132 134),
          show lt 134 = tCat (lt 133) (lt 65) from lt_true 134 (.cat 133 65), h_132, h_133, h_65]; rfl
      have h_137 : lt 137 = (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).iv := by
        rw [show lt 137 = tKdf (lt 132) (lt 136) from lt_true 137 (.kdf 132 136),
          show lt 136 = tCat (lt 135) (lt 68) from lt_true 136 (.cat 135 68), h_132, h_135, h_68]; rfl
      have h_139 : lt 139 = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey (DY.Libsignal.TripleRatchet.kdfCk stA0Opk.cks).2).macKey
          (DY.Libsignal.PQXDH.serializedIk (dhPk ikA)) (DY.Libsignal.PQXDH.serializedIk (dhPk ikB))
          (encSig stA0Opk coins0Opk key0Opk m0Opk).wire := by
        rw [show lt 139 = tTr8 (lt 138) from lt_true 139 (.tr8 138),
          show lt 138 = tKdf (lt 135) (lt 80) from lt_true 138 (.kdf 135 80), h_135, h_80]; rfl
      simp only [bobTrialTermsOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨20, by decide, h_20⟩
      · exact ⟨21, by decide, h_21⟩
      · exact ⟨83, by decide, h_encMsg⟩
      · exact ⟨40, by decide, h_rk⟩
      · exact ⟨44, by decide, h_ck⟩
      · exact ⟨48, by decide, h_pqr⟩
      · exact ⟨59, by decide, h_stA0_cks⟩
      · exact ⟨93, by decide, h_cks1⟩
      · exact ⟨133, by decide, h_133⟩
      · exact ⟨135, by decide, h_135⟩
      · exact ⟨137, by decide, h_137⟩
      · exact ⟨139, by decide, h_139⟩
      · exact ⟨64, by decide, h_64⟩
      · exact ⟨67, by decide, h_67⟩
      · exact ⟨70, by decide, h_70⟩
      · exact ⟨82, by decide, h_82⟩
      · exact ⟨18, by decide, h_18⟩

theorem attackerKnows_torsionVariant_bridge (v : Fin 4) (t : Fin 8) (tr : DY.ExecTrace) (k : DY.Bytes)
    (hak : k.AttackerKnows tr) : (x25519TorsionVariant k v t).AttackerKnows tr :=
  DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr ⟨k, v, t, rfl, hak⟩

theorem symEnc_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.SymEnc.symEnc.attackerKnowledge.pred p out = (∃ key iv msg, out = symEnc key iv msg ∧ p key ∧ p iv ∧ p msg) := by rfl
theorem symDec_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.SymEnc.symDec.attackerKnowledge.pred p out = (∃ key iv ct, some out = symDec key iv ct ∧ p key ∧ p iv ∧ p ct) := by rfl
theorem trunc8_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Trunc.trunc8.attackerKnowledge.pred p out = (∃ inp, out = trunc8 inp ∧ p inp) := by rfl
theorem x25519Variant_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.X25519.x25519Variant.attackerKnowledge.pred p out =
      (∃ key v t, out = x25519TorsionVariant key v t ∧ p key) := by rfl
theorem x25519VariantKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    normalizeX25519Key.attackerKnowledge.pred p out =
      (∃ x : DY.X25519.Variant.SubF DY.Bytes, p x.pack ∧ out = x.key) := by rfl
theorem kemPk_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemPk.attackerKnowledge.pred p out = (∃ sk, out = kemPk sk ∧ p sk) := by rfl
theorem kemEncapCipher_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemEncapCipher.attackerKnowledge.pred p out =
      (∃ pk entropy rhs, (out, rhs) = kemEncap pk entropy ∧ p pk ∧ p entropy) := by rfl
theorem kemEncapSS_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemEncapSS.attackerKnowledge.pred p out =
      (∃ pk entropy lhs, (lhs, out) = kemEncap pk entropy ∧ p pk ∧ p entropy) := by rfl
theorem kemDecap_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.PQKem.kemDecap.attackerKnowledge.pred p out = (∃ sk cipher, some out = kemDecap sk cipher ∧ p sk ∧ p cipher) := by rfl
theorem spqrInit_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    spqrInit.attackerKnowledge.pred p out = (∃ authKey params, out = spqrInit authKey params ∧ p authKey ∧ p params) := by rfl
theorem spqrChainKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    spqrChainKey.attackerKnowledge.pred p out =
      (∃ authKey params idx, out = spqrChainKey authKey params idx ∧ p authKey ∧ p params ∧ p idx) := by rfl
theorem spqrSendState_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendState.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).1 ∧ p st ∧ p coins) := by rfl
theorem spqrSendKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendKey.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).2.1 ∧ p st ∧ p coins) := by rfl
theorem spqrSendMsg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrSendMsg.attackerKnowledge.pred p out =
      (∃ st coins, out = (spqrSend st coins).2.2 ∧ p st ∧ p coins) := by rfl
theorem spqrRecvState_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrRecvState.attackerKnowledge.pred p out =
      (∃ st msg idx r, spqrRecv st msg idx = some r ∧ out = r.1 ∧ p st ∧ p msg) := by rfl
theorem spqrRecvKey_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrRecvKey.attackerKnowledge.pred p out =
      (∃ st msg idx r, spqrRecv st msg idx = some r ∧ out = r.2 ∧ p st ∧ p msg) := by rfl
theorem spqrStateArg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.Spqr.spqrStateArg.attackerKnowledge.pred p out =
      ((∃ x : DY.Spqr.InitState.SubF DY.Bytes, p x.pack ∧ (out = x.authKey ∨ out = x.params)) ∨
       (∃ x : DY.Spqr.SendState.SubF DY.Bytes, p x.pack ∧ (out = x.st ∨ out = x.coins)) ∨
       (∃ x : DY.Spqr.RecvState.SubF DY.Bytes, p x.pack ∧ (out = x.st ∨ out = x.msg))) := by rfl
theorem trWireMsg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.TrWire.trWireMsg.attackerKnowledge.pred p out = (∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
        out = x.pack ∧ p x.senderRatchetKey ∧ p x.ciphertext ∧ p x.pqRatchet) := by rfl
theorem trWireMsgArg_attackerKnowledge_pred (p : DY.Bytes → Prop) (out : DY.Bytes) :
    DY.TrWire.trWireMsgArg.attackerKnowledge.pred p out = (∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
        p x.pack ∧ (out = x.senderRatchetKey ∨ out = x.ciphertext ∨ out = x.pqRatchet)) := by rfl

theorem bool_serialize_singleton_head (b : Bool) : ∃ ba : ByteArray, ba.size = 1 ∧
      ba = (if b then ⟨#[1]⟩ else ⟨#[0]⟩) ∧ (bool (Bytes := DY.Bytes)).serialize b = [literalToBytes ba] := by
  refine ⟨if b then ⟨#[1]⟩ else ⟨#[0]⟩, by cases b <;> decide, rfl, ?_⟩
  rw [Comparse.NonExtensibleMessageFormat.bool_serialize, DY.Comparse.bytesLike_fromByteArray]

theorem uint32_serialize_singleton_head (x : UInt32) (hx : x = 0 ∨ x = 1 ∨ x = 2) : ∃ ba : ByteArray, ba.size = 4 ∧
      (ba = ⟨#[0, 0, 0, 0]⟩ ∨ ba = ⟨#[0, 0, 0, 1]⟩ ∨ ba = ⟨#[1, 0, 0, 0]⟩ ∨
       ba = ⟨#[0, 0, 0, 2]⟩ ∨ ba = ⟨#[2, 0, 0, 0]⟩) ∧
      (uint32 (Bytes := DY.Bytes)).serialize x = [literalToBytes ba] := by
  rw [Comparse.NonExtensibleMessageFormat.uint32_serialize, DY.Comparse.bytesLike_fromByteArray]
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨#[0, 0, 0, 0]⟩, by decide, by simp, rfl⟩
  · exact ⟨⟨#[1, 0, 0, 0]⟩, by decide, by simp, rfl⟩
  · exact ⟨⟨#[2, 0, 0, 0]⟩, by decide, by simp, rfl⟩

theorem variant_view?_none (k : DY.Bytes) (v : Fin 4) (t : Fin 8) :
    let x := (({ key := k, variation := v, torsion := t } : DY.X25519.Variant.SubF DY.Bytes).pack)
    x.view? DY.Random.Random = none ∧ x.view? DY.DiffieHellman.DhPk.SubF = none ∧
    x.view? DY.DiffieHellman.Dh.SubF = none ∧ x.view? DY.KdfExtract.KdfExtract.SubF = none ∧
    x.view? DY.SymEnc.Enc.SubF = none ∧ x.view? DY.Trunc.Trunc8.SubF = none ∧
    x.view? DY.PQKem.Encap.SubF = none ∧ x.view? DY.PQKem.SharedSecret.SubF = none :=
  ⟨DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _⟩

theorem randTerm_zero_view? (ts : Nat) :
    let x := (({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack)
    x.view? DY.Random.Random = some { timestamp := ts, size := 0 } ∧ x.view? DY.DiffieHellman.DhPk.SubF = none ∧
    x.view? DY.DiffieHellman.Dh.SubF = none ∧ x.view? DY.KdfExtract.KdfExtract.SubF = none ∧
    x.view? DY.SymEnc.Enc.SubF = none ∧ x.view? DY.Trunc.Trunc8.SubF = none ∧
    x.view? DY.PQKem.Encap.SubF = none ∧ x.view? DY.PQKem.SharedSecret.SubF = none :=
  ⟨DY.BytesView.view_pack _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _,
   DY.BytesView.view?_pack_eq_none _ _, DY.BytesView.view?_pack_eq_none _ _⟩

theorem dhPk_ne_kdfExtract (x s m : DY.Bytes) : dhPk x ≠ kdfExtract s m :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h
theorem dh_pack_ne_kdfExtract (a b s m : DY.Bytes) :
    ({ pk := a, sk := b } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ≠ kdfExtract s m :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h
theorem trunc8_ne_kdfExtract (a s m : DY.Bytes) : trunc8 a ≠ kdfExtract s m :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
