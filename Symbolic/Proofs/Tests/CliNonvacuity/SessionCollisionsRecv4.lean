/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.ALaCarte.Ordering
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.Comparse.Basic
import DyLeanLemmas.Comparse.Formats.Basic
import DyLeanLemmas.Comparse.Formats.Derived
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
import Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm

/-!
# Multi-Turn Session Collision Refutations (Calls 3, 4, 6, 8)

Discharges all session-start, byte-chain reselection, and receiver whisper collision checks
(`not_bobStartCollides_call3`, `noBobStartCollision_call4`, `bobDoneBaseKey_call4`,
`noReselectCollision_call{4,6,8}`, `noRecvCollision_call{4,6,8}`) from the pre-certified
`Table.Cli.cliTable` without `import all`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY
open DY.Libsignal (HwBytes)
open DY.PQKem (kemDecap kemRejKey)
open DY.Spqr (spqrRecv spqrInit)
open DY.Libsignal.PQXDH (agree errToOption pqxdhKdf pqxdhIkm serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain createChain consumeMessageKey skippedSeeds
   trMsgKeys computeMac spqrA2B spqrB2A findRecvChain recvChainFor)
open DY.Libsignal.Composed.Refinement
  (VisEntry setupPublic setupSecret runTrace honestSaltsOf PreKeyFields PreKeyRep TrialCtx
   parsePreKeyWire preKeySpqrIndex bobDoneBaseKeys availableStates ownKeys
   bobTrials whisperTrials trialTerms BobSessionStartCollidesOrImplicitRejectsOn
   assumedInjective storedStates storedSecrets plaintextTerms prefixTerms principalTerms
   gamma gamma')
open DY.Libsignal.Composed.Refinement.ProtocolSetup
  (ikAPubTerm ikBPubTerm ikBSecTerm spkSecTerm pqskSecTerm)
open Symbolic.Proofs.DyWP.ComposedWP
  (at?_append_at at?_append_of_lt normalizeX25519Key_dhPk)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (Trie emptyTrie trieBucket trieInsert trieToList trieBucket_mem_toList
   foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots serialize_localTR_memo
   firstTwoBytesKey suffix_drop_eq r0Comp r0_eq_comp S0Comp S0_eq_comp myGhostComp myGhost_eq_comp)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (extractMacSeed? extractMacSeed?_computeMac noMemoEntryPairCollides noMemoCollisionBool
   noUnknownSeedMacGuessBool noTruncatedMacSeedCollisionBool noMacForgeryBool
   noBobStartCollisionBool noReselectCollisionBool noRecvCollisionBool
   not_bobSessionStartCollidesOrImplicitRejectsOn_check)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs (r0 S0 myGhost msExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04 (pkMsg0 pkMsg1)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
  (msPre3 msPre4 msPre6 msPre8 trAt visAt saltsAt runTrace_take_eq honestSalts_take_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
  (ekTerm ctTerm msg0Term msg0Sig msg1Term msg1Sig msgReply0Term msgReply0Sig msg2Term msg2Sig
   x3Rep x4Rep parse_msg0Term parse_msg1Term parse_msgReply0Term parse_msg2Term)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
  (setupPublic_r0Comp_0 setupPublic_r0Comp_2
   setupSecret_r0Comp_1 setupSecret_r0Comp_2 setupSecret_r0Comp_4
   saltsAt_3_eq saltsAt_4_eq saltsAt_6_eq saltsAt_10_eq
   sendTerms_visAt_3 sendTerms_visAt_4 sendTerms_visAt_6 sendTerms_visAt_10
   plaintextTerms_visAt_3 plaintextTerms_visAt_4 plaintextTerms_visAt_6 plaintextTerms_visAt_10
   pqSecretsList storedStates_trAt_3 storedStates_trAt_4 storedStates_trAt_6 storedStates_trAt_10
   storedSecrets_trAt_3 storedSecrets_trAt_4 storedSecrets_trAt_6 storedSecrets_trAt_10
   bobDoneBaseKeys_trAt_4 storedRatchetKeysNoSkipped
   storedRatchetKeys_trAt_4 storedRatchetKeys_trAt_6 storedRatchetKeys_trAt_10
   whisperTrialsNoSkipped whisperTrials_trAt_4 whisperTrials_trAt_6 whisperTrials_trAt_10)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (encSig encMsg aliceTr aliceTrOpt encTr encSt recvSt aliceSt bobSt0 ratchetState NetE)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB o1 keys1 dhsA dhsB1 dhsA2
   t5 t6 t7 t10 t14 t4_length t5_length t6_length t9_length t13_length
   stA0 coins0 key0 pqm0 m0 stA1 coins1 key1 pqm1 m1 stA2 stB00 stB0' cB cB' cB''
   stB1 stB2 coins2 key2 pqm2 m2 stB3 stA3' cA0 cA1 cA1' stA4 coins3 key3 pqm3 m3 stA5)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (BinTree btGet btToList btGet_mem NodeSkel skelTerm CertNode lookupTerm lookupBytes
   btMapTerm_eq_imp MemoRec collectFromId SeenSound seenSound_empty collectFromId_sound)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tVar tKemPk tKemEnc tKemSS tVk tSig
   tSInit tSSendSt tSSendK tSSendM tSRecvSt tSRecvK tSChain tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07 (dh_10_0 dh_5_22 dh_10_22 dh_10_24)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli (cliTable cliTable_sound)

/-! ## `cliTable` Node Helpers & Soundness Lemmas -/

private noncomputable abbrev cliTerm (id : Nat) : DY.Bytes := lookupTerm cliTable.depth cliTable.idTree id
private noncomputable abbrev cliBytes (id : Nat) : HwBytes := lookupBytes cliTable.depth cliTable.idTree id

private theorem cli_node_wf :
    ∀ n ∈ btToList cliTable.idTree, n.term = skelTerm cliTerm n.skel :=
  btMapTerm_eq_imp cliTable.depth cliTable.idTree cliTable.idTree
    Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs.cli_wire

private theorem cliTerm_eq_of_btGet {id : Nat} {n : CertNode}
    (h : btGet cliTable.depth cliTable.idTree id = some n) : cliTerm id = n.term := by
  unfold cliTerm lookupTerm; rw [h]; rfl

private theorem cliBytes_eq_of_btGet {id : Nat} {n : CertNode}
    (h : btGet cliTable.depth cliTable.idTree id = some n) : cliBytes id = n.bytes := by
  unfold cliBytes lookupBytes; rw [h]; rfl

private theorem gamma_cliTerm_of_btGet {id : Nat} {n : CertNode}
    (h : btGet cliTable.depth cliTable.idTree id = some n) :
    gamma myInterp S0Comp myGhostComp (cliTerm id) = cliBytes id := by
  rw [cliTerm_eq_of_btGet h, cliBytes_eq_of_btGet h]
  exact (cliTable_sound n (btGet_mem h)).2.1.symm

private theorem cliTerm_skel_of_btGet {id : Nat} {n : CertNode}
    (h : btGet cliTable.depth cliTable.idTree id = some n) :
    cliTerm id = skelTerm cliTerm n.skel := by
  rw [cliTerm_eq_of_btGet h]; exact cli_node_wf n (btGet_mem h)

private theorem cliTerm_ne_of_btGet {id1 id2 : Nat} {n1 n2 : CertNode}
    (h1 : btGet cliTable.depth cliTable.idTree id1 = some n1)
    (h2 : btGet cliTable.depth cliTable.idTree id2 = some n2)
    (hne : cliBytes id1 ≠ cliBytes id2) :
    cliTerm id1 ≠ cliTerm id2 := fun h => by
  have hg1 := gamma_cliTerm_of_btGet h1
  have hg2 := gamma_cliTerm_of_btGet h2
  rw [h] at hg1
  exact hne (hg1.symm.trans hg2)

/-! ## `skelAssumedInjective` & ID-Based Memo Collision Checker -/

private def skelAssumedInjective : NodeSkel → Bool
  | .rnd _ sz => sz != 0
  | .dhPk _ | .dh _ _ | .kdf _ _ | .sym _ _ _ | .tr8 _ | .kemEnc _ _ | .kemSS _ _ => true
  | _ => false

private theorem assumedInjective_pack_nonInj {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : DY.BytesView F)
    (h1 : (DY.BytesView.pack x).view? DY.Random.Random = none)
    (h2 : (DY.BytesView.pack x).view? DY.DiffieHellman.DhPk.SubF = none)
    (h3 : (DY.BytesView.pack x).view? DY.DiffieHellman.Dh.SubF = none)
    (h4 : (DY.BytesView.pack x).view? DY.KdfExtract.KdfExtract.SubF = none)
    (h5 : (DY.BytesView.pack x).view? DY.SymEnc.Enc.SubF = none)
    (h6 : (DY.BytesView.pack x).view? DY.Trunc.Trunc8.SubF = none)
    (h7 : (DY.BytesView.pack x).view? DY.PQKem.Encap.SubF = none)
    (h8 : (DY.BytesView.pack x).view? DY.PQKem.SharedSecret.SubF = none) :
    assumedInjective (DY.BytesView.pack x) = false := by
  unfold assumedInjective; rw [h1, h2, h3, h4, h5, h6, h7, h8]; rfl

local macro "close_nonInj_pack" : tactic =>
  `(tactic| (
    refine assumedInjective_pack_nonInj _
      (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
      (DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF _)
      (DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF _)))

private theorem assumedInjective_false_of_skel {tOf : Nat → DY.Bytes} {sk : NodeSkel}
    (h : skelAssumedInjective sk = false) :
    assumedInjective (skelTerm tOf sk) = false := by
  cases sk with
  | rnd ts sz =>
    have hsz : sz = 0 := by simpa [skelAssumedInjective] using h
    subst hsz
    dsimp only [skelTerm, tRnd]
    unfold assumedInjective DY.Random.Random.pack
    rw [DY.BytesView.view_pack,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF]
    rfl
  | dhPk _ | dh _ _ | kdf _ _ | sym _ _ _ | tr8 _ | kemEnc _ _ | kemSS _ _ => cases h
  | lit _ => dsimp only [skelTerm, tLit]; close_nonInj_pack
  | cat _ _ => dsimp only [skelTerm, tCat]; close_nonInj_pack
  | var _ _ _ => dsimp only [skelTerm, tVar]; close_nonInj_pack
  | kemPk _ => dsimp only [skelTerm, tKemPk]; close_nonInj_pack
  | vk _ => dsimp only [skelTerm, tVk]; close_nonInj_pack
  | sig _ _ _ => dsimp only [skelTerm, tSig]; close_nonInj_pack
  | sInit _ _ => dsimp only [skelTerm, tSInit]; close_nonInj_pack
  | sSendSt _ _ => dsimp only [skelTerm, tSSendSt]; close_nonInj_pack
  | sSendK _ _ => dsimp only [skelTerm, tSSendK]; close_nonInj_pack
  | sSendM _ _ => dsimp only [skelTerm, tSSendM]; close_nonInj_pack
  | sRecvSt _ _ => dsimp only [skelTerm, tSRecvSt]; close_nonInj_pack
  | sRecvK _ _ => dsimp only [skelTerm, tSRecvK]; close_nonInj_pack
  | sChain _ _ _ => dsimp only [skelTerm, tSChain]; close_nonInj_pack
  | trW _ _ _ _ _ _ _ => dsimp only [skelTerm, tTrW]; close_nonInj_pack

private def idAssumedInjective (d : Nat) (full : BinTree CertNode) (id : Nat) : Bool :=
  match btGet d full id with
  | some n => skelAssumedInjective n.skel
  | none => true

private theorem assumedInjective_false_of_cliId {id : Nat}
    (h : idAssumedInjective cliTable.depth cliTable.idTree id = false) :
    assumedInjective (cliTerm id) = false := by
  unfold idAssumedInjective at h
  cases hg : btGet cliTable.depth cliTable.idTree id with
  | none => rw [hg] at h; cases h
  | some n =>
    rw [hg] at h
    rw [cliTerm_skel_of_btGet hg]
    exact assumedInjective_false_of_skel h

private def noMemoEntryPairIdOnlyBool (d : Nat) (full : BinTree CertNode)
    (ptsIds : List Nat) (r₁ r₂ : MemoRec) : Bool :=
  let hasPt := fun id : Nat => ptsIds.any (Nat.beq id)
  let inj₁ := idAssumedInjective d full r₁.id
  let inj₂ := idAssumedInjective d full r₂.id
  Nat.beq r₁.id r₂.id || !(r₁.bytes == r₂.bytes) ||
  (!inj₁ && !inj₂) ||
  (hasPt r₁.id && (hasPt r₂.id || !inj₂)) ||
  (hasPt r₂.id && (hasPt r₁.id || !inj₁))

private theorem noMemoEntryPairIdOnlyBool_imp
    {pts : List DY.Bytes} {ptsIds : List Nat} {r₁ r₂ : MemoRec}
    (hpts : ∀ id ∈ ptsIds, cliTerm id ∈ pts)
    (hid₁ : cliTerm r₁.id = r₁.term) (hid₂ : cliTerm r₂.id = r₂.term)
    (hb : noMemoEntryPairIdOnlyBool cliTable.depth cliTable.idTree ptsIds r₁ r₂ = true) :
    noMemoEntryPairCollides pts
      (r₁.term, (gamma' myInterp S0Comp myGhostComp r₁.term).shape, r₁.bytes)
      (r₂.term, (gamma' myInterp S0Comp myGhostComp r₂.term).shape, r₂.bytes) = true := by
  have hPtMem : ∀ {r : MemoRec}, cliTerm r.id = r.term →
      ptsIds.any (Nat.beq r.id) = true → pts.contains r.term = true := by
    intro r hid ha
    rcases List.any_eq_true.mp ha with ⟨id, hmem, hbeq⟩
    have heq : r.id = id := Nat.eq_of_beq_eq_true hbeq
    rw [← hid, heq]
    exact List.contains_iff_mem.mpr (hpts id hmem)
  have hNotInj : ∀ {r : MemoRec}, cliTerm r.id = r.term →
      idAssumedInjective cliTable.depth cliTable.idTree r.id = false →
      assumedInjective r.term = false := by
    intro r hid hni; rw [← hid]; exact assumedInjective_false_of_cliId hni
  unfold noMemoEntryPairIdOnlyBool at hb
  unfold noMemoEntryPairCollides
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb ⊢
  rcases hb with (((hId | hBy) | ⟨hni₁, hni₂⟩) | ⟨hp₁, hp₂ | hni₂⟩) | ⟨hp₂, hp₁ | hni₁⟩
  · have hEq : r₁.term = r₂.term := by rw [← hid₁, ← hid₂, Nat.eq_of_beq_eq_true hId]
    left; left; left; right; rw [hEq]; exact beq_self_eq_true _
  · left; left; left; left; exact hBy
  · left; left; right; exact ⟨hNotInj hid₁ hni₁, hNotInj hid₂ hni₂⟩
  · left; right; exact ⟨hPtMem hid₁ hp₁, Or.inl (hPtMem hid₂ hp₂)⟩
  · left; right; exact ⟨hPtMem hid₁ hp₁, Or.inr (hNotInj hid₂ hni₂)⟩
  · right; exact ⟨hPtMem hid₂ hp₂, Or.inl (hPtMem hid₁ hp₁)⟩
  · right; exact ⟨hPtMem hid₂ hp₂, Or.inr (hNotInj hid₁ hni₁)⟩

private def collectIds (d : Nat) (full : BinTree CertNode) (ids : List Nat)
    (st : Trie Nat × List MemoRec) : Trie Nat × List MemoRec :=
  ids.foldl (fun s id => collectFromId d full 60 s id) st

private theorem collectIds_sound :
    ∀ (ids : List Nat) (st : Trie Nat × List MemoRec),
      SeenSound myInterp S0Comp myGhostComp cliTable.depth cliTable.idTree st.1 st.2 →
      let st' := collectIds cliTable.depth cliTable.idTree ids st
      SeenSound myInterp S0Comp myGhostComp cliTable.depth cliTable.idTree st'.1 st'.2 ∧
      (∀ k ∈ trieToList st.1, k ∈ trieToList st'.1) ∧
      (∀ r ∈ st.2, r ∈ st'.2)
  | [], _, hst => ⟨hst, fun _ => id, fun _ => id⟩
  | id :: rest, st, hst => by
    dsimp only [collectIds, List.foldl_cons]
    have h1 := collectFromId_sound cliTable_sound 60 st id hst
    have h2 := collectIds_sound rest (collectFromId cliTable.depth cliTable.idTree 60 st id) h1.1
    exact ⟨h2.1, fun k hk => h2.2.1 k (h1.2.1 k hk), fun r hr => h2.2.2 r (h1.2.2 r hr)⟩

private def noMemoCollisionIdBool (d : Nat) (full : BinTree CertNode)
    (ptsIds : List Nat) (sfxPairs : List (Nat × Nat))
    (newIds prefIds : List Nat) : Bool :=
  let stNew := collectIds d full newIds (emptyTrie 9, [])
  let stAll := collectIds d full prefIds stNew
  newIds.all (fun id => (trieBucket stNew.1 id).any (Nat.beq id)) &&
  prefIds.all (fun id => (trieBucket stAll.1 id).any (Nat.beq id)) &&
  withForcedList stNew.2 [] fun newMemos =>
  forceTrieOnce (stAll.2.foldl
    (fun mt r => trieInsert mt (firstTwoBytesKey r.bytes) r) (emptyTrie 8)) fun memoTrie =>
  let sfxs := sfxPairs.map fun (a, s) => lookupBytes d full a ++ lookupBytes d full s
  (newMemos.all fun r₁ =>
    !idAssumedInjective d full r₁.id || sfxs.all fun sfx =>
      !(decide (sfx.length ≤ r₁.bytes.length) &&
        (r₁.bytes.drop (r₁.bytes.length - sfx.length) == sfx))) &&
  (newMemos.all fun r₁ =>
    (trieBucket memoTrie (firstTwoBytesKey r₁.bytes)).all fun r₂ =>
      noMemoEntryPairIdOnlyBool d full ptsIds r₁ r₂)

private theorem noMemoCollisionBool_of_idBool
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms : List DY.Bytes}
    {ptsIds newIds prefIds : List Nat} {sfxPairs : List (Nat × Nat)}
    (hsts : storedStates r0Comp tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr = secrets)
    (hpts : plaintextTerms vis = visPts)
    (hptsIds : ∀ id ∈ ptsIds, cliTerm id ∈ visPts)
    (hnew : ∀ t ∈ newTerms, ∃ id ∈ newIds, cliTerm id = t)
    (hpref : ∀ t ∈ sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts,
      ∃ id ∈ prefIds, cliTerm id = t)
    (hsfx : ∀ ls ∈ sts, ∃ p ∈ sfxPairs,
      (∃ n1, btGet cliTable.depth cliTable.idTree p.1 = some n1) ∧
      (∃ n2, btGet cliTable.depth cliTable.idTree p.2 = some n2) ∧
      cliTerm p.1 = (stateAnchorPair ls).1 ∧ cliTerm p.2 = (stateAnchorPair ls).2)
    (hb : noMemoCollisionIdBool cliTable.depth cliTable.idTree ptsIds sfxPairs newIds prefIds = true) :
    noMemoCollisionBool myInterp r0Comp S0Comp myGhostComp tr vis newTerms [] = true := by
  dsimp only [noMemoCollisionIdBool] at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append, forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨hcovNew, hcovPref⟩, hSfxCheck, hPairCheck⟩
  have hS0 := seenSound_empty myInterp S0Comp myGhostComp cliTable.depth cliTable.idTree 9
  have hNew := collectIds_sound newIds (emptyTrie 9, []) hS0
  have hAll := collectIds_sound prefIds (collectIds cliTable.depth cliTable.idTree newIds (emptyTrie 9, [])) hNew.1
  set stNew := collectIds cliTable.depth cliTable.idTree newIds (emptyTrie 9, [])
  set stAll := collectIds cliTable.depth cliTable.idTree prefIds stNew
  set memoTrie := stAll.2.foldl (fun mt r => trieInsert mt (firstTwoBytesKey r.bytes) r) (emptyTrie 8)
  have hInNew : ∀ {t : DY.Bytes}, t ∈ newTerms →
      ∀ m ∈ (gamma' myInterp S0Comp myGhostComp t).memo,
        ∃ r ∈ stNew.2, (r.term, (gamma' myInterp S0Comp myGhostComp r.term).shape, r.bytes) = m := by
    intro t ht m hm
    rcases hnew t ht with ⟨id, hid, hEq⟩
    have hbuck := List.all_eq_true.mp hcovNew id hid
    rcases List.any_eq_true.mp hbuck with ⟨id', hmem, hbeq⟩
    have hid' : id = id' := Nat.eq_of_beq_eq_true hbeq
    have htri : id ∈ trieToList stNew.1 := trieBucket_mem_toList stNew.1 id (hid' ▸ hmem)
    rw [← hEq] at hm
    exact hNew.1.2 id htri m hm
  have hInPref : ∀ {t : DY.Bytes}, t ∈ sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts →
      ∀ m ∈ (gamma' myInterp S0Comp myGhostComp t).memo,
        ∃ r ∈ stAll.2, (r.term, (gamma' myInterp S0Comp myGhostComp r.term).shape, r.bytes) = m := by
    intro t ht m hm
    rcases hpref t ht with ⟨id, hid, hEq⟩
    have hbuck := List.all_eq_true.mp hcovPref id hid
    rcases List.any_eq_true.mp hbuck with ⟨id', hmem, hbeq⟩
    have hid' : id = id' := Nat.eq_of_beq_eq_true hbeq
    have htri : id ∈ trieToList stAll.1 := trieBucket_mem_toList stAll.1 id (hid' ▸ hmem)
    rw [← hEq] at hm
    exact hAll.1.2 id htri m hm
  have hPair : ∀ {r₁ r₂ : MemoRec}, r₁ ∈ stNew.2 → r₂ ∈ stAll.2 →
      noMemoEntryPairCollides visPts
        (r₁.term, (gamma' myInterp S0Comp myGhostComp r₁.term).shape, r₁.bytes)
        (r₂.term, (gamma' myInterp S0Comp myGhostComp r₂.term).shape, r₂.bytes) = true := by
    intro r₁ r₂ hr₁ hr₂
    by_cases hby : r₁.bytes = r₂.bytes
    · have hkey : firstTwoBytesKey r₂.bytes = firstTwoBytesKey r₁.bytes := by rw [hby]
      have hmemT : r₂ ∈ trieBucket memoTrie (firstTwoBytesKey r₁.bytes) := by
        rw [← hkey]
        exact foldl_memoTrie_mem (fun r : MemoRec => firstTwoBytesKey r.bytes) stAll.2 (emptyTrie 8) r₂ (Or.inl hr₂)
      have hb' := List.all_eq_true.mp (List.all_eq_true.mp hPairCheck r₁ hr₁) r₂ hmemT
      exact noMemoEntryPairIdOnlyBool_imp hptsIds (hNew.1.1 r₁ hr₁).1 (hAll.1.1 r₂ hr₂).1 hb'
    · unfold noMemoEntryPairCollides
      have hbf : (r₁.bytes == r₂.bytes) = false := beq_eq_false_iff_ne.mpr hby
      simp [hbf]
  unfold noMemoCollisionBool
  rw [hpts, List.append_nil]
  refine List.all_eq_true.mpr fun x₁ hx₁ => List.all_eq_true.mpr fun x₂ hx₂ => ?_
  rcases List.mem_flatMap.mp hx₁ with ⟨t₁, ht₁, hm₁⟩
  rcases hInNew ht₁ x₁ hm₁ with ⟨r₁, hr₁, hr₁Eq⟩
  rcases List.mem_append.mp hx₂ with hxPref | hxNew
  · rcases List.mem_flatMap.mp hxPref with ⟨t₂, ht₂, hm₂⟩
    unfold prefixTerms principalTerms at ht₂
    rw [hsends, hsts, hsec, hpts] at ht₂
    rcases List.mem_append.mp ht₂ with htPrin | htPt
    · rcases List.mem_append.mp htPrin with htSS | htSec
      · rcases List.mem_append.mp htSS with htSnd | htSt
        · rcases hInPref (by simp [htSnd]) x₂ hm₂ with ⟨r₂, hr₂, hr₂Eq⟩
          rw [← hr₁Eq, ← hr₂Eq]; exact hPair hr₁ hr₂
        · rcases List.mem_map.mp htSt with ⟨ls, hls, rfl⟩
          rcases serialize_localTR_memo myInterp S0Comp myGhostComp ls hm₂ with ⟨p, hp, hmp⟩ | ⟨hni₂, hsfx₂⟩
          · have hpMem : p ∈ sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts := by
              simp only [List.mem_append, List.mem_flatMap]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩))
            rcases hInPref hpMem x₂ hmp with ⟨r₂, hr₂, hr₂Eq⟩
            rw [← hr₁Eq, ← hr₂Eq]; exact hPair hr₁ hr₂
          · by_cases hby : x₁.2.2 = x₂.2.2
            · rcases hsfx ls hls with ⟨⟨a, s⟩, hpMem, ⟨n1, hg1⟩, ⟨n2, hg2⟩, haEq, hsEq⟩
              have hSfxEq : gamma myInterp S0Comp myGhostComp (stateAnchorPair ls).1 ++
                  gamma myInterp S0Comp myGhostComp (stateAnchorPair ls).2 =
                  cliBytes a ++ cliBytes s := by
                rw [← haEq, ← hsEq, gamma_cliTerm_of_btGet hg1, gamma_cliTerm_of_btGet hg2]
              rw [hSfxEq, ← hby, ← hr₁Eq] at hsfx₂
              have hdrop := suffix_drop_eq hsfx₂
              have hchk := List.all_eq_true.mp hSfxCheck r₁ hr₁
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
              rcases hchk with hni₁ | hallSfx
              · have hni1' : assumedInjective x₁.1 = false := by
                  rw [← hr₁Eq, ← (hNew.1.1 r₁ hr₁).1]
                  exact assumedInjective_false_of_cliId hni₁
                unfold noMemoEntryPairCollides; simp [hni1', hni₂]
              · have hsfxIn : cliBytes a ++ cliBytes s ∈
                    sfxPairs.map (fun p => cliBytes p.1 ++ cliBytes p.2) :=
                  List.mem_map.mpr ⟨(a, s), hpMem, rfl⟩
                have hbad := List.all_eq_true.mp hallSfx _ hsfxIn
                change (!(decide ((cliBytes a ++ cliBytes s).length ≤ r₁.bytes.length) &&
                  (r₁.bytes.drop (r₁.bytes.length - (cliBytes a ++ cliBytes s).length) ==
                    cliBytes a ++ cliBytes s))) = true at hbad
                rw [decide_eq_true hdrop.1, hdrop.2, beq_self_eq_true] at hbad
                cases hbad
            · unfold noMemoEntryPairCollides
              have hbf : (x₁.2.2 == x₂.2.2) = false := beq_eq_false_iff_ne.mpr hby
              simp [hbf]
      · rcases hInPref (by simp [htSec]) x₂ hm₂ with ⟨r₂, hr₂, hr₂Eq⟩
        rw [← hr₁Eq, ← hr₂Eq]; exact hPair hr₁ hr₂
    · rcases hInPref (by simp [htPt]) x₂ hm₂ with ⟨r₂, hr₂, hr₂Eq⟩
      rw [← hr₁Eq, ← hr₂Eq]; exact hPair hr₁ hr₂
  · rcases List.mem_flatMap.mp hxNew with ⟨t₂, ht₂, hm₂⟩
    rcases hInNew ht₂ x₂ hm₂ with ⟨r₂, hr₂, hr₂Eq⟩
    rw [← hr₁Eq, ← hr₂Eq]; exact hPair hr₁ (hAll.2.2 r₂ hr₂)

/-! ## UTF-8, DH, SPQR, KEM, and Trace Lookup Helpers -/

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

private theorem utf8_alice :
    "alice".toUTF8 =
      ⟨(Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.bAlice.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by decide +kernel)

private theorem utf8_bob :
    "bob".toUTF8 =
      ⟨(Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.bBob.map UInt8.ofBitVec).toArray⟩ :=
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

private theorem dh_24_10 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 24 32)) (tRnd 10 32) =
    tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := dh_tRnd_le (by decide)
private theorem dh_24_24 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 24 32)) (tRnd 24 32) =
    tDh (tDhPk (tRnd 24 32)) (tRnd 24 32) := dh_tRnd_le (Nat.le_refl _)
private theorem dh_24_45 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 24 32)) (tRnd 45 32) =
    tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := dh_tRnd_ge (by decide)
private theorem dh_45_24 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 45 32)) (tRnd 24 32) =
    tDh (tDhPk (tRnd 45 32)) (tRnd 24 32) := dh_tRnd_le (by decide)
private theorem dh_45_45 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 45 32)) (tRnd 45 32) =
    tDh (tDhPk (tRnd 45 32)) (tRnd 45 32) := dh_tRnd_le (Nat.le_refl _)
private theorem dh_45_65 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 45 32)) (tRnd 65 32) =
    tDh (tDhPk (tRnd 65 32)) (tRnd 45 32) := dh_tRnd_ge (by decide)
private theorem dh_65_24 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 65 32)) (tRnd 24 32) =
    tDh (tDhPk (tRnd 65 32)) (tRnd 24 32) := dh_tRnd_le (by decide)
private theorem dh_65_45 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 65 32)) (tRnd 45 32) =
    tDh (tDhPk (tRnd 65 32)) (tRnd 45 32) := dh_tRnd_le (by decide)
private theorem dh_65_65 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 65 32)) (tRnd 65 32) =
    tDh (tDhPk (tRnd 65 32)) (tRnd 65 32) := dh_tRnd_le (Nat.le_refl _)

private theorem view?_init_sendState (st coins : DY.Bytes) :
    (DY.BytesView.pack (SubF := DY.Spqr.SendState.SubF) ⟨st, coins⟩).view? DY.Spqr.InitState.SubF = none := by
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]

private theorem view?_init_recvState (st msg : DY.Bytes) :
    (DY.BytesView.pack (SubF := DY.Spqr.RecvState.SubF) ⟨st, msg⟩).view? DY.Spqr.InitState.SubF = none := by
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]

private theorem x25519LowOrder_dhPk (s : DY.Bytes) :
    DY.X25519.x25519LowOrder (tDhPk s) = false := by
  have h0 : tDhPk s = DY.DiffieHellman.dhPk s := rfl
  rw [h0]
  unfold DY.X25519.x25519LowOrder
  rw [normalizeX25519Key_dhPk]
  have hn : DY.Literal.bytesToLiteral (DY.DiffieHellman.dhPk s) = none := by
    have h := DY.Literal.literalToBytes_bytesToLiteral (DY.DiffieHellman.dhPk s)
    cases hb : DY.Literal.bytesToLiteral (DY.DiffieHellman.dhPk s) with
    | none => rfl
    | some lit =>
      rw [hb] at h
      have h1 : (DY.DiffieHellman.dhPk s).view? DY.Literal.Literal.SubF = none :=
        DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF _
      have h2 : (DY.Literal.literalToBytes lit : DY.Bytes).view? DY.Literal.Literal.SubF = some ⟨lit⟩ :=
        DY.BytesView.view_pack _
      rw [h] at h1; rw [h1] at h2; cases h2
  rw [hn]

private theorem kemDecap_kemEnc (sk e : DY.Bytes) :
    kemDecap sk (tKemEnc (tKemPk sk) e) = some (tKemSS (tKemPk sk) e) := by
  simp only [kemDecap, tKemEnc, tKemPk, tKemSS, DY.PQKem.Encap.SubF.pack, DY.PQKem.Pk.SubF.pack,
    DY.PQKem.SharedSecret.SubF.pack, DY.BytesView.view_pack, ↓reduceIte]

private theorem spqrRecv_init_b2a (a st c : DY.Bytes) (idx : UInt32) (hpos : idx ≠ 0) :
    spqrRecv (spqrInit a spqrB2A) (tSSendM st c) idx =
      some (tSRecvSt (spqrInit a spqrB2A) (tSSendM st c),
        tSChain a spqrA2B (DY.Spqr.encodeSpqrIndexTerm idx)) := by
  have he : DY.Literal.bytesToLiteral (tSSendM st c) = none := by
    have h := DY.Literal.literalToBytes_bytesToLiteral (tSSendM st c)
    cases hb : DY.Literal.bytesToLiteral (tSSendM st c) with
    | none => rfl
    | some lit =>
      rw [hb] at h
      have h1 : (tSSendM st c).view? DY.Literal.Literal.SubF = none :=
        DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF _
      have h2 : (DY.Literal.literalToBytes lit : DY.Bytes).view? DY.Literal.Literal.SubF = some ⟨lit⟩ :=
        DY.BytesView.view_pack _
      rw [h] at h1; rw [h1] at h2; cases h2
  have hi : (spqrInit a spqrB2A).view? DY.Spqr.InitState.SubF = some ⟨a, spqrB2A⟩ :=
    DY.BytesView.view_pack _
  have hd : DY.Literal.bytesToLiteral spqrB2A = some { data := #[1] } :=
    DY.Literal.bytesToLiteral_literalToBytes { data := #[1] }
  unfold spqrRecv DY.Spqr.spqrEmptyMsg DY.Spqr.spqrParamsDir?
  rw [he]; dsimp only
  rw [hi]; dsimp only
  rw [hd]; dsimp only
  simp [hpos, tSRecvSt, tSChain, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrDirectionParams,
    spqrA2B, DY.Spqr.Direction.flip]

local macro "peel_at?" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat rw [at?_append_of_lt _ _ (by simp only [dylean_trace_simps, $args,*]; decide)]
    rw [at?_append_at _ _ (by simp only [dylean_trace_simps, $args,*])]
    try simp only [$args,*]
    try rfl))

private theorem getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {m : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE m)) :
    tr.getMessageSentAt i = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1, h]

private theorem ekTerm_eq_o1 : ekTerm = o1.ek := by
  unfold ekTerm
  rw [getMessageSentAt_of_at? (by dsimp only [t5, aliceTr, aliceTrOpt, o1]; peel_at? [t4_length])]; rfl

private theorem ctTerm_eq_o1 : ctTerm = o1.ct := by
  unfold ctTerm
  rw [getMessageSentAt_of_at? (by dsimp only [t5, aliceTr, aliceTrOpt, o1]; peel_at? [t4_length])]; rfl

private theorem msg0Term_eq_enc : msg0Term = encMsg stA0 coins0 key0 m0 := by
  unfold msg0Term
  rw [getMessageSentAt_of_at? (by dsimp only [t6, encTr, m0, coins0]; peel_at? [t5_length]), t5_length]; rfl

private theorem msg1Term_eq_enc : msg1Term = encMsg stA1 coins1 key1 m1 := by
  unfold msg1Term
  rw [getMessageSentAt_of_at? (by dsimp only [t7, encTr, m1, coins1]; peel_at? [t6_length]), t6_length]; rfl

private theorem msgReply0Term_eq_enc : msgReply0Term = encMsg stB2 coins2 key2 m2 := by
  unfold msgReply0Term
  rw [getMessageSentAt_of_at? (by dsimp only [t10, encTr, m2, coins2]; peel_at? [t9_length]), t9_length]; rfl

private theorem msg2Term_eq_enc : msg2Term = encMsg stA4 coins3 key3 m3 := by
  unfold msg2Term
  rw [getMessageSentAt_of_at? (by dsimp only [t14, encTr, m3, coins3]; peel_at? [t13_length]), t13_length]; rfl

/-! ## Pure `NodeSkel` Checkers for `trMsgKeys`, `computeMac`, `symDec`, and `noMacForgeryBool` -/

private def checkKdfNode (d : Nat) (full : BinTree CertNode) (id a b : Nat) : Bool :=
  match btGet d full id with
  | some n => match n.skel with | .kdf a' b' => Nat.beq a a' && Nat.beq b b' | _ => false
  | none => false

private def checkCatNode (d : Nat) (full : BinTree CertNode) (id a b : Nat) : Bool :=
  match btGet d full id with
  | some n => match n.skel with | .cat a' b' => Nat.beq a a' && Nat.beq b b' | _ => false
  | none => false

private theorem cliTerm_of_checkKdf {id a b : Nat}
    (h : checkKdfNode cliTable.depth cliTable.idTree id a b = true) :
    cliTerm id = tKdf (cliTerm a) (cliTerm b) := by
  unfold checkKdfNode at h
  cases hg : btGet cliTable.depth cliTable.idTree id with
  | none => rw [hg] at h; cases h
  | some n =>
    rw [hg] at h; dsimp only at h
    cases hs : n.skel <;> rw [hs] at h <;> try cases h
    simp only [Bool.and_eq_true] at h
    have ha := Nat.eq_of_beq_eq_true h.1; have hb := Nat.eq_of_beq_eq_true h.2
    subst ha; subst hb
    rw [cliTerm_skel_of_btGet hg, hs]; rfl

private theorem cliTerm_of_checkCat {id a b : Nat}
    (h : checkCatNode cliTable.depth cliTable.idTree id a b = true) :
    cliTerm id = tCat (cliTerm a) (cliTerm b) := by
  unfold checkCatNode at h
  cases hg : btGet cliTable.depth cliTable.idTree id with
  | none => rw [hg] at h; cases h
  | some n =>
    rw [hg] at h; dsimp only at h
    cases hs : n.skel <;> rw [hs] at h <;> try cases h
    simp only [Bool.and_eq_true] at h
    have ha := Nat.eq_of_beq_eq_true h.1; have hb := Nat.eq_of_beq_eq_true h.2
    subst ha; subst hb
    rw [cliTerm_skel_of_btGet hg, hs]; rfl

private theorem cliTerm_132 :
    DY.Concat.concat (DY.Literal.literalToBytes "WhisperMessageKeys".toUTF8)
      (DY.Literal.literalToBytes ⟨#[1]⟩) = cliTerm 132 := by
  rw [utf8_msgKeysInfo]; rfl

private theorem cliTerm_134 :
    DY.Concat.concat (DY.Literal.literalToBytes "WhisperMessageKeys".toUTF8)
      (DY.Literal.literalToBytes ⟨#[2]⟩) = cliTerm 134 := by
  rw [utf8_msgKeysInfo]; rfl

private theorem cliTerm_137 :
    DY.Concat.concat (DY.Literal.literalToBytes "WhisperMessageKeys".toUTF8)
      (DY.Literal.literalToBytes ⟨#[3]⟩) = cliTerm 137 := by
  rw [utf8_msgKeysInfo]; rfl

private structure SaltMacSpec where
  saltId : Nat
  ckId : Nat
  mkId : Nat
  ivId : Nat
  tagId : Nat
  decHit? : Option Nat

private def checkSaltMacSpec (d : Nat) (full : BinTree CertNode)
    (seedId peerId myId wireId : Nat) (s : SaltMacSpec) : Bool :=
  match btGet d full s.ckId, btGet d full s.mkId, btGet d full s.ivId, btGet d full s.tagId with
  | some nCk, some nMk, some nIv, some nTag =>
    match nCk.skel, nMk.skel, nIv.skel, nTag.skel with
    | .kdf prkId c132, .kdf prkId' mkInId, .kdf prkId'' ivInId, .tr8 macInId =>
      Nat.beq c132 132 && Nat.beq prkId prkId' && Nat.beq prkId prkId'' &&
      checkKdfNode d full prkId s.saltId seedId &&
      checkCatNode d full mkInId s.ckId 134 &&
      checkCatNode d full ivInId s.mkId 137 &&
      match btGet d full macInId with
      | some nMacIn =>
        match nMacIn.skel with
        | .kdf mkId' cat1Id =>
          Nat.beq s.mkId mkId' &&
          match btGet d full cat1Id with
          | some nCat1 =>
            match nCat1.skel with
            | .cat peerId' cat2Id =>
              Nat.beq peerId peerId' && checkCatNode d full cat2Id myId wireId
            | _ => false
          | none => false
        | _ => false
      | none => false
    | _, _, _, _ => false
  | _, _, _, _ => false

private theorem checkSaltMacSpec_sound
    {seedId peerId myId wireId : Nat} {s : SaltMacSpec}
    (h : checkSaltMacSpec cliTable.depth cliTable.idTree seedId peerId myId wireId s = true) :
    (∃ nCk, btGet cliTable.depth cliTable.idTree s.ckId = some nCk) ∧
    (∃ nMk, btGet cliTable.depth cliTable.idTree s.mkId = some nMk) ∧
    (∃ nIv, btGet cliTable.depth cliTable.idTree s.ivId = some nIv) ∧
    (∃ nTag, btGet cliTable.depth cliTable.idTree s.tagId = some nTag) ∧
    trMsgKeys (cliTerm s.saltId) (cliTerm seedId) =
      { cipherKey := cliTerm s.ckId, macKey := cliTerm s.mkId, iv := cliTerm s.ivId } ∧
    computeMac (cliTerm s.mkId) (cliTerm peerId) (cliTerm myId) (cliTerm wireId) = cliTerm s.tagId := by
  unfold checkSaltMacSpec at h
  cases hCk : btGet cliTable.depth cliTable.idTree s.ckId with
  | none => rw [hCk] at h; cases h
  | some nCk =>
  cases hMk : btGet cliTable.depth cliTable.idTree s.mkId with
  | none => rw [hCk, hMk] at h; cases h
  | some nMk =>
  cases hIv : btGet cliTable.depth cliTable.idTree s.ivId with
  | none => rw [hCk, hMk, hIv] at h; cases h
  | some nIv =>
  cases hTag : btGet cliTable.depth cliTable.idTree s.tagId with
  | none => rw [hCk, hMk, hIv, hTag] at h; cases h
  | some nTag =>
  rw [hCk, hMk, hIv, hTag] at h; dsimp only at h
  cases hsCk : nCk.skel <;> rw [hsCk] at h <;> try cases h
  rename_i prkId c132
  cases hsMk : nMk.skel <;> rw [hsMk] at h <;> try cases h
  rename_i prkId' mkInId
  cases hsIv : nIv.skel <;> rw [hsIv] at h <;> try cases h
  rename_i prkId'' ivInId
  cases hsTag : nTag.skel <;> rw [hsTag] at h <;> try cases h
  rename_i macInId
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hc132, hp1⟩, hp2⟩, hprk⟩, hmkIn⟩, hivIn⟩, hmac⟩
  have hc132' := Nat.eq_of_beq_eq_true hc132; subst hc132'
  have hp1' := Nat.eq_of_beq_eq_true hp1; subst hp1'
  have hp2' := Nat.eq_of_beq_eq_true hp2; subst hp2'
  cases hMacIn : btGet cliTable.depth cliTable.idTree macInId with
  | none => rw [hMacIn] at hmac; cases hmac
  | some nMacIn =>
  rw [hMacIn] at hmac; dsimp only at hmac
  cases hsMacIn : nMacIn.skel <;> rw [hsMacIn] at hmac <;> try cases hmac
  rename_i mkId' cat1Id
  simp only [Bool.and_eq_true] at hmac
  rcases hmac with ⟨hmkEq, hcat1⟩
  have hmkEq' := Nat.eq_of_beq_eq_true hmkEq; subst hmkEq'
  cases hCat1 : btGet cliTable.depth cliTable.idTree cat1Id with
  | none => rw [hCat1] at hcat1; cases hcat1
  | some nCat1 =>
  rw [hCat1] at hcat1; dsimp only at hcat1
  cases hsCat1 : nCat1.skel <;> rw [hsCat1] at hcat1 <;> try cases hcat1
  rename_i peerId' cat2Id
  simp only [Bool.and_eq_true] at hcat1
  rcases hcat1 with ⟨hpeerEq, hcat2⟩
  have hpeerEq' := Nat.eq_of_beq_eq_true hpeerEq; subst hpeerEq'
  have hPrkTerm : cliTerm prkId = tKdf (cliTerm s.saltId) (cliTerm seedId) := cliTerm_of_checkKdf hprk
  have hMkInTerm : cliTerm mkInId = tCat (cliTerm s.ckId) (cliTerm 134) := cliTerm_of_checkCat hmkIn
  have hIvInTerm : cliTerm ivInId = tCat (cliTerm s.mkId) (cliTerm 137) := cliTerm_of_checkCat hivIn
  have hCkTerm : cliTerm s.ckId = tKdf (cliTerm prkId) (cliTerm 132) := by
    rw [cliTerm_skel_of_btGet hCk, hsCk]; rfl
  have hMkTerm : cliTerm s.mkId = tKdf (cliTerm prkId) (cliTerm mkInId) := by
    rw [cliTerm_skel_of_btGet hMk, hsMk]; rfl
  have hIvTerm : cliTerm s.ivId = tKdf (cliTerm prkId) (cliTerm ivInId) := by
    rw [cliTerm_skel_of_btGet hIv, hsIv]; rfl
  have hCat2Term : cliTerm cat2Id = tCat (cliTerm myId) (cliTerm wireId) := cliTerm_of_checkCat hcat2
  have hCat1Term : cliTerm cat1Id = tCat (cliTerm peerId) (cliTerm cat2Id) := by
    rw [cliTerm_skel_of_btGet hCat1, hsCat1]; rfl
  have hMacInTerm : cliTerm macInId = tKdf (cliTerm s.mkId) (cliTerm cat1Id) := by
    rw [cliTerm_skel_of_btGet hMacIn, hsMacIn]; rfl
  have hTagTerm : cliTerm s.tagId = tTr8 (cliTerm macInId) := by
    rw [cliTerm_skel_of_btGet hTag, hsTag]; rfl
  refine ⟨⟨nCk, rfl⟩, ⟨nMk, rfl⟩, ⟨nIv, rfl⟩, ⟨nTag, rfl⟩, ?_, ?_⟩
  · unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hkdfBlock2
      DY.Libsignal.TripleRatchet.hkdfBlock3 DY.Libsignal.TripleRatchet.hmac
      DY.Libsignal.TripleRatchet.lit DY.Libsignal.TripleRatchet.litByte
    dsimp only
    rw [cliTerm_132, cliTerm_134, cliTerm_137]
    change ({ cipherKey := tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId)) (cliTerm 132),
              macKey := tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId))
                (tCat (tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId)) (cliTerm 132)) (cliTerm 134)),
              iv := tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId))
                (tCat (tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId))
                  (tCat (tKdf (tKdf (cliTerm s.saltId) (cliTerm seedId)) (cliTerm 132)) (cliTerm 134)))
                  (cliTerm 137)) } : DY.Libsignal.TripleRatchet.MessageKeys) = _
    rw [← hPrkTerm, ← hCkTerm, ← hMkInTerm, ← hMkTerm, ← hIvInTerm, ← hIvTerm]
  · unfold computeMac DY.Libsignal.TripleRatchet.hmac
    change tTr8 (tKdf (cliTerm s.mkId) (tCat (cliTerm peerId) (tCat (cliTerm myId) (cliTerm wireId)))) = _
    rw [← hCat2Term, ← hCat1Term, ← hMacInTerm, ← hTagTerm]

private def checkSymDecSpec (d : Nat) (full : BinTree CertNode)
    (msgCkId msgIvId msgMId : Nat) (s : SaltMacSpec) : Bool :=
  match s.decHit? with
  | some mId => Nat.beq s.ckId msgCkId && Nat.beq s.ivId msgIvId && Nat.beq mId msgMId
  | none =>
    (btGet d full s.ckId).isSome && (btGet d full msgCkId).isSome &&
    !(lookupBytes d full s.ckId == lookupBytes d full msgCkId)

private theorem checkSymDecSpec_sound {msgCkId msgIvId msgMId : Nat} {s : SaltMacSpec}
    (h : checkSymDecSpec cliTable.depth cliTable.idTree msgCkId msgIvId msgMId s = true) :
    DY.SymEnc.symDec (cliTerm s.ckId) (cliTerm s.ivId)
        (tSym (cliTerm msgCkId) (cliTerm msgIvId) (cliTerm msgMId)) =
      s.decHit?.map cliTerm := by
  unfold checkSymDecSpec at h
  simp only [DY.SymEnc.symDec, tSym, DY.SymEnc.Enc.SubF.pack, DY.BytesView.view_pack]
  cases hd : s.decHit? with
  | some mId =>
    rw [hd] at h; simp only [Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1.1
    have h2 := Nat.eq_of_beq_eq_true h.1.2
    have h3 := Nat.eq_of_beq_eq_true h.2
    subst h1; subst h2; subst h3; simp
  | none =>
    rw [hd] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Option.isSome_iff_exists.mp h.1.1 with ⟨n1, hg1⟩
    rcases Option.isSome_iff_exists.mp h.1.2 with ⟨n2, hg2⟩
    have hneB : cliBytes s.ckId ≠ cliBytes msgCkId := beq_eq_false_iff_ne.mp h.2
    have hneT : cliTerm s.ckId ≠ cliTerm msgCkId := cliTerm_ne_of_btGet hg1 hg2 hneB
    simp [hneT]

private structure TrialIdSpec where
  peerId : Nat
  myId : Nat
  extraIds : List Nat
  seedId : Nat
  ownSpecs : List SaltMacSpec
  honestSpecs : List SaltMacSpec

private noncomputable def trialIdSpecToCtx (t : TrialIdSpec) : TrialCtx :=
  { peerIk := cliTerm t.peerId
    myIk := cliTerm t.myId
    extra := t.extraIds.map cliTerm
    ownSalts := t.ownSpecs.map (fun s => cliTerm s.saltId)
    seed? := some (cliTerm t.seedId) }

private def trialSpecNewIds (t : TrialIdSpec) : List Nat :=
  t.extraIds ++ t.honestSpecs.flatMap fun s => [s.ckId, s.mkId, s.ivId, s.tagId] ++ s.decHit?.toList

private def checkTrialSpec (d : Nat) (full : BinTree CertNode)
    (honestIds : List Nat) (wireId msgCkId msgIvId msgMId : Nat) (t : TrialIdSpec) : Bool :=
  (btGet d full t.seedId).isSome &&
  (t.honestSpecs.map (·.saltId) == honestIds) &&
  t.ownSpecs.all (checkSaltMacSpec d full t.seedId t.peerId t.myId wireId) &&
  t.honestSpecs.all (fun s =>
    checkSaltMacSpec d full t.seedId t.peerId t.myId wireId s &&
    checkSymDecSpec d full msgCkId msgIvId msgMId s)

private theorem trialTerms_covered_of_spec
    {honestIds : List Nat} {wireId msgCkId msgIvId msgMId : Nat}
    {msg : TRSignalMsg} {t : TrialIdSpec}
    (hw : msg.wire = cliTerm wireId)
    (hct : msg.ciphertext = tSym (cliTerm msgCkId) (cliTerm msgIvId) (cliTerm msgMId))
    (hchk : checkTrialSpec cliTable.depth cliTable.idTree honestIds wireId msgCkId msgIvId msgMId t = true) :
    ∀ x ∈ trialTerms (honestIds.map cliTerm) msg (trialIdSpecToCtx t),
      ∃ id ∈ trialSpecNewIds t, cliTerm id = x := by
  unfold checkTrialSpec at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hhon⟩, _⟩, hhs⟩
  intro x hx
  unfold trialTerms trialIdSpecToCtx at hx
  dsimp only at hx
  rcases List.mem_append.mp hx with hEx | hFlat
  · rcases List.mem_map.mp hEx with ⟨id, hid, rfl⟩
    exact ⟨id, List.mem_append_left _ hid, rfl⟩
  · rw [← hhon, List.map_map] at hFlat
    rcases List.mem_flatMap.mp hFlat with ⟨salt, hsalt, hxIn⟩
    rcases List.mem_map.mp hsalt with ⟨s, hsMem, rfl⟩
    have hsi := List.all_eq_true.mp hhs s hsMem
    simp only [Bool.and_eq_true] at hsi
    have hsm := checkSaltMacSpec_sound hsi.1
    have hsd := checkSymDecSpec_sound hsi.2
    dsimp only [Function.comp] at hxIn
    rw [hsm.2.2.2.2.1, hw, hsm.2.2.2.2.2, hct, hsd] at hxIn
    rcases List.mem_append.mp hxIn with hx4 | hxDec
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx4
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact ⟨s.ckId, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hsMem, by simp⟩), rfl⟩
      · exact ⟨s.mkId, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hsMem, by simp⟩), rfl⟩
      · exact ⟨s.ivId, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hsMem, by simp⟩), rfl⟩
      · exact ⟨s.tagId, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hsMem, by simp⟩), rfl⟩
    · cases hdh : s.decHit? with
      | none => rw [hdh] at hxDec; simp at hxDec
      | some mId =>
        rw [hdh] at hxDec; simp at hxDec; subst hxDec
        exact ⟨mId, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hsMem, by simp [hdh]⟩), rfl⟩

private def noMacForgeryIdBool (d : Nat) (full : BinTree CertNode)
    (macId macSeedId : Nat) (specs : List TrialIdSpec) : Bool :=
  (btGet d full macId).isSome && (btGet d full macSeedId).isSome &&
  (specs.all fun t => t.ownSpecs.all fun k =>
    !(lookupBytes d full k.tagId == lookupBytes d full macId) ||
    t.honestSpecs.any fun h =>
      (lookupBytes d full h.ckId == lookupBytes d full k.ckId) &&
      (lookupBytes d full h.mkId == lookupBytes d full k.mkId) &&
      (lookupBytes d full h.ivId == lookupBytes d full k.ivId)) &&
  (specs.all fun t => t.ownSpecs.all fun k =>
    !(lookupBytes d full k.tagId == lookupBytes d full macId) ||
    specs.all fun t₀ =>
      (lookupBytes d full t.seedId == lookupBytes d full t₀.seedId) ||
      (((t₀.ownSpecs ++ t₀.honestSpecs).all fun s₀ =>
          !(lookupBytes d full s₀.tagId == lookupBytes d full macId)) &&
       !(lookupBytes d full macSeedId == lookupBytes d full t₀.seedId)))

private theorem noMacForgeryBool_of_idBool
    {honestIds : List Nat} {wireId msgCkId msgIvId msgMId macId macSeedId : Nat}
    {msg : TRSignalMsg} {specs : List TrialIdSpec}
    (hw : msg.wire = cliTerm wireId)
    (hmac : msg.mac = cliTerm macId)
    (hseed : extractMacSeed? msg.mac = some (cliTerm macSeedId))
    (hspecs : specs.all (checkTrialSpec cliTable.depth cliTable.idTree honestIds wireId msgCkId msgIvId msgMId) = true)
    (hchk : noMacForgeryIdBool cliTable.depth cliTable.idTree macId macSeedId specs = true) :
    noMacForgeryBool myInterp S0Comp myGhostComp (honestIds.map cliTerm) msg (specs.map trialIdSpecToCtx) = true := by
  unfold noMacForgeryIdBool at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hMacGet, hSeedGet⟩, hUnk⟩, hTr⟩
  rcases Option.isSome_iff_exists.mp hMacGet with ⟨nMac, hgMac⟩
  rcases Option.isSome_iff_exists.mp hSeedGet with ⟨nSeed, hgSeed⟩
  have hGammaMac : gamma myInterp S0Comp myGhostComp msg.mac = cliBytes macId := by
    rw [hmac]; exact gamma_cliTerm_of_btGet hgMac
  have hSpecUnpack : ∀ t ∈ specs,
      (∃ nS, btGet cliTable.depth cliTable.idTree t.seedId = some nS) ∧
      t.honestSpecs.map (·.saltId) = honestIds ∧
      (∀ k ∈ t.ownSpecs, checkSaltMacSpec cliTable.depth cliTable.idTree t.seedId t.peerId t.myId wireId k = true) ∧
      (∀ h ∈ t.honestSpecs, checkSaltMacSpec cliTable.depth cliTable.idTree t.seedId t.peerId t.myId wireId h = true) := by
    intro t ht
    have hc := List.all_eq_true.mp hspecs t ht
    unfold checkTrialSpec at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨Option.isSome_iff_exists.mp hc.1.1.1, hc.1.1.2,
      fun k hk => List.all_eq_true.mp hc.1.2 k hk,
      fun h hh => (Bool.and_eq_true .. |>.mp (List.all_eq_true.mp hc.2 h hh)).1⟩
  unfold noMacForgeryBool
  simp only [Bool.and_eq_true]
  constructor
  · unfold noUnknownSeedMacGuessBool
    refine List.all_eq_true.mpr fun ctx hctx => ?_
    rcases List.mem_map.mp hctx with ⟨t, ht, rfl⟩
    rcases hSpecUnpack t ht with ⟨_, hhon, hown, hhs⟩
    dsimp only [trialIdSpecToCtx]
    refine List.all_eq_true.mpr fun salt hsalt => ?_
    rcases List.mem_map.mp hsalt with ⟨k, hk, rfl⟩
    have hkm := checkSaltMacSpec_sound (hown k hk)
    rcases hkm with ⟨⟨nCk, hgCk⟩, ⟨nMk, hgMk⟩, ⟨nIv, hgIv⟩, ⟨nTag, hgTag⟩, hmkEq, htagEq⟩
    rw [hmkEq]; dsimp only
    rw [hw, htagEq, gamma_cliTerm_of_btGet hgTag, hGammaMac]
    have hku := List.all_eq_true.mp (List.all_eq_true.mp hUnk t ht) k hk
    simp only [Bool.or_eq_true] at hku ⊢
    rcases hku with hne | hany
    · exact Or.inl hne
    · right
      rcases List.any_eq_true.mp hany with ⟨h, hh, hmatch⟩
      refine List.any_eq_true.mpr ⟨cliTerm h.saltId, ?_, ?_⟩
      · rw [← hhon, List.map_map]; exact List.mem_map.mpr ⟨h, hh, rfl⟩
      · have hhm := checkSaltMacSpec_sound (hhs h hh)
        rcases hhm with ⟨⟨nCk', hgCk'⟩, ⟨nMk', hgMk'⟩, ⟨nIv', hgIv'⟩, _, hmkEq', _⟩
        rw [hmkEq']; dsimp only
        rw [gamma_cliTerm_of_btGet hgCk', gamma_cliTerm_of_btGet hgCk,
          gamma_cliTerm_of_btGet hgMk', gamma_cliTerm_of_btGet hgMk,
          gamma_cliTerm_of_btGet hgIv', gamma_cliTerm_of_btGet hgIv]
        exact hmatch
  · unfold noTruncatedMacSeedCollisionBool
    rw [hseed]
    refine List.all_eq_true.mpr fun ctx hctx => ?_
    rcases List.mem_map.mp hctx with ⟨t, ht, rfl⟩
    rcases hSpecUnpack t ht with ⟨⟨nSt, hgSt⟩, _, hown, _⟩
    dsimp only [trialIdSpecToCtx]
    refine List.all_eq_true.mpr fun salt hsalt => ?_
    rcases List.mem_map.mp hsalt with ⟨k, hk, rfl⟩
    have hkm := checkSaltMacSpec_sound (hown k hk)
    rcases hkm with ⟨_, _, _, ⟨nTag, hgTag⟩, hmkEq, htagEq⟩
    rw [hmkEq]; dsimp only
    rw [hw, htagEq, gamma_cliTerm_of_btGet hgTag, hGammaMac]
    have hkt := List.all_eq_true.mp (List.all_eq_true.mp hTr t ht) k hk
    simp only [Bool.or_eq_true] at hkt ⊢
    rcases hkt with hne | hall0
    · exact Or.inl hne
    · right
      refine List.all_eq_true.mpr fun ctx₀ hctx₀ => ?_
      rcases List.mem_map.mp hctx₀ with ⟨t₀, ht₀, rfl⟩
      rcases hSpecUnpack t₀ ht₀ with ⟨⟨nSt₀, hgSt₀⟩, hhon₀, hown₀, hhs₀⟩
      dsimp only [trialIdSpecToCtx]
      rw [gamma_cliTerm_of_btGet hgSt, gamma_cliTerm_of_btGet hgSt₀]
      have h0 := List.all_eq_true.mp hall0 t₀ ht₀
      simp only [Bool.or_eq_true] at h0 ⊢
      rcases h0 with hsame | hand
      · exact Or.inl hsame
      · right
        simp only [Bool.and_eq_true] at hand ⊢
        rcases hand with ⟨hallS, hneSeed⟩
        constructor
        · refine List.all_eq_true.mpr fun s0 hs0 => ?_
          rcases List.mem_append.mp hs0 with hsOwn | hsHon
          · rcases List.mem_map.mp hsOwn with ⟨s, hsMem, rfl⟩
            have hsm := checkSaltMacSpec_sound (hown₀ s hsMem)
            rcases hsm with ⟨_, _, _, ⟨nTag0, hgTag0⟩, hmkEq0, htagEq0⟩
            rw [hmkEq0]; dsimp only
            rw [htagEq0, gamma_cliTerm_of_btGet hgTag0]
            exact List.all_eq_true.mp hallS s (List.mem_append_left _ hsMem)
          · rw [← hhon₀, List.map_map] at hsHon
            rcases List.mem_map.mp hsHon with ⟨s, hsMem, rfl⟩
            have hsm := checkSaltMacSpec_sound (hhs₀ s hsMem)
            rcases hsm with ⟨_, _, _, ⟨nTag0, hgTag0⟩, hmkEq0, htagEq0⟩
            dsimp only [Function.comp]
            rw [hmkEq0]; dsimp only
            rw [htagEq0, gamma_cliTerm_of_btGet hgTag0]
            exact List.all_eq_true.mp hallS s (List.mem_append_right _ hsMem)
        · have hneB : cliBytes macSeedId ≠ cliBytes t₀.seedId := by
            simp only [Bool.not_eq_true'] at hneSeed; exact beq_eq_false_iff_ne.mp hneSeed
          have hneT : cliTerm macSeedId ≠ cliTerm t₀.seedId := cliTerm_ne_of_btGet hgSeed hgSt₀ hneB
          simp [beq_eq_false_iff_ne.mpr hneT]

/-! ## Canonical `cliTerm` Equalities for States, Messages, Secrets, and Proxy Roots -/

private theorem o1_ek_cli : o1.ek = cliTerm 17 := by
  dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [t4_length]; rfl

private theorem o1_ct_cli : o1.ct = cliTerm 127 := by
  dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement]
  rw [t4_length]; rfl

private theorem ekTerm_cli : ekTerm = cliTerm 17 := ekTerm_eq_o1.trans o1_ek_cli
private theorem ctTerm_cli : ctTerm = cliTerm 127 := ctTerm_eq_o1.trans o1_ct_cli

private theorem keys1_cli :
    keys1 = { rk := cliTerm 31, ck := cliTerm 47, pqr := cliTerm 51 } := by
  have hk : keys1 = pqxdhKdf (pqxdhIkm
      (tDh (tDhPk (tRnd 10 32)) (tRnd 0 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 5 32))
      (tDh (tDhPk (tRnd 22 32)) (tRnd 10 32)) none
      (tKemSS (tKemPk (tRnd 16 64)) (tRnd 23 32))) := by
    dsimp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement, agree, ikA, ikB, spkB]
    rw [t4_length]; simp only [normalizeX25519Key_dhPk]
    change pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 0 32))
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 5 32)) (tRnd 22 32))
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 22 32)) none _) = _
    rw [dh_10_0, dh_5_22, dh_10_22]; rfl
  rw [hk]
  simp only [pqxdhKdf, pqxdhIkm, DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.PQXDH.discontinuity,
    DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
    DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
    DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.TripleRatchet.lit,
    DY.Libsignal.TripleRatchet.litByte, utf8_pqxdhInfo]
  rfl

local macro "close_kdfRk_cli" : tactic =>
  `(tactic| (
    simp only [DY.Libsignal.TripleRatchet.kdfRk, DY.Libsignal.TripleRatchet.hkdfBlock1,
      DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hmac,
      DY.Libsignal.TripleRatchet.lit, DY.Libsignal.TripleRatchet.litByte, utf8_ratchetInfo]
    rfl))

private theorem kdfRk_31_34 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 31) (cliTerm 34) = (cliTerm 38, cliTerm 42) := by close_kdfRk_cli
private theorem kdfRk_38_67 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38) (cliTerm 67) = (cliTerm 69, cliTerm 71) := by close_kdfRk_cli
private theorem kdfRk_69_85 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 69) (cliTerm 85) = (cliTerm 87, cliTerm 89) := by close_kdfRk_cli
private theorem kdfRk_38_246 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38) (cliTerm 246) = (cliTerm 248, cliTerm 250) := by close_kdfRk_cli
private theorem kdfRk_69_341 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 69) (cliTerm 341) = (cliTerm 343, cliTerm 345) := by close_kdfRk_cli
private theorem kdfRk_38_436 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38) (cliTerm 436) = (cliTerm 438, cliTerm 440) := by close_kdfRk_cli
private theorem kdfRk_87_517 : DY.Libsignal.TripleRatchet.kdfRk (cliTerm 87) (cliTerm 517) = (cliTerm 519, cliTerm 521) := by close_kdfRk_cli

private theorem createChain_cli_14_32 : createChain (cliTerm 31) (cliTerm 14) (cliTerm 32) = (cliTerm 38, cliTerm 42) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 31)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 10 32))) (tRnd 24 32)) = _
  rw [normalizeX25519Key_dhPk, dh_10_24]; exact kdfRk_31_34

private theorem createChain_cli_33_13 : createChain (cliTerm 31) (cliTerm 33) (cliTerm 13) = (cliTerm 38, cliTerm 42) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 31)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 24 32))) (tRnd 10 32)) = _
  rw [normalizeX25519Key_dhPk, dh_24_10]; exact kdfRk_31_34

private theorem createChain_cli_33_32 : createChain (cliTerm 38) (cliTerm 33) (cliTerm 32) = (cliTerm 248, cliTerm 250) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 24 32))) (tRnd 24 32)) = _
  rw [normalizeX25519Key_dhPk, dh_24_24]; exact kdfRk_38_246

private theorem createChain_cli_33_65 : createChain (cliTerm 38) (cliTerm 33) (cliTerm 65) = (cliTerm 69, cliTerm 71) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 24 32))) (tRnd 45 32)) = _
  rw [normalizeX25519Key_dhPk, dh_24_45]; exact kdfRk_38_67

private theorem createChain_cli_66_32 : createChain (cliTerm 38) (cliTerm 66) (cliTerm 32) = (cliTerm 69, cliTerm 71) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 45 32))) (tRnd 24 32)) = _
  rw [normalizeX25519Key_dhPk, dh_45_24]; exact kdfRk_38_67

private theorem createChain_cli_66_65 : createChain (cliTerm 69) (cliTerm 66) (cliTerm 65) = (cliTerm 343, cliTerm 345) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 69)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 45 32))) (tRnd 45 32)) = _
  rw [normalizeX25519Key_dhPk, dh_45_45]; exact kdfRk_69_341

private theorem createChain_cli_66_83 : createChain (cliTerm 69) (cliTerm 66) (cliTerm 83) = (cliTerm 87, cliTerm 89) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 69)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 45 32))) (tRnd 65 32)) = _
  rw [normalizeX25519Key_dhPk, dh_45_65]; exact kdfRk_69_85

private theorem createChain_cli_84_32 : createChain (cliTerm 38) (cliTerm 84) (cliTerm 32) = (cliTerm 438, cliTerm 440) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 38)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 65 32))) (tRnd 24 32)) = _
  rw [normalizeX25519Key_dhPk, dh_65_24]; exact kdfRk_38_436

private theorem createChain_cli_84_65 : createChain (cliTerm 69) (cliTerm 84) (cliTerm 65) = (cliTerm 87, cliTerm 89) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 69)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 65 32))) (tRnd 45 32)) = _
  rw [normalizeX25519Key_dhPk, dh_65_45]; exact kdfRk_69_85

private theorem createChain_cli_84_83 : createChain (cliTerm 87) (cliTerm 84) (cliTerm 83) = (cliTerm 519, cliTerm 521) := by
  dsimp only [createChain, agree]; change DY.Libsignal.TripleRatchet.kdfRk (cliTerm 87)
    (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk (tRnd 65 32))) (tRnd 65 32)) = _
  rw [normalizeX25519Key_dhPk, dh_65_65]; exact kdfRk_87_517

private theorem stA0_cli :
    stA0 = {
      peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 38,
      dhs := cliTerm 32, cks := cliTerm 42, ns := 0, pn := 0, sid := cliTerm 44,
      initiator := true, rIdx := 1,
      recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 }],
      spqr := cliTerm 52 } := by
  dsimp only [stA0, aliceSt, DY.Libsignal.TripleRatchet.initAliceState]
  have hkeys : o1.keys = { rk := cliTerm 31, ck := cliTerm 47, pqr := cliTerm 51 } := keys1_cli
  have hspk : o1.spk = cliTerm 14 := rfl
  have hdhs : dhsA = cliTerm 32 := rfl
  rw [hkeys, hspk, hdhs, createChain_cli_14_32]; rfl

private theorem pqm0_cli : pqm0 = cliTerm 73 := by
  dsimp only [pqm0]; rw [stA0_cli]; rfl

private theorem key0_cli : key0 = cliTerm 128 := by
  dsimp only [key0]; rw [stA0_cli]
  change (DY.Spqr.spqrSend (DY.Spqr.spqrInit (cliTerm 51) spqrA2B) (cliTerm 59)).2.1 = cliTerm 128
  simp only [DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.Spqr.InitState.SubF.pack, DY.BytesView.view_pack]
  rfl

private theorem stA1_cli :
    stA1 = {
      peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 38,
      dhs := cliTerm 32, cks := cliTerm 57, ns := 1, pn := 0, sid := cliTerm 44,
      initiator := true, rIdx := 1,
      recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 }],
      spqr := cliTerm 60 } := by
  dsimp only [stA1, encSt]; rw [stA0_cli]; rfl

private theorem pqm1_cli : pqm1 = cliTerm 77 := by
  dsimp only [pqm1]; rw [stA1_cli]; rfl

private theorem key1_cli : key1 = cliTerm 148 := by
  dsimp only [key1]; rw [stA1_cli]
  change (DY.Spqr.spqrSend (DY.BytesView.pack (SubF := DY.Spqr.SendState.SubF) ⟨cliTerm 52, cliTerm 59⟩) (cliTerm 63)).2.1 = cliTerm 148
  simp only [DY.Spqr.spqrSend, view?_init_sendState]; rfl

private theorem stA2_cli :
    stA2 = {
      peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 38,
      dhs := cliTerm 32, cks := cliTerm 61, ns := 2, pn := 0, sid := cliTerm 44,
      initiator := true, rIdx := 1,
      recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 }],
      spqr := cliTerm 64 } := by
  dsimp only [stA2, encSt]; rw [stA1_cli]; rfl

private theorem stB0'_cli :
    stB0' = {
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 69,
      dhs := cliTerm 65, cks := cliTerm 71, ns := 0, pn := 0, sid := cliTerm 44,
      initiator := false, rIdx := 2,
      recv := [{ ratchetKey := cliTerm 33, chainKey := cliTerm 42, index := 0, rIdx := 2 }],
      spqr := cliTerm 72 } ∧
    cB = { ratchetKey := cliTerm 33, chainKey := cliTerm 42, index := 0, rIdx := 2 } := by
  have h0 : stB00 = {
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 31,
      dhs := cliTerm 13, cks := cliTerm 47, ns := 0, pn := 0, sid := cliTerm 44,
      initiator := false, rIdx := 0, recv := [], spqr := cliTerm 72 } := by
    dsimp only [stB00, bobSt0, DY.Libsignal.TripleRatchet.initBobState, encSig]
    rw [keys1_cli, stA0_cli]; dsimp only
    change ({
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 31,
      dhs := cliTerm 13, cks := cliTerm 47, ns := 0, pn := 0,
      sid := DY.Concat.concat (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk dhsA)) (cliTerm 31),
      initiator := false, rIdx := 0, recv := [], spqr := cliTerm 72 } : TRState) = _
    rw [normalizeX25519Key_dhPk]; rfl
  have hr : ratchetState stB00 (DY.DiffieHellman.dhPk dhsA) dhsB1 =
      ({
        peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 69,
        dhs := cliTerm 65, cks := cliTerm 71, ns := 0, pn := 0, sid := cliTerm 44,
        initiator := false, rIdx := 2,
        recv := [{ ratchetKey := cliTerm 33, chainKey := cliTerm 42, index := 0, rIdx := 2 }],
        spqr := cliTerm 72 },
       { ratchetKey := cliTerm 33, chainKey := cliTerm 42, index := 0, rIdx := 2 }) := by
    dsimp only [ratchetState]
    rw [h0]
    have h33 : DY.DiffieHellman.dhPk dhsA = cliTerm 33 := rfl
    have h65 : dhsB1 = cliTerm 65 := rfl
    rw [h33, h65, createChain_cli_33_13]; dsimp only; rw [createChain_cli_33_65]; rfl
  exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩

private theorem stB1_cli :
    stB1 = {
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 69,
      dhs := cliTerm 65, cks := cliTerm 71, ns := 0, pn := 0, sid := cliTerm 44,
      initiator := false, rIdx := 2,
      recv := [{ ratchetKey := cliTerm 33, chainKey := cliTerm 57, index := 1, rIdx := 2 }],
      spqr := cliTerm 74 } := by
  dsimp only [stB1, cB', recvSt]; rw [stB0'_cli.1, stB0'_cli.2, keys1_cli, pqm0_cli]; rfl

private theorem stB2_cli :
    stB2 = {
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 69,
      dhs := cliTerm 65, cks := cliTerm 71, ns := 0, pn := 0, sid := cliTerm 44,
      initiator := false, rIdx := 2,
      recv := [{ ratchetKey := cliTerm 33, chainKey := cliTerm 61, index := 2, rIdx := 2 }],
      spqr := cliTerm 78 } := by
  dsimp only [stB2, cB'', cB', recvSt]; rw [stB1_cli, stB0'_cli.2, pqm1_cli]; rfl

private theorem pqm2_cli : pqm2 = cliTerm 90 := by
  dsimp only [pqm2]; rw [stB2_cli]; rfl

private theorem key2_cli : key2 = cliTerm 164 := by
  dsimp only [key2]; rw [stB2_cli]
  change (DY.Spqr.spqrSend (DY.BytesView.pack (SubF := DY.Spqr.RecvState.SubF) ⟨cliTerm 74, cliTerm 77⟩) (cliTerm 81)).2.1 = cliTerm 164
  simp only [DY.Spqr.spqrSend, view?_init_recvState]; rfl

private theorem stB3_cli :
    stB3 = {
      peer := "alice", myIk := cliTerm 10, peerIk := cliTerm 7, rk := cliTerm 69,
      dhs := cliTerm 65, cks := cliTerm 80, ns := 1, pn := 0, sid := cliTerm 44,
      initiator := false, rIdx := 2,
      recv := [{ ratchetKey := cliTerm 33, chainKey := cliTerm 61, index := 2, rIdx := 2 }],
      spqr := cliTerm 82 } := by
  dsimp only [stB3, encSt]; rw [stB2_cli]; rfl

private theorem stA4_cli :
    stA4 = {
      peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 87,
      dhs := cliTerm 83, cks := cliTerm 89, ns := 0, pn := 1, sid := cliTerm 44,
      initiator := true, rIdx := 3,
      recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 },
               { ratchetKey := cliTerm 66, chainKey := cliTerm 80, index := 1, rIdx := 3 }],
      spqr := cliTerm 91 } := by
  have hr : ratchetState stA2 (DY.DiffieHellman.dhPk dhsB1) dhsA2 =
      ({
        peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 87,
        dhs := cliTerm 83, cks := cliTerm 89, ns := 0, pn := 1, sid := cliTerm 44,
        initiator := true, rIdx := 3,
        recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 },
                 { ratchetKey := cliTerm 66, chainKey := cliTerm 71, index := 0, rIdx := 3 }],
        spqr := cliTerm 64 },
       { ratchetKey := cliTerm 66, chainKey := cliTerm 71, index := 0, rIdx := 3 }) := by
    dsimp only [ratchetState]; rw [stA2_cli]
    have h66 : DY.DiffieHellman.dhPk dhsB1 = cliTerm 66 := rfl
    have h83 : dhsA2 = cliTerm 83 := rfl
    rw [h66, h83, createChain_cli_66_32]; dsimp only; rw [createChain_cli_66_83]; rfl
  dsimp only [stA4, stA3', cA0, cA1', cA1, recvSt]
  rw [congrArg Prod.fst hr, congrArg Prod.snd hr, keys1_cli, stA2_cli, pqm2_cli]; rfl

private theorem key3_cli : key3 = cliTerm 180 := by
  dsimp only [key3]; rw [stA4_cli]
  change (DY.Spqr.spqrSend (DY.BytesView.pack (SubF := DY.Spqr.RecvState.SubF) ⟨cliTerm 64, cliTerm 90⟩) (cliTerm 95)).2.1 = cliTerm 180
  simp only [DY.Spqr.spqrSend, view?_init_recvState]; rfl

private theorem stA5_cli :
    stA5 = {
      peer := "bob", myIk := cliTerm 7, peerIk := cliTerm 10, rk := cliTerm 87,
      dhs := cliTerm 83, cks := cliTerm 94, ns := 1, pn := 1, sid := cliTerm 44,
      initiator := true, rIdx := 3,
      recv := [{ ratchetKey := cliTerm 14, chainKey := cliTerm 47, index := 0, rIdx := 1 },
               { ratchetKey := cliTerm 66, chainKey := cliTerm 80, index := 1, rIdx := 3 }],
      spqr := cliTerm 96 } := by
  dsimp only [stA5, encSt]; rw [stA4_cli]; rfl

private theorem msg0Sig_cli :
    msg0Sig = {
      version := 4, ratchetKey := cliTerm 33, counter := 0,
      ciphertext := tSym (cliTerm 133) (cliTerm 139) (cliTerm 140),
      pqRatchet := cliTerm 73, wire := cliTerm 142, mac := cliTerm 146 } ∧
    msg0Term = cliTerm 147 ∧
    extractMacSeed? msg0Sig.mac = some (cliTerm 129) := by
  have hsm := checkSaltMacSpec_sound (seedId := 129) (peerId := 7) (myId := 10) (wireId := 142)
    (s := ⟨128, 133, 136, 139, 146, some 140⟩) (by decide +kernel)
  have hmk : trMsgKeys (cliTerm 128) (cliTerm 129) =
      { cipherKey := cliTerm 133, macKey := cliTerm 136, iv := cliTerm 139 } := hsm.2.2.2.2.1
  have hcm : computeMac (cliTerm 136) (cliTerm 7) (cliTerm 10) (cliTerm 142) = cliTerm 146 := hsm.2.2.2.2.2
  have hsig : msg0Sig = {
      version := 4, ratchetKey := cliTerm 33, counter := 0,
      ciphertext := tSym (cliTerm 133) (cliTerm 139) (cliTerm 140),
      pqRatchet := cliTerm 73, wire := cliTerm 142, mac := cliTerm 146 } := by
    dsimp only [msg0Sig, encSig]; rw [stA0_cli, key0_cli]
    change ({
      version := 4, ratchetKey := cliTerm 33, counter := 0,
      ciphertext := DY.SymEnc.symEnc (trMsgKeys (cliTerm 128) (cliTerm 129)).cipherKey
        (trMsgKeys (cliTerm 128) (cliTerm 129)).iv (cliTerm 140),
      pqRatchet := cliTerm 73,
      wire := tTrW 4 (cliTerm 33) 0 0
        (DY.SymEnc.symEnc (trMsgKeys (cliTerm 128) (cliTerm 129)).cipherKey
          (trMsgKeys (cliTerm 128) (cliTerm 129)).iv (cliTerm 140)) (cliTerm 73) DY.TrWire.canonicalVariation,
      mac := computeMac (trMsgKeys (cliTerm 128) (cliTerm 129)).macKey (cliTerm 7) (cliTerm 10)
        (tTrW 4 (cliTerm 33) 0 0
          (DY.SymEnc.symEnc (trMsgKeys (cliTerm 128) (cliTerm 129)).cipherKey
            (trMsgKeys (cliTerm 128) (cliTerm 129)).iv (cliTerm 140)) (cliTerm 73) DY.TrWire.canonicalVariation) } : TRSignalMsg) = _
    rw [hmk]; rfl
  have hterm : msg0Term = cliTerm 147 := by
    rw [msg0Term_eq_enc]; dsimp only [encMsg]; change DY.Concat.concat msg0Sig.wire msg0Sig.mac = cliTerm 147
    rw [hsig]; rfl
  have hmac : extractMacSeed? msg0Sig.mac = some (cliTerm 129) := by
    rw [hsig]; dsimp only
    rw [← hcm, show cliTerm 136 = (trMsgKeys (cliTerm 128) (cliTerm 129)).macKey from by rw [hmk]]
    exact extractMacSeed?_computeMac ..
  exact ⟨hsig, hterm, hmac⟩

private theorem msg1Sig_cli :
    msg1Sig = {
      version := 4, ratchetKey := cliTerm 33, counter := 1,
      ciphertext := tSym (cliTerm 151) (cliTerm 155) (cliTerm 156),
      pqRatchet := cliTerm 77, wire := cliTerm 158, mac := cliTerm 162 } ∧
    msg1Term = cliTerm 163 ∧
    extractMacSeed? msg1Sig.mac = some (cliTerm 149) := by
  have hsm := checkSaltMacSpec_sound (seedId := 149) (peerId := 7) (myId := 10) (wireId := 158)
    (s := ⟨148, 151, 153, 155, 162, some 156⟩) (by decide +kernel)
  have hmk : trMsgKeys (cliTerm 148) (cliTerm 149) =
      { cipherKey := cliTerm 151, macKey := cliTerm 153, iv := cliTerm 155 } := hsm.2.2.2.2.1
  have hcm : computeMac (cliTerm 153) (cliTerm 7) (cliTerm 10) (cliTerm 158) = cliTerm 162 := hsm.2.2.2.2.2
  have hsig : msg1Sig = {
      version := 4, ratchetKey := cliTerm 33, counter := 1,
      ciphertext := tSym (cliTerm 151) (cliTerm 155) (cliTerm 156),
      pqRatchet := cliTerm 77, wire := cliTerm 158, mac := cliTerm 162 } := by
    dsimp only [msg1Sig, encSig]; rw [stA1_cli, key1_cli]
    change ({
      version := 4, ratchetKey := cliTerm 33, counter := 1,
      ciphertext := DY.SymEnc.symEnc (trMsgKeys (cliTerm 148) (cliTerm 149)).cipherKey
        (trMsgKeys (cliTerm 148) (cliTerm 149)).iv (cliTerm 156),
      pqRatchet := cliTerm 77,
      wire := tTrW 4 (cliTerm 33) 1 0
        (DY.SymEnc.symEnc (trMsgKeys (cliTerm 148) (cliTerm 149)).cipherKey
          (trMsgKeys (cliTerm 148) (cliTerm 149)).iv (cliTerm 156)) (cliTerm 77) DY.TrWire.canonicalVariation,
      mac := computeMac (trMsgKeys (cliTerm 148) (cliTerm 149)).macKey (cliTerm 7) (cliTerm 10)
        (tTrW 4 (cliTerm 33) 1 0
          (DY.SymEnc.symEnc (trMsgKeys (cliTerm 148) (cliTerm 149)).cipherKey
            (trMsgKeys (cliTerm 148) (cliTerm 149)).iv (cliTerm 156)) (cliTerm 77) DY.TrWire.canonicalVariation) } : TRSignalMsg) = _
    rw [hmk]; rfl
  have hterm : msg1Term = cliTerm 163 := by
    rw [msg1Term_eq_enc]; dsimp only [encMsg]; change DY.Concat.concat msg1Sig.wire msg1Sig.mac = cliTerm 163
    rw [hsig]; rfl
  have hmac : extractMacSeed? msg1Sig.mac = some (cliTerm 149) := by
    rw [hsig]; dsimp only
    rw [← hcm, show cliTerm 153 = (trMsgKeys (cliTerm 148) (cliTerm 149)).macKey from by rw [hmk]]
    exact extractMacSeed?_computeMac ..
  exact ⟨hsig, hterm, hmac⟩

private theorem msgReply0Sig_cli :
    msgReply0Sig = {
      version := 4, ratchetKey := cliTerm 66, counter := 0,
      ciphertext := tSym (cliTerm 167) (cliTerm 171) (cliTerm 172),
      pqRatchet := cliTerm 90, wire := cliTerm 174, mac := cliTerm 178 } ∧
    msgReply0Term = cliTerm 179 ∧
    extractMacSeed? msgReply0Sig.mac = some (cliTerm 165) := by
  have hsm := checkSaltMacSpec_sound (seedId := 165) (peerId := 10) (myId := 7) (wireId := 174)
    (s := ⟨164, 167, 169, 171, 178, some 172⟩) (by decide +kernel)
  have hmk : trMsgKeys (cliTerm 164) (cliTerm 165) =
      { cipherKey := cliTerm 167, macKey := cliTerm 169, iv := cliTerm 171 } := hsm.2.2.2.2.1
  have hcm : computeMac (cliTerm 169) (cliTerm 10) (cliTerm 7) (cliTerm 174) = cliTerm 178 := hsm.2.2.2.2.2
  have hsig : msgReply0Sig = {
      version := 4, ratchetKey := cliTerm 66, counter := 0,
      ciphertext := tSym (cliTerm 167) (cliTerm 171) (cliTerm 172),
      pqRatchet := cliTerm 90, wire := cliTerm 174, mac := cliTerm 178 } := by
    dsimp only [msgReply0Sig, encSig]; rw [stB2_cli, key2_cli]
    change ({
      version := 4, ratchetKey := cliTerm 66, counter := 0,
      ciphertext := DY.SymEnc.symEnc (trMsgKeys (cliTerm 164) (cliTerm 165)).cipherKey
        (trMsgKeys (cliTerm 164) (cliTerm 165)).iv (cliTerm 172),
      pqRatchet := cliTerm 90,
      wire := tTrW 4 (cliTerm 66) 0 0
        (DY.SymEnc.symEnc (trMsgKeys (cliTerm 164) (cliTerm 165)).cipherKey
          (trMsgKeys (cliTerm 164) (cliTerm 165)).iv (cliTerm 172)) (cliTerm 90) DY.TrWire.canonicalVariation,
      mac := computeMac (trMsgKeys (cliTerm 164) (cliTerm 165)).macKey (cliTerm 10) (cliTerm 7)
        (tTrW 4 (cliTerm 66) 0 0
          (DY.SymEnc.symEnc (trMsgKeys (cliTerm 164) (cliTerm 165)).cipherKey
            (trMsgKeys (cliTerm 164) (cliTerm 165)).iv (cliTerm 172)) (cliTerm 90) DY.TrWire.canonicalVariation) } : TRSignalMsg) = _
    rw [hmk]; rfl
  have hterm : msgReply0Term = cliTerm 179 := by
    rw [msgReply0Term_eq_enc]; dsimp only [encMsg]; change DY.Concat.concat msgReply0Sig.wire msgReply0Sig.mac = cliTerm 179
    rw [hsig]; rfl
  have hmac : extractMacSeed? msgReply0Sig.mac = some (cliTerm 165) := by
    rw [hsig]; dsimp only
    rw [← hcm, show cliTerm 169 = (trMsgKeys (cliTerm 164) (cliTerm 165)).macKey from by rw [hmk]]
    exact extractMacSeed?_computeMac ..
  exact ⟨hsig, hterm, hmac⟩

private theorem msg2Sig_cli :
    msg2Sig = {
      version := 4, ratchetKey := cliTerm 84, counter := 0,
      ciphertext := tSym (cliTerm 183) (cliTerm 187) (cliTerm 188),
      pqRatchet := cliTerm 190, wire := cliTerm 191, mac := cliTerm 195 } ∧
    msg2Term = cliTerm 196 ∧
    extractMacSeed? msg2Sig.mac = some (cliTerm 181) := by
  have hsm := checkSaltMacSpec_sound (seedId := 181) (peerId := 7) (myId := 10) (wireId := 191)
    (s := ⟨180, 183, 185, 187, 195, some 188⟩) (by decide +kernel)
  have hmk : trMsgKeys (cliTerm 180) (cliTerm 181) =
      { cipherKey := cliTerm 183, macKey := cliTerm 185, iv := cliTerm 187 } := hsm.2.2.2.2.1
  have hcm : computeMac (cliTerm 185) (cliTerm 7) (cliTerm 10) (cliTerm 191) = cliTerm 195 := hsm.2.2.2.2.2
  have hsig : msg2Sig = {
      version := 4, ratchetKey := cliTerm 84, counter := 0,
      ciphertext := tSym (cliTerm 183) (cliTerm 187) (cliTerm 188),
      pqRatchet := cliTerm 190, wire := cliTerm 191, mac := cliTerm 195 } := by
    dsimp only [msg2Sig, encSig]; rw [stA4_cli, key3_cli]
    change ({
      version := 4, ratchetKey := cliTerm 84, counter := 0,
      ciphertext := DY.SymEnc.symEnc (trMsgKeys (cliTerm 180) (cliTerm 181)).cipherKey
        (trMsgKeys (cliTerm 180) (cliTerm 181)).iv (cliTerm 188),
      pqRatchet := cliTerm 190,
      wire := tTrW 4 (cliTerm 84) 0 1
        (DY.SymEnc.symEnc (trMsgKeys (cliTerm 180) (cliTerm 181)).cipherKey
          (trMsgKeys (cliTerm 180) (cliTerm 181)).iv (cliTerm 188)) (cliTerm 190) DY.TrWire.canonicalVariation,
      mac := computeMac (trMsgKeys (cliTerm 180) (cliTerm 181)).macKey (cliTerm 7) (cliTerm 10)
        (tTrW 4 (cliTerm 84) 0 1
          (DY.SymEnc.symEnc (trMsgKeys (cliTerm 180) (cliTerm 181)).cipherKey
            (trMsgKeys (cliTerm 180) (cliTerm 181)).iv (cliTerm 188)) (cliTerm 190) DY.TrWire.canonicalVariation) } : TRSignalMsg) = _
    rw [hmk]; rfl
  have hterm : msg2Term = cliTerm 196 := by
    rw [msg2Term_eq_enc]; dsimp only [encMsg]; change DY.Concat.concat msg2Sig.wire msg2Sig.mac = cliTerm 196
    rw [hsig]; rfl
  have hmac : extractMacSeed? msg2Sig.mac = some (cliTerm 181) := by
    rw [hsig]; dsimp only
    rw [← hcm, show cliTerm 185 = (trMsgKeys (cliTerm 180) (cliTerm 181)).macKey from by rw [hmk]]
    exact extractMacSeed?_computeMac ..
  exact ⟨hsig, hterm, hmac⟩

private theorem utf8ByteSize_alice : "alice".utf8ByteSize = 5 := by
  rw [← String.size_toByteArray, ← String.toUTF8_eq_toByteArray, utf8_alice]; rfl

private theorem utf8ByteSize_bob : "bob".utf8ByteSize = 3 := by
  rw [← String.size_toByteArray, ← String.toUTF8_eq_toByteArray, utf8_bob]; rfl

private theorem pqSecretsList_cli :
    pqSecretsList = [105, 112, 119, 126].map cliTerm := by
  unfold pqSecretsList
  simp only [DY.PersistentLocalState.LocalState.serialize_eq]
  simp only [DY.Comparse.serialize_eq_1]
  dsimp only [DY.Comparse.ParseableSerializeable.mf,
    DY.Libsignal.PQXDH.instParseableSerializeablePQXDHState,
    DY.Comparse.ParseableSerializeable.make]
  simp only [Comparse.concatPrefixes_eq_1,
    Comparse.NonExtensibleMessageFormat.slowString_serialize,
    utf8ByteSize_alice, utf8ByteSize_bob,
    Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
    Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero,
    Comparse.NonExtensibleMessageFormat.bool_serialize,
    Comparse.ExtensibleMessageFormat.triviallyIsomorphic_serialize,
    Comparse.ExtensibleMessageFormat.prod_serialize,
    Comparse.ExtensibleMessageFormat.bytes_serialize,
    DY.Comparse.bytesLike_concat, DY.Comparse.bytesLike_fromByteArray,
    ← String.toUTF8_eq_toByteArray, utf8_alice, utf8_bob,
    DY.Libsignal.PQXDH.KeyKind.toBits,
    ↓reduceIte, Bool.false_eq_true,
    List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]
  rfl

private theorem list_getLast_pair {α : Type} (a b : α) (h : [a, b] ≠ []) :
    [a, b].getLast h = b := rfl

local macro "close_proxy_roots" : tactic =>
  `(tactic| (
    simp only [trStateProxyRoots, stateAnchorPair, recvTailTerm, List.getLast?,
      List.getLast_singleton, list_getLast_pair,
      Comparse.concatPrefixes_eq_1,
      Comparse.NonExtensibleMessageFormat.bool_serialize,
      Comparse.NonExtensibleMessageFormat.slowString_serialize,
      utf8ByteSize_alice, utf8ByteSize_bob,
      Comparse.NonExtensibleMessageFormat.uint32_serialize,
      Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
      Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero,
      DY.Comparse.bytesLike_empty, DY.Comparse.bytesLike_concat, DY.Comparse.bytesLike_fromByteArray,
      ← String.toUTF8_eq_toByteArray, utf8_alice, utf8_bob,
      ↓reduceIte, Bool.false_eq_true,
      List.flatMap_cons, List.flatMap_nil,
      List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil]
    rfl))

local macro "close_anchor" : tactic =>
  `(tactic| (
    simp only [stateAnchorPair, recvTailTerm, List.getLast?,
      List.getLast_singleton, list_getLast_pair, Comparse.concatPrefixes_eq_1,
      Comparse.NonExtensibleMessageFormat.bool_serialize,
      Comparse.NonExtensibleMessageFormat.uint32_serialize,
      Comparse.NonExtensibleMessageFormat.slowNat_serialize_succ,
      Comparse.NonExtensibleMessageFormat.slowNat_serialize_zero,
      DY.Comparse.bytesLike_empty, DY.Comparse.bytesLike_concat, DY.Comparse.bytesLike_fromByteArray,
      ↓reduceIte, Bool.false_eq_true,
      List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
    rfl))

private theorem proxyRoots_cli_stA0 :
    trStateProxyRoots ⟨"alice", stA0⟩ =
      ([0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 7, 10, 38, 32, 42, 43, 43, 44, 0, 1, 52, 53, 47, 56, 14, 47, 43, 0, 1]).map cliTerm := by
  rw [stA0_cli]; close_proxy_roots

private theorem proxyRoots_cli_stA1 :
    trStateProxyRoots ⟨"alice", stA1⟩ =
      ([0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 7, 10, 38, 32, 57, 58, 43, 44, 0, 1, 60, 53, 47, 56, 14, 47, 43, 0, 1]).map cliTerm := by
  rw [stA1_cli]; close_proxy_roots

private theorem proxyRoots_cli_stA2 :
    trStateProxyRoots ⟨"alice", stA2⟩ =
      ([0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 7, 10, 38, 32, 61, 62, 43, 44, 0, 1, 64, 53, 47, 56, 14, 47, 43, 0, 1]).map cliTerm := by
  rw [stA2_cli]; close_proxy_roots

private theorem proxyRoots_cli_stB1 :
    trStateProxyRoots ⟨"bob", stB1⟩ =
      ([0, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2, 10, 7, 69, 65, 71, 43, 43, 44, 0, 0, 1, 74, 53, 57, 76, 33, 57, 58, 0, 0, 1]).map cliTerm := by
  rw [stB1_cli]; close_proxy_roots

private theorem proxyRoots_cli_stB2 :
    trStateProxyRoots ⟨"bob", stB2⟩ =
      ([0, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2, 10, 7, 69, 65, 71, 43, 43, 44, 0, 0, 1, 78, 53, 61, 79, 33, 61, 62, 0, 0, 1]).map cliTerm := by
  rw [stB2_cli]; close_proxy_roots

private theorem proxyRoots_cli_stB3 :
    trStateProxyRoots ⟨"bob", stB3⟩ =
      ([0, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2, 10, 7, 69, 65, 80, 58, 43, 44, 0, 0, 1, 82, 53, 61, 79, 33, 61, 62, 0, 0, 1]).map cliTerm := by
  rw [stB3_cli]; close_proxy_roots

private theorem proxyRoots_cli_stA4 :
    trStateProxyRoots ⟨"alice", stA4⟩ =
      ([0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 7, 10, 87, 83, 89, 43, 58, 44, 0, 0, 0, 1, 91, 53, 80, 93, 14, 47, 43, 0, 1, 66, 80, 58, 0, 0, 0, 1]).map cliTerm := by
  rw [stA4_cli]; close_proxy_roots

private theorem proxyRoots_cli_stA5 :
    trStateProxyRoots ⟨"alice", stA5⟩ =
      ([0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 7, 10, 87, 83, 94, 58, 58, 44, 0, 0, 0, 1, 96, 53, 80, 93, 14, 47, 43, 0, 1, 66, 80, 58, 0, 0, 0, 1]).map cliTerm := by
  rw [stA5_cli]; close_proxy_roots

private theorem stateAnchor_stA0 : stateAnchorPair ⟨"alice", stA0⟩ = (cliTerm 47, cliTerm 56) := by rw [stA0_cli]; close_anchor
private theorem stateAnchor_stA1 : stateAnchorPair ⟨"alice", stA1⟩ = (cliTerm 47, cliTerm 56) := by rw [stA1_cli]; close_anchor
private theorem stateAnchor_stA2 : stateAnchorPair ⟨"alice", stA2⟩ = (cliTerm 47, cliTerm 56) := by rw [stA2_cli]; close_anchor
private theorem stateAnchor_stB1 : stateAnchorPair ⟨"bob", stB1⟩ = (cliTerm 57, cliTerm 76) := by rw [stB1_cli]; close_anchor
private theorem stateAnchor_stB2 : stateAnchorPair ⟨"bob", stB2⟩ = (cliTerm 61, cliTerm 79) := by rw [stB2_cli]; close_anchor
private theorem stateAnchor_stB3 : stateAnchorPair ⟨"bob", stB3⟩ = (cliTerm 61, cliTerm 79) := by rw [stB3_cli]; close_anchor
private theorem stateAnchor_stA4 : stateAnchorPair ⟨"alice", stA4⟩ = (cliTerm 80, cliTerm 93) := by rw [stA4_cli]; close_anchor
private theorem stateAnchor_stA5 : stateAnchorPair ⟨"alice", stA5⟩ = (cliTerm 80, cliTerm 93) := by rw [stA5_cli]; close_anchor

/-! ## Prefix ID Sets & Suffix Anchor Sets for `k ∈ {3, 4, 6, 10}` -/

private def prefIds_3 : List Nat :=
  [17, 127, 147, 163, 0, 1, 2, 3, 7, 10, 14, 32, 38, 42, 43, 44, 47, 52, 53, 56,
   57, 58, 60, 61, 62, 64, 105, 112, 119, 126, 140, 156]

private def prefIds_4 : List Nat := prefIds_3 ++ [33, 65, 69, 71, 74, 76]
private def prefIds_6 : List Nat := prefIds_4 ++ [179, 78, 79, 80, 82, 172]
private def prefIds_10 : List Nat := prefIds_6 ++ [196, 66, 83, 87, 89, 91, 93, 94, 96, 188]

private def sfxPairs_3 : List (Nat × Nat) := [(47, 56)]
private def sfxPairs_4 : List (Nat × Nat) := [(47, 56), (57, 76)]
private def sfxPairs_6 : List (Nat × Nat) := [(47, 56), (57, 76), (61, 79)]
private def sfxPairs_10 : List (Nat × Nat) := [(47, 56), (57, 76), (61, 79), (80, 93)]

private theorem mem_map_cliTerm_cover {xs ys : List Nat} (hsub : xs.all (fun x => ys.any (Nat.beq x)) = true) :
    ∀ t ∈ xs.map cliTerm, ∃ id ∈ ys, cliTerm id = t := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  rcases List.any_eq_true.mp (List.all_eq_true.mp hsub x hx) with ⟨y, hy, hbeq⟩
  exact ⟨y, hy, by rw [Nat.eq_of_beq_eq_true hbeq]⟩

private theorem pref_cover_3 :
    ∀ t ∈ [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term] ++
      ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
      pqSecretsList ++ [m0, m1],
      ∃ id ∈ prefIds_3, cliTerm id = t := by
  rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1, msg1Sig_cli.2.1, pqSecretsList_cli]
  simp only [List.flatMap_cons, List.flatMap_nil, proxyRoots_cli_stA0, proxyRoots_cli_stA1,
    proxyRoots_cli_stA2, List.append_nil]
  have hm : [m0, m1] = [140, 156].map cliTerm := rfl
  rw [hm]
  change ∀ t ∈ ([17, 127, 147, 17, 127, 163].map cliTerm) ++ _ ++ _ ++ _, _
  simp only [← List.map_append]
  exact mem_map_cliTerm_cover (by decide)

private theorem pref_cover_4 :
    ∀ t ∈ [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term] ++
      ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
      pqSecretsList ++ [m0, m1],
      ∃ id ∈ prefIds_4, cliTerm id = t := by
  rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1, msg1Sig_cli.2.1, pqSecretsList_cli]
  simp only [List.flatMap_cons, List.flatMap_nil, proxyRoots_cli_stA0, proxyRoots_cli_stA1,
    proxyRoots_cli_stA2, proxyRoots_cli_stB1, List.append_nil]
  have hm : [m0, m1] = [140, 156].map cliTerm := rfl
  rw [hm]
  change ∀ t ∈ ([17, 127, 147, 17, 127, 163].map cliTerm) ++ _ ++ _ ++ _, _
  simp only [← List.map_append]
  exact mem_map_cliTerm_cover (by decide)

private theorem pref_cover_6 :
    ∀ t ∈ [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term, msgReply0Term] ++
      ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩] :
        List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
      pqSecretsList ++ [m0, m1, m2],
      ∃ id ∈ prefIds_6, cliTerm id = t := by
  rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1, msg1Sig_cli.2.1, msgReply0Sig_cli.2.1, pqSecretsList_cli]
  simp only [List.flatMap_cons, List.flatMap_nil, proxyRoots_cli_stA0, proxyRoots_cli_stA1,
    proxyRoots_cli_stA2, proxyRoots_cli_stB1, proxyRoots_cli_stB2, proxyRoots_cli_stB3, List.append_nil]
  have hm : [m0, m1, m2] = [140, 156, 172].map cliTerm := rfl
  rw [hm]
  change ∀ t ∈ ([17, 127, 147, 17, 127, 163, 179].map cliTerm) ++ _ ++ _ ++ _, _
  simp only [← List.map_append]
  exact mem_map_cliTerm_cover (by decide)

private theorem pref_cover_10 :
    ∀ t ∈ [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term, msgReply0Term, msg2Term] ++
      ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩,
        ⟨"alice", stA4⟩, ⟨"alice", stA5⟩] :
        List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
      pqSecretsList ++ [m0, m1, m2, m3],
      ∃ id ∈ prefIds_10, cliTerm id = t := by
  rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1, msg1Sig_cli.2.1, msgReply0Sig_cli.2.1, msg2Sig_cli.2.1,
    pqSecretsList_cli]
  simp only [List.flatMap_cons, List.flatMap_nil, proxyRoots_cli_stA0, proxyRoots_cli_stA1,
    proxyRoots_cli_stA2, proxyRoots_cli_stB1, proxyRoots_cli_stB2, proxyRoots_cli_stB3,
    proxyRoots_cli_stA4, proxyRoots_cli_stA5, List.append_nil]
  have hm : [m0, m1, m2, m3] = [140, 156, 172, 188].map cliTerm := rfl
  rw [hm]
  change ∀ t ∈ ([17, 127, 147, 17, 127, 163, 179, 196].map cliTerm) ++ _ ++ _ ++ _, _
  simp only [← List.map_append]
  exact mem_map_cliTerm_cover (by decide)

private theorem sfx_cover_3 :
    ∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩] : List (DY.PersistentLocalState.LocalState TRState)),
      ∃ p ∈ sfxPairs_3,
        (∃ n1, btGet cliTable.depth cliTable.idTree p.1 = some n1) ∧
        (∃ n2, btGet cliTable.depth cliTable.idTree p.2 = some n2) ∧
        cliTerm p.1 = (stateAnchorPair ls).1 ∧ cliTerm p.2 = (stateAnchorPair ls).2 := by
  intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl
  · exact ⟨(47, 56), by simp [sfxPairs_3], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA0 ▸ rfl, stateAnchor_stA0 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_3], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA1 ▸ rfl, stateAnchor_stA1 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_3], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA2 ▸ rfl, stateAnchor_stA2 ▸ rfl⟩

private theorem sfx_cover_4 :
    ∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩] : List (DY.PersistentLocalState.LocalState TRState)),
      ∃ p ∈ sfxPairs_4,
        (∃ n1, btGet cliTable.depth cliTable.idTree p.1 = some n1) ∧
        (∃ n2, btGet cliTable.depth cliTable.idTree p.2 = some n2) ∧
        cliTerm p.1 = (stateAnchorPair ls).1 ∧ cliTerm p.2 = (stateAnchorPair ls).2 := by
  intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl
  · exact ⟨(47, 56), by simp [sfxPairs_4], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA0 ▸ rfl, stateAnchor_stA0 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_4], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA1 ▸ rfl, stateAnchor_stA1 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_4], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA2 ▸ rfl, stateAnchor_stA2 ▸ rfl⟩
  · exact ⟨(57, 76), by simp [sfxPairs_4], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB1 ▸ rfl, stateAnchor_stB1 ▸ rfl⟩

private theorem sfx_cover_6 :
    ∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩] :
      List (DY.PersistentLocalState.LocalState TRState)),
      ∃ p ∈ sfxPairs_6,
        (∃ n1, btGet cliTable.depth cliTable.idTree p.1 = some n1) ∧
        (∃ n2, btGet cliTable.depth cliTable.idTree p.2 = some n2) ∧
        cliTerm p.1 = (stateAnchorPair ls).1 ∧ cliTerm p.2 = (stateAnchorPair ls).2 := by
  intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(47, 56), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA0 ▸ rfl, stateAnchor_stA0 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA1 ▸ rfl, stateAnchor_stA1 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA2 ▸ rfl, stateAnchor_stA2 ▸ rfl⟩
  · exact ⟨(57, 76), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB1 ▸ rfl, stateAnchor_stB1 ▸ rfl⟩
  · exact ⟨(61, 79), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB2 ▸ rfl, stateAnchor_stB2 ▸ rfl⟩
  · exact ⟨(61, 79), by simp [sfxPairs_6], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB3 ▸ rfl, stateAnchor_stB3 ▸ rfl⟩

private theorem sfx_cover_10 :
    ∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩,
      ⟨"alice", stA4⟩, ⟨"alice", stA5⟩] : List (DY.PersistentLocalState.LocalState TRState)),
      ∃ p ∈ sfxPairs_10,
        (∃ n1, btGet cliTable.depth cliTable.idTree p.1 = some n1) ∧
        (∃ n2, btGet cliTable.depth cliTable.idTree p.2 = some n2) ∧
        cliTerm p.1 = (stateAnchorPair ls).1 ∧ cliTerm p.2 = (stateAnchorPair ls).2 := by
  intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(47, 56), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA0 ▸ rfl, stateAnchor_stA0 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA1 ▸ rfl, stateAnchor_stA1 ▸ rfl⟩
  · exact ⟨(47, 56), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA2 ▸ rfl, stateAnchor_stA2 ▸ rfl⟩
  · exact ⟨(57, 76), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB1 ▸ rfl, stateAnchor_stB1 ▸ rfl⟩
  · exact ⟨(61, 79), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB2 ▸ rfl, stateAnchor_stB2 ▸ rfl⟩
  · exact ⟨(61, 79), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stB3 ▸ rfl, stateAnchor_stB3 ▸ rfl⟩
  · exact ⟨(80, 93), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA4 ▸ rfl, stateAnchor_stA4 ▸ rfl⟩
  · exact ⟨(80, 93), by simp [sfxPairs_10], ⟨_, rfl⟩, ⟨_, rfl⟩, stateAnchor_stA5 ▸ rfl, stateAnchor_stA5 ▸ rfl⟩

/-! ## Bob Session-Start Collisions (Calls 3 & 4) -/

private theorem bobTrials_r0Comp_or_nil (tr : ExecTrace) {p : PreKeyFields}
    (xRep : PreKeyRep) (sig : TRSignalMsg) (hp_id : p.preKeyId = none) :
    bobTrials r0Comp tr p xRep sig = [] ∨
    bobTrials r0Comp tr p xRep sig =
      (let pqsk := setupSecret r0Comp 4
       let ss := (errToOption (kemDecap pqsk xRep.ct)).getD (kemRejKey pqsk xRep.ct)
       let keys := pqxdhKdf (pqxdhIkm (agree (setupPublic r0Comp 0) (setupSecret r0Comp 2))
         (agree xRep.ek (setupSecret r0Comp 1)) (agree xRep.ek (setupSecret r0Comp 2)) none ss)
       let c : RecvChain := RecvChain.mk sig.ratchetKey
         (createChain keys.rk sig.ratchetKey (setupSecret r0Comp 2)).2 0 2
       let peerIk := serializedIk (setupPublic r0Comp 0)
       let myIk := serializedIk (setupPublic r0Comp 2)
       match consumeMessageKey c sig.counter with
       | none => [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey], ownSalts := [], seed? := none }]
       | some (seed, c') =>
         let own := ((spqrRecv (spqrInit keys.pqr spqrB2A) sig.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
         [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c sig.counter,
            ownSalts := own, seed? := some seed }]) := by
  unfold bobTrials ikAPubTerm ikBPubTerm ikBSecTerm spkSecTerm pqskSecTerm
  rw [hp_id]; dsimp only; split <;> [exact .inl rfl; exact .inr rfl]

private theorem of_parse_map {α β : Type} {o : Option α} {a : α} {f : α → β} {b : β}
    (h : o = some a) (hm : o.map f = some b) : f a = b := by rw [h] at hm; exact Option.some.inj hm

private theorem bobKeys_eq_cli :
    pqxdhKdf (pqxdhIkm (agree (setupPublic r0Comp 0) (setupSecret r0Comp 2))
      (agree (cliTerm 17) (setupSecret r0Comp 1)) (agree (cliTerm 17) (setupSecret r0Comp 2)) none
      ((errToOption (kemDecap (setupSecret r0Comp 4) (cliTerm 127))).getD
        (kemRejKey (setupSecret r0Comp 4) (cliTerm 127)))) =
    { rk := cliTerm 31, ck := cliTerm 47, pqr := cliTerm 51 } := by
  rw [setupPublic_r0Comp_0, setupSecret_r0Comp_1, setupSecret_r0Comp_2, setupSecret_r0Comp_4]
  change pqxdhKdf (pqxdhIkm
    (agree (DY.DiffieHellman.dhPk (tRnd 0 32)) (tRnd 10 32))
    (agree (DY.DiffieHellman.dhPk (tRnd 22 32)) (tRnd 5 32))
    (agree (DY.DiffieHellman.dhPk (tRnd 22 32)) (tRnd 10 32)) none
    ((errToOption (kemDecap (tRnd 16 64) (tKemEnc (tKemPk (tRnd 16 64)) (tRnd 23 32)))).getD _)) = _
  rw [kemDecap_kemEnc]
  dsimp only [errToOption, Option.getD, agree]
  simp only [normalizeX25519Key_dhPk]
  rw [DY.DiffieHellman.dh_commutes (tRnd 0 32) (tRnd 10 32), dh_10_0,
    DY.DiffieHellman.dh_commutes (tRnd 22 32) (tRnd 5 32), dh_5_22,
    DY.DiffieHellman.dh_commutes (tRnd 22 32) (tRnd 10 32), dh_10_22]
  simp only [pqxdhKdf, pqxdhIkm, DY.Libsignal.PQXDH.pqxdhLabel, DY.Libsignal.PQXDH.discontinuity,
    DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
    DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
    DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.TripleRatchet.lit,
    DY.Libsignal.TripleRatchet.litByte, utf8_pqxdhInfo]
  rfl

private def bobSpec_call3 : TrialIdSpec :=
  { peerId := 7, myId := 10, extraIds := [31, 47, 51, 42, 57], seedId := 129,
    ownSpecs := [⟨128, 133, 136, 139, 146, some 140⟩],
    honestSpecs := [
      ⟨11, 206, 208, 210, 212, none⟩,
      ⟨128, 133, 136, 139, 146, some 140⟩,
      ⟨148, 214, 216, 218, 220, none⟩] }

private def bobSpec_call4 : TrialIdSpec :=
  { peerId := 7, myId := 10, extraIds := [31, 47, 51, 42, 61, 129], seedId := 149,
    ownSpecs := [⟨237, 239, 241, 243, 245, none⟩],
    honestSpecs := [
      ⟨11, 222, 224, 226, 228, none⟩,
      ⟨128, 230, 232, 234, 236, none⟩,
      ⟨148, 151, 153, 155, 162, some 156⟩] }

private theorem saltsAt_3_cli : saltsAt 3 = [11, 128, 148].map cliTerm := by
  rw [saltsAt_3_eq, key0_cli, key1_cli]; rfl

private theorem saltsAt_4_cli : saltsAt 4 = [11, 128, 148].map cliTerm := by
  rw [saltsAt_4_eq, key0_cli, key1_cli]; rfl

private theorem saltsAt_6_cli : saltsAt 6 = [11, 128, 148, 164].map cliTerm := by
  rw [saltsAt_6_eq, key0_cli, key1_cli, key2_cli]; rfl

private theorem saltsAt_10_cli : saltsAt 10 = [11, 128, 148, 164, 180].map cliTerm := by
  rw [saltsAt_10_eq, key0_cli, key1_cli, key2_cli, key3_cli]; rfl

private theorem pts_mem_2 : ∀ id ∈ [140, 156], cliTerm id ∈ [m0, m1] := by
  intro id hid; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl <;> [exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)]

private theorem pts_mem_3 : ∀ id ∈ [140, 156, 172], cliTerm id ∈ [m0, m1, m2] := by
  intro id hid; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl | rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private theorem pts_mem_4 : ∀ id ∈ [140, 156, 172, 188], cliTerm id ∈ [m0, m1, m2, m3] := by
  intro id hid; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl | rfl | rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem not_bobStartCollides_call3 {p : PreKeyFields}
    (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg0.bytes) = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn myInterp r0 S0 myGhost
        (runTrace r0 msPre3) (visAt 3) (honestSaltsOf r0 msPre3) p x3Rep := by
  refine not_bobSessionStartCollidesOrImplicitRejectsOn_check (withOpk := false) ?_
  have hw : wirePrekeyTag :: pkMsg0.bytes = CryptoVerification.E2E.wirePrekey :: pkMsg0.bytes := rfl
  rw [hw, DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg0 (by decide)] at hp
  have hp_id : p.preKeyId = none := of_parse_map hp (by decide +kernel)
  have hp_idx : preKeySpqrIndex p = 1 := of_parse_map hp (by decide +kernel)
  rw [show msPre3 = msExposed.take 3 from rfl, runTrace_take_eq 3, honestSalts_take_eq 3,
    show Symbolic.Proofs.Tests.CliNonvacuity.Witness.mkRecords false = r0Comp from r0_eq_comp,
    S0_eq_comp, myGhost_eq_comp]
  unfold noBobStartCollisionBool
  rw [show x3Rep.msg = msg0Term from rfl, parse_msg0Term]
  dsimp only
  simp only [Bool.and_eq_true]
  rcases bobTrials_r0Comp_or_nil (trAt 3) x3Rep msg0Sig hp_id with htr | htr
  · rw [htr]
    refine ⟨?_, rfl⟩
    refine noMemoCollisionBool_of_idBool storedStates_trAt_3 sendTerms_visAt_3 storedSecrets_trAt_3
      plaintextTerms_visAt_3 pts_mem_2 (newIds := [17, 127, 147]) ?_ pref_cover_3 sfx_cover_3 (by decide +kernel)
    intro t ht
    change t ∈ [ekTerm, ctTerm, msg0Term] at ht
    rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1] at ht
    exact mem_map_cliTerm_cover (xs := [17, 127, 147]) (ys := [17, 127, 147]) (by decide) t ht
  · have htrEq : bobTrials r0Comp (trAt 3) p x3Rep msg0Sig = [trialIdSpecToCtx bobSpec_call3] := by
      rw [htr, hp_idx]
      have hx : x3Rep.ek = cliTerm 17 ∧ x3Rep.ct = cliTerm 127 := ⟨ekTerm_cli, ctTerm_cli⟩
      rw [hx.1, hx.2]; dsimp only
      rw [bobKeys_eq_cli, msg0Sig_cli.1, setupPublic_r0Comp_0, setupPublic_r0Comp_2,
        setupSecret_r0Comp_2]
      dsimp only
      rw [show spkB = cliTerm 13 from rfl, createChain_cli_33_13]
      have hsp : spqrRecv (spqrInit (cliTerm 51) spqrB2A) (cliTerm 73) 1 =
          some (tSRecvSt (spqrInit (cliTerm 51) spqrB2A) (cliTerm 73), cliTerm 128) := by
        have h73 : cliTerm 73 = tSSendM (cliTerm 52) (cliTerm 59) := by
          rw [cliTerm_skel_of_btGet (id := 73) rfl]; rfl
        have h128 : cliTerm 128 = tSChain (cliTerm 51) spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
          rw [cliTerm_skel_of_btGet (id := 128) rfl]; rfl
        rw [h73, h128]; exact spqrRecv_init_b2a (cliTerm 51) (cliTerm 52) (cliTerm 59) 1 (by decide)
      dsimp only [consumeMessageKey, DY.Libsignal.TripleRatchet.chainKeyAt, skippedSeeds]
      rw [hsp]; rfl
    rw [htrEq, saltsAt_3_cli]
    have hchk : ([bobSpec_call3]).all (checkTrialSpec cliTable.depth cliTable.idTree [11, 128, 148] 142 133 139 140) = true := by
      decide +kernel
    constructor
    · refine noMemoCollisionBool_of_idBool storedStates_trAt_3 sendTerms_visAt_3 storedSecrets_trAt_3
        plaintextTerms_visAt_3 pts_mem_2 (newIds := [17, 127, 147] ++ trialSpecNewIds bobSpec_call3)
        ?_ pref_cover_3 sfx_cover_3 (by decide +kernel)
      intro t ht
      rcases List.mem_append.mp ht with h3 | htrm
      · change t ∈ [ekTerm, ctTerm, msg0Term] at h3
        rw [ekTerm_cli, ctTerm_cli, msg0Sig_cli.2.1] at h3
        exact mem_map_cliTerm_cover (xs := [17, 127, 147]) (ys := [17, 127, 147] ++ trialSpecNewIds bobSpec_call3)
          (by decide) t h3
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at htrm
        have ⟨id, hid, heq⟩ := trialTerms_covered_of_spec (by rw [msg0Sig_cli.1]) (by rw [msg0Sig_cli.1])
          (List.all_eq_true.mp hchk bobSpec_call3 (List.mem_cons_self ..)) t htrm
        exact ⟨id, List.mem_append_right _ hid, heq⟩
    · exact noMacForgeryBool_of_idBool (macId := 146) (macSeedId := 129)
        (by rw [msg0Sig_cli.1]) (by rw [msg0Sig_cli.1]) msg0Sig_cli.2.2 hchk (by decide +kernel)

theorem noBobStartCollision_call4 {p : PreKeyFields}
    (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes) = some p) :
    noBobStartCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre4) (visAt 4) (honestSaltsOf r0 msPre4) p x4Rep = true := by
  have hw : wirePrekeyTag :: pkMsg1.bytes = CryptoVerification.E2E.wirePrekey :: pkMsg1.bytes := rfl
  rw [hw, DY.Libsignal.Composed.Refinement.Cli.parsePreKeyWire_preKeyMsgE pkMsg1 (by decide)] at hp
  have hp_id : p.preKeyId = none := of_parse_map hp (by decide +kernel)
  have hp_idx : preKeySpqrIndex p = 2 := of_parse_map hp (by decide +kernel)
  rw [show msPre4 = msExposed.take 4 from rfl, runTrace_take_eq 4, honestSalts_take_eq 4,
    r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noBobStartCollisionBool
  rw [show x4Rep.msg = msg1Term from rfl, parse_msg1Term]
  dsimp only
  simp only [Bool.and_eq_true]
  rcases bobTrials_r0Comp_or_nil (trAt 4) x4Rep msg1Sig hp_id with htr | htr
  · rw [htr]
    refine ⟨?_, rfl⟩
    refine noMemoCollisionBool_of_idBool storedStates_trAt_4 sendTerms_visAt_4 storedSecrets_trAt_4
      plaintextTerms_visAt_4 pts_mem_2 (newIds := [17, 127, 163]) ?_ pref_cover_4 sfx_cover_4 (by decide +kernel)
    intro t ht
    change t ∈ [ekTerm, ctTerm, msg1Term] at ht
    rw [ekTerm_cli, ctTerm_cli, msg1Sig_cli.2.1] at ht
    exact mem_map_cliTerm_cover (xs := [17, 127, 163]) (ys := [17, 127, 163]) (by decide) t ht
  · have htrEq : bobTrials r0Comp (trAt 4) p x4Rep msg1Sig = [trialIdSpecToCtx bobSpec_call4] := by
      rw [htr, hp_idx]
      have hx : x4Rep.ek = cliTerm 17 ∧ x4Rep.ct = cliTerm 127 := ⟨ekTerm_cli, ctTerm_cli⟩
      rw [hx.1, hx.2]; dsimp only
      rw [bobKeys_eq_cli, msg1Sig_cli.1, setupPublic_r0Comp_0, setupPublic_r0Comp_2,
        setupSecret_r0Comp_2]
      dsimp only
      rw [show spkB = cliTerm 13 from rfl, createChain_cli_33_13]
      have hsp : spqrRecv (spqrInit (cliTerm 51) spqrB2A) (cliTerm 77) 2 =
          some (tSRecvSt (spqrInit (cliTerm 51) spqrB2A) (cliTerm 77), cliTerm 237) := by
        have h77 : cliTerm 77 = tSSendM (cliTerm 60) (cliTerm 63) := by
          rw [cliTerm_skel_of_btGet (id := 77) rfl]; rfl
        have h237 : cliTerm 237 = tSChain (cliTerm 51) spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2) := by
          rw [cliTerm_skel_of_btGet (id := 237) rfl]; rfl
        rw [h77, h237]; exact spqrRecv_init_b2a (cliTerm 51) (cliTerm 60) (cliTerm 63) 2 (by decide)
      dsimp only [consumeMessageKey, DY.Libsignal.TripleRatchet.chainKeyAt, skippedSeeds]
      rw [hsp]; rfl
    rw [htrEq, saltsAt_4_cli]
    have hchk : ([bobSpec_call4]).all (checkTrialSpec cliTable.depth cliTable.idTree [11, 128, 148] 158 151 155 156) = true := by
      decide +kernel
    constructor
    · refine noMemoCollisionBool_of_idBool storedStates_trAt_4 sendTerms_visAt_4 storedSecrets_trAt_4
        plaintextTerms_visAt_4 pts_mem_2 (newIds := [17, 127, 163] ++ trialSpecNewIds bobSpec_call4)
        ?_ pref_cover_4 sfx_cover_4 (by decide +kernel)
      intro t ht
      rcases List.mem_append.mp ht with h3 | htrm
      · change t ∈ [ekTerm, ctTerm, msg1Term] at h3
        rw [ekTerm_cli, ctTerm_cli, msg1Sig_cli.2.1] at h3
        exact mem_map_cliTerm_cover (xs := [17, 127, 163]) (ys := [17, 127, 163] ++ trialSpecNewIds bobSpec_call4)
          (by decide) t h3
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at htrm
        have ⟨id, hid, heq⟩ := trialTerms_covered_of_spec (by rw [msg1Sig_cli.1]) (by rw [msg1Sig_cli.1])
          (List.all_eq_true.mp hchk bobSpec_call4 (List.mem_cons_self ..)) t htrm
        exact ⟨id, List.mem_append_right _ hid, heq⟩
    · exact noMacForgeryBool_of_idBool (macId := 162) (macSeedId := 149)
        (by rw [msg1Sig_cli.1]) (by rw [msg1Sig_cli.1]) msg1Sig_cli.2.2 hchk (by decide +kernel)

theorem bobDoneBaseKey_call4 : ((bobDoneBaseKeys (runTrace r0 msPre4)).any fun ek =>
      gamma myInterp S0 myGhost ek == gamma myInterp S0 myGhost x4Rep.ek) = true := by
  rw [show msPre4 = msExposed.take 4 from rfl, runTrace_take_eq 4, bobDoneBaseKeys_trAt_4]; simp

/-! ## Reselection Collisions (Calls 4, 6, 8) -/

private theorem reselect_item_eq (id : Nat) :
    ((cliTerm id == cliTerm id) || !(gamma myInterp S0Comp myGhostComp (cliTerm id) ==
      gamma myInterp S0Comp myGhostComp (cliTerm id))) = true := by
  simp

private theorem reselect_item_ne {id1 id2 : Nat} {n1 n2 : CertNode}
    (h1 : btGet cliTable.depth cliTable.idTree id1 = some n1)
    (h2 : btGet cliTable.depth cliTable.idTree id2 = some n2)
    (hne : (cliBytes id1 == cliBytes id2) = false) :
    ((cliTerm id1 == cliTerm id2) || !(gamma myInterp S0Comp myGhostComp (cliTerm id1) ==
      gamma myInterp S0Comp myGhostComp (cliTerm id2))) = true := by
  rw [gamma_cliTerm_of_btGet h1, gamma_cliTerm_of_btGet h2, hne]; simp

theorem noReselectCollision_call4 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre4) msg1Term = true := by
  rw [show msPre4 = msExposed.take 4 from rfl, runTrace_take_eq 4, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noReselectCollisionBool
  rw [parse_msg1Term]; dsimp only
  rw [storedRatchetKeys_trAt_4]
  dsimp only [storedRatchetKeysNoSkipped, availableStates]
  rw [storedStates_trAt_4, stA0_cli, stA1_cli, stA2_cli, stB1_cli, msg1Sig_cli.1]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨reselect_item_ne (id1 := 14) (id2 := 33) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 33) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 33) rfl rfl (by decide +kernel),
         reselect_item_eq 33⟩

theorem noReselectCollision_call6 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre6) msgReply0Term = true := by
  rw [show msPre6 = msExposed.take 6 from rfl, runTrace_take_eq 6, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noReselectCollisionBool
  rw [parse_msgReply0Term]; dsimp only
  rw [storedRatchetKeys_trAt_6]
  dsimp only [storedRatchetKeysNoSkipped, availableStates]
  rw [storedStates_trAt_6, stA0_cli, stA1_cli, stA2_cli, stB1_cli, stB2_cli, stB3_cli, msgReply0Sig_cli.1]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨reselect_item_ne (id1 := 14) (id2 := 66) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 66) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 66) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 66) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 66) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 66) rfl rfl (by decide +kernel)⟩

theorem noReselectCollision_call8 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre8) msg2Term = true := by
  rw [show msPre8 = msExposed.take 10 from rfl, runTrace_take_eq 10, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noReselectCollisionBool
  rw [parse_msg2Term]; dsimp only
  rw [storedRatchetKeys_trAt_10]
  dsimp only [storedRatchetKeysNoSkipped, availableStates]
  rw [storedStates_trAt_10, stA0_cli, stA1_cli, stA2_cli, stB1_cli, stB2_cli, stB3_cli, stA4_cli, stA5_cli, msg2Sig_cli.1]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨reselect_item_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 33) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 66) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel),
         reselect_item_ne (id1 := 66) (id2 := 84) rfl rfl (by decide +kernel)⟩

/-! ## Receiver Whisper Collisions (Calls 4, 6, 8) -/

private theorem decide_gamma_cli_ne {id1 id2 : Nat} {n1 n2 : CertNode}
    (h1 : btGet cliTable.depth cliTable.idTree id1 = some n1)
    (h2 : btGet cliTable.depth cliTable.idTree id2 = some n2)
    (hne : cliBytes id1 ≠ cliBytes id2) :
    decide (gamma myInterp S0Comp myGhostComp (cliTerm id1) =
      gamma myInterp S0Comp myGhostComp (cliTerm id2)) = false := by
  rw [gamma_cliTerm_of_btGet h1, gamma_cliTerm_of_btGet h2]; exact decide_eq_false hne

private theorem beq_cli_ne {id1 id2 : Nat} {n1 n2 : CertNode}
    (h1 : btGet cliTable.depth cliTable.idTree id1 = some n1)
    (h2 : btGet cliTable.depth cliTable.idTree id2 = some n2)
    (hne : cliBytes id1 ≠ cliBytes id2) :
    (cliTerm id1 == cliTerm id2) = false :=
  beq_eq_false_iff_ne.mpr (cliTerm_ne_of_btGet h1 h2 hne)

private def recvSpec_call4_A : TrialIdSpec :=
  { peerId := 10, myId := 7, extraIds := [250, 252, 253], seedId := 254,
    ownSpecs := [
      ⟨281, 283, 285, 287, 289, none⟩,
      ⟨290, 292, 294, 296, 298, none⟩,
      ⟨299, 301, 303, 305, 307, none⟩],
    honestSpecs := [
      ⟨11, 256, 258, 260, 264, none⟩,
      ⟨128, 266, 268, 270, 272, none⟩,
      ⟨148, 274, 276, 278, 280, none⟩] }

private def recvSpec_call4_B : TrialIdSpec :=
  { peerId := 7, myId := 10, extraIds := [57, 61], seedId := 149,
    ownSpecs := [⟨308, 310, 312, 314, 316, none⟩],
    honestSpecs := [
      ⟨11, 222, 224, 226, 228, none⟩,
      ⟨128, 230, 232, 234, 236, none⟩,
      ⟨148, 151, 153, 155, 162, some 156⟩] }

private def recvSpecs_call4 : List TrialIdSpec :=
  [recvSpec_call4_A, recvSpec_call4_A, recvSpec_call4_A, recvSpec_call4_B]

private def recvSpec_call6_A : TrialIdSpec :=
  { peerId := 10, myId := 7, extraIds := [71, 80], seedId := 165,
    ownSpecs := [
      ⟨382, 384, 386, 388, 390, none⟩,
      ⟨391, 393, 395, 397, 399, none⟩,
      ⟨400, 402, 404, 406, 408, none⟩],
    honestSpecs := [
      ⟨11, 318, 320, 322, 324, none⟩,
      ⟨128, 326, 328, 330, 332, none⟩,
      ⟨148, 334, 336, 338, 340, none⟩,
      ⟨164, 167, 169, 171, 178, some 172⟩] }

private def recvSpec_call6_B : TrialIdSpec :=
  { peerId := 7, myId := 10, extraIds := [345, 346], seedId := 347,
    ownSpecs := [
      ⟨409, 411, 413, 415, 417, none⟩,
      ⟨418, 420, 422, 424, 426, none⟩,
      ⟨427, 429, 431, 433, 435, none⟩],
    honestSpecs := [
      ⟨11, 349, 351, 353, 357, none⟩,
      ⟨128, 359, 361, 363, 365, none⟩,
      ⟨148, 367, 369, 371, 373, none⟩,
      ⟨164, 375, 377, 379, 381, none⟩] }

private def recvSpecs_call6 : List TrialIdSpec :=
  [recvSpec_call6_A, recvSpec_call6_A, recvSpec_call6_A,
   recvSpec_call6_B, recvSpec_call6_B, recvSpec_call6_B]

private def recvSpec_call8_A1 : TrialIdSpec :=
  { peerId := 10, myId := 7, extraIds := [440, 441], seedId := 442,
    ownSpecs := [
      ⟨564, 566, 568, 570, 572, none⟩,
      ⟨573, 575, 577, 579, 581, none⟩,
      ⟨582, 584, 586, 588, 590, none⟩,
      ⟨591, 593, 595, 597, 599, none⟩,
      ⟨600, 602, 604, 606, 608, none⟩],
    honestSpecs := [
      ⟨11, 444, 446, 448, 452, none⟩,
      ⟨128, 454, 456, 458, 460, none⟩,
      ⟨148, 462, 464, 466, 468, none⟩,
      ⟨164, 470, 472, 474, 476, none⟩,
      ⟨180, 478, 480, 482, 484, none⟩] }

private def recvSpec_call8_B : TrialIdSpec :=
  { peerId := 7, myId := 10, extraIds := [89, 94], seedId := 181,
    ownSpecs := [
      ⟨609, 611, 613, 615, 617, none⟩,
      ⟨618, 620, 622, 624, 626, none⟩,
      ⟨627, 629, 631, 633, 635, none⟩],
    honestSpecs := [
      ⟨11, 486, 488, 490, 492, none⟩,
      ⟨128, 494, 496, 498, 500, none⟩,
      ⟨148, 502, 504, 506, 508, none⟩,
      ⟨164, 510, 512, 514, 516, none⟩,
      ⟨180, 183, 185, 187, 195, some 188⟩] }

private def recvSpec_call8_A2 : TrialIdSpec :=
  { peerId := 10, myId := 7, extraIds := [521, 522], seedId := 523,
    ownSpecs := [
      ⟨564, 637, 639, 641, 643, none⟩,
      ⟨573, 645, 647, 649, 651, none⟩,
      ⟨582, 653, 655, 657, 659, none⟩,
      ⟨591, 661, 663, 665, 667, none⟩,
      ⟨600, 669, 671, 673, 675, none⟩],
    honestSpecs := [
      ⟨11, 525, 527, 529, 531, none⟩,
      ⟨128, 533, 535, 537, 539, none⟩,
      ⟨148, 541, 543, 545, 547, none⟩,
      ⟨164, 549, 551, 553, 555, none⟩,
      ⟨180, 557, 559, 561, 563, none⟩] }

private def recvSpecs_call8 : List TrialIdSpec :=
  [recvSpec_call8_A1, recvSpec_call8_A1, recvSpec_call8_A1,
   recvSpec_call8_B, recvSpec_call8_B, recvSpec_call8_B,
   recvSpec_call8_A2, recvSpec_call8_A2]

private theorem whisperTrials_call4_eq :
    whisperTrials myInterp r0Comp S0Comp myGhostComp (trAt 4) msg1Sig =
      recvSpecs_call4.map trialIdSpecToCtx := by
  rw [whisperTrials_trAt_4]
  dsimp only [whisperTrialsNoSkipped, ownKeys, availableStates]
  rw [storedStates_trAt_4, stA0_cli, stA1_cli, stA2_cli, stB1_cli, msg1Sig_cli.1]
  have h14_33_g : decide (gamma myInterp S0Comp myGhostComp (cliTerm 14) =
      gamma myInterp S0Comp myGhostComp (cliTerm 33)) = false :=
    decide_gamma_cli_ne (id1 := 14) (id2 := 33) rfl rfl (by decide +kernel)
  have h14_33_b : (cliTerm 14 == cliTerm 33) = false :=
    beq_cli_ne (id1 := 14) (id2 := 33) rfl rfl (by decide +kernel)
  have hlow33 : DY.X25519.x25519LowOrder (cliTerm 33) = false := x25519LowOrder_dhPk (cliTerm 32)
  dsimp only [TRState.toDRState, recvChainFor, findRecvChain, DY.Libsignal.TripleRatchet.recvHalfStep]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    List.find?_cons, List.find?_nil, beq_self_eq_true, decide_true,
    h14_33_g, h14_33_b, hlow33, createChain_cli_33_32,
    Bool.false_eq_true, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  rfl

private theorem whisperTrials_call6_eq :
    whisperTrials myInterp r0Comp S0Comp myGhostComp (trAt 6) msgReply0Sig =
      recvSpecs_call6.map trialIdSpecToCtx := by
  rw [whisperTrials_trAt_6]
  dsimp only [whisperTrialsNoSkipped, ownKeys, availableStates]
  rw [storedStates_trAt_6, stA0_cli, stA1_cli, stA2_cli, stB1_cli, stB2_cli, stB3_cli, msgReply0Sig_cli.1]
  have h14_66_g := decide_gamma_cli_ne (id1 := 14) (id2 := 66) rfl rfl (by decide +kernel)
  have h14_66_b := beq_cli_ne (id1 := 14) (id2 := 66) rfl rfl (by decide +kernel)
  have h33_66_g := decide_gamma_cli_ne (id1 := 33) (id2 := 66) rfl rfl (by decide +kernel)
  have h33_66_b := beq_cli_ne (id1 := 33) (id2 := 66) rfl rfl (by decide +kernel)
  have hlow66 : DY.X25519.x25519LowOrder (cliTerm 66) = false := x25519LowOrder_dhPk (cliTerm 65)
  dsimp only [TRState.toDRState, recvChainFor, findRecvChain, DY.Libsignal.TripleRatchet.recvHalfStep]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    List.find?_cons, List.find?_nil,
    h14_66_g, h14_66_b, h33_66_g, h33_66_b, hlow66, createChain_cli_66_32, createChain_cli_66_65,
    Bool.false_eq_true, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  rfl

private theorem whisperTrials_call8_eq :
    whisperTrials myInterp r0Comp S0Comp myGhostComp (trAt 10) msg2Sig =
      recvSpecs_call8.map trialIdSpecToCtx := by
  rw [whisperTrials_trAt_10]
  dsimp only [whisperTrialsNoSkipped, ownKeys, availableStates]
  rw [storedStates_trAt_10, stA0_cli, stA1_cli, stA2_cli, stB1_cli, stB2_cli, stB3_cli, stA4_cli, stA5_cli,
    msg2Sig_cli.1]
  have h14_84_g := decide_gamma_cli_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel)
  have h14_84_b := beq_cli_ne (id1 := 14) (id2 := 84) rfl rfl (by decide +kernel)
  have h33_84_g := decide_gamma_cli_ne (id1 := 33) (id2 := 84) rfl rfl (by decide +kernel)
  have h33_84_b := beq_cli_ne (id1 := 33) (id2 := 84) rfl rfl (by decide +kernel)
  have h66_84_g := decide_gamma_cli_ne (id1 := 66) (id2 := 84) rfl rfl (by decide +kernel)
  have h66_84_b := beq_cli_ne (id1 := 66) (id2 := 84) rfl rfl (by decide +kernel)
  have hlow84 : DY.X25519.x25519LowOrder (cliTerm 84) = false := x25519LowOrder_dhPk (cliTerm 83)
  dsimp only [TRState.toDRState, recvChainFor, findRecvChain, DY.Libsignal.TripleRatchet.recvHalfStep]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    List.find?_cons, List.find?_nil,
    h14_84_g, h14_84_b, h33_84_g, h33_84_b, h66_84_g, h66_84_b, hlow84,
    createChain_cli_84_32, createChain_cli_84_65, createChain_cli_84_83,
    Bool.false_eq_true, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  rfl

private theorem newTerms_recv_cover
    {honestIds : List Nat} {termId wireId msgCkId msgIvId msgMId : Nat}
    {t : DY.Bytes} {msg : TRSignalMsg} {specs : List TrialIdSpec}
    (ht : t = cliTerm termId)
    (hw : msg.wire = cliTerm wireId)
    (hct : msg.ciphertext = tSym (cliTerm msgCkId) (cliTerm msgIvId) (cliTerm msgMId))
    (hchk : specs.all (checkTrialSpec cliTable.depth cliTable.idTree honestIds wireId msgCkId msgIvId msgMId) = true) :
    ∀ x ∈ t :: (specs.map trialIdSpecToCtx).flatMap (trialTerms (honestIds.map cliTerm) msg),
      ∃ id ∈ termId :: specs.flatMap trialSpecNewIds, cliTerm id = x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hfl
  · exact ⟨termId, List.mem_cons_self .., ht.symm⟩
  · rcases List.mem_flatMap.mp hfl with ⟨ctx, hctx, hxIn⟩
    rcases List.mem_map.mp hctx with ⟨sp, hsp, rfl⟩
    have ⟨id, hid, heq⟩ := trialTerms_covered_of_spec hw hct (List.all_eq_true.mp hchk sp hsp) x hxIn
    exact ⟨id, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨sp, hsp, hid⟩), heq⟩

theorem noRecvCollision_call4 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre4) (visAt 4) (honestSaltsOf r0 msPre4) msg1Term = true := by
  rw [show msPre4 = msExposed.take 4 from rfl, runTrace_take_eq 4, honestSalts_take_eq 4,
    r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noRecvCollisionBool
  rw [parse_msg1Term]; dsimp only
  rw [whisperTrials_call4_eq, saltsAt_4_cli]
  have hchk : recvSpecs_call4.all (checkTrialSpec cliTable.depth cliTable.idTree [11, 128, 148] 158 151 155 156) = true := by
    decide +kernel
  simp only [Bool.and_eq_true]
  exact ⟨noMemoCollisionBool_of_idBool storedStates_trAt_4 sendTerms_visAt_4 storedSecrets_trAt_4
      plaintextTerms_visAt_4 pts_mem_2
      (newTerms_recv_cover msg1Sig_cli.2.1 (by rw [msg1Sig_cli.1]) (by rw [msg1Sig_cli.1]) hchk)
      pref_cover_4 sfx_cover_4 (by decide +kernel),
    noMacForgeryBool_of_idBool (macId := 162) (macSeedId := 149)
      (by rw [msg1Sig_cli.1]) (by rw [msg1Sig_cli.1]) msg1Sig_cli.2.2 hchk (by decide +kernel)⟩

theorem noRecvCollision_call6 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre6) (visAt 6) (honestSaltsOf r0 msPre6) msgReply0Term = true := by
  rw [show msPre6 = msExposed.take 6 from rfl, runTrace_take_eq 6, honestSalts_take_eq 6,
    r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noRecvCollisionBool
  rw [parse_msgReply0Term]; dsimp only
  rw [whisperTrials_call6_eq, saltsAt_6_cli]
  have hchk : recvSpecs_call6.all (checkTrialSpec cliTable.depth cliTable.idTree [11, 128, 148, 164] 174 167 171 172) = true := by
    decide +kernel
  simp only [Bool.and_eq_true]
  exact ⟨noMemoCollisionBool_of_idBool storedStates_trAt_6 sendTerms_visAt_6 storedSecrets_trAt_6
      plaintextTerms_visAt_6 pts_mem_3
      (newTerms_recv_cover msgReply0Sig_cli.2.1 (by rw [msgReply0Sig_cli.1]) (by rw [msgReply0Sig_cli.1]) hchk)
      pref_cover_6 sfx_cover_6 (by decide +kernel),
    noMacForgeryBool_of_idBool (macId := 178) (macSeedId := 165)
      (by rw [msgReply0Sig_cli.1]) (by rw [msgReply0Sig_cli.1]) msgReply0Sig_cli.2.2 hchk (by decide +kernel)⟩

theorem noRecvCollision_call8 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre8) (visAt 10) (honestSaltsOf r0 msPre8) msg2Term = true := by
  rw [show msPre8 = msExposed.take 10 from rfl, runTrace_take_eq 10, honestSalts_take_eq 10,
    r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  unfold noRecvCollisionBool
  rw [parse_msg2Term]; dsimp only
  rw [whisperTrials_call8_eq, saltsAt_10_cli]
  have hchk : recvSpecs_call8.all (checkTrialSpec cliTable.depth cliTable.idTree [11, 128, 148, 164, 180] 191 183 187 188) = true := by
    decide +kernel
  simp only [Bool.and_eq_true]
  exact ⟨noMemoCollisionBool_of_idBool storedStates_trAt_10 sendTerms_visAt_10 storedSecrets_trAt_10
      plaintextTerms_visAt_10 pts_mem_4
      (newTerms_recv_cover msg2Sig_cli.2.1 (by rw [msg2Sig_cli.1]) (by rw [msg2Sig_cli.1]) hchk)
      pref_cover_10 sfx_cover_10 (by decide +kernel),
    noMacForgeryBool_of_idBool (macId := 195) (macSeedId := 181)
      (by rw [msg2Sig_cli.1]) (by rw [msg2Sig_cli.1]) msg2Sig_cli.2.2 hchk (by decide +kernel)⟩

end Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4
