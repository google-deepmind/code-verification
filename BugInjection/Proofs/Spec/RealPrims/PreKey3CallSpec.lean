/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Common443.CompC3RestPre38HB
public import BugInjection.Proofs.Spec.Common443.CompC3RestFn38HB
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Specifications.Model.Instance
import Symbolic.Specifications.Model.PQXDH
import Symbolic.Specifications.Model.TripleRatchet
import Symbolic.Specifications.Model.Composed
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Refinement.ModelTraces
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Shared 3-Call (`init`, `send`, `recv`) Real-Primitive `SpecHalf` Toolkit

Provides shared real-primitive `(S)` reduction, 2-call `[.run evInit, .run evSend]` coin-split
pinning, flat-DAG `InDag` candidate memo coverage (zero tree duplication, zero runtime Kyber-1024
re-encapsulation), and `BobStartOk` extraction under `CliSetupMatchesRealPinned w`,
`RealPrimsMatch`, and `RealSpqrSemantics` across the 3-call PreKey bug family
(`cheval26-small-subgroup`, `synthetic-verify-mac-skip`, and
`synthetic-zero-base-key-pqxdh`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent MachineEvent RunEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge
  (BreakFree breakFree_nil explainsClassical_of)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeRealSpec fillFresh hexBytes)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned pubBytes_of_realPrimsMatch)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (compKyberRow0_encaps_decaps defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemPk gamma'_litOf gamma'_literalToBytes gamma'_randTerm_nz gamma'_symEnc_real
   gamma'_trWireMsg gamma'_trunc8 gamma'_variant_pack gamma_agree_dhPk_real gamma_concat
   gamma_dhPk_real gamma_hmac_real gamma_litOf_eq gamma_randTerm_nz gamma_symEnc_real gamma_trunc8
   hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrSendFuelOk spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers assumedInjective_concat assumedInjective_lit
   assumedInjective_litOf assumedInjective_trWireMsg assumedInjective_variant candPairSafe_sound
   gamma_hkdfBlock3_real gamma_litByte_eq gamma_literalToBytes_eq listCovers_mono listCovers_nil
   noCandCollisionHsBool not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0_length initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv breakFree_cons_run
   honestSalts_split38_swap_eq nextEventCollidesClassical_of
   not_readCollisionCliClassical_of_no_recv plaintextTerms_split38_swap_eq
   prefixTerms_split38_swap_eq_of_init_send xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 evInit evSend ptB_eq_ptMsg35 rngMsg39 schedFits_evInit_evSend)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq
   trStateProxyRoots)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.COMPOSED.CompTrace

/-! ## 1. Parametric 3-Call Event Trace (`evRecvGen`, `cliEventsGen`) -/

@[expose] def evRecvGen (msg38 accOut : HwBytes) : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := msg38
    coins := rngMsg39
    exit := some (0, accOut) }

@[expose] def cliEventsGen (msg38 accOut : HwBytes) : List CliEvent :=
  [.run evInit, .run evSend, .run (evRecvGen msg38 accOut)]

theorem breakFree_cliEventsGen (msg38 accOut : HwBytes) :
    BreakFree (cliEventsGen msg38 accOut) :=
  breakFree_cons_run _ (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil))

set_option linter.unnecessarySeqFocus false in
theorem schedFits_cliEventsGen (msg38 accOut : HwBytes) :
    SchedFits (callsOf (cliEventsGen msg38 accOut))
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok := by
  have hc : callsOf (cliEventsGen msg38 accOut) =
      [("alice", true), ("alice", true), ("bob", true)] := rfl
  rw [hc]
  refine ⟨by decide, fun k p b hget => ?_⟩
  rcases k with _ | _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem runWrapped_evSend : runWrapped evSend = true := by
  unfold runWrapped evSend
  dsimp only [Option.bind]
  rw [CompRPlantWire.sentWireBytes_eq]
  decide

/-! ## 2. Subset-Based `not_memoCollisionOn_of_candHsBool_subset` & Flat-DAG `InDag` Combinators -/

theorem not_memoCollisionOn_of_candHsBool_subset
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)}
    {proxyRoots visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    (hsts : ∀ ls ∈ storedStates r tr, ls ∈ sts)
    (hsts_roots : ∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, p ∈ proxyRoots)
    (hsends : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms), t ∈ proxyRoots)
    (hsec : ∀ t ∈ storedSecrets tr, t ∈ proxyRoots)
    (hpts : plaintextTerms vis = visPts)
    (hpts_sub : ∀ t ∈ visPts, t ∈ proxyRoots)
    (hNew : ListCovers (visPts ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp S g t).memo))
    (hProxy : ListCovers (visPts ++ newPts) shapeFn proxyCs
      (proxyRoots.flatMap fun t => (gamma' interp S g t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := hb
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts] at hpt₁ hpt₂
  obtain ⟨c₁, hc₁_mem, hc₁_cov⟩ := hNew x₁ hx₁
  have hcheckPair : ∀ {c₂ : CandEntry}, c₂ ∈ proxyCs ++ newCs →
      EntryCovered (visPts ++ newPts) shapeFn c₂ x₂ → False := by
    intro c₂ hc₂_mem hc₂_cov
    by_cases hb_eq : c₁.bytes = c₂.bytes
    · have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
      have hbuck : c₂ ∈ trieBucket
          ((proxyCs ++ newCs).foldl
            (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
          (firstTwoBytesKey c₁.bytes) := by
        rw [hkey]
        exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
          (Or.inl hc₂_mem)
      have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck
      exact candPairSafe_sound hc₁_cov hc₂_cov hsafe ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
    · exact hb_eq (hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm))
  rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
    dsimp only [prefixTerms, principalTerms] at ht₂
    simp only [List.mem_append, List.mem_map] at ht₂
    rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, hsends t₂ hsend, hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · have hls_sts := hsts ls hls
      rcases serialize_localTR_memo interp S g ls hmx₂ with ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
      · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
          (List.mem_flatMap.mpr ⟨p, hsts_roots ls hls_sts p hp, hmxp⟩)
        exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
      · have hinj₁ : assumedInjective x₁.1 = true := by
          rcases hinj with h1 | h2
          · exact h1
          · rw [hinj₂] at h2; cases h2
        have hc₁_ai := hc₁_cov.2.1 hinj₁
        have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_ai, Bool.not_true, Bool.false_or] at hanc₁
        have hsfx_mem := hAnchors ls hls_sts
        have hno_sfx := List.all_eq_true.mp hanc₁ _ hsfx_mem
        rw [← hbytes, ← hc₁_cov.1] at hsfx₂
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsfx₂
        rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, hsec t₂ hsec', hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · rw [hpts] at hpt
      obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, hpts_sub t₂ hpt, hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
  · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hNew x₂ hx₂_new
    exact hcheckPair (List.mem_append_right _ hc₂_mem) hc₂_cov

/-- Flat-DAG concretization & memo-coverage invariant against a fixed candidate pool `cs`
(no exponential tree duplication across shared DAG subterms). -/
@[expose] def InDag (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (cs : List CandEntry)
    (t : DY.Bytes) (bs : HwBytes) : Prop :=
  gamma interp S g t = bs ∧ ListCovers pts shapeFn cs (gamma' interp S g t).memo

theorem listCovers_union {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs : List CandEntry} {xs₁ xs₂ : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h₁ : ListCovers pts shapeFn cs xs₁) (h₂ : ListCovers pts shapeFn cs xs₂) :
    ListCovers pts shapeFn cs (xs₁ ++ xs₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · exact h₁ x hx₁
  · exact h₂ x hx₂

theorem listCovers_mem_cons {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {c : CandEntry} {cs : List CandEntry}
    {x : DY.Bytes × DY.Bytes × HwBytes} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hmem : c ∈ cs) (hx : EntryCovered pts shapeFn c x) (hxs : ListCovers pts shapeFn cs xs) :
    ListCovers pts shapeFn cs (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ⟨c, hmem, hx⟩
  · exact hxs y hy'

theorem listCovers_flatMap_of_forall {α : Type} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs : List CandEntry} {ts : List α} {f : α → List (DY.Bytes × DY.Bytes × HwBytes)}
    (hall : ∀ t ∈ ts, ListCovers pts shapeFn cs (f t)) :
    ListCovers pts shapeFn cs (ts.flatMap f) := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
  exact hall t ht x hxt

theorem inDag_mono {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs₁ cs₂ : List CandEntry}
    {t : DY.Bytes} {bs : HwBytes}
    (hsub : cs₁ ⊆ cs₂) (h : InDag interp S g pts shapeFn cs₁ t bs) :
    InDag interp S g pts shapeFn cs₂ t bs :=
  ⟨h.1, listCovers_mono hsub h.2⟩

theorem inDag_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0)
    (hγ : gamma interp S g (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → randTerm ts sz = shapeFn tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts)
    (hmem : { shapeTag := tag, ai := true, isPt := isPt, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (randTerm ts sz) bs := by
  refine ⟨hγ, ?_⟩
  rw [gamma'_randTerm_nz interp S g hsz]
  simp only [node, List.flatMap_nil]
  have hσ : g.σ ts sz = bs := by rw [← gamma_randTerm_nz interp S g hsz, hγ]
  exact listCovers_mem_cons hmem ⟨hσ.symm, fun _ => rfl, hsh, hpt⟩ (listCovers_nil _ _ _)

theorem inDag_litBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {b : ByteArray} {bs : HwBytes}
    (hob : ofByteArray b = bs)
    (hmem : { shapeTag := 0, ai := false, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes b) bs := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, ?_⟩
  rw [gamma'_literalToBytes]
  simp only [node, List.flatMap_nil]
  refine listCovers_mem_cons hmem
    ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)
  rw [assumedInjective_lit]; intro h; cases h

theorem inDag_litOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry} {bs : HwBytes}
    (hmem : { shapeTag := 0, ai := false, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (litOf bs) bs := by
  refine ⟨gamma_litOf_eq interp S g bs, ?_⟩
  rw [gamma'_litOf]
  simp only [node, List.flatMap_nil]
  refine listCovers_mem_cons hmem
    ⟨rfl, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)
  rw [assumedInjective_litOf]; intro h; cases h

theorem inDag_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {ta tb : DY.Bytes} {bsA bsB bs : HwBytes}
    (ha : InDag interp S g pts shapeFn cs ta bsA)
    (hb : InDag interp S g pts shapeFn cs tb bsB)
    (hbs : bsA ++ bsB = bs)
    (hmem : { shapeTag := 0, ai := false, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.Concat.concat ta tb) bs := by
  refine ⟨by rw [gamma_concat, ha.1, hb.1, hbs], ?_⟩
  rw [gamma'_concat]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_mem_cons hmem
    ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_union ha.2 hb.2)
  · change bs = gamma interp S g ta ++ gamma interp S g tb; rw [ha.1, hb.1, hbs]
  · rw [assumedInjective_concat]; intro h; cases h

theorem inDag_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag : Nat} {tsk : DY.Bytes} {bsSk bs : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hsk : InDag interp S g pts shapeFn cs tsk bsSk)
    (hlen : bsSk.length = 32)
    (hbs : x25519PubBytesFast bsSk = bs)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = shapeFn tag)
    (hmem : { shapeTag := tag, ai := true, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.DiffieHellman.dhPk tsk) bs := by
  have hsk32 : (gamma interp S g tsk).length = 32 := by rw [hsk.1]; exact hlen
  have hpk := gamma'_dhPk_real S g hReal hsk32
  refine ⟨by rw [gamma_dhPk_real S g hReal hsk32, hsk.1, hbs], ?_⟩
  rw [hpk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_mem_cons hmem
    ⟨by change bs = x25519PubBytesFast (gamma interp S g tsk); rw [hsk.1, hbs],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hpk] at this; exact this,
     fun h => Bool.noConfusion h⟩
    hsk.2

theorem inDag_agreeDhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag pkTag1 pkTag2 : Nat} {tsk1 tsk2 : DY.Bytes} {bs1 bs2 pk1 pk2 bs : HwBytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (h1 : InDag interp S g pts shapeFn cs tsk1 bs1)
    (h2 : InDag interp S g pts shapeFn cs tsk2 bs2)
    (hlen1 : bs1.length = 32) (hlen2 : bs2.length = 32)
    (hpk1 : x25519PubBytesFast bs1 = pk1) (hpk2 : x25519PubBytesFast bs2 = pk2)
    (hbs : x25519DhBytesFast bs1 pk2 = bs)
    (hsh : tag ≠ 0 →
      (gamma' interp S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1)).shape =
        shapeFn tag)
    (hsh1 : pkTag1 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk1)).shape = shapeFn pkTag1)
    (hsh2 : pkTag2 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk2)).shape = shapeFn pkTag2)
    (hmem : { shapeTag := tag, ai := true, isPt := false, bytes := bs } ∈ cs)
    (hmem1 : { shapeTag := pkTag1, ai := true, isPt := false, bytes := pk1 } ∈ cs)
    (hmem2 : { shapeTag := pkTag2, ai := true, isPt := false, bytes := pk2 } ∈ cs) :
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1) bs := by
  have hsk1 : (gamma interp S g tsk1).length = 32 := by rw [h1.1]; exact hlen1
  have hsk2 : (gamma interp S g tsk2).length = 32 := by rw [h2.1]; exact hlen2
  have hγ_ag := gamma_agree_dhPk_real S g hc hReal hsk1 hsk2
  rw [h1.1, h2.1, hpk2, hbs] at hγ_ag
  refine ⟨hγ_ag, ?_⟩
  set u := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1
  have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk tsk2) =
      DY.DiffieHellman.dhPk tsk2 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq tsk2
  have hu_eq : u =
      if tsk1 ≤ tsk2 then
        ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]
    unfold DY.X25519.agree
    rw [hnorm]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (DY.DiffieHellman.dhPk tsk2).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨tsk2⟩ := DY.BytesView.view_pack _
    rw [hview]
    rfl
  have hpk1_g := gamma'_dhPk_real S g hReal hsk1
  have hpk2_g := gamma'_dhPk_real S g hReal hsk2
  have hpk1_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk1, x25519PubBytesFast_length]
  have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk2, x25519PubBytesFast_length]
  by_cases hord : tsk1 ≤ tsk2
  · have hu1 : u = ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S g hReal hpk2_len hsk1
    rw [← hu1] at hdh
    have hbytes_u : (gamma' interp S g u).bytes = bs := hγ_ag
    rw [hdh] at hbytes_u ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_mem_cons hmem
      ⟨hbytes_u.symm, fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
       fun h => Bool.noConfusion h⟩ ?_
    refine listCovers_union ?_ h1.2
    rw [hpk2_g]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mem_cons hmem2
      ⟨by change pk2 = x25519PubBytesFast (gamma interp S g tsk2); rw [h2.1, hpk2],
       fun _ => rfl,
       fun hnz => by have := hsh2 hnz; rw [hpk2_g] at this; exact this,
       fun h => Bool.noConfusion h⟩
      h2.2
  · have hu2 : u = ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh := gamma'_dh_pack_real S g hReal hpk1_len hsk2
    rw [← hu2] at hdh
    have hbytes_u : (gamma' interp S g u).bytes = bs := hγ_ag
    rw [hdh] at hbytes_u ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_mem_cons hmem
      ⟨hbytes_u.symm, fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hdh] at this; exact this,
       fun h => Bool.noConfusion h⟩ ?_
    refine listCovers_union ?_ h2.2
    rw [hpk1_g]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mem_cons hmem1
      ⟨by change pk1 = x25519PubBytesFast (gamma interp S g tsk1); rw [h1.1, hpk1],
       fun _ => rfl,
       fun hnz => by have := hsh1 hnz; rw [hpk1_g] at this; exact this,
       fun h => Bool.noConfusion h⟩
      h1.2

theorem inDag_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag : Nat} {tsalt tikm : DY.Bytes} {bsS bsI bs : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hs : InDag interp S g pts shapeFn cs tsalt bsS)
    (hi : InDag interp S g pts shapeFn cs tikm bsI)
    (hbs : hmacSha256Fast bsS bsI = bs)
    (hsh : tag ≠ 0 →
      (gamma' interp S g (DY.KdfExtract.kdfExtract tsalt tikm)).shape = shapeFn tag)
    (hmem : { shapeTag := tag, ai := true, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.KdfExtract.kdfExtract tsalt tikm) bs := by
  have hk := gamma'_kdfExtract_real S g hReal tsalt tikm
  refine ⟨by unfold gamma; rw [hk]; dsimp only [node]; rw [← gamma, ← gamma, hs.1, hi.1, hbs], ?_⟩
  rw [hk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_mem_cons hmem
    ⟨by change bs = hmacSha256Fast (gamma interp S g tsalt) (gamma interp S g tikm)
        rw [hs.1, hi.1, hbs],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_union hs.2 hi.2)

theorem inDag_symEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag : Nat} {tk tiv tm : DY.Bytes} {bsK bsIv bsM bs : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hk : InDag interp S g pts shapeFn cs tk bsK)
    (hiv : InDag interp S g pts shapeFn cs tiv bsIv)
    (hm : InDag interp S g pts shapeFn cs tm bsM)
    (hklen : bsK.length = 32) (hivlen : 16 ≤ bsIv.length)
    (hbs : aesCbcEncryptFast bsK bsIv bsM = bs)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc tk tiv tm)).shape = shapeFn tag)
    (hmem : { shapeTag := tag, ai := true, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.SymEnc.symEnc tk tiv tm) bs := by
  have hk32 : (gamma interp S g tk).length = 32 := by rw [hk.1]; exact hklen
  have hiv16 : 16 ≤ (gamma interp S g tiv).length := by rw [hiv.1]; exact hivlen
  have hse := gamma'_symEnc_real (m := tm) S g hReal hk32 hiv16
  refine ⟨by rw [gamma_symEnc_real (m := tm) S g hReal hk32 hiv16, hk.1, hiv.1, hm.1, hbs], ?_⟩
  rw [hse]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_mem_cons hmem
    ⟨by change bs = aesCbcEncryptFast (gamma interp S g tk) (gamma interp S g tiv)
          (gamma interp S g tm)
        rw [hk.1, hiv.1, hm.1, hbs],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_union hk.2 (listCovers_union hiv.2 hm.2))

theorem inDag_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag : Nat} {ta : DY.Bytes} {bsA bs : HwBytes}
    (ha : InDag interp S g pts shapeFn cs ta bsA)
    (hbs : bsA.take 8 = bs)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.Trunc.trunc8 ta)).shape = shapeFn tag)
    (hmem : { shapeTag := tag, ai := true, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.Trunc.trunc8 ta) bs := by
  have ht8 := gamma'_trunc8 interp S g ta
  refine ⟨by rw [gamma_trunc8, ha.1, hbs], ?_⟩
  rw [ht8]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_mem_cons hmem
    ⟨by change bs = (gamma interp S g ta).take 8; rw [ha.1, hbs],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
     fun h => Bool.noConfusion h⟩
    ha.2

theorem inDag_variant0 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tk : DY.Bytes} {v : Fin 4} {bsK bs : HwBytes}
    (hk : InDag interp S g pts shapeFn cs tk bsK)
    (hbs : variantBytes bsK v = bs)
    (hmem : { shapeTag := 0, ai := false, isPt := false, bytes := bs } ∈ cs) :
    InDag interp S g pts shapeFn cs
      (({ key := tk, variation := v, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack) bs := by
  have hv0 := gamma'_variant_pack interp S g tk v 0
  have ht0 : DY.Libsignal.Refinement.torsionShift interp (gamma' interp S g tk).bytes 0 =
      gamma interp S g tk := rfl
  refine ⟨by unfold gamma; rw [hv0]; dsimp only [node]; rw [ht0, hk.1, hbs], ?_⟩
  rw [hv0]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_mem_cons hmem
    ⟨by rw [ht0, hk.1, hbs], ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    hk.2
  rw [assumedInjective_variant]; intro h; cases h

theorem inDag_trWireKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {ver : UInt8} {trk : DY.Bytes} {c pc : UInt32} {tct tpq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {bsRk bsCt bsPq wireBytes : HwBytes}
    (hγw : gamma interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) = wireBytes)
    (hrk : InDag interp S g pts shapeFn cs trk bsRk)
    (hct : InDag interp S g pts shapeFn cs tct bsCt)
    (hpq : InDag interp S g pts shapeFn cs tpq bsPq)
    (hmem : { shapeTag := 0, ai := false, isPt := false, bytes := wireBytes } ∈ cs) :
    InDag interp S g pts shapeFn cs (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) wireBytes := by
  have htw := gamma'_trWireMsg interp S g ver trk c pc tct tpq ev
  have hbytes_w : (gamma' interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev)).bytes =
      wireBytes := hγw
  rw [htw] at hbytes_w
  refine ⟨hγw, ?_⟩
  rw [htw]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine listCovers_mem_cons hmem
    ⟨hbytes_w.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_union hrk.2 (listCovers_union hct.2 hpq.2))
  rw [assumedInjective_trWireMsg]; intro h; cases h

private theorem interp_kyberEncaps_row0 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
      some (compKyberCt0 ++ compKyberSs0) := by
  have he0_len : compKyberE0.length = 32 := by decide
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he0_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  obtain ⟨hEnc0, _⟩ := compKyberRow0_encaps_decaps
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hEnc0
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hEnc0
  rw [h1, h2] at henc
  exact henc

theorem gamma'_kemEncap_row0_fst {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pk e : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
      let cp := gamma' interp S g pk
      let ce := gamma' interp S g e
      node compKyberCt0 (DY.PQKem.kemEncap pk e).1
        (DY.PQKem.kemEncap cp.shape ce.shape).1 [cp, ce] := by
  have he_len : (gamma interp S g e).length = 32 := by rw [he]; decide
  unfold gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)]
  dsimp only [concretizeKemEncap]
  change (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he_len, ↓reduceIte]
  change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).take 1568) _ _ _ = _
  rw [hpk, he, interp_kyberEncaps_row0 hReal, Option.getD_some,
      List.take_left' compKyberCt0_length]
  rfl

theorem gamma'_kemEncap_row0_snd {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pk e : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
      let cp := gamma' interp S g pk
      let ce := gamma' interp S g e
      node compKyberSs0 (DY.PQKem.kemEncap pk e).2
        (DY.PQKem.kemEncap cp.shape ce.shape).2 [cp, ce] := by
  have he_len : (gamma interp S g e).length = 32 := by rw [he]; decide
  unfold gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
  dsimp only [concretizeKemSS]
  change (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he_len, ↓reduceIte]
  change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568) _ _ _ = _
  rw [hpk, he, interp_kyberEncaps_row0 hReal, Option.getD_some,
      List.drop_left' compKyberCt0_length]
  rfl

/-! ## 3. Concrete Witness Constants & Shared Flat-DAG `allDagCands38` Table (`tags 1..42`) -/

@[expose] def hbAliceId : HwBytes := Witnesses.Cheval26SmallSubgroupHighBitCli.setup.aliceId
@[expose] def hbBobId : HwBytes := Witnesses.Cheval26SmallSubgroupHighBitCli.setup.bobId
@[expose] def hbSpk : HwBytes := Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spk
@[expose] def fresh16_64 : HwBytes := fillFresh 16 64
@[expose] def b0Bytes : HwBytes := CompRX0SS38.b0Bytes
@[expose] def dhsBytes : HwBytes := CompC3RestFn38HBA.ssDhsBytes
@[expose] def ptBytes : HwBytes := CompRX0SS38.ptB
@[expose] def cBBytes : HwBytes := CompRX0SS38.cB

@[expose] def sentWireInnerBytes : HwBytes :=
  match parsePreKeyWire CompRPlantWire.sentWireFast with
  | some q₀ => q₀.message.take (q₀.message.length - 8)
  | none => []

@[expose] def sentMacBytes : HwBytes :=
  match parsePreKeyWire CompRPlantWire.sentWireFast with
  | some q₀ => q₀.message.drop (q₀.message.length - 8)
  | none => []

@[expose] def utf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

@[expose] def ff32Bytes : HwBytes := List.replicate 32 0xff#8
@[expose] def zeroSaltBytes : HwBytes := List.replicate 32 0x00#8
@[expose] def pqxdhLabelBytes : HwBytes :=
  utf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"
@[expose] def whisperRatchetBytes : HwBytes := utf8HwBytes "WhisperRatchet"
@[expose] def whisperMsgKeysBytes : HwBytes := utf8HwBytes "WhisperMessageKeys"
@[expose] def spqrA2BBytes : HwBytes := [0x00#8]
@[expose] def spqrIdx1Bytes : HwBytes := [0x01#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def u32Bytes0000 : HwBytes := [0x00#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def u32Bytes0001 : HwBytes := [0x00#8, 0x00#8, 0x00#8, 0x01#8]
@[expose] def u32Bytes1000 : HwBytes := [0x01#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def u32Bytes0002 : HwBytes := [0x00#8, 0x00#8, 0x00#8, 0x02#8]
@[expose] def u32Bytes2000 : HwBytes := [0x02#8, 0x00#8, 0x00#8, 0x00#8]

@[expose] def pk0Fast : HwBytes := x25519PubBytesFast hbAliceId
@[expose] def pk5Fast : HwBytes := x25519PubBytesFast hbBobId
@[expose] def pk10Fast : HwBytes := x25519PubBytesFast hbSpk
@[expose] def pkEkFast : HwBytes := x25519PubBytesFast b0Bytes
@[expose] def pkDhsFast : HwBytes := x25519PubBytesFast dhsBytes

@[expose] def dh1Fast : HwBytes := x25519DhBytesFast hbAliceId pk10Fast
@[expose] def dh2Fast : HwBytes := x25519DhBytesFast b0Bytes pk5Fast
@[expose] def dh3Fast : HwBytes := x25519DhBytesFast b0Bytes pk10Fast
@[expose] def dh4Fast : HwBytes := x25519DhBytesFast dhsBytes pk10Fast

@[expose] def ikm3Fast : HwBytes := dh3Fast ++ compKyberSs0
@[expose] def ikm2Fast : HwBytes := dh2Fast ++ ikm3Fast
@[expose] def ikm1Fast : HwBytes := dh1Fast ++ ikm2Fast
@[expose] def ikmFast : HwBytes := ff32Bytes ++ ikm1Fast

@[expose] def pqPrkFast : HwBytes := hmacSha256Fast zeroSaltBytes ikmFast
@[expose] def rk0Fast : HwBytes := hkdfBlock1Fast pqPrkFast pqxdhLabelBytes
@[expose] def ck0Fast : HwBytes := hkdfBlock2Fast pqPrkFast pqxdhLabelBytes
@[expose] def pqr0Fast : HwBytes := hkdfBlock3Fast pqPrkFast pqxdhLabelBytes

@[expose] def chPrkFast : HwBytes := hmacSha256Fast rk0Fast dh4Fast
@[expose] def stARkFast : HwBytes := hkdfBlock1Fast chPrkFast whisperRatchetBytes
@[expose] def cks0Fast : HwBytes := hkdfBlock2Fast chPrkFast whisperRatchetBytes
@[expose] def cks1Fast : HwBytes := hmacSha256Fast cks0Fast [0x02#8]
@[expose] def seed0Fast : HwBytes := hmacSha256Fast cks0Fast [0x01#8]

@[expose] def myIkFast : HwBytes := [0x05#8] ++ pk0Fast
@[expose] def peerIkFast : HwBytes := [0x05#8] ++ pk5Fast
@[expose] def sidFast : HwBytes := pkDhsFast ++ rk0Fast
@[expose] def spqr0Fast : HwBytes := spqrInitFast pqr0Fast spqrA2BBytes
@[expose] def encSaltFast : HwBytes :=
  spqrKeyBytes (spqrChainKeyFast pqr0Fast spqrA2BBytes spqrIdx1Bytes)

@[expose] def encPrkFast : HwBytes := hmacSha256Fast encSaltFast seed0Fast
@[expose] def akCkFast : HwBytes := hkdfBlock1Fast encPrkFast whisperMsgKeysBytes
@[expose] def akMkFast : HwBytes := hkdfBlock2Fast encPrkFast whisperMsgKeysBytes
@[expose] def akIvFast : HwBytes := hkdfBlock3Fast encPrkFast whisperMsgKeysBytes
@[expose] def encCipFast : HwBytes := aesCbcEncryptFast akCkFast akIvFast ptBytes
@[expose] def adTailFast : HwBytes := peerIkFast ++ sentWireInnerBytes
@[expose] def adFast : HwBytes := myIkFast ++ adTailFast
@[expose] def encHmacFast : HwBytes := hmacSha256Fast akMkFast adFast
@[expose] def encMacFast : HwBytes := encHmacFast.take 8
@[expose] def encOutFast : HwBytes := sentWireInnerBytes ++ encMacFast

@[expose] def zPrkFast : HwBytes := hmacSha256Fast zeroSaltBytes seed0Fast
@[expose] def zkCkFast : HwBytes := hkdfBlock1Fast zPrkFast whisperMsgKeysBytes
@[expose] def zkMkFast : HwBytes := hkdfBlock2Fast zPrkFast whisperMsgKeysBytes
@[expose] def zkIvFast : HwBytes := hkdfBlock3Fast zPrkFast whisperMsgKeysBytes
@[expose] def zHmacFast : HwBytes := hmacSha256Fast zkMkFast adFast
@[expose] def zMacFast : HwBytes := zHmacFast.take 8

@[expose] def hkdf123CandsOf (tag1 tag2 tag3 : Nat) (infoBs t1 t2 t3 : HwBytes) :
    List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := infoBs }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x01#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x02#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x03#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := infoBs ++ [0x01#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := infoBs ++ [0x02#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := t1 ++ (infoBs ++ [0x02#8]) }
  , { shapeTag := 0, ai := false, isPt := false, bytes := infoBs ++ [0x03#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := t2 ++ (infoBs ++ [0x03#8]) }
  , { shapeTag := tag1, ai := true, isPt := false, bytes := t1 }
  , { shapeTag := tag2, ai := true, isPt := false, bytes := t2 }
  , { shapeTag := tag3, ai := true, isPt := false, bytes := t3 } ]

@[expose] def hkdf12CandsOf (tag1 tag2 : Nat) (infoBs t1 t2 : HwBytes) : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := infoBs }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x01#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x02#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := infoBs ++ [0x01#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := infoBs ++ [0x02#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := t1 ++ (infoBs ++ [0x02#8]) }
  , { shapeTag := tag1, ai := true, isPt := false, bytes := t1 }
  , { shapeTag := tag2, ai := true, isPt := false, bytes := t2 } ]

@[expose] def concatPrefixBytes : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixBytes ps s

@[expose] def concatPrefixCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s =>
    let rest := concatPrefixBytes ps s
    { shapeTag := 0, ai := false, isPt := false, bytes := p } ::
    { shapeTag := 0, ai := false, isPt := false, bytes := p ++ rest } ::
    concatPrefixCands ps s

@[expose] def slowNatPrefixes : Nat → List HwBytes
  | 0 => [[0x00#8]]
  | n + 1 => [0x01#8] :: slowNatPrefixes n

@[expose] def pqxdhSecretPrefixes (part : String) (b1 b2 : Bool) : List HwBytes :=
  slowNatPrefixes part.utf8ByteSize ++
    ([utf8HwBytes part] ++
      ([if b1 then [0x01#8] else [0x00#8]] ++ [if b2 then [0x01#8] else [0x00#8]]))

@[expose] def recvTailCands38 : List CandEntry :=
  concatPrefixCands [u32Bytes0000, [0x01#8], [0x00#8]] [] ++
  (concatPrefixCands [u32Bytes0001, [0x01#8], [0x00#8]] [] ++
  (concatPrefixCands [u32Bytes1000, [0x01#8], [0x00#8]] [] ++
  (concatPrefixCands [u32Bytes0002, [0x01#8], [0x00#8]] [] ++
   concatPrefixCands [u32Bytes2000, [0x01#8], [0x00#8]] [])))

@[expose] def coreSingleCands38 : List CandEntry :=
  [ { shapeTag := 1, ai := true, isPt := false, bytes := hbAliceId }       -- 0
  , { shapeTag := 2, ai := true, isPt := false, bytes := hbBobId }         -- 1
  , { shapeTag := 3, ai := true, isPt := false, bytes := hbSpk }           -- 2
  , { shapeTag := 4, ai := true, isPt := false, bytes := fresh16_64 }      -- 3
  , { shapeTag := 5, ai := true, isPt := false, bytes := b0Bytes }         -- 4
  , { shapeTag := 6, ai := true, isPt := false, bytes := compKyberE0 }     -- 5
  , { shapeTag := 7, ai := true, isPt := false, bytes := dhsBytes }        -- 6
  , { shapeTag := 8, ai := true, isPt := true, bytes := ptBytes }          -- 7
  , { shapeTag := 9, ai := true, isPt := false, bytes := cBBytes }         -- 8
  , { shapeTag := 10, ai := true, isPt := false, bytes := pk0Fast }        -- 9
  , { shapeTag := 11, ai := true, isPt := false, bytes := pk5Fast }        -- 10
  , { shapeTag := 12, ai := true, isPt := false, bytes := pk10Fast }       -- 11
  , { shapeTag := 13, ai := true, isPt := false, bytes := pkEkFast }       -- 12
  , { shapeTag := 14, ai := true, isPt := false, bytes := pkDhsFast }      -- 13
  , { shapeTag := 15, ai := true, isPt := false, bytes := compKyberCt0 }   -- 14
  , { shapeTag := 16, ai := true, isPt := false, bytes := compKyberSs0 }   -- 15
  , { shapeTag := 17, ai := true, isPt := false, bytes := dh1Fast }        -- 16
  , { shapeTag := 18, ai := true, isPt := false, bytes := dh2Fast }        -- 17
  , { shapeTag := 19, ai := true, isPt := false, bytes := dh3Fast }        -- 18
  , { shapeTag := 20, ai := true, isPt := false, bytes := dh4Fast }        -- 19
  , { shapeTag := 0, ai := false, isPt := false, bytes := ff32Bytes }      -- 20
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm3Fast }       -- 21
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm2Fast }       -- 22
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm1Fast }       -- 23
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikmFast }        -- 24
  , { shapeTag := 0, ai := false, isPt := false, bytes := zeroSaltBytes }  -- 25
  , { shapeTag := 21, ai := true, isPt := false, bytes := pqPrkFast }      -- 26
  , { shapeTag := 25, ai := true, isPt := false, bytes := chPrkFast }      -- 27
  , { shapeTag := 28, ai := true, isPt := false, bytes := cks1Fast }       -- 28
  , { shapeTag := 29, ai := true, isPt := false, bytes := seed0Fast }      -- 29
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] }       -- 30
  , { shapeTag := 0, ai := false, isPt := false, bytes := myIkFast }       -- 31
  , { shapeTag := 0, ai := false, isPt := false, bytes := peerIkFast }     -- 32
  , { shapeTag := 0, ai := false, isPt := false, bytes := sidFast }        -- 33
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrA2BBytes }   -- 34
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrIdx1Bytes }  -- 35
  , { shapeTag := 30, ai := true, isPt := false, bytes := encPrkFast }     -- 36
  , { shapeTag := 34, ai := true, isPt := false, bytes := encCipFast }     -- 37
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes } -- 38
  , { shapeTag := 0, ai := false, isPt := false, bytes := adTailFast }     -- 39
  , { shapeTag := 0, ai := false, isPt := false, bytes := adFast }         -- 40
  , { shapeTag := 35, ai := true, isPt := false, bytes := encHmacFast }    -- 41
  , { shapeTag := 36, ai := true, isPt := false, bytes := encMacFast }     -- 42
  , { shapeTag := 0, ai := false, isPt := false, bytes := encOutFast }     -- 43
  , { shapeTag := 37, ai := true, isPt := false, bytes := zPrkFast }       -- 44
  , { shapeTag := 41, ai := true, isPt := false, bytes := zHmacFast }      -- 45
  , { shapeTag := 42, ai := true, isPt := false, bytes := zMacFast }       -- 46
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x01#8] }       -- 47
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x02#8] }       -- 48
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x00#8] }       -- 49
  , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "alice" } -- 50
  , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "bob" }   -- 51
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0000 }   -- 52
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0001 }   -- 53
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes1000 }   -- 54
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0002 }   -- 55
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes2000 }   -- 56
  , { shapeTag := 0, ai := false, isPt := false, bytes := [] }             -- 57
  ]

/-- Right-associated tail candidate blocks so `List.mem_append_right` peels one block at a time. -/
@[expose] def tailDagCands38 : List CandEntry :=
  hkdf123CandsOf 22 23 24 pqxdhLabelBytes rk0Fast ck0Fast pqr0Fast ++
  (hkdf12CandsOf 26 27 whisperRatchetBytes stARkFast cks0Fast ++
  (hkdf123CandsOf 31 32 33 whisperMsgKeysBytes akCkFast akMkFast akIvFast ++
  (hkdf123CandsOf 38 39 40 whisperMsgKeysBytes zkCkFast zkMkFast zkIvFast ++
  (recvTailCands38 ++
  (concatPrefixCands (pqxdhSecretPrefixes "alice" false false) hbAliceId ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false false) hbBobId ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false true) hbSpk ++
   concatPrefixCands (pqxdhSecretPrefixes "bob" true false) fresh16_64)))))))

/-- Complete flat candidate memo pool for the 3-call PreKey DAG (`~160` entries, 0 tree
duplication). -/
@[expose] def allDagCands38 : List CandEntry :=
  coreSingleCands38 ++ tailDagCands38

/-- State-anchor suffix list for `[⟨"alice", stA⟩, ⟨"alice", encSt tr₂ stA cl⟩]`. -/
@[expose] def anchorSfxs38Of (ck0 : HwBytes) : List HwBytes :=
  [ ck0 ++ (u32Bytes0000 ++ [0x01#8, 0x00#8])
  , ck0 ++ (u32Bytes0001 ++ [0x01#8, 0x00#8])
  , ck0 ++ (u32Bytes1000 ++ [0x01#8, 0x00#8])
  , ck0 ++ (u32Bytes0002 ++ [0x01#8, 0x00#8])
  , ck0 ++ (u32Bytes2000 ++ [0x01#8, 0x00#8]) ]

@[expose] def anchorSfxs38 : List HwBytes :=
  anchorSfxs38Of ck0Fast

/-! ### Single-Pass Bottom-Up CPS Evaluators (`< 0.2s` in `decide +kernel`) -/

private theorem hkdfBlock2Fast_of_b1 (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock1Fast prk info ++ (info ++ [2#8])) = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq]

private theorem hkdfBlock3Fast_of_b2 (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock2Fast prk info ++ (info ++ [3#8])) = hkdfBlock3Fast prk info := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq]

@[expose] def buildSpqr0Fast : HwBytes :=
  forceListBV8 hbAliceId fun aId =>
  forceListBV8 hbBobId fun bId =>
  forceListBV8 hbSpk fun spk =>
  forceListBV8 b0Bytes fun b0 =>
  forceListBV8 (x25519PubBytesFast bId) fun pk5 =>
  forceListBV8 (x25519PubBytesFast spk) fun pk10 =>
  forceListBV8 (x25519DhBytesFast aId pk10) fun dh1 =>
  forceListBV8 (x25519DhBytesFast b0 pk5) fun dh2 =>
  forceListBV8 (x25519DhBytesFast b0 pk10) fun dh3 =>
  forceListBV8 (ff32Bytes ++ (dh1 ++ (dh2 ++ (dh3 ++ compKyberSs0)))) fun ikm =>
  forceListBV8 (hmacSha256Fast zeroSaltBytes ikm) fun pqPrk =>
  forceListBV8 (hkdfBlock1Fast pqPrk pqxdhLabelBytes) fun rk0 =>
  forceListBV8 (hmacSha256Fast pqPrk (rk0 ++ (pqxdhLabelBytes ++ [2#8]))) fun ck0 =>
  forceListBV8 (hmacSha256Fast pqPrk (ck0 ++ (pqxdhLabelBytes ++ [3#8]))) fun pqr0 =>
  spqrInitFast pqr0 spqrA2BBytes

theorem buildSpqr0Fast_eq : buildSpqr0Fast = spqr0Fast := by
  unfold buildSpqr0Fast spqr0Fast pqr0Fast pqPrkFast ikmFast ikm1Fast ikm2Fast
    ikm3Fast dh3Fast dh2Fast dh1Fast pk10Fast pk5Fast
  simp only [forceListBV8_eq, hkdfBlock2Fast_of_b1, hkdfBlock3Fast_of_b2]

@[expose] def buildDagAndAnchor38Fast : List CandEntry × List HwBytes :=
  forceListBV8 hbAliceId fun aId =>
  forceListBV8 hbBobId fun bId =>
  forceListBV8 hbSpk fun spk =>
  forceListBV8 fresh16_64 fun f16 =>
  forceListBV8 b0Bytes fun b0 =>
  forceListBV8 dhsBytes fun dhs =>
  forceListBV8 ptBytes fun pt =>
  forceListBV8 cBBytes fun cB =>
  forceListBV8 sentWireInnerBytes fun wire0 =>
  forceListBV8 (x25519PubBytesFast aId) fun pk0 =>
  forceListBV8 (x25519PubBytesFast bId) fun pk5 =>
  forceListBV8 (x25519PubBytesFast spk) fun pk10 =>
  forceListBV8 (x25519PubBytesFast b0) fun pkEk =>
  forceListBV8 (x25519PubBytesFast dhs) fun pkDhs =>
  forceListBV8 (x25519DhBytesFast aId pk10) fun dh1 =>
  forceListBV8 (x25519DhBytesFast b0 pk5) fun dh2 =>
  forceListBV8 (x25519DhBytesFast b0 pk10) fun dh3 =>
  forceListBV8 (x25519DhBytesFast dhs pk10) fun dh4 =>
  forceListBV8 (dh3 ++ compKyberSs0) fun ikm3 =>
  forceListBV8 (dh2 ++ ikm3) fun ikm2 =>
  forceListBV8 (dh1 ++ ikm2) fun ikm1 =>
  forceListBV8 (ff32Bytes ++ ikm1) fun ikm =>
  forceListBV8 (hmacSha256Fast zeroSaltBytes ikm) fun pqPrk =>
  forceListBV8 (hkdfBlock1Fast pqPrk pqxdhLabelBytes) fun rk0 =>
  forceListBV8 (hmacSha256Fast pqPrk (rk0 ++ (pqxdhLabelBytes ++ [2#8]))) fun ck0 =>
  forceListBV8 (hmacSha256Fast pqPrk (ck0 ++ (pqxdhLabelBytes ++ [3#8]))) fun pqr0 =>
  forceListBV8 (hmacSha256Fast rk0 dh4) fun chPrk =>
  forceListBV8 (hkdfBlock1Fast chPrk whisperRatchetBytes) fun stARk =>
  forceListBV8 (hmacSha256Fast chPrk (stARk ++ (whisperRatchetBytes ++ [2#8]))) fun cks0 =>
  forceListBV8 (hmacSha256Fast cks0 [0x02#8]) fun cks1 =>
  forceListBV8 (hmacSha256Fast cks0 [0x01#8]) fun seed0 =>
  forceListBV8 ([0x05#8] ++ pk0) fun myIk =>
  forceListBV8 ([0x05#8] ++ pk5) fun peerIk =>
  forceListBV8 (pkDhs ++ rk0) fun sid =>
  forceListBV8 (spqrKeyBytes (spqrChainKeyFast pqr0 spqrA2BBytes spqrIdx1Bytes)) fun encSalt =>
  forceListBV8 (hmacSha256Fast encSalt seed0) fun encPrk =>
  forceListBV8 (hkdfBlock1Fast encPrk whisperMsgKeysBytes) fun akCk =>
  forceListBV8 (hmacSha256Fast encPrk (akCk ++ (whisperMsgKeysBytes ++ [2#8]))) fun akMk =>
  forceListBV8 (hmacSha256Fast encPrk (akMk ++ (whisperMsgKeysBytes ++ [3#8]))) fun akIv =>
  forceListBV8 (aesCbcEncryptFast akCk akIv pt) fun encCip =>
  forceListBV8 (peerIk ++ wire0) fun adTail =>
  forceListBV8 (myIk ++ adTail) fun ad =>
  forceListBV8 (hmacSha256Fast akMk ad) fun encHmac =>
  forceListBV8 (encHmac.take 8) fun encMac =>
  forceListBV8 (wire0 ++ encMac) fun encOut =>
  forceListBV8 (hmacSha256Fast zeroSaltBytes seed0) fun zPrk =>
  forceListBV8 (hkdfBlock1Fast zPrk whisperMsgKeysBytes) fun zkCk =>
  forceListBV8 (hmacSha256Fast zPrk (zkCk ++ (whisperMsgKeysBytes ++ [2#8]))) fun zkMk =>
  forceListBV8 (hmacSha256Fast zPrk (zkMk ++ (whisperMsgKeysBytes ++ [3#8]))) fun zkIv =>
  forceListBV8 (hmacSha256Fast zkMk ad) fun zHmac =>
  forceListBV8 (zHmac.take 8) fun zMac =>
  let singles : List CandEntry :=
    [ { shapeTag := 1, ai := true, isPt := false, bytes := aId }
    , { shapeTag := 2, ai := true, isPt := false, bytes := bId }
    , { shapeTag := 3, ai := true, isPt := false, bytes := spk }
    , { shapeTag := 4, ai := true, isPt := false, bytes := f16 }
    , { shapeTag := 5, ai := true, isPt := false, bytes := b0 }
    , { shapeTag := 6, ai := true, isPt := false, bytes := compKyberE0 }
    , { shapeTag := 7, ai := true, isPt := false, bytes := dhs }
    , { shapeTag := 8, ai := true, isPt := true, bytes := pt }
    , { shapeTag := 9, ai := true, isPt := false, bytes := cB }
    , { shapeTag := 10, ai := true, isPt := false, bytes := pk0 }
    , { shapeTag := 11, ai := true, isPt := false, bytes := pk5 }
    , { shapeTag := 12, ai := true, isPt := false, bytes := pk10 }
    , { shapeTag := 13, ai := true, isPt := false, bytes := pkEk }
    , { shapeTag := 14, ai := true, isPt := false, bytes := pkDhs }
    , { shapeTag := 15, ai := true, isPt := false, bytes := compKyberCt0 }
    , { shapeTag := 16, ai := true, isPt := false, bytes := compKyberSs0 }
    , { shapeTag := 17, ai := true, isPt := false, bytes := dh1 }
    , { shapeTag := 18, ai := true, isPt := false, bytes := dh2 }
    , { shapeTag := 19, ai := true, isPt := false, bytes := dh3 }
    , { shapeTag := 20, ai := true, isPt := false, bytes := dh4 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ff32Bytes }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ikm3 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ikm2 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ikm1 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ikm }
    , { shapeTag := 0, ai := false, isPt := false, bytes := zeroSaltBytes }
    , { shapeTag := 21, ai := true, isPt := false, bytes := pqPrk }
    , { shapeTag := 25, ai := true, isPt := false, bytes := chPrk }
    , { shapeTag := 28, ai := true, isPt := false, bytes := cks1 }
    , { shapeTag := 29, ai := true, isPt := false, bytes := seed0 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] }
    , { shapeTag := 0, ai := false, isPt := false, bytes := myIk }
    , { shapeTag := 0, ai := false, isPt := false, bytes := peerIk }
    , { shapeTag := 0, ai := false, isPt := false, bytes := sid }
    , { shapeTag := 0, ai := false, isPt := false, bytes := spqrA2BBytes }
    , { shapeTag := 0, ai := false, isPt := false, bytes := spqrIdx1Bytes }
    , { shapeTag := 30, ai := true, isPt := false, bytes := encPrk }
    , { shapeTag := 34, ai := true, isPt := false, bytes := encCip }
    , { shapeTag := 0, ai := false, isPt := false, bytes := wire0 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := adTail }
    , { shapeTag := 0, ai := false, isPt := false, bytes := ad }
    , { shapeTag := 35, ai := true, isPt := false, bytes := encHmac }
    , { shapeTag := 36, ai := true, isPt := false, bytes := encMac }
    , { shapeTag := 0, ai := false, isPt := false, bytes := encOut }
    , { shapeTag := 37, ai := true, isPt := false, bytes := zPrk }
    , { shapeTag := 41, ai := true, isPt := false, bytes := zHmac }
    , { shapeTag := 42, ai := true, isPt := false, bytes := zMac }
    , { shapeTag := 0, ai := false, isPt := false, bytes := [0x01#8] }
    , { shapeTag := 0, ai := false, isPt := false, bytes := [0x02#8] }
    , { shapeTag := 0, ai := false, isPt := false, bytes := [0x00#8] }
    , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "alice" }
    , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "bob" }
    , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0000 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0001 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes1000 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0002 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes2000 }
    , { shapeTag := 0, ai := false, isPt := false, bytes := [] } ]
  let tails : List CandEntry :=
    hkdf123CandsOf 22 23 24 pqxdhLabelBytes rk0 ck0 pqr0 ++
    (hkdf12CandsOf 26 27 whisperRatchetBytes stARk cks0 ++
    (hkdf123CandsOf 31 32 33 whisperMsgKeysBytes akCk akMk akIv ++
    (hkdf123CandsOf 38 39 40 whisperMsgKeysBytes zkCk zkMk zkIv ++
    (recvTailCands38 ++
    (concatPrefixCands (pqxdhSecretPrefixes "alice" false false) aId ++
    (concatPrefixCands (pqxdhSecretPrefixes "bob" false false) bId ++
    (concatPrefixCands (pqxdhSecretPrefixes "bob" false true) spk ++
     concatPrefixCands (pqxdhSecretPrefixes "bob" true false) f16)))))))
  (singles ++ tails, anchorSfxs38Of ck0)

theorem buildDagAndAnchor38Fast_eq :
    buildDagAndAnchor38Fast = (allDagCands38, anchorSfxs38) := by
  unfold buildDagAndAnchor38Fast allDagCands38 coreSingleCands38 tailDagCands38 anchorSfxs38
    zMacFast zHmacFast zkIvFast zkMkFast zkCkFast zPrkFast
    encOutFast encMacFast encHmacFast adFast adTailFast encCipFast akIvFast akMkFast akCkFast
    encPrkFast encSaltFast sidFast peerIkFast myIkFast seed0Fast cks1Fast cks0Fast stARkFast
    chPrkFast pqr0Fast ck0Fast rk0Fast pqPrkFast ikmFast ikm1Fast ikm2Fast ikm3Fast
    dh4Fast dh3Fast dh2Fast dh1Fast pkDhsFast pkEkFast pk10Fast pk5Fast pk0Fast
  simp only [forceListBV8_eq, hkdfBlock2Fast_of_b1, hkdfBlock3Fast_of_b2]

/-- Single-pass `< 0.1s` boolean non-collision checker against `allDagCands38` plus bug-specific
`extraCs`. -/
@[expose] def noCandCollision38Bool (extraCs : List CandEntry) : Bool :=
  let p := buildDagAndAnchor38Fast
  noCandCollisionHsBool (p.1 ++ extraCs) p.1 p.2

theorem noCandCollision38Bool_eq (extraCs : List CandEntry) :
    noCandCollision38Bool extraCs =
      noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 :=
  @Eq.rec _ buildDagAndAnchor38Fast
    (fun p _ => noCandCollision38Bool extraCs = noCandCollisionHsBool (p.1 ++ extraCs) p.1 p.2)
    rfl (allDagCands38, anchorSfxs38) buildDagAndAnchor38Fast_eq

private theorem spqr0_short_coins_nil_fast :
    (forceListBV8 buildSpqr0Fast fun initSt =>
      (List.range 64).all fun n =>
        spqrSendFuelOk defaultKyberFuel initSt (cBBytes.take n) &&
        (spqrSendMsgFast defaultKyberFuel initSt (cBBytes.take n) == [])) = true := by
  decide +kernel

private theorem spqr0_short_coins_nil :
    ((List.range 64).all fun n =>
      spqrSendFuelOk defaultKyberFuel spqr0Fast (cBBytes.take n) &&
      (spqrSendMsgFast defaultKyberFuel spqr0Fast (cBBytes.take n) == [])) = true := by
  have h := spqr0_short_coins_nil_fast
  rwa [forceListBV8_eq, buildSpqr0Fast_eq] at h

private theorem spqr0_cB_fuelOk_fast :
    (forceListBV8 buildSpqr0Fast fun initSt =>
      spqrSendFuelOk defaultKyberFuel initSt cBBytes) = true := by
  decide +kernel

theorem spqr0_cB_fuelOk : spqrSendFuelOk defaultKyberFuel spqr0Fast cBBytes = true := by
  have h := spqr0_cB_fuelOk_fast
  rwa [forceListBV8_eq, buildSpqr0Fast_eq] at h

private theorem b0Bytes_length : b0Bytes.length = 32 := by decide +kernel
private theorem dhsBytes_length : dhsBytes.length = 32 := by decide +kernel
private theorem cBBytes_length : cBBytes.length = 64 := by decide +kernel

private theorem sentWire_pqRatchet_ne_nil :
    ∀ q₀, parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀ → q₀.inner.pqRatchet ≠ [] := by
  rw [CompRPlantWire.sentWireBytes_eq]
  decide +kernel

/-! ### Symbolic Term Table (`termOfTag38`, `shapeFn38`, `proxyRoots38`) -/

attribute [local irreducible] Symbolic.BugInjection.hexBytes

@[expose] def canonicalOut (tr₁ : ExecTrace) : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  CompPrefixInvAlice.iniAliceOut tr₁ (randTerm 0 32)
    (DY.DiffieHellman.dhPk (randTerm 5 32))
    (DY.DiffieHellman.dhPk (randTerm 10 32))
    (DY.PQKem.kemPk (randTerm 16 64)) none

@[expose] def canonicalStA (tr₁ : ExecTrace) : DY.Libsignal.TripleRatchet.TRState :=
  CompPrefixInvAlice.iniAliceStartState tr₁ "bob" (canonicalOut tr₁)

@[expose] def termOfTag38 (tr₁ tr₂ : ExecTrace) (cl : Nat) : Nat → DY.Bytes :=
  let r0 := randTerm 0 32
  let r5 := randTerm 5 32
  let r10 := randTerm 10 32
  let r16 := randTerm 16 64
  let rek := randTerm tr₁.length 32
  let re0 := randTerm (tr₁.length + 1) 32
  let rdhs := randTerm (tr₁.length + 2) 32
  let rpt := randTerm tr₂.length 32
  let rcoins := randTerm (tr₂.length + 1) cl
  let pk0 := DY.DiffieHellman.dhPk r0
  let pk5 := DY.DiffieHellman.dhPk r5
  let pk10 := DY.DiffieHellman.dhPk r10
  let pkek := DY.DiffieHellman.dhPk rek
  let pkdhs := DY.DiffieHellman.dhPk rdhs
  let kpk := DY.PQKem.kemPk r16
  let kct := (DY.PQKem.kemEncap kpk re0).1
  let kss := (DY.PQKem.kemEncap kpk re0).2
  let dh1 := DY.Libsignal.PQXDH.agree pk10 r0
  let dh2 := DY.Libsignal.PQXDH.agree pk5 rek
  let dh3 := DY.Libsignal.PQXDH.agree pk10 rek
  let dh4 := DY.Libsignal.PQXDH.agree pk10 rdhs
  let ikm := DY.Libsignal.PQXDH.pqxdhIkm dh1 dh2 dh3 none kss
  let pqPrk := DY.KdfExtract.kdfExtract DY.Libsignal.TripleRatchet.zeroSalt ikm
  let rk0 := DY.Libsignal.TripleRatchet.hkdfBlock1 pqPrk DY.Libsignal.PQXDH.pqxdhLabel
  let ck0 := DY.Libsignal.TripleRatchet.hkdfBlock2 pqPrk DY.Libsignal.PQXDH.pqxdhLabel
  let pqr0 := DY.Libsignal.TripleRatchet.hkdfBlock3 pqPrk DY.Libsignal.PQXDH.pqxdhLabel
  let chPrk := DY.KdfExtract.kdfExtract rk0 dh4
  let stARk := DY.Libsignal.TripleRatchet.hkdfBlock1 chPrk
    (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
  let cks0 := DY.Libsignal.TripleRatchet.hkdfBlock2 chPrk
    (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
  let cks1 := (DY.Libsignal.TripleRatchet.kdfCk cks0).1
  let seed0 := (DY.Libsignal.TripleRatchet.kdfCk cks0).2
  let stA := canonicalStA tr₁
  let encSalt0 := DY.Spqr.spqrChainKey pqr0 DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)
  let encPrk0 := DY.KdfExtract.kdfExtract encSalt0 seed0
  let wmkInfo := DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys"
  let akCk := DY.Libsignal.TripleRatchet.hkdfBlock1 encPrk0 wmkInfo
  let akMk := DY.Libsignal.TripleRatchet.hkdfBlock2 encPrk0 wmkInfo
  let akIv := DY.Libsignal.TripleRatchet.hkdfBlock3 encPrk0 wmkInfo
  let encCip0 := DY.SymEnc.symEnc akCk akIv rpt
  let encWire0 := CompPrefixInvEnc.encWire tr₂ stA cl (tr₂.length + 2)
  let encHmac0 := DY.KdfExtract.kdfExtract akMk
    (DY.Concat.concat stA.myIk (DY.Concat.concat stA.peerIk encWire0))
  let encMac0 := DY.Trunc.trunc8 encHmac0
  let zPrk0 := DY.KdfExtract.kdfExtract DY.Spqr.zeroKey seed0
  let zkCk := DY.Libsignal.TripleRatchet.hkdfBlock1 zPrk0 wmkInfo
  let zkMk := DY.Libsignal.TripleRatchet.hkdfBlock2 zPrk0 wmkInfo
  let zkIv := DY.Libsignal.TripleRatchet.hkdfBlock3 zPrk0 wmkInfo
  let zHmac0 := DY.KdfExtract.kdfExtract zkMk
    (DY.Concat.concat stA.myIk (DY.Concat.concat stA.peerIk encWire0))
  let zMac0 := DY.Trunc.trunc8 zHmac0
  fun
  | 1 => r0 | 2 => r5 | 3 => r10 | 4 => r16
  | 5 => rek | 6 => re0 | 7 => rdhs | 8 => rpt | 9 => rcoins
  | 10 => pk0 | 11 => pk5 | 12 => pk10 | 13 => pkek | 14 => pkdhs
  | 15 => kct | 16 => kss
  | 17 => dh1 | 18 => dh2 | 19 => dh3 | 20 => dh4
  | 21 => pqPrk | 22 => rk0 | 23 => ck0 | 24 => pqr0
  | 25 => chPrk | 26 => stARk | 27 => cks0 | 28 => cks1 | 29 => seed0
  | 30 => encPrk0 | 31 => akCk | 32 => akMk | 33 => akIv
  | 34 => encCip0 | 35 => encHmac0 | 36 => encMac0
  | 37 => zPrk0 | 38 => zkCk | 39 => zkMk | 40 => zkIv | 41 => zHmac0 | 42 => zMac0
  | _ => randTerm 0 0

@[expose] def shapeFn38 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ : ExecTrace) (cl : Nat) (tag : Nat) : DY.Bytes :=
  (gamma' interp S g (termOfTag38 tr₁ tr₂ cl tag)).shape

@[expose] def recvChain1 (tr₁ : ExecTrace) : DY.Libsignal.TripleRatchet.RecvChain :=
  { ratchetKey := DY.DiffieHellman.dhPk (randTerm 10 32)
    chainKey := (canonicalOut tr₁).keys.ck
    index := 0
    rIdx := 1 }

@[expose] def proxyRoots38 (tr₁ tr₂ : ExecTrace) (cl : Nat) : List DY.Bytes :=
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let boolT := (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true
  let boolF := (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false
  let u32_0 := (Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize 0
  let u32_1 := (Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize 1
  [ o.ek, o.ct, CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2) ] ++
  boolT ++ boolF ++
  [ DY.Literal.literalToBytes "alice".toUTF8,
    DY.Literal.literalToBytes "bob".toUTF8 ] ++
  u32_0 ++ u32_1 ++
  [ Comparse.BytesLike.empty,
    stA.myIk, stA.peerIk, stA.rk, stA.dhs, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
    stA.sid, stA.spqr, (CompPrefixInvEnc.encSt tr₂ stA cl).spqr,
    DY.DiffieHellman.dhPk (randTerm 10 32), o.keys.ck, recvTailTerm (recvChain1 tr₁),
    (DY.Comparse.serialize
      (⟨"alice", { kind := .identity, sk := randTerm 0 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)),
    (DY.Comparse.serialize
      (⟨"bob", { kind := .identity, sk := randTerm 5 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)),
    (DY.Comparse.serialize
      (⟨"bob", { kind := .signedPrekey, sk := randTerm 10 32 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)),
    (DY.Comparse.serialize
      (⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)),
    randTerm tr₂.length 32 ]

/-! ## 4. Flat-DAG `InDag` Proofs for `inDag_core38`, `proxyRoots38`, and `bobTerms` -/

private theorem shape_randTerm_nz (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {ts sz : Nat} (hsz : sz ≠ 0) :
    (gamma' interp S g (randTerm ts sz)).shape = randTerm ts sz := by
  rw [gamma'_randTerm_nz interp S g hsz]; rfl

private theorem mem_of_idx : ∀ {α : Type} {xs : List α} (i : Nat) {x : α},
    xs[i]? = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by injection h with h'; subst h'; exact List.mem_cons_self
  | _, _ :: _, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_idx i h)

private theorem mem_allDag_single (i : Nat) {c : CandEntry}
    (h : coreSingleCands38[i]? = some c) : c ∈ allDagCands38 :=
  List.mem_append_left _ (mem_of_idx i h)

private theorem forall2_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], _, _, _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons h h₁, h₂ => .cons h (forall2_append h₁ h₂)

/-- Bundle of concrete byte-value pins on the 2-call `split38` prefix under `RealPrimsMatch` and
`RealSpqrSemantics`. -/
structure RealCoins38 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ : ExecTrace) (cl : Nat) : Prop where
  hcl : cl ≠ 0
  h0 : gamma interp S g (randTerm 0 32) = hbAliceId
  h5 : gamma interp S g (randTerm 5 32) = hbBobId
  h10 : gamma interp S g (randTerm 10 32) = hbSpk
  h16 : gamma interp S g (randTerm 16 64) = fresh16_64
  hek : gamma interp S g (randTerm tr₁.length 32) = b0Bytes
  he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0
  hdhs : gamma interp S g (randTerm (tr₁.length + 2) 32) = dhsBytes
  hpt : gamma interp S g (randTerm tr₂.length 32) = ptBytes
  hcoins : gamma interp S g (randTerm (tr₂.length + 1) cl) = cBBytes
  hkpk : gamma interp S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk
  hencWire : gamma interp S g
    (CompPrefixInvEnc.encWire tr₂ (canonicalStA tr₁) cl (tr₂.length + 2)) = sentWireInnerBytes

private theorem inDag_hkdf123 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 tag3 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 t3 : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (ht3 : hkdfBlock3Fast prkBs infoBs = t3)
    (hsh1 : tag1 ≠ 0 →
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape =
        shapeFn tag1)
    (hsh2 : tag2 ≠ 0 →
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape =
        shapeFn tag2)
    (hsh3 : tag3 ≠ 0 →
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock3 tprk (DY.Literal.literalToBytes infoB))).shape =
        shapeFn tag3)
    (hsub : hkdf123CandsOf tag1 tag2 tag3 infoBs t1 t2 t3 ⊆ cs) :
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 ∧
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock3 tprk (DY.Literal.literalToBytes infoB)) t3 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (DY.Libsignal.TripleRatchet.litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (DY.Libsignal.TripleRatchet.litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 2 rfl))
  have dB3 : InDag interp S g pts shapeFn cs (DY.Libsignal.TripleRatchet.litByte 3) [0x03#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 3 rfl))
  have dC1 := inDag_concat dInfo dB1 rfl (hsub (mem_of_idx 4 rfl))
  have dT1 : InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 :=
    inDag_kdf hReal hprk dC1 ht1 hsh1 (hsub (mem_of_idx 9 rfl))
  have dC2a := inDag_concat dInfo dB2 rfl (hsub (mem_of_idx 5 rfl))
  have dC2 := inDag_concat dT1 dC2a rfl (hsub (mem_of_idx 6 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1, hkdfBlock2Fast_of_b1, ht2]
  have dT2 : InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 :=
    inDag_kdf hReal hprk dC2 hb2 hsh2 (hsub (mem_of_idx 10 rfl))
  have dC3a := inDag_concat dInfo dB3 rfl (hsub (mem_of_idx 7 rfl))
  have dC3 := inDag_concat dT2 dC3a rfl (hsub (mem_of_idx 8 rfl))
  have hb3 : hmacSha256Fast prkBs (t2 ++ (infoBs ++ [0x03#8])) = t3 := by
    rw [← ht2, hkdfBlock3Fast_of_b2, ht3]
  have dT3 : InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock3 tprk (DY.Literal.literalToBytes infoB)) t3 :=
    inDag_kdf hReal hprk dC3 hb3 hsh3 (hsub (mem_of_idx 11 rfl))
  exact ⟨dT1, dT2, dT3⟩

private theorem inDag_hkdf12 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (hsh1 : tag1 ≠ 0 →
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape =
        shapeFn tag1)
    (hsh2 : tag2 ≠ 0 →
      (gamma' interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape =
        shapeFn tag2)
    (hsub : hkdf12CandsOf tag1 tag2 infoBs t1 t2 ⊆ cs) :
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (DY.Libsignal.TripleRatchet.litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (DY.Libsignal.TripleRatchet.litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx 2 rfl))
  have dC1 := inDag_concat dInfo dB1 rfl (hsub (mem_of_idx 3 rfl))
  have dT1 : InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 :=
    inDag_kdf hReal hprk dC1 ht1 hsh1 (hsub (mem_of_idx 6 rfl))
  have dC2a := inDag_concat dInfo dB2 rfl (hsub (mem_of_idx 4 rfl))
  have dC2 := inDag_concat dT1 dC2a rfl (hsub (mem_of_idx 5 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1, hkdfBlock2Fast_of_b1, ht2]
  have dT2 : InDag interp S g pts shapeFn cs
      (DY.Libsignal.TripleRatchet.hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 :=
    inDag_kdf hReal hprk dC2 hb2 hsh2 (hsub (mem_of_idx 7 rfl))
  exact ⟨dT1, dT2⟩

private def LitTermBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pb : HwBytes) (p : DY.Bytes) : Prop :=
  gamma' interp S g p = node pb p p [] ∧ assumedInjective p = false

private theorem litTermBytes_litBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {b : ByteArray} {bs : HwBytes} (h : ofByteArray b = bs) :
    LitTermBytes interp S g bs (DY.Literal.literalToBytes b) :=
  ⟨by rw [gamma'_literalToBytes, h], assumedInjective_lit b⟩

private theorem inDag_concatPrefix {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry} :
    ∀ {pbs : List HwBytes} {ps : List DY.Bytes} {s : DY.Bytes} {bsS : HwBytes},
      List.Forall₂ (LitTermBytes interp S g) pbs ps →
      InDag interp S g pts shapeFn cs s bsS →
      concatPrefixCands pbs bsS ⊆ cs →
      InDag interp S g pts shapeFn cs (Comparse.concatPrefixes ps s) (concatPrefixBytes pbs bsS)
  | [], _, _, _, .nil, hs, _ => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
    exact hs
  | pb :: pbs, p :: ps, s, bsS, .cons hp hrest, hs, hsub => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    have htail := inDag_concatPrefix hrest hs (fun c hc =>
      hsub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
    have dp : InDag interp S g pts shapeFn cs p pb := by
      refine ⟨by unfold gamma; rw [hp.1]; rfl, ?_⟩
      rw [hp.1]
      simp only [node, List.flatMap_nil]
      refine listCovers_mem_cons (hsub List.mem_cons_self)
        ⟨rfl, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
        (listCovers_nil _ _ _)
      rw [hp.2]; intro h; cases h
    exact inDag_concat dp htail rfl (hsub (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem bool_ser_true :
    (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true =
      [DY.Literal.literalToBytes ⟨#[1]⟩] := by
  obtain ⟨ba, _, rfl, heq⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head true
  exact heq

private theorem bool_ser_false :
    (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false =
      [DY.Literal.literalToBytes ⟨#[0]⟩] := by
  obtain ⟨ba, _, rfl, heq⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head false
  exact heq

private theorem litForall2_bool_true (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    List.Forall₂ (LitTermBytes interp S g) [[0x01#8]]
      ((Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true) := by
  rw [bool_ser_true]
  exact List.Forall₂.cons (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide)) .nil

private theorem litForall2_bool_false (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    List.Forall₂ (LitTermBytes interp S g) [[0x00#8]]
      ((Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false) := by
  rw [bool_ser_false]
  exact List.Forall₂.cons (litTermBytes_litBytes interp S g (b := ⟨#[0]⟩) (bs := [0x00#8]) (by decide)) .nil

private theorem litForall2_slowNat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    ∀ n : Nat,
      List.Forall₂ (LitTermBytes interp S g) (slowNatPrefixes n)
        ((Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n)
  | 0 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero]
    exact litForall2_bool_false interp S g
  | n + 1 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ,
        bool_ser_true]
    exact List.Forall₂.cons
      (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide))
      (litForall2_slowNat interp S g n)

private theorem inDag_pqxdhSecret {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    (part : String) (kind : DY.Libsignal.PQXDH.KeyKind)
    {sk : DY.Bytes} {bsSk : HwBytes}
    (hsk : InDag interp S g pts shapeFn cs sk bsSk)
    (hsub : concatPrefixCands (pqxdhSecretPrefixes part kind.toBits.1 kind.toBits.2) bsSk ⊆ cs) :
    InDag interp S g pts shapeFn cs
      (DY.Comparse.serialize
        (⟨part, { kind := kind, sk := sk }⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState))
      (concatPrefixBytes (pqxdhSecretPrefixes part kind.toBits.1 kind.toBits.2) bsSk) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
  dsimp only [pqxdhSecretPrefixes]
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq,
      List.append_assoc]
  refine inDag_concatPrefix ?_ hsk hsub
  refine forall2_append (litForall2_slowNat interp S g part.utf8ByteSize) ?_
  refine List.Forall₂.cons
    (litTermBytes_litBytes interp S g (b := part.toUTF8) (bs := utf8HwBytes part)
      (ofByteArray_toUTF8_eq part)) ?_
  cases kind.toBits.1 <;> cases kind.toBits.2 <;>
    simp only [List.nil_append, List.cons_append, ↓reduceIte, bool_ser_false, bool_ser_true]
  · exact .cons (litTermBytes_litBytes interp S g (b := ⟨#[0]⟩) (bs := [0x00#8]) (by decide))
      (.cons (litTermBytes_litBytes interp S g (b := ⟨#[0]⟩) (bs := [0x00#8]) (by decide)) .nil)
  · exact .cons (litTermBytes_litBytes interp S g (b := ⟨#[0]⟩) (bs := [0x00#8]) (by decide))
      (.cons (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide)) .nil)
  · exact .cons (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide))
      (.cons (litTermBytes_litBytes interp S g (b := ⟨#[0]⟩) (bs := [0x00#8]) (by decide)) .nil)
  · exact .cons (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide))
      (.cons (litTermBytes_litBytes interp S g (b := ⟨#[1]⟩) (bs := [0x01#8]) (by decide)) .nil)

section Dag38
variable {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
  {tr₁ tr₂ : ExecTrace} {cl : Nat} {newPts : List DY.Bytes}

theorem inDag_core38 (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hpins : RealCoins38 interp S g tr₁ tr₂ cl) :
    let pts := [randTerm tr₂.length 32] ++ newPts
    let sf := shapeFn38 interp S g tr₁ tr₂ cl
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    let seed := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
    let encSalt := DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
      (DY.Spqr.spqrIdx 1)
    let akeys := CompRNoBSC.encMsgKeys tr₂ stA cl pq
    let zkeys := DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed
    InDag interp S g pts sf allDagCands38 (randTerm 0 32) hbAliceId ∧
    InDag interp S g pts sf allDagCands38 (randTerm 5 32) hbBobId ∧
    InDag interp S g pts sf allDagCands38 (randTerm 10 32) hbSpk ∧
    InDag interp S g pts sf allDagCands38 (randTerm 16 64) fresh16_64 ∧
    InDag interp S g pts sf allDagCands38 (randTerm tr₁.length 32) b0Bytes ∧
    InDag interp S g pts sf allDagCands38 (randTerm (tr₁.length + 1) 32) compKyberE0 ∧
    InDag interp S g pts sf allDagCands38 (randTerm (tr₁.length + 2) 32) dhsBytes ∧
    InDag interp S g pts sf allDagCands38 (randTerm tr₂.length 32) ptBytes ∧
    InDag interp S g pts sf allDagCands38 (randTerm (tr₂.length + 1) cl) cBBytes ∧
    InDag interp S g pts sf allDagCands38 (DY.DiffieHellman.dhPk (randTerm 10 32)) pk10Fast ∧
    InDag interp S g pts sf allDagCands38 o.ek pkEkFast ∧
    InDag interp S g pts sf allDagCands38 (DY.DiffieHellman.dhPk stA.dhs) pkDhsFast ∧
    InDag interp S g pts sf allDagCands38 o.ct compKyberCt0 ∧
    InDag interp S g pts sf allDagCands38 o.keys.rk rk0Fast ∧
    InDag interp S g pts sf allDagCands38 o.keys.ck ck0Fast ∧
    InDag interp S g pts sf allDagCands38 o.keys.pqr pqr0Fast ∧
    InDag interp S g pts sf allDagCands38 stA.myIk myIkFast ∧
    InDag interp S g pts sf allDagCands38 stA.peerIk peerIkFast ∧
    InDag interp S g pts sf allDagCands38 stA.rk stARkFast ∧
    InDag interp S g pts sf allDagCands38 stA.cks cks0Fast ∧
    InDag interp S g pts sf allDagCands38 (CompPrefixInvEnc.encSt tr₂ stA cl).cks cks1Fast ∧
    InDag interp S g pts sf allDagCands38 seed seed0Fast ∧
    InDag interp S g pts sf allDagCands38 stA.sid sidFast ∧
    InDag interp S g pts sf allDagCands38 stA.spqr spqr0Fast ∧
    ListCovers pts sf allDagCands38 (gamma' interp S g (CompPrefixInvEnc.encSt tr₂ stA cl).spqr).memo ∧
    ListCovers pts sf allDagCands38 (gamma' interp S g (CompRNoBSC.encPqMsg tr₂ stA cl)).memo ∧
    InDag interp S g pts sf allDagCands38 encSalt encSaltFast ∧
    InDag interp S g pts sf allDagCands38 akeys.cipherKey akCkFast ∧
    InDag interp S g pts sf allDagCands38 akeys.macKey akMkFast ∧
    InDag interp S g pts sf allDagCands38 akeys.iv akIvFast ∧
    InDag interp S g pts sf allDagCands38 (CompPrefixInvEnc.encWire tr₂ stA cl pq) sentWireInnerBytes ∧
    InDag interp S g pts sf allDagCands38 (CompPrefixInvEnc.encMac tr₂ stA cl pq) encMacFast ∧
    InDag interp S g pts sf allDagCands38 (CompPrefixInvEnc.encOut tr₂ stA cl pq) encOutFast ∧
    InDag interp S g pts sf allDagCands38 zkeys.cipherKey zkCkFast ∧
    InDag interp S g pts sf allDagCands38 zkeys.macKey zkMkFast ∧
    InDag interp S g pts sf allDagCands38 zkeys.iv zkIvFast ∧
    InDag interp S g pts sf allDagCands38
      (DY.Libsignal.TripleRatchet.computeMac zkeys.macKey stA.myIk stA.peerIk
        (CompPrefixInvEnc.encWire tr₂ stA cl pq)) zMacFast := by
  intro pts sf o stA pq seed encSalt akeys zkeys
  have dR0 : InDag interp S g pts sf allDagCands38 (randTerm 0 32) hbAliceId :=
    inDag_rand (by decide) hpins.h0
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 0 rfl)
  have dR5 : InDag interp S g pts sf allDagCands38 (randTerm 5 32) hbBobId :=
    inDag_rand (by decide) hpins.h5
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 1 rfl)
  have dR10 : InDag interp S g pts sf allDagCands38 (randTerm 10 32) hbSpk :=
    inDag_rand (by decide) hpins.h10
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 2 rfl)
  have dR16 : InDag interp S g pts sf allDagCands38 (randTerm 16 64) fresh16_64 :=
    inDag_rand (by decide) hpins.h16
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 3 rfl)
  have dREk : InDag interp S g pts sf allDagCands38 (randTerm tr₁.length 32) b0Bytes :=
    inDag_rand (by decide) hpins.hek
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 4 rfl)
  have dRE0 : InDag interp S g pts sf allDagCands38 (randTerm (tr₁.length + 1) 32) compKyberE0 :=
    inDag_rand (by decide) hpins.he0
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 5 rfl)
  have dRDhs : InDag interp S g pts sf allDagCands38 (randTerm (tr₁.length + 2) 32) dhsBytes :=
    inDag_rand (by decide) hpins.hdhs
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 6 rfl)
  have dRPt : InDag interp S g pts sf allDagCands38 (randTerm tr₂.length 32) ptBytes :=
    inDag_rand (by decide) hpins.hpt
      (fun _ => (shape_randTerm_nz interp S g (by decide)).symm)
      (fun _ => List.mem_append_left _ List.mem_cons_self) (mem_allDag_single 7 rfl)
  have dRCoins : InDag interp S g pts sf allDagCands38 (randTerm (tr₂.length + 1) cl) cBBytes :=
    inDag_rand hpins.hcl hpins.hcoins
      (fun _ => (shape_randTerm_nz interp S g hpins.hcl).symm)
      (fun h => Bool.noConfusion h) (mem_allDag_single 8 rfl)
  have hbAlice_len : hbAliceId.length = 32 := by decide
  have hbBob_len : hbBobId.length = 32 := by decide
  have hbSpk_len : hbSpk.length = 32 := by decide
  have dPk0 := inDag_dhPk hReal dR0 hbAlice_len rfl (fun _ => rfl) (mem_allDag_single 9 rfl)
  have dPk5 := inDag_dhPk hReal dR5 hbBob_len rfl (fun _ => rfl) (mem_allDag_single 10 rfl)
  have dPk10 := inDag_dhPk hReal dR10 hbSpk_len rfl (fun _ => rfl) (mem_allDag_single 11 rfl)
  have dPkEk : InDag interp S g pts sf allDagCands38 o.ek pkEkFast :=
    inDag_dhPk hReal dREk b0Bytes_length rfl (fun _ => rfl) (mem_allDag_single 12 rfl)
  have dPkDhs : InDag interp S g pts sf allDagCands38 (DY.DiffieHellman.dhPk stA.dhs) pkDhsFast :=
    inDag_dhPk hReal dRDhs dhsBytes_length rfl (fun _ => rfl) (mem_allDag_single 13 rfl)
  have hcovKpk : ListCovers pts sf allDagCands38
      (gamma' interp S g (DY.PQKem.kemPk (randTerm 16 64))).memo := by
    rw [gamma'_kemPk]; simpa [opaqueNode] using dR16.2
  have hoct_eq : o.ct =
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).1 := rfl
  have dKct : InDag interp S g pts sf allDagCands38 o.ct compKyberCt0 := by
    have hk1 := gamma'_kemEncap_row0_fst hReal hpins.hkpk hpins.he0
    have hsh15 : (gamma' interp S g o.ct).shape = sf 15 := rfl
    rw [hoct_eq] at hsh15 ⊢
    refine ⟨by unfold gamma; rw [hk1]; rfl, ?_⟩
    rw [hk1] at hsh15 ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mem_cons (mem_allDag_single 14 rfl)
      ⟨rfl, fun _ => rfl, fun _ => hsh15, fun h => Bool.noConfusion h⟩
      (listCovers_union hcovKpk dRE0.2)
  have dKss : InDag interp S g pts sf allDagCands38
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2
      compKyberSs0 := by
    have hk2 := gamma'_kemEncap_row0_snd hReal hpins.hkpk hpins.he0
    have hsh16 : (gamma' interp S g
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
          (randTerm (tr₁.length + 1) 32)).2).shape = sf 16 := rfl
    refine ⟨by unfold gamma; rw [hk2]; rfl, ?_⟩
    rw [hk2] at hsh16 ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mem_cons (mem_allDag_single 15 rfl)
      ⟨rfl, fun _ => rfl, fun _ => hsh16, fun h => Bool.noConfusion h⟩
      (listCovers_union hcovKpk dRE0.2)
  have dDh1 := inDag_agreeDhPk hc hReal dR0 dR10 hbAlice_len hbSpk_len rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (mem_allDag_single 16 rfl) (mem_allDag_single 9 rfl) (mem_allDag_single 11 rfl)
  have dDh2 := inDag_agreeDhPk hc hReal dREk dR5 b0Bytes_length hbBob_len rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (mem_allDag_single 17 rfl) (mem_allDag_single 12 rfl) (mem_allDag_single 10 rfl)
  have dDh3 := inDag_agreeDhPk hc hReal dREk dR10 b0Bytes_length hbSpk_len rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (mem_allDag_single 18 rfl) (mem_allDag_single 12 rfl) (mem_allDag_single 11 rfl)
  have dDh4 := inDag_agreeDhPk hc hReal dRDhs dR10 dhsBytes_length hbSpk_len rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (mem_allDag_single 19 rfl) (mem_allDag_single 13 rfl) (mem_allDag_single 11 rfl)
  have dFF : InDag interp S g pts sf allDagCands38 DY.Libsignal.PQXDH.discontinuity ff32Bytes :=
    inDag_litBytes (by decide) (mem_allDag_single 20 rfl)
  have dIkm3 := inDag_concat dDh3 dKss rfl (mem_allDag_single 21 rfl)
  have dIkm2 := inDag_concat dDh2 dIkm3 rfl (mem_allDag_single 22 rfl)
  have dIkm1 := inDag_concat dDh1 dIkm2 rfl (mem_allDag_single 23 rfl)
  have dIkm := inDag_concat dFF dIkm1 rfl (mem_allDag_single 24 rfl)
  have dZSalt : InDag interp S g pts sf allDagCands38 DY.Libsignal.TripleRatchet.zeroSalt
      zeroSaltBytes :=
    inDag_litBytes (by decide) (mem_allDag_single 25 rfl)
  have dPqPrk := inDag_kdf hReal dZSalt dIkm rfl (fun _ => rfl) (mem_allDag_single 26 rfl)
  have hsubPq : hkdf123CandsOf 22 23 24 pqxdhLabelBytes rk0Fast ck0Fast pqr0Fast ⊆
      allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_left _ hc)
  obtain ⟨dRk0', dCk0', dPqr0'⟩ := inDag_hkdf123 hReal dPqPrk (ofByteArray_toUTF8_eq _)
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubPq
  have dRk0 : InDag interp S g pts sf allDagCands38 o.keys.rk rk0Fast := dRk0'
  have dCk0 : InDag interp S g pts sf allDagCands38 o.keys.ck ck0Fast := dCk0'
  have dPqr0 : InDag interp S g pts sf allDagCands38 o.keys.pqr pqr0Fast := dPqr0'
  have dChPrk := inDag_kdf hReal dRk0' dDh4 rfl (fun _ => rfl) (mem_allDag_single 27 rfl)
  have hsubCh : hkdf12CandsOf 26 27 whisperRatchetBytes stARkFast cks0Fast ⊆
      allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))
  obtain ⟨dStARk', dCks0'⟩ := inDag_hkdf12 hReal dChPrk (ofByteArray_toUTF8_eq _)
    rfl rfl (fun _ => rfl) (fun _ => rfl) hsubCh
  have dStARk : InDag interp S g pts sf allDagCands38 stA.rk stARkFast := dStARk'
  have dCks0 : InDag interp S g pts sf allDagCands38 stA.cks cks0Fast := dCks0'
  have dB1 : InDag interp S g pts sf allDagCands38 (DY.Libsignal.TripleRatchet.litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (mem_allDag_single 47 rfl)
  have dB2 : InDag interp S g pts sf allDagCands38 (DY.Libsignal.TripleRatchet.litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (mem_allDag_single 48 rfl)
  have dCks1 : InDag interp S g pts sf allDagCands38
      (CompPrefixInvEnc.encSt tr₂ stA cl).cks cks1Fast :=
    inDag_kdf hReal dCks0' dB2 rfl (fun _ => rfl) (mem_allDag_single 28 rfl)
  have dSeed0 : InDag interp S g pts sf allDagCands38 seed seed0Fast :=
    inDag_kdf hReal dCks0' dB1 rfl (fun _ => rfl) (mem_allDag_single 29 rfl)
  have dB5 : InDag interp S g pts sf allDagCands38 (DY.Libsignal.TripleRatchet.litByte 5) [0x05#8] :=
    inDag_litBytes (by decide) (mem_allDag_single 30 rfl)
  have dMyIk : InDag interp S g pts sf allDagCands38 stA.myIk myIkFast :=
    inDag_concat dB5 dPk0 rfl (mem_allDag_single 31 rfl)
  have dPeerIk : InDag interp S g pts sf allDagCands38 stA.peerIk peerIkFast :=
    inDag_concat dB5 dPk5 rfl (mem_allDag_single 32 rfl)
  have dSid : InDag interp S g pts sf allDagCands38 stA.sid sidFast :=
    inDag_concat dPkDhs dRk0 rfl (mem_allDag_single 33 rfl)
  have dA2B : InDag interp S g pts sf allDagCands38 DY.Libsignal.TripleRatchet.spqrA2B
      spqrA2BBytes :=
    inDag_litBytes (by decide) (mem_allDag_single 34 rfl)
  have dIdx1 : InDag interp S g pts sf allDagCands38 (DY.Spqr.spqrIdx 1) spqrIdx1Bytes :=
    inDag_litBytes (by decide) (mem_allDag_single 35 rfl)
  have dSpqr0 : InDag interp S g pts sf allDagCands38 stA.spqr spqr0Fast := by
    have hsi := gamma'_spqrInit_real interp g hSpqr o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
    refine ⟨by unfold gamma; dsimp only [stA, canonicalStA, CompPrefixInvAlice.iniAliceStartState]
               rw [hsi]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, dPqr0.1, dA2B.1]; rfl, ?_⟩
    dsimp only [stA, canonicalStA, CompPrefixInvAlice.iniAliceStartState]
    rw [hsi]
    simpa [opaqueNode] using listCovers_union dPqr0.2 dA2B.2
  have hfuel_spqr : spqrSendFuelOk defaultKyberFuel (gamma interp S g stA.spqr)
      (gamma interp S g (randTerm (tr₂.length + 1) cl)) = true := by
    rw [dSpqr0.1, dRCoins.1]; exact spqr0_cB_fuelOk
  have hcovSpqr1 : ListCovers pts sf allDagCands38
      (gamma' interp S g (CompPrefixInvEnc.encSt tr₂ stA cl).spqr).memo := by
    dsimp only [CompPrefixInvEnc.encSt, DY.Spqr.spqrSend]
    rw [gamma'_spqrSendState_real interp g hSpqr hfuel_spqr]
    simpa [opaqueNode] using listCovers_union dSpqr0.2 dRCoins.2
  have hcovPqMsg0 : ListCovers pts sf allDagCands38
      (gamma' interp S g (CompRNoBSC.encPqMsg tr₂ stA cl)).memo := by
    dsimp only [CompRNoBSC.encPqMsg, DY.Spqr.spqrSend]
    rw [gamma'_spqrSendMsg_real interp g hSpqr hfuel_spqr]
    simpa [opaqueNode] using listCovers_union dSpqr0.2 dRCoins.2
  have dPqMsg0 : InDag interp S g pts sf allDagCands38 (CompRNoBSC.encPqMsg tr₂ stA cl)
      (gamma interp S g (CompRNoBSC.encPqMsg tr₂ stA cl)) :=
    ⟨rfl, hcovPqMsg0⟩
  have dEncSalt : InDag interp S g pts sf allDagCands38 encSalt encSaltFast := by
    have hsc := gamma'_spqrChainKey_real interp g hSpqr o.keys.pqr
      DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)
    refine ⟨by unfold gamma; rw [hsc]; dsimp only [spqrKeyNode, opaqueNode]
               rw [← gamma, ← gamma, ← gamma, dPqr0.1, dA2B.1, dIdx1.1]; rfl, ?_⟩
    rw [hsc]
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_union dPqr0.2 (listCovers_union dA2B.2 dIdx1.2)
  have dEncPrk := inDag_kdf hReal dEncSalt dSeed0 rfl (fun _ => rfl) (mem_allDag_single 36 rfl)
  have hsubAk : hkdf123CandsOf 31 32 33 whisperMsgKeysBytes akCkFast akMkFast akIvFast ⊆
      allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hc)))
  obtain ⟨dAkCk0, dAkMk0, dAkIv0⟩ := inDag_hkdf123 hReal dEncPrk (ofByteArray_toUTF8_eq _)
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubAk
  have hsalt_eq : CompPrefixInvEnc.encSalt tr₂ stA cl pq = encSalt :=
    CompRNoBSC.encSalt_iniAliceStartState_eq_spqrChainKey tr₁ tr₂ "bob" o cl
  have dAkCk : InDag interp S g pts sf allDagCands38 akeys.cipherKey akCkFast := by
    dsimp only [akeys, CompRNoBSC.encMsgKeys, DY.Libsignal.TripleRatchet.trMsgKeys]
    rwa [hsalt_eq]
  have dAkMk : InDag interp S g pts sf allDagCands38 akeys.macKey akMkFast := by
    dsimp only [akeys, CompRNoBSC.encMsgKeys, DY.Libsignal.TripleRatchet.trMsgKeys]
    rwa [hsalt_eq]
  have dAkIv : InDag interp S g pts sf allDagCands38 akeys.iv akIvFast := by
    dsimp only [akeys, CompRNoBSC.encMsgKeys, DY.Libsignal.TripleRatchet.trMsgKeys]
    rwa [hsalt_eq]
  have hhmac32 : ∀ {F} (k m : List (BitVec 8)), (CryptoGames.HMAC.hmacWith F k m).length = 32 := by
    intro F k m
    unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
    generalize (CryptoGames.HMAC.chunks64 (CryptoGames.HMAC.sha256Pad _)).foldl F
      CryptoGames.HMAC.sha256IV = s
    rcases s with ⟨l, hl⟩
    simp [CryptoGames.HMAC.toBEBytes, List.length_flatMap]
  have hakCk_len : akCkFast.length = 32 := by
    unfold akCkFast hkdfBlock1Fast hmacSha256Fast
    simp only [forceListBV8_eq, id_eq]
    exact hhmac32 _ _
  have hakIv_len : 16 ≤ akIvFast.length := by
    have h32 : akIvFast.length = 32 := by
      unfold akIvFast hkdfBlock3Fast hmacSha256Fast
      simp only [forceListBV8_eq, id_eq]
      exact hhmac32 _ _
    omega
  have dEncCip0 := inDag_symEnc hReal dAkCk0 dAkIv0 dRPt hakCk_len hakIv_len rfl (fun _ => rfl)
    (mem_allDag_single 37 rfl)
  have dEncCip : InDag interp S g pts sf allDagCands38
      (CompRNoBSC.encCiphertext tr₂ stA cl pq) encCipFast := by
    dsimp only [CompRNoBSC.encCiphertext, CompRNoBSC.encMsgKeys, DY.Libsignal.TripleRatchet.trMsgKeys]
    rwa [hsalt_eq]
  have dEncWire : InDag interp S g pts sf allDagCands38
      (CompPrefixInvEnc.encWire tr₂ stA cl pq) sentWireInnerBytes :=
    inDag_trWireKnown hpins.hencWire dPkDhs dEncCip dPqMsg0 (mem_allDag_single 38 rfl)
  have dAdTail := inDag_concat dPeerIk dEncWire rfl (mem_allDag_single 39 rfl)
  have dAd := inDag_concat dMyIk dAdTail rfl (mem_allDag_single 40 rfl)
  have dEncHmac0 := inDag_kdf hReal dAkMk0 dAd rfl (fun _ => rfl) (mem_allDag_single 41 rfl)
  have dEncMac0 := inDag_trunc8 dEncHmac0 rfl (fun _ => rfl) (mem_allDag_single 42 rfl)
  have dEncMac : InDag interp S g pts sf allDagCands38
      (CompPrefixInvEnc.encMac tr₂ stA cl pq) encMacFast := by
    dsimp only [CompPrefixInvEnc.encMac, DY.Libsignal.TripleRatchet.computeMac,
      DY.Libsignal.TripleRatchet.hmac, DY.Libsignal.TripleRatchet.trMsgKeys]
    rwa [hsalt_eq]
  have dEncOut : InDag interp S g pts sf allDagCands38
      (CompPrefixInvEnc.encOut tr₂ stA cl pq) encOutFast :=
    inDag_concat dEncWire dEncMac rfl (mem_allDag_single 43 rfl)
  have dZPrk := inDag_kdf hReal dZSalt dSeed0 rfl (fun _ => rfl) (mem_allDag_single 44 rfl)
  have hsubZk : hkdf123CandsOf 38 39 40 whisperMsgKeysBytes zkCkFast zkMkFast zkIvFast ⊆
      allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))
  obtain ⟨dZkCk', dZkMk', dZkIv'⟩ := inDag_hkdf123 hReal dZPrk (ofByteArray_toUTF8_eq _)
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubZk
  have dZkCk : InDag interp S g pts sf allDagCands38 zkeys.cipherKey zkCkFast := dZkCk'
  have dZkMk : InDag interp S g pts sf allDagCands38 zkeys.macKey zkMkFast := dZkMk'
  have dZkIv : InDag interp S g pts sf allDagCands38 zkeys.iv zkIvFast := dZkIv'
  have dZHmac := inDag_kdf hReal dZkMk' dAd rfl (fun _ => rfl) (mem_allDag_single 45 rfl)
  have dZMac : InDag interp S g pts sf allDagCands38
      (DY.Libsignal.TripleRatchet.computeMac zkeys.macKey stA.myIk stA.peerIk
        (CompPrefixInvEnc.encWire tr₂ stA cl pq)) zMacFast :=
    inDag_trunc8 dZHmac rfl (fun _ => rfl) (mem_allDag_single 46 rfl)
  exact ⟨dR0, dR5, dR10, dR16, dREk, dRE0, dRDhs, dRPt, dRCoins,
    dPk10, dPkEk, dPkDhs, dKct, dRk0, dCk0, dPqr0,
    dMyIk, dPeerIk, dStARk, dCks0, dCks1, dSeed0, dSid, dSpqr0,
    hcovSpqr1, hcovPqMsg0, dEncSalt, dAkCk, dAkMk, dAkIv, dEncWire, dEncMac, dEncOut,
    dZkCk, dZkMk, dZkIv, dZMac⟩

theorem listCovers_proxyRoots38 (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hpins : RealCoins38 interp S g tr₁ tr₂ cl) :
    let pts := [randTerm tr₂.length 32] ++ newPts
    let sf := shapeFn38 interp S g tr₁ tr₂ cl
    ListCovers pts sf allDagCands38
      ((proxyRoots38 tr₁ tr₂ cl).flatMap fun t => (gamma' interp S g t).memo) := by
  intro pts sf
  obtain ⟨dR0, dR5, dR10, dR16, _, _, dRDhs, dRPt, _,
    dPk10, dPkEk, _, dKct, _, dCk0, _,
    dMyIk, dPeerIk, dStARk, dCks0, dCks1, _, dSid, dSpqr0,
    hcovSpqr1, _, _, _, _, _, _, _, dEncOut, _, _, _, _⟩ :=
    inDag_core38 (newPts := newPts) hc hReal hSpqr hpins
  have dEmpty : InDag interp S g pts sf allDagCands38 Comparse.BytesLike.empty [] :=
    inDag_litBytes (by decide) (mem_allDag_single 57 rfl)
  have hsubRecvTail : recvTailCands38 ⊆ allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))
  have hcovTail1 : ListCovers pts sf allDagCands38
      (gamma' interp S g (recvTailTerm (recvChain1 tr₁))).memo := by
    unfold recvTailTerm recvChain1
    dsimp only
    obtain ⟨ba0, _, hba0_cases, hu0⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.uint32_serialize_singleton_head
        0 (Or.inl rfl)
    rw [hu0]
    rcases hba0_cases with rfl | rfl | rfl | rfl | rfl
    · exact (inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_left _ hc))).2
    · exact (inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0001) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _ (List.mem_append_left _ hc)))).2
    · exact (inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes1000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hc))))).2
    · exact (inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0002) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))).2
    · exact (inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes2000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc)))))).2
  have dSec0 := inDag_pqxdhSecret "alice" .identity dR0 (fun c hc => by
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits] at hc
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ hc)))))))
  have dSec1 := inDag_pqxdhSecret "bob" .identity dR5 (fun c hc => by
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits] at hc
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))))))
  have dSec2 := inDag_pqxdhSecret "bob" .signedPrekey dR10 (fun c hc => by
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits] at hc
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hc)))))))))
  have dSec4 := inDag_pqxdhSecret "bob" .pqPrekey dR16 (fun c hc => by
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits] at hc
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hc)))))))))
  have hcovU32 : ∀ {x : UInt32}, (x = 0 ∨ x = 1 ∨ x = 2) →
      ∀ u ∈ (Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x,
        ListCovers pts sf allDagCands38 (gamma' interp S g u).memo := by
    intro x hx u hu
    obtain ⟨ba, _, hcases, hser⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.uint32_serialize_singleton_head x hx
    rw [hser, List.mem_singleton] at hu; subst hu
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (inDag_litBytes (by decide) (mem_allDag_single 52 rfl)).2
    · exact (inDag_litBytes (by decide) (mem_allDag_single 53 rfl)).2
    · exact (inDag_litBytes (by decide) (mem_allDag_single 54 rfl)).2
    · exact (inDag_litBytes (by decide) (mem_allDag_single 55 rfl)).2
    · exact (inDag_litBytes (by decide) (mem_allDag_single 56 rfl)).2
  refine listCovers_flatMap_of_forall fun t ht => ?_
  dsimp only [proxyRoots38] at ht
  rw [bool_ser_true, bool_ser_false] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ((((((rfl | rfl | rfl) | rfl) | rfl) | (rfl | rfl)) | hu0) | hu1) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl)
  · exact dPkEk.2
  · exact dKct.2
  · exact dEncOut.2
  · exact (inDag_litBytes (by decide) (mem_allDag_single 47 rfl)).2
  · exact (inDag_litBytes (by decide) (mem_allDag_single 49 rfl)).2
  · exact (inDag_litBytes (ofByteArray_toUTF8_eq "alice") (mem_allDag_single 50 rfl)).2
  · exact (inDag_litBytes (ofByteArray_toUTF8_eq "bob") (mem_allDag_single 51 rfl)).2
  · exact hcovU32 (Or.inl rfl) _ hu0
  · exact hcovU32 (Or.inr (Or.inl rfl)) _ hu1
  · exact dEmpty.2
  · exact dMyIk.2
  · exact dPeerIk.2
  · exact dStARk.2
  · exact dRDhs.2
  · exact dCks0.2
  · exact dCks1.2
  · exact dSid.2
  · exact dSpqr0.2
  · exact hcovSpqr1
  · exact dPk10.2
  · exact dCk0.2
  · exact hcovTail1
  · exact dSec0.2
  · exact dSec1.2
  · exact dSec2.2
  · exact dSec4.2
  · exact dRPt.2

theorem anchors_mem_anchorSfxs38 (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hpins : RealCoins38 interp S g tr₁ tr₂ cl) :
    ∀ ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
             ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
      List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)),
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        anchorSfxs38 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, dCk0, _⟩ :=
    inDag_core38 (newPts := []) hc hReal hSpqr hpins
  have dEmpty : InDag interp S g [] (shapeFn38 interp S g tr₁ tr₂ cl) allDagCands38
      Comparse.BytesLike.empty [] :=
    inDag_litBytes (by decide) (mem_allDag_single 57 rfl)
  have hsubRecvTail : recvTailCands38 ⊆ allDagCands38 := fun c hc =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))
  have hTailMem :
      (ck0Fast ++ gamma interp S g (recvTailTerm (recvChain1 tr₁))) ∈ anchorSfxs38 := by
    unfold recvTailTerm recvChain1 anchorSfxs38 anchorSfxs38Of
    dsimp only
    obtain ⟨ba0, _, hba0_cases, hu0⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.uint32_serialize_singleton_head
        0 (Or.inl rfl)
    rw [hu0]
    rcases hba0_cases with rfl | rfl | rfl | rfl | rfl
    · rw [(inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_left _ hc))).1]
      exact List.mem_cons_self
    · rw [(inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0001) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _ (List.mem_append_left _ hc)))).1]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [(inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes1000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hc))))).1]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [(inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes0002) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))).1]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [(inDag_concatPrefix
        (forall2_append (.cons (litTermBytes_litBytes interp S g (bs := u32Bytes2000) (by decide)) .nil)
          (litForall2_slowNat interp S g 1))
        dEmpty (fun c hc => hsubRecvTail (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc)))))).1]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  intro ls hls
  rcases List.mem_cons.mp hls with rfl | hls'
  · change (gamma interp S g (canonicalOut tr₁).keys.ck ++
      gamma interp S g (recvTailTerm (recvChain1 tr₁))) ∈ anchorSfxs38
    rw [dCk0.1]; exact hTailMem
  · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
    change (gamma interp S g (canonicalOut tr₁).keys.ck ++
      gamma interp S g (recvTailTerm (recvChain1 tr₁))) ∈ anchorSfxs38
    rw [dCk0.1]; exact hTailMem

theorem listCovers_bobTerms14 (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hpins : RealCoins38 interp S g tr₁ tr₂ cl) {u : DY.Bytes}
    (hu :
      let o := canonicalOut tr₁
      let stA := canonicalStA tr₁
      let pq := tr₂.length + 2
      let seed := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
      let akeys := CompRNoBSC.encMsgKeys tr₂ stA cl pq
      let zkeys := DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed
      u ∈ [ o.keys.rk, o.keys.ck, o.keys.pqr, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
            akeys.cipherKey, akeys.macKey, akeys.iv, CompPrefixInvEnc.encMac tr₂ stA cl pq,
            randTerm tr₂.length 32,
            zkeys.cipherKey, zkeys.macKey, zkeys.iv,
            DY.Libsignal.TripleRatchet.computeMac zkeys.macKey stA.myIk stA.peerIk
              (CompPrefixInvEnc.encWire tr₂ stA cl pq) ]) :
    ListCovers ([randTerm tr₂.length 32] ++ newPts) (shapeFn38 interp S g tr₁ tr₂ cl)
      allDagCands38 (gamma' interp S g u).memo := by
  obtain ⟨_, _, _, _, _, _, _, dRPt, _,
    _, _, _, _, dRk0, dCk0, dPqr0,
    _, _, _, dCks0, dCks1, _, _, _, _, _, _,
    dAkCk, dAkMk, dAkIv, _, dEncMac, _,
    dZkCk, dZkMk, dZkIv, dZMac⟩ := inDag_core38 (newPts := newPts) hc hReal hSpqr hpins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dRk0.2
  · exact dCk0.2
  · exact dPqr0.2
  · exact dCks0.2
  · exact dCks1.2
  · exact dAkCk.2
  · exact dAkMk.2
  · exact dAkIv.2
  · exact dEncMac.2
  · exact dRPt.2
  · exact dZkCk.2
  · exact dZkMk.2
  · exact dZkIv.2
  · exact dZMac.2

end Dag38

/-! ## 5. Proxy Root Subset Coverage on the 2-Call `split38` Prefix -/

private theorem slowNat_sub_bools :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      p ∈ (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true ++
        (Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact List.mem_append_right _ hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact List.mem_append_left _ h1
    · exact slowNat_sub_bools n h2

theorem trStateProxyRoots_sub_proxyRoots38 (tr₁ tr₂ : ExecTrace) (cl : Nat)
    {ls : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState}
    (hls : ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
                  ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
      List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))) :
    ∀ p ∈ trStateProxyRoots ls, p ∈ proxyRoots38 tr₁ tr₂ cl := by
  have hbool_sub : ∀ {n : Nat} {p : DY.Bytes},
      p ∈ (Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      p ∈ proxyRoots38 tr₁ tr₂ cl := by
    intro n p hp
    have hb := slowNat_sub_bools n hp
    dsimp only [proxyRoots38]
    rcases List.mem_append.mp hb with h1 | h2
    · simp [h1]
    · simp [h2]
  rcases List.mem_cons.mp hls with rfl | hls'
  · intro p hp
    unfold trStateProxyRoots at hp
    dsimp only [stateAnchorPair, canonicalStA, CompPrefixInvAlice.iniAliceStartState,
      List.getLast?] at hp
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq "alice",
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq "bob"]
      at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hp
    rcases hp with (((((((((((h | h) | (h | rfl)) | (h | rfl)) |
      (rfl | rfl | rfl | rfl | rfl)) | h) | h) | rfl) | h) |
      (rfl | rfl | rfl | rfl)) | ((rfl | rfl) | h) | h))
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38]; simp [h]
    · exact hbool_sub h
    · dsimp only [proxyRoots38]; simp
    · exact hbool_sub h
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · exact hbool_sub h
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38, recvChain1, canonicalOut, CompPrefixInvAlice.iniAliceOut]; simp
    · dsimp only [proxyRoots38, canonicalOut, CompPrefixInvAlice.iniAliceOut]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38]; simp [h]
    · exact hbool_sub h
  · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
    intro p hp
    unfold trStateProxyRoots at hp
    dsimp only [stateAnchorPair, CompPrefixInvEnc.encSt, canonicalStA,
      CompPrefixInvAlice.iniAliceStartState, List.getLast?] at hp
    have hns1 : (0 : UInt32) + 1 = 1 := rfl
    rw [hns1,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq "alice",
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq "bob"]
      at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hp
    rcases hp with (((((((((((h | h) | (h | rfl)) | (h | rfl)) |
      (rfl | rfl | rfl | rfl | rfl)) | h) | h) | rfl) | h) |
      (rfl | rfl | rfl | rfl)) | ((rfl | rfl) | h) | h))
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38]; simp [h]
    · exact hbool_sub h
    · dsimp only [proxyRoots38]; simp
    · exact hbool_sub h
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38, CompPrefixInvEnc.encSt, canonicalStA,
        CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38]; simp [h]
    · dsimp only [proxyRoots38, canonicalStA, CompPrefixInvAlice.iniAliceStartState]; simp
    · exact hbool_sub h
    · dsimp only [proxyRoots38, CompPrefixInvEnc.encSt, canonicalStA,
        CompPrefixInvAlice.iniAliceStartState]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38, recvChain1, canonicalOut, CompPrefixInvAlice.iniAliceOut]; simp
    · dsimp only [proxyRoots38, canonicalOut, CompPrefixInvAlice.iniAliceOut]; simp
    · dsimp only [proxyRoots38]; simp
    · dsimp only [proxyRoots38]; simp [h]
    · exact hbool_sub h

theorem storedSecrets_sub_proxyRoots38 {r : ProtocolSetup} {ms : List Move}
    (tr₁ tr₂ : ExecTrace) (cl : Nat)
    (hNe : r.alice ≠ r.bob) (hopk : r.withOpk = false)
    (hA : r.alice = "alice") (hB : r.bob = "bob")
    (hns : ∀ m ∈ ms, m.isSetup = false)
    (hreach : (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability) :
    ∀ u ∈ storedSecrets (runTraceMoves r ms), u ∈ proxyRoots38 tr₁ tr₂ cl := by
  have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (runTraceMoves r ms) hreach
  intro u hu
  obtain ⟨j, _, ⟨part, kind, sk⟩, hat, rfl⟩ := CompRVariantFree38.mem_storedSecrets_iff.mp hu
  have hkind := hinv.stOK part ⟨kind, sk⟩ j hat
  dsimp only [Symbolic.Swarm.COMPOSED.CompInv.KindOK] at hkind
  cases kind with
  | identity =>
    rcases CompSetupSecrecy.ikAt_cases_of_no_setup hNe hns hkind with ⟨hp, rfl, _⟩ | ⟨hp, rfl, _⟩
    · rw [hp, hA, CompSetupSecrecy.setupSecret_0 hNe]; dsimp only [proxyRoots38]; simp
    · rw [hp, hB, CompSetupSecrecy.setupSecret_1 hNe]; dsimp only [proxyRoots38]; simp
  | signedPrekey =>
    obtain ⟨hp, rfl, _⟩ := CompSetupSecrecy.spkAt_eq_of_no_setup hNe hns hkind
    rw [hp, hB, CompSetupSecrecy.setupSecret_2 hNe]; dsimp only [proxyRoots38]; simp
  | pqPrekey =>
    obtain ⟨hp, rfl, _⟩ := CompSetupSecrecy.pqAt_eq_of_no_setup hNe hns hkind
    rw [hp, hB, CompSetupSecrecy.setupSecret_4 hNe]; dsimp only [proxyRoots38]; simp
  | oneTimePrekey =>
    obtain ⟨t, rfl, _, hev⟩ := hkind
    rcases CompSetupSecrecy.setupTrace_eventLoggedAt_cases hNe
        (CompSetupSecrecy.noNewNonMovePQEv_runTrace r ms hns _ (t + 1) rfl hev) with
      ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hopk_true, _, _⟩ <;>
      [cases heq; cases heq; cases heq; cases heq; (rw [hopk] at hopk_true; cases hopk_true)]

/-! ## 6. 2-Call `[.run evInit, .run evSend]` Real-Primitive Prefix Decomposition & Pins -/

/-- Hypothesis bundle asserting that witness setup `w` shares the standard 3-call PreKey setup keys. -/
structure SameSetupAsHB (w : PQXDHSpqrSetup) : Prop where
  hopk : w.withOpk = false
  haliceId : w.aliceId = hbAliceId
  hbobId : w.bobId = hbBobId
  hspk : w.spk = hbSpk
  hkyberPk : w.kyberPk = compKyberPk
  hkyberSk : w.kyberSec.drop 1 = compKyberSk
  hregIdA : w.regIdA = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.regIdA
  hspkId : w.spkId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId
  hkpkId : w.kpkId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId

theorem canonicalOut_eq_iniAliceOut {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) (tr₁ : ExecTrace) :
    CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none = canonicalOut tr₁ := by
  unfold canonicalOut
  rw [CompSetupSecrecy.setupSecret_0 hNe, CompSetupSecrecy.setupPublic_2 hNe,
      CompSetupSecrecy.setupPublic_4 hNe, CompSetupSecrecy.setupPublic_6 hNe]

theorem canonicalStA_eq_iniAliceStartState {r : ProtocolSetup}
    (hNe : r.alice ≠ r.bob) (hB : r.bob = "bob") (tr₁ : ExecTrace) :
    CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
      (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none) = canonicalStA tr₁ := by
  rw [hB, canonicalOut_eq_iniAliceOut hNe tr₁]; rfl

private theorem gamma_setup_pins {w : PQXDHSpqrSetup}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hw : SameSetupAsHB w) (hfit : CliSetupMatchesRealPinned w iw r)
    (hcompat : GhostAndSemMatchSetup iw.1 r S g) :
    gamma iw.1 S g (randTerm 0 32) = hbAliceId ∧
    gamma iw.1 S g (randTerm 5 32) = hbBobId ∧
    gamma iw.1 S g (randTerm 10 32) = hbSpk ∧
    gamma iw.1 S g (randTerm 16 64) = fresh16_64 ∧
    gamma iw.1 S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk := by
  obtain ⟨hwf, _, _, _, _, _, hs0', hs1', hs2', _, hpk6', _, _, _⟩ := hfit.1.1
  have hNe : r.alice ≠ r.bob := hwf.1
  have hR := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe
  have hs0 : secretBytes r 0 = hbAliceId := hs0'.trans hw.haliceId
  have hs1 : secretBytes r 1 = hbBobId := hs1'.trans hw.hbobId
  have hs2 : secretBytes r 2 = hbSpk := hs2'.trans hw.hspk
  have hs4 : secretBytes r 4 = fresh16_64 := hfit.2.1.2.1
  have ho6 : r.opaqueBytes (setupPublic r 6) = compKyberPk := hpk6'.trans hw.hkyberPk
  have hg0 : gamma iw.1 S g (randTerm 0 32) = secretBytes r 0 := by
    rw [gamma_randTerm_nz iw.1 S g (by decide), hcompat.1 (0, 32) (by rw [hR]; simp)]
    unfold secretBytes; rw [hR]; cases r.withOpk <;> rfl
  have hg5 : gamma iw.1 S g (randTerm 5 32) = secretBytes r 1 := by
    rw [gamma_randTerm_nz iw.1 S g (by decide), hcompat.1 (5, 32) (by rw [hR]; simp)]
    unfold secretBytes; rw [hR]; cases r.withOpk <;> rfl
  have hg10 : gamma iw.1 S g (randTerm 10 32) = secretBytes r 2 := by
    rw [gamma_randTerm_nz iw.1 S g (by decide), hcompat.1 (10, 32) (by rw [hR]; simp)]
    unfold secretBytes; rw [hR]; cases r.withOpk <;> rfl
  have hg16 : gamma iw.1 S g (randTerm 16 64) = secretBytes r 4 := by
    rw [gamma_randTerm_nz iw.1 S g (by decide), hcompat.1 (16, 64) (by rw [hR]; simp)]
    unfold secretBytes; rw [hR]; cases r.withOpk <;> rfl
  have hkpk : gamma iw.1 S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk := by
    rw [← CompSetupSecrecy.setupPublic_6 hNe]
    have hm : setupPublic r 6 ∈ [r.spkSigTerm, r.pqpkPubTerm, r.pqpkSigTerm] := by
      dsimp only [ProtocolSetup.pqpkPubTerm]; simp
    exact (hcompat.2.1 _ hm).trans ho6
  exact ⟨hg0.trans hs0, hg5.trans hs1, hg10.trans hs2, hg16.trans hs4, hkpk⟩

private theorem gamma_pqr0_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr₁ : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (h0 : gamma interp S g (randTerm 0 32) = hbAliceId)
    (h5 : gamma interp S g (randTerm 5 32) = hbBobId)
    (h10 : gamma interp S g (randTerm 10 32) = hbSpk)
    (hek : gamma interp S g (randTerm tr₁.length 32) = b0Bytes)
    (he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0)
    (hkpk : gamma interp S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk) :
    gamma interp S g (canonicalOut tr₁).keys.pqr = pqr0Fast := by
  have hkss : gamma interp S g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 =
      compKyberSs0 := by
    unfold gamma
    rw [gamma'_kemEncap_row0_snd hReal hkpk he0]
    rfl
  have hdh1 : gamma interp S g
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32)) =
      dh1Fast := by
    rw [gamma_agree_dhPk_real S g hc hReal (by rw [h0]; decide) (by rw [h10]; decide), h0, h10]
    rfl
  have hdh2 : gamma interp S g
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32)) =
      dh2Fast := by
    rw [gamma_agree_dhPk_real S g hc hReal (by rw [hek]; exact b0Bytes_length)
        (by rw [h5]; decide), hek, h5]
    rfl
  have hdh3 : gamma interp S g
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32)) =
      dh3Fast := by
    rw [gamma_agree_dhPk_real S g hc hReal (by rw [hek]; exact b0Bytes_length)
        (by rw [h10]; decide), hek, h10]
    rfl
  change gamma interp S g
    (DY.Libsignal.TripleRatchet.hkdfBlock3
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))
          none
          (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2))
      DY.Libsignal.PQXDH.pqxdhLabel) = pqr0Fast
  rw [gamma_hkdfBlock3_real S g hReal, gamma_hmac_real S g hReal]
  unfold DY.Libsignal.PQXDH.pqxdhIkm
  dsimp only [Option.getD]
  rw [gamma_concat, gamma_concat, gamma_concat, gamma_concat, hdh1, hdh2, hdh3, hkss]
  have hz : gamma interp S g DY.Libsignal.TripleRatchet.zeroSalt = zeroSaltBytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _
    rw [gamma_literalToBytes_eq]; decide
  have hff : gamma interp S g DY.Libsignal.PQXDH.discontinuity = ff32Bytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _
    rw [gamma_literalToBytes_eq]; decide
  have hlbl : gamma interp S g DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLabelBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  rw [hz, hff, hlbl]
  rfl

theorem realPrefix38_decomp
    {w : PQXDHSpqrSetup} {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {blk₁ : List MachineEvent} {ms : List Move}
    (hw : SameSetupAsHB w)
    (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hcs : CoinSplit [.pt CompRX0SS38.ptB, .rng CompRX0SS38.cB, .send CompRPlantWire.sentWireBytes] blk₁)
    (hex_cli : ExplainsCli iw.1 r S
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok
      (flatEvents [.run evInit, .run evSend])
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) g ms) :
    ∃ (pre mid post : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles) (shown cl e c' : Nat),
      let tr₁ := (runMoves pre (setupTrace r)).1
      let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
      let tr₂ := (runMoves mid (m₀.next tr₁)).1
      let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
      let ms₀ := pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
      ms = ms₀ ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid ∧
      MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post ∧
      m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o ∧
      bobDoneBaseKeys (runTraceMoves r ms₀) = [] ∧
      NetMsgAt o.ek (tr₁.length + 3) tr₂ ∧
      NetMsgAt o.ct (tr₁.length + 4) tr₂ ∧
      o.ek.AttackerKnows (runTraceMoves r ms₀) ∧
      o.ct.AttackerKnows (runTraceMoves r ms₀) ∧
      (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)).AttackerKnows (runTraceMoves r ms₀) ∧
      CompRPreKeyWire.SendMatchesMoves iw.1 r S g CompRPlantWire.sentWireBytes
        (received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)]) ∧
      ExplainsMoves iw.1 r S
        Witnesses.Cheval26SmallSubgroupHighBitComp.who
        Witnesses.Cheval26SmallSubgroupHighBitComp.ok g ms₀
        ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) ∧
      RealCoins38 iw.1 S g tr₁ tr₂ cl := by
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hc : ExternContractsHoldCli iw.1 := hfit.1.2.1
  have hReal : RealPrimsMatch iw.1 := hfit.1.2.2
  have hB : r.bob = "bob" := hfit.2.2.2
  have hex : ExplainsMoves iw.1 r S
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok g ms
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) :=
    ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex.1
  obtain ⟨pre, a, idS, hb, shown, mid, me, sIdx, cl, pq, wr, post, ikA, _, _, hms,
    hpre, hmid, hpost, _, _, _, hdisj, _, _, _, _, _, hm₀, hls, hvis₀, hvis₁⟩ :=
    CliCoinSplit.matchedPrefix_ini_send_bundle_legacy_split hNe hnb hcs hmp'
      (by simp [CompRX0SS38.rsT_len]) CompRX0SS38.rsT_kind
      CompRX0SS38.bunBytes_getElem4_ne CompRX0SS38.sentWireBytes_head_ne
  rcases wr with ⟨e, c'⟩
  have ha_alice : a = "alice" := by
    have hrf := hex.1.2.2.1
    have hget : ms[pre.length]? = some (.aliceStart a r.bob idS 6 hb shown) := by
      rw [hms, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htake : ms.take pre.length = pre := by
      rw [hms, List.append_assoc, List.take_left]
    have hvis_pre : runVis r pre = [] := by
      change r.setupMove.vis Trace.nil ++ (runMoves pre (setupTrace r)).2 = []
      rw [CompRVariantFree38.setupMove_vis_nil hNe,
          CompRVariantFree38.runMoves_snd_of_movesFrom_invisibleNoEffect hpre]; rfl
    have hwho := hrf pre.length (.aliceStart a r.bob idS 6 hb shown) a hget rfl
    rw [htake, hvis_pre] at hwho
    change some "alice" = some a at hwho
    exact (Option.some.inj hwho).symm
  have ⟨hidS, ha, hikA⟩ : idS = 4 ∧ a = r.alice ∧ ikA = setupSecret r 0 := by
    rcases hdisj with h1 | ⟨_, hab, _⟩
    · exact h1
    · exfalso; rw [ha_alice, hB] at hab; revert hab; decide
  subst hidS ha hikA
  have hown : ownSaltsFrom (setupTrace r) ms = true := hmp'.2.1.2.2.2.2.1
  have hntr : CompPrefixInvStruct.NoTRState (runMoves pre (setupTrace r)).1 :=
    CompPrefixInvStruct.noTRState_of_movesFrom_invisibleNoEffect
      (CompPrefixInvStruct.noTRState_setupTrace r) hpre
  let tr₁ := (runMoves pre (setupTrace r)).1
  let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  have hm₀' : (Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁ =
      CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o := hm₀
  have hek₁ : NetMsgAt o.ek (tr₁.length + 3)
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) := by
    rw [hm₀']; exact CompPrefixInvAlice.netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : NetMsgAt o.ct (tr₁.length + 4)
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) := by
    rw [hm₀']; exact CompPrefixInvAlice.netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      (((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁).at? j : Option TRStEntry) =
      if j = tr₁.length + 8 then
        some (TRStE r.alice (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o))
      else none := by
    rw [hm₀']; exact CompPrefixInvAlice.at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_, hme, hsIdx, hpq, _, hnext₁, hlastSent, hek₂, hct₂, _, _, _,
    hekK, hctK, hencK, hnil⟩ :=
    CompPrefixInvEnc.pia_enc_inv (stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o)
      hms hpre hmid hpost hown hek₁ hct₁ hst₁ hls
  have hsm := CliCoinSplit.sendMatches_of_encVis_split hcs hlastSent hvis₁
  subst hme hsIdx hpq
  obtain ⟨h0, h5, h10, h16, hkpk⟩ := gamma_setup_pins hw hfit hex.1.1
  have hvis₀' : List.Forall₂ (EventMatchesEntry iw.1 r S g)
      (.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT)
      (aliceVis tr₁ (CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o) hb) := by
    have hv := hvis₀
    change List.Forall₂ (EventMatchesEntry iw.1 r S g) _
      (aliceVis tr₁ ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) hb) at hv
    rwa [hm₀'] at hv
  obtain ⟨hb0_s, hcoins_kyb, hdhs_s⟩ := CompRX0NBSC38Wire.aliceVis_dhs_coin
    CompRX0SS38.rsT_len CompC3RestFn38HBA.rsT_drop32 hvis₀'
  have hb0 : gamma iw.1 S g (randTerm tr₁.length 32) = b0Bytes :=
    CompRX0NBSC38Wire.single_eq_inv hb0_s
  have he0 : gamma iw.1 S g (randTerm (tr₁.length + 1) 32) = compKyberE0 :=
    (CompRX0Gamma.gamma_of_kyberCoins hcoins_kyb).trans CompRX0SS38.rsT_coinHeads_eq
  have hdhs : gamma iw.1 S g (randTerm (tr₁.length + 2) 32) = dhsBytes :=
    CompRX0NBSC38Wire.single_eq_inv hdhs_s
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  have hm₁_enc : List.Forall₂ (EventMatchesEntry iw.1 r S g) blk₁
      (encVis tr₂ (CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2))
        (some (e, c')) true) := hnext₁ ▸ hvis₁
  obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
  obtain ⟨hpt_s, _, hmsg₀⟩ := CompC3RestPre38HB.encVis_split38_pins_split
    hcs CompRX0SS38.sentWireBytes_len hq₀ hm₁_enc
  have hpt : gamma iw.1 S g (randTerm tr₂.length 32) = ptBytes :=
    CompRX0NBSC38Wire.single_eq_inv hpt_s
  obtain ⟨_, ⟨n, hn_le, hcl_iff, hc_take, _⟩, _⟩ :=
    CliCoinSplit.encVis_of_coinSplit_send hcs hm₁_enc
  have hstA_canon : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  have hpqr_γ : gamma iw.1 S g (canonicalOut tr₁).keys.pqr = pqr0Fast :=
    gamma_pqr0_real hc hReal h0 h5 h10 hb0 he0 hkpk
  have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic
    iw.1 S g tr₂ stA cl (tr₂.length + 2) q₀ rfl rfl hmsg₀ hcan₀
  obtain ⟨m_enc, hp_enc, hwire₀, _, _, _, _, hpq₀, _, _⟩ := hfi₀
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp_enc
  injection hp_enc with hm_enc; subst hm_enc
  have hspqr0_γ : gamma iw.1 S g stA.spqr = spqr0Fast := by
    rw [hstA_canon]
    change gamma iw.1 S g (DY.Spqr.spqrInit (canonicalOut tr₁).keys.pqr
      DY.Libsignal.TripleRatchet.spqrA2B) = _
    unfold gamma
    rw [gamma'_spqrInit_real iw.1 g hSpqr]
    dsimp only [opaqueNode]
    rw [← gamma, ← gamma, hpqr_γ]
    have ha2b : gamma iw.1 S g DY.Libsignal.TripleRatchet.spqrA2B = spqrA2BBytes := by
      change gamma iw.1 S g (DY.Literal.literalToBytes _) = _
      rw [gamma_literalToBytes_eq]; decide
    rw [ha2b]; rfl
  have hpq_ne_nil : q₀.inner.pqRatchet ≠ [] := sentWire_pqRatchet_ne_nil q₀ hq₀
  have hcB_len64 : CompRX0SS38.cB.length = 64 := cBBytes_length
  have hn_eq_64 : n = 64 := by
    have hn_le64 : n ≤ 64 := by rw [← hcB_len64]; exact hn_le
    by_contra hne64
    have hlt64 : n < 64 := by omega
    have hrow := List.all_eq_true.mp spqr0_short_coins_nil n (List.mem_range.mpr hlt64)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    have hfuel : spqrSendFuelOk defaultKyberFuel (gamma iw.1 S g stA.spqr)
        (gamma iw.1 S g (randTerm (tr₂.length + 1) cl)) = true := by
      rw [hspqr0_γ, hc_take]; exact hrow.1
    have hsm_γ : gamma iw.1 S g ((DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.2) =
        [] := by
      change (gamma' iw.1 S g
        (({ st := stA.spqr, coins := randTerm (tr₂.length + 1) cl } :
          DY.Spqr.SendMsg.SubF DY.Bytes).pack)).bytes = []
      rw [gamma'_spqrSendMsg_real iw.1 g hSpqr hfuel]
      dsimp only [opaqueNode]
      rw [← gamma, ← gamma, hspqr0_γ, hc_take]
      exact hrow.2
    exact hpq_ne_nil (hpq₀.symm.trans hsm_γ)
  have hcl_nz : cl ≠ 0 := fun h0_cl => by
    have := hcl_iff.mp h0_cl; omega
  have hcoins_eq : gamma iw.1 S g (randTerm (tr₂.length + 1) cl) = cBBytes := by
    rw [hc_take, hn_eq_64]
    exact List.take_of_length_le (by rw [hcB_len64])
  have hencWire_γ : gamma iw.1 S g
      (CompPrefixInvEnc.encWire tr₂ (canonicalStA tr₁) cl (tr₂.length + 2)) =
      sentWireInnerBytes := by
    rw [← hstA_canon]
    change gamma iw.1 S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl (tr₂.length + 2)).wire = _
    rw [hwire₀]
    rw [CompRPlantWire.sentWireBytes_eq] at hq₀
    change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
    unfold sentWireInnerBytes
    rw [hq₀]
  have hpins : RealCoins38 iw.1 S g tr₁ tr₂ cl :=
    ⟨hcl_nz, h0, h5, h10, h16, hb0, he0, hdhs, hpt, hcoins_eq, hkpk, hencWire_γ⟩
  exact ⟨pre, mid, post, hb, shown, cl, e, c', hms, hpre, hmid, hpost, hm₀',
    hms ▸ hnil, hek₂, hct₂, hms ▸ hekK, hms ▸ hctK, hms ▸ hencK, hsm, hms ▸ hex, hpins⟩

/-! ## 7. Real-Primitive `PreKeyOuterMatches`, `KyberMismatchOn`, and Representation Swap Helper -/

theorem gamma_o_ek_ct_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₁ tr₂ : ExecTrace} {cl : Nat}
    (hReal : RealPrimsMatch interp) (hpins : RealCoins38 interp S g tr₁ tr₂ cl) :
    gamma interp S g (canonicalOut tr₁).ek = pkEkFast ∧
    gamma interp S g (canonicalOut tr₁).ct = compKyberCt0 := by
  have hek : gamma interp S g (canonicalOut tr₁).ek = pkEkFast := by
    change gamma interp S g (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) = _
    rw [gamma_dhPk_real S g hReal (by rw [hpins.hek]; exact b0Bytes_length), hpins.hek]; rfl
  have hct : gamma interp S g (canonicalOut tr₁).ct = compKyberCt0 := by
    change (gamma' interp S g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
        (randTerm (tr₁.length + 1) 32)).1).bytes = _
    rw [gamma'_kemEncap_row0_fst hReal hpins.hkpk hpins.he0]
    rfl
  exact ⟨hek, hct⟩

theorem not_kyberMismatchOn_o_ct_real
    {w : PQXDHSpqrSetup} {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₁ tr₂ : ExecTrace} {cl : Nat} {p : PreKeyFields} {x : PreKeyRep}
    (hw : SameSetupAsHB w) (hfit : CliSetupMatchesRealPinned w iw r)
    (hpins : RealCoins38 iw.1 S g tr₁ tr₂ cl)
    (hxct : x.ct = (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none).ct) :
    ¬ KyberMismatchOn iw.1 r S g p x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpk6, _, hsecB, _⟩ := hfit.1.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk := hpk6.trans hw.hkyberPk
  have hsk : r.kyberSecB.drop 1 = compKyberSk := (congrArg (List.drop 1) hsecB).trans hw.hkyberSk
  exact not_kyberMismatchOn_compKyberRow0 hfit.1.2.2 hxct hpk hsk hpins.he0

theorem preKeyOuterMatches_of_sameSetupAsHB
    {w : PQXDHSpqrSetup} {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {b : HwBytes} {p : PreKeyFields}
    (hw : SameSetupAsHB w) (hfit : CliSetupMatchesRealPinned w iw r)
    (hp : parsePreKeyWire b = some p)
    (hver : p.version = 4)
    (hspkId : p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId)
    (hkpkId : p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId)
    (hik : p.identityKey.take 33 = ecKey pk0Fast)
    (hopk : p.preKeyId = none) :
    CompRPreKeyWire.PreKeyOuterMatches iw.1 r b p := by
  obtain ⟨_, _, _, _, hspkId_m, hkpkId_m, hs0_m, _⟩ := hfit.1.1
  have hReal : RealPrimsMatch iw.1 := hfit.1.2.2
  have hs0 : r.ikASecBytes = hbAliceId := hs0_m.trans hw.haliceId
  have hrSpk : r.spkId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId :=
    hspkId_m.trans hw.hspkId
  have hrKpk : r.kpkId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId :=
    hkpkId_m.trans hw.hkpkId
  have hpub : pubBytes iw.1 r.ikASecBytes = pk0Fast := by
    have haLen : hbAliceId.length = 32 := by decide +kernel
    rw [hs0, pubBytes_of_realPrimsMatch hReal haLen]
    unfold pk0Fast x25519PubBytesFast
    simp only [forceListBV8_eq, id_eq]
    change CryptoGames.RFC7748.x25519Pubkey (clamp hbAliceId) =
      (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519PubFast
        (ElfGuard.vec32 (clamp hbAliceId))).toList
    rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519PubFast_eq_ref]
    rfl
  exact ⟨hver, hspkId.trans hrSpk.symm, hkpkId.trans (congrArg some hrKpk.symm),
    hik.trans (congrArg ecKey hpub.symm), ⟨false, ⟨p, hp, hopk⟩⟩⟩

theorem swap_and_mem_real38
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {msg38 : HwBytes} {p : PreKeyFields}
    {pre mid post : List Move} {m₀ : Move} {cl e c' : Nat}
    {tr₁ tr₂ : ExecTrace} {x : PreKeyRep}
    (htr₁ : tr₁ = (runMoves pre (setupTrace r)).1)
    (hp : parsePreKeyWire msg38 = some p)
    (hout : CompRPreKeyWire.PreKeyOuterMatches interp r msg38 p)
    (hx_ekK : x.ek.AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)))
    (hx_ctK : x.ct.AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)))
    (hx_msgK : x.msg.AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)))
    (hx_bk : p.baseKey.take 33 = ecKey (gamma interp S g x.ek))
    (hx_kc : p.kyberCiphertext = some (kyberKey (gamma interp S g x.ct)))
    (hx_msg : p.message = gamma interp S g x.msg)
    (hx_fi : FaithfulInner interp S g x.msg p) :
    x ∈ preKeyRepresentations interp r S g
      (pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: post) msg38 := by
  subst htr₁
  have hmem := CompRX0Mem.x0_mem_of_parts hx_ekK hx_ctK hx_msgK
    hp hx_bk hx_kc hx_msg hout hx_fi
  have hk : (pre ++ m₀ :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl (tr₂.length + 2)
        (some (e, c')) :: post)[(pre ++ m₀ :: mid).length]? =
      some (.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl (tr₂.length + 2)
        (some (e, c'))) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hset : (pre ++ m₀ :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl (tr₂.length + 2)
        (some (e, c')) :: post).set (pre ++ m₀ :: mid).length
      (.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl (tr₂.length + 2)
        (some ((runMoves pre (setupTrace r)).1.length + 3,
               (runMoves pre (setupTrace r)).1.length + 4))) =
      pre ++ m₀ :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl (tr₂.length + 2)
          (some ((runMoves pre (setupTrace r)).1.length + 3,
                 (runMoves pre (setupTrace r)).1.length + 4)) :: post := by
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
  have htr_eq := CompPrefixInvSwap.runTrace_set_wrap (r := r)
    (w₂ := some ((runMoves pre (setupTrace r)).1.length + 3,
                 (runMoves pre (setupTrace r)).1.length + 4)) hk
  rw [hset] at htr_eq
  unfold preKeyRepresentations at hmem ⊢
  rw [htr_eq]; exact hmem

/-! ## 8. Full `AliceDone` Pin & Branch-A 2-Call Peeling (`BobStartOk` Extraction) -/

private theorem at?_pqEv_encNextTr' (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) :
    ((CompPrefixInvEnc.encNextTr tr₂ me sIdx stA cl pq).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    (tr₂.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold CompPrefixInvEnc.encNextTr CompPrefixInvEnc.encPreSaltTr
  dsimp only
  repeat rw [CompPrefixInvAlice.at?_append_other_eq _ _ rfl]

private theorem at?_pqEv_iniAliceStartTr' (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((CompPrefixInvAlice.iniAliceStartTr tr a b o).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    if j = tr.length + 5 then
      some ⟨DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩
    else (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold CompPrefixInvAlice.iniAliceStartTr; dsimp only
  rw [CompPrefixInvAlice.at?_append_other_eq _ (TRStE _ _) rfl,
      CompPrefixInvAlice.at?_append_other_eq _ (CEvE _) rfl,
      CompPrefixInvAlice.at?_append_other_eq _ (TREvE _) rfl]
  by_cases hj : j = tr.length + 5
  · subst hj; simp only [↓reduceIte]
    exact CompPrefixInvSwap.at?_append_eq_of_eq _ _
      (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq])
  · simp only [hj, ↓reduceIte]
    by_cases hlt : j < tr.length + 5
    · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt _ _
        (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega)]
      repeat rw [CompPrefixInvAlice.at?_append_other_eq _ _ rfl]
    · rw [Symbolic.Swarm.CREF.at?_ge_length _
        (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega),
        Symbolic.Swarm.CREF.at?_ge_length tr (by omega)]

theorem aliceDone_split38_pin_full {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl : Nat} {wrap : Option (Nat × Nat)} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (ho : o = CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
      (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o)
    {d : Nat} {a' b' : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys}
    (hEv : (runTraceMoves r (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) wrap :: post)).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) d) :
    ikA = o.ikA ∧ ek = o.ek ∧ ct = o.ct ∧ keys = o.keys := by
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have henc : m₁.next tr₂ = CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl
      (tr₂.length + 2) := by
    subst ho; exact CompRVariantFree38.encrypt_next_split38_eq wrap hm₀ hmid rfl
  have htr_eq : runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) =
      (runMoves post (m₁.next tr₂)).1 := by
    rw [Symbolic.Swarm.CREF.xpl_runTrace_eq]
    change (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).1 = _
    rw [CompPrefixInvStruct.runMoves_append_fst, CompPrefixInvStruct.runMoves_append_fst,
        runMoves, runMoves]
  rw [htr_eq, CompPrefixInvBundle.eventLoggedAt_of_movesFrom_invisibleNoEffect hpost, henc] at hEv
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent),
      at?_pqEv_encNextTr',
      ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent)] at hEv
  have hEv_mid : (m₀.next tr₁).EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) d :=
    (CompPrefixInvBundle.eventLoggedAt_of_movesFrom_invisibleNoEffect hmid).mp hEv
  rw [hm₀,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent),
      at?_pqEv_iniAliceStartTr'] at hEv_mid
  split at hEv_mid
  · cases hEv_mid; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
          (E := DY.Libsignal.PQXDH.PQXDHEvent)] at hEv_mid
    have hEv_pre := (CompPrefixInvBundle.eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hEv_mid
    rcases CompSetupSecrecy.setupTrace_eventLoggedAt_cases hNe hEv_pre with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

private theorem stepsWF_prefix :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace), StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | _ :: ss₁, ss₂, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, stepsWF_prefix ss₁ ss₂ _ h3⟩

private theorem modelRunWF_prefix {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (h : ModelRunWF r (ss₁ ++ ss₂)) : ModelRunWF r ss₁ := by
  refine ⟨h.1, h.2.1, stepsWF_prefix ss₁ ss₂ (setupTrace r) h.2.2.1, ?_⟩
  intro i j si sj p k b hij hsi hsj hload1 hok1 hload2
  have hi_lt : i < ss₁.length := (List.getElem?_eq_some_iff.mp hsi).1
  have hj_lt : j < ss₁.length := (List.getElem?_eq_some_iff.mp hsj).1
  have hsi' : (ss₁ ++ ss₂)[i]? = some si := by rw [List.getElem?_append_left hi_lt]; exact hsi
  have hsj' : (ss₁ ++ ss₂)[j]? = some sj := by rw [List.getElem?_append_left hj_lt]; exact hsj
  have htake : (ss₁ ++ ss₂).take i = ss₁.take i :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  exact h.2.2.2 i j si sj p k b hij hsi' hsj' hload1 (by rwa [htake]) hload2

private theorem ghostWF_sub {g : Ghost} {vis₁ vis : List VisEntry}
    (hsub : ∀ v ∈ vis₁, v ∈ vis) (hg : GhostWF g vis) : GhostWF g vis₁ :=
  ⟨fun v hv => hg.1 v (hsub v hv), hg.2.1, fun v hv => hg.2.2 v (hsub v hv)⟩

private theorem runSteps_append_eq :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      runSteps (ss₁ ++ ss₂) tr = runSteps ss₂ (runSteps ss₁ tr)
  | [], _, _ => rfl
  | _ :: ss₁, ss₂, _ => runSteps_append_eq ss₁ ss₂ _

private theorem peel_explainsClassical_3call
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {msg38 accOut : HwBytes}
    (hex : ExplainsClassical interp r S g ss vis (cliEventsGen msg38 accOut)) :
    ∃ ss₀₁ vis₀₁ s₂ v₂ ids₂,
      ExplainsClassical interp r S g ss₀₁ vis₀₁ [.run evInit, .run evSend] ∧
      RunMatches interp r S g (runTrace r ss₀₁) s₂ (evRecvGen msg38 accOut) v₂ ids₂ := by
  obtain ⟨hgs, hgwf, hmr, hme⟩ := hex
  dsimp only [cliEventsGen, MatchesEventsClassical] at hme
  generalize h0 : evInit = e0 at hme
  generalize h1 : evSend = e1 at hme
  generalize h2 : evRecvGen msg38 accOut = e2 at hme
  cases hme with
  | run0 _ hrej _ => subst h0; exact False.elim (hrej [] rfl)
  | @run1 _ _ pre₀ s₀ ss₁ _ _ v₀ vs₁ hinv₀ hrm₀ hme₁ =>
    subst h0
    cases hme₁ with
    | run0 _ hrej _ => subst h1; exact False.elim (hrej CompRPlantWire.sentWireBytes rfl)
    | @run1 _ _ pre₁ s₁ ss₂ _ _ v₁ vs₂ hinv₁ hrm₁ hme₂ =>
      subst h1
      cases hme₂ with
      | run0 _ hrej _ => subst h2; exact False.elim (hrej accOut rfl)
      | @run1 _ _ pre₂ s₂ ss₃ _ _ v₂ vs₃ hinv₂ hrm₂ _ =>
        subst h2
        let ss₀₁ := pre₀ ++ s₀ :: (pre₁ ++ s₁ :: pre₂)
        let vis₀₁ := v₀ ++ (v₁ ++ [])
        have hme₀₁ : MatchesEventsClassical interp r S g (setupTrace r) ss₀₁
            [.run evInit, .run evSend] vis₀₁ :=
          .run1 hinv₀ hrm₀ (.run1 hinv₁ hrm₁ (.nil hinv₂))
        have hss_eq : pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: ss₃)) =
            ss₀₁ ++ (s₂ :: ss₃) := by
          simp [ss₀₁, List.append_assoc]
        have hmr₀₁ : ModelRunWF r ss₀₁ := modelRunWF_prefix (hss_eq ▸ hmr)
        have hgwf₀₁ : GhostWF g vis₀₁ := by
          refine ghostWF_sub (fun v hv => ?_) hgwf
          dsimp only [vis₀₁] at hv
          simp only [List.append_nil, List.mem_append] at hv ⊢
          rcases hv with hv₀ | hv₁
          · exact Or.inl hv₀
          · exact Or.inr (Or.inl hv₁)
        have htr_eq : runTrace r ss₀₁ =
            runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) := by
          unfold runTrace
          dsimp only [ss₀₁]
          rw [runSteps_append_eq, runSteps, runSteps_append_eq, runSteps]
        exact ⟨ss₀₁, vis₀₁, s₂, v₂, _, ⟨hgs, hgwf₀₁, hmr₀₁, hme₀₁⟩, htr_eq ▸ hrm₂⟩

open scoped DY.Libsignal.Composed in
private theorem step_bobStart_vis_eq (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) (wrapped : Bool)
    (hok : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).ok tr = true) :
    let shown :=
      (bobVis tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) mh
        (bobOpkPk b kh tr)).length
    (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr =
      stepView (.bobStart b a kh regA mh pqIdx spqrMsgIdx) tr wrapped := by
  intro shown
  let inst : DY.ReachabilityConfig.HasStep DY.Libsignal.Composed.bobStart.reachability
      DY.Libsignal.Composed.reachability := inferInstance
  have hstep : DY.Libsignal.Composed.reachability.step
        (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).toInput =
      DY.Libsignal.Composed.bobStart.reachability.step
        (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) :=
    inst.pf_step (b, a, kh, regA, mh, pqIdx, spqrMsgIdx)
  have hnext : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr =
      (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr := by
    unfold Move.next Move.act Step.next
    rw [hstep]
    exact Symbolic.Swarm.CREF.XplSteps.xrun_bind_unit _ tr
  rw [Symbolic.Swarm.CREF.xpl_vis_eq]
  dsimp only [Symbolic.Swarm.CREF.xpl_ownVis, stepView]
  simp only [hok, ↓reduceIte, hnext]
  rw [List.take_of_length_le (Nat.le_refl _)]

/-! ## 9. Unified 3-Call Real-Primitive `SpecHalf` Combinator (`spec_half_real3Call_of_gen`) -/

private theorem step_le_next' (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property

private theorem runSteps_le' : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (step_le_next' s tr) (runSteps_le' ss (s.next tr))

private theorem exists_aliceDone_of_pendingPreKey' {tr₀ tr : ExecTrace} {stateIdx : Nat}
    {ek ct : DY.Bytes}
    (hle : tr₀ ≤ tr) (hppk : pendingPreKey tr₀ stateIdx = some (ek, ct)) :
    ∃ d a b ikA ikB spk pqpk opk keys,
      tr.EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt at hppk
  cases hat_st : (tr₀.at? stateIdx :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))) with
  | none => rw [hat_st] at hppk; cases hppk
  | some e =>
    rw [hat_st] at hppk
    dsimp only [Option.map, Option.bind] at hppk
    split at hppk
    · cases hppk
    · rw [List.findSome?_eq_some_iff] at hppk
      obtain ⟨_, ev, _, heq_evs, hmatch, _⟩ := hppk
      have hev_mem : ev ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr₀
          (e.st.state.sessionInfo e.st.participant) := by
        rw [heq_evs]; simp
      unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hev_mem
      obtain ⟨i, _, hcev_ev⟩ := List.mem_filterMap.mp hev_mem
      split at hcev_ev <;> try simp at hcev_ev
      rename_i s d hcev
      obtain ⟨_, hcev_ev⟩ := hcev_ev
      cases ev <;> simp at hmatch
      rename_i a b ikA ikB spk pqpk opk ek' ct' keys
      obtain ⟨rfl, rfl⟩ := hmatch
      have hat₀ : (tr₀.at? d :
          Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
          some ⟨.AliceDone a b ikA ikB spk pqpk opk ek' ct' keys⟩ := by
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?] at hcev_ev
        rcases hat : (tr₀.at? d :
          Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) with _ | ⟨⟨ev0⟩⟩ <;>
          rw [hat] at hcev_ev
        · cases hcev_ev
        · injection hcev_ev with hev0; subst hev0; rfl
      exact ⟨d, a, b, ikA, ikB, spk, pqpk, opk, keys,
        (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at?
          DY.Libsignal.PQXDH.PQXDHEvent _ _ _).mpr (at?_le_some hle hat₀)⟩

private theorem filter_send_aliceVis_take_nil' (tr₁ tr' : ExecTrace)
    (hb : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat) :
    ((aliceVis tr₁ tr' hb).take shown).filter (·.kind == .send) = [] := by
  rw [List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases Symbolic.Swarm.CREF.xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;>
    (rw [hk]; decide)

private theorem filter_send_encDraws_nil' (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    (encDraws (newRandoms tr₂
      (CompPrefixInvEnc.encNextTr tr₂ me sIdx stA cl pq))).filter (·.kind == .send) = [] := by
  rw [List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases CompRVariantFree38.mem_encDraws_encNextTr hv with rfl | rfl <;> intro h <;> cases h

private theorem sendTerms_split38_eq' {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (ho : o = CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
      (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    ((runVis r (pre ++ m₀ :: mid ++
        Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)).filter
      (·.kind == .send)).flatMap (·.terms) =
      received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)] := by
  dsimp only
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂ =
      CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2) := by
    subst ho; exact CompRVariantFree38.encrypt_next_split38_eq (some (e, c')) hm₀ hmid rfl
  dsimp only [tr₁, m₀, tr₂, stA] at henc
  rw [CompRVariantFree38.runVis_split38_eq hNe hpre hmid hpost,
      CompRVariantFree38.aliceStart_vis_eq, CompRVariantFree38.encrypt_vis_eq, henc]
  unfold encVis
  simp only [↓reduceIte, List.filter_append, filter_send_aliceVis_take_nil',
    filter_send_encDraws_nil', List.nil_append]
  unfold encSend; rw [CompPrefixInvEnc.lastSent_encNextTr]; simp

private theorem received_split38_handles_eq' {tr₁ : ExecTrace} {a b : Participant}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {m₀ : Move} {mid : List Move}
    (hm₀ : m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ a b o) :
    received (runMoves mid (m₀.next tr₁)).1 [tr₁.length + 3, tr₁.length + 4] = [o.ek, o.ct] := by
  have hek₀ : NetMsgAt o.ek (tr₁.length + 3) (m₀.next tr₁) := by
    rw [hm₀]; exact CompPrefixInvAlice.netMsgAt_ek_iniAliceStartTr tr₁ a b o
  have hct₀ : NetMsgAt o.ct (tr₁.length + 4) (m₀.next tr₁) := by
    rw [hm₀]; exact CompPrefixInvAlice.netMsgAt_ct_iniAliceStartTr tr₁ a b o
  have hek := CompPrefixInvAlice.getMessageSentAt_of_netMsgAt
    (at?_le_some (CompPrefixInvEnc.runMoves_le mid (m₀.next tr₁)) hek₀)
  have hct := CompPrefixInvAlice.getMessageSentAt_of_netMsgAt
    (at?_le_some (CompPrefixInvEnc.runMoves_le mid (m₀.next tr₁)) hct₀)
  simp [received, hek, hct]

private theorem getLast?_append_singleton' :
    ∀ (xs : List DY.Bytes) (y : DY.Bytes), (xs ++ [y]).getLast? = some y
  | [], _ | [_], _ => rfl
  | _ :: b :: xs, y => getLast?_append_singleton' (b :: xs) y

private theorem prefixTerms_split38_swap_eq_of_init_send_poly
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} (hNe : r.alice ≠ r.bob)
    (hmev : MatchesEventsClassical interp r S g (setupTrace r) ss [.run evInit, .run evSend] vis)
    (ho : o = CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
      (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o)
    (htr : runTraceMoves r (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post) = runTrace r ss)
    (hpre_vis : prefixTerms r (runTrace r ss) (runVis r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)) =
      prefixTerms r (runTrace r ss) vis)
    (hpt_vis : plaintextTerms (runVis r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)) =
      plaintextTerms vis) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    prefixTerms r (runTrace r ss) (runVis r (pre ++ m₀ :: mid ++
      Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post)) =
    prefixTerms r (runTrace r ss) vis := by
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  have hpt' := (plaintextTerms_split38_swap_eq hNe (some (e, c'))
    (some (tr₁.length + 3, tr₁.length + 4)) hpre hmid hpost).trans hpt_vis
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have hv_send_eq : ∃ tr_s₁ stateIdx ek ct msg,
      tr_s₁ ≤ runTrace r ss ∧ pendingPreKey tr_s₁ stateIdx = some (ek, ct) ∧
      (vis.filter (·.kind == .send)).flatMap (·.terms) = [ek, ct, msg] := by
    generalize h0 : evInit = e0 at hmev
    generalize h1 : evSend = e1 at hmev
    cases hmev with
    | run0 _ hrej _ => subst h0; exact False.elim (hrej [] rfl)
    | @run1 _ _ pre₀ s₀ ss₁ _ _ v₀ vs₁ _ hrm₀ hmev₁ =>
      subst h0
      cases hmev₁ with
      | run0 _ hrej _ => subst h1; exact False.elim (hrej CompRPlantWire.sentWireBytes rfl)
      | @run1 _ _ pre₁ s₁ ss₂ _ _ v₁ vs₂ _ hrm₁ hmev₂ =>
        subst h1
        have hnil : vs₂ = [] := by cases hmev₂; rfl
        subst hnil
        have hv₀ := CliEventBridge.runMatches_filter_send_init rfl hrm₀
        obtain ⟨stateIdx, _, _, msg, _, _, hwrap_fn, _⟩ :=
          CliEventBridge.runMatches_filter_send_send rfl hrm₁
        obtain ⟨ek, ct, hppk, hv₁⟩ := hwrap_fn runWrapped_evSend
        have htr_ss : runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂)) =
            runSteps ss₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) := by
          unfold runTrace
          rw [runSteps_append_eq, runSteps, runSteps_append_eq, runSteps]
        have hle : runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))) ≤
            runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂)) := by
          rw [htr_ss]; exact DY.Trace.le_trans _ _ _ (step_le_next' s₁ _) (runSteps_le' ss₂ _)
        refine ⟨_, stateIdx, ek, ct, msg, hle, hppk, ?_⟩
        rw [List.append_nil, List.filter_append, hv₀, hv₁]; rfl
  obtain ⟨tr_s₁, stateIdx, ek, ct, msg, hle, hppk, hvis_send⟩ := hv_send_eq
  rw [← htr] at hle
  obtain ⟨d, a', b', ikA, ikB, spk, pqpk, opk, keys, hEv⟩ :=
    exists_aliceDone_of_pendingPreKey' hle hppk
  obtain ⟨_, rfl, rfl, _⟩ := aliceDone_split38_pin_full hNe ho hpre hmid hpost hm₀ hEv
  have hsend_ms := sendTerms_split38_eq' hNe ho hpre hmid hpost hm₀
  have hsend_eq := CliEventBridge.sendTerms_eq_of_prefixTerms_eq hpre_vis hpt_vis
  have hlist_eq : received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)] =
      [o.ek, o.ct, msg] := by
    rw [← hsend_ms, hsend_eq, hvis_send]
  have hlast := congrArg List.getLast? hlist_eq; rw [getLast?_append_singleton'] at hlast
  change some (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) = some msg at hlast
  have hmsg : CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2) = msg := Option.some.inj hlast
  have hsend_ms' := sendTerms_split38_eq' hNe ho hpre hmid hpost' hm₀; dsimp only at hsend_ms'
  rw [received_split38_handles_eq' hm₀, hmsg] at hsend_ms'
  exact CliEventBridge.prefixTerms_eq_of_sendTerms_eq (hsend_ms'.trans hvis_send.symm) hpt'

private theorem list_eq_three_splits {α : Type} {a b c x : α} {xs ys : List α}
    (h : [a, b, c] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b, c]) ∨
    (xs = [a] ∧ x = b ∧ ys = [c]) ∨
    (xs = [a, b] ∧ x = c ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · simp at h

private theorem kind_ne_leak_of_forall2_rng {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {ps : List HwBytes} {ds : List VisEntry},
      List.Forall₂ (fun p v => BytesMatchEntry interp r S g .rng p v none) ps ds →
      ∀ u ∈ ds, u.kind ≠ .leak
  | _, _, .nil, _, hu => by cases hu
  | _, _, .cons hpv hrest, _, hu => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hk : VisEntry.kind _ = VisEventKind.rng := hpv.1.symm
      rw [hk]; decide
    · exact kind_ne_leak_of_forall2_rng hrest _ hu'

theorem spec_half_real3Call_of_gen
    (w : PQXDHSpqrSetup) (msg38 accOut : HwBytes) {p : PreKeyFields}
    (hw : SameSetupAsHB w)
    (hhead38 : msg38.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hp : parsePreKeyWire msg38 = some p)
    (hNoAccept : ∀ (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
        (r : ProtocolSetup)
        (S : OpaqueSymbolSemantics) (g : Ghost)
        (pre mid post : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles)
        (shown cl e c' : Nat),
      CliSetupMatchesRealPinned w iw r →
      RealSpqrSemantics S →
      let tr₁ := (runMoves pre (setupTrace r)).1
      let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
      let tr₂ := (runMoves mid (m₀.next tr₁)).1
      let ms := pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
      MovesFrom InvisibleNoEffect (setupTrace r) pre →
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid →
      MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post →
      m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o →
      (∀ m ∈ ms, m.isSetup = false) →
      (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability →
      CompSetupSecrecy.NoBrk r ms →
      (∀ v ∈ runVis r ms, v.kind ≠ .leak) →
      RealCoins38 iw.1 S g tr₁ tr₂ cl →
      ∀ {b' a' : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
        {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
        {pqIdx : Nat} {spqrMsgIdx : UInt32}
        (wb : CompSetupSecrecy.BobStartOk (runTraceMoves r ms) b' a' kh regA mh pqIdx spqrMsgIdx),
        wb.ikAPk = o.ikA → wb.ek = o.ek → wb.ct = o.ct → wb.keys = o.keys →
        PreKeyRecvMatches iw.1 r S g msg38 [wb.ek, wb.ct, wb.raw] → False)
    (hNoBsc : ∀ (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
        (r : ProtocolSetup)
        (S : OpaqueSymbolSemantics) (g : Ghost)
        (blk₁ : List MachineEvent)
        (pre mid post : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles)
        (shown cl e c' : Nat),
      CliSetupMatchesRealPinned w iw r →
      RealSpqrSemantics S →
      let tr₁ := (runMoves pre (setupTrace r)).1
      let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
      let tr₂ := (runMoves mid (m₀.next tr₁)).1
      let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
      let ms₀ := pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
      let ms' := pre ++ m₀ :: mid ++
        .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: post
      MovesFrom InvisibleNoEffect (setupTrace r) pre →
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid →
      MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post →
      m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o →
      NetMsgAt o.ek (tr₁.length + 3) tr₂ →
      NetMsgAt o.ct (tr₁.length + 4) tr₂ →
      o.ek.AttackerKnows (runTraceMoves r ms₀) →
      o.ct.AttackerKnows (runTraceMoves r ms₀) →
      (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)).AttackerKnows (runTraceMoves r ms₀) →
      CompRPreKeyWire.SendMatchesMoves iw.1 r S g CompRPlantWire.sentWireBytes
        (received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)]) →
      ExplainsMoves iw.1 r S
        Witnesses.Cheval26SmallSubgroupHighBitComp.who
        Witnesses.Cheval26SmallSubgroupHighBitComp.ok g ms₀
        ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) →
      RealCoins38 iw.1 S g tr₁ tr₂ cl →
      ∃ x ∈ preKeyRepresentations iw.1 r S g ms' msg38,
        ¬ BobStartCollision iw.1 r S g ms' p x) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w)
      (cliEventsGen msg38 accOut) := by
  intro (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  have hc : ExternContractsHoldCli iw.1 := hfit.1.2.1
  have hReal : RealPrimsMatch iw.1 := hfit.1.2.2
  have hno_recv₂ : ∀ ev' out', CliEvent.run ev' ∈ [CliEvent.run evInit, .run evSend] →
      (∃ peer, ev'.cmd = .recv peer) → ev'.exit = some (0, out') → False := by
    intro ev' out' hev' ⟨_, hcmd'⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
    rcases hev' with h | h
    · injection h with h'; subst h'; cases hcmd'
    · injection h with h'; subst h'; cases hcmd'
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) (hSpqr : RealSpqrSemantics S) hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · have hex_cl := explainsClassical_of hex (breakFree_cliEventsGen msg38 accOut)
    obtain ⟨ss₀₁, vis₀₁, s₂, v₂, ids₂, hex₀₁, hrm₂⟩ := peel_explainsClassical_3call hex_cl
    have hnrc₂ : ¬ ReadCollisionCliClassical iw.1 r S g ss₀₁ [.run evInit, .run evSend] :=
      not_readCollisionCliClassical_of_no_recv hno_recv₂
    have hbob_nil : bobDoneBaseKeys (runTrace r ss₀₁) = [] :=
      bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hwf.1 hex₀₁.2.2.2 hno_recv₂
    obtain ⟨τ, ms, hex_cli, _, hnb, htr, _, _, _⟩ :=
      xlate_inv_with_noBrk hwf schedFits_evInit_evSend hex₀₁ hnrc₂
    obtain ⟨blk₁, hτ, hcs₁, _⟩ :=
      CliCoinSplit.explainsCli_init_send_decomp (by decide) cliCoins0_length hex_cli
    rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ; subst hτ
    obtain ⟨pre, mid, post, hb, shown, cl, e, c', hms, hpre, hmid, hpost, hm₀,
      _, _, _, _, _, _, _, hex_mv, hpins⟩ :=
      realPrefix38_decomp hw hfit hSpqr hnb hcs₁ hex_cli
    subst hms
    rw [← htr] at hrm₂ hbob_nil
    obtain ⟨_, _, hfits₂, _, hok₂, _, hv₂_eq, inp, drs, outs, hv₂_split, hinp, hdrs, houts,
      _, hpath₂⟩ := hrm₂
    dsimp only [evRecvGen, OutputsMatch] at hfits₂ hinp houts hpath₂
    obtain ⟨v_acc, rfl, hv_acc_m⟩ := houts
    match hs₂ : s₂ with
    | .messageDecrypt .. =>
      obtain ⟨ek, hek, _⟩ := hpath₂ p hp
      rw [hbob_nil] at hek; cases hek
    | .messageDecryptSkipped .. =>
      obtain ⟨ek, hek, _⟩ := hpath₂ p hp
      rw [hbob_nil] at hek; cases hek
    | .bobStart b' a' kh regA mh pqIdx spqrMsgIdx =>
      let ms₀ := pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post
      let tr₀ := runTraceMoves r ms₀
      let shown_bob :=
        (bobVis tr₀ ((Step.bobStart b' a' kh regA mh pqIdx spqrMsgIdx).next tr₀) mh
          (bobOpkPk b' kh tr₀)).length
      have hm_vis := step_bobStart_vis_eq b' a' kh regA mh pqIdx spqrMsgIdx
        tr₀ (runWrapped (evRecvGen msg38 accOut)) hok₂
      rw [← hv₂_eq, hv₂_split] at hm_vis
      have hv_acc_in : v_acc ∈
          (Move.bobStart b' a' kh regA mh pqIdx spqrMsgIdx shown_bob).vis tr₀ := by
        rw [hm_vis]; simp
      obtain ⟨wb⟩ := CompSetupSecrecy.bobStart_accept_ok hv_acc_in hv_acc_m.1.symm
      have hnoleak_v₂ : ∀ v ∈ inp :: (drs ++ [v_acc]), v.kind ≠ .leak := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · have hk : VisEntry.kind v = VisEventKind.recv := hinp.1.symm
          rw [hk]; decide
        · rcases List.mem_append.mp hv' with hdr | hacc
          · obtain ⟨_, _, _, hf2⟩ := hdrs
            exact kind_ne_leak_of_forall2_rng hf2 v hdr
          · rcases List.mem_singleton.mp hacc with rfl
            have hk : VisEntry.kind v = VisEventKind.accept := hv_acc_m.1.symm
            rw [hk]; decide
      have hm0_ev : EventMatchesEntry iw.1 r S g (.recv msg38) inp :=
        Symbolic.Proofs.Swarm.UA.XlateSteps.eventMatchesEntry_of_bytesMatchEntry (e := .recv msg38) hinp
      have hpm := wb.preKeyRecvMatches_of_vis hm_vis hnoleak_v₂ hm0_ev
      have hnoleak_ms : ∀ v ∈ runVis r
          (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
            Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
              ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
                (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post),
          v.kind ≠ .leak := by
        refine CompSetupSecrecy.crit_noleak_of_forall2 ?_ hex_mv.1.2.2.2.2.2
        intro ev hev
        rcases List.mem_append.mp hev with h0 | h1
        · rcases List.mem_cons.mp h0 with rfl | h0'
          · dsimp only [eventKind]; decide
          · rcases List.mem_cons.mp h0' with rfl | hrs
            · dsimp only [eventKind]; decide
            · rw [CompRX0SS38.rsT_kind ev (List.mem_cons_of_mem _ hrs)]; decide
        · obtain ⟨_, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hcs₁
          rcases List.mem_cons.mp h1 with rfl | h1'
          · dsimp only [eventKind]; decide
          · rcases List.mem_append.mp h1' with hr | hs
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; dsimp only [eventKind]; decide
            · rcases List.mem_singleton.mp hs with rfl; dsimp only [eventKind]; decide
      obtain ⟨_, _, _, _, _, _, j, _, _, hAlice, _⟩ :=
        wb.aliceMatch_and_ek_dhPk_of_no_leak hwf.1 hex_mv.1.2.1.2.1
          hex_mv.1.2.1.2.2.1.1 hnoleak_ms hnb
      obtain ⟨hikA_eq, hek_eq, hct_eq, hkeys_eq⟩ :=
        aliceDone_split38_pin_full hwf.1 rfl hpre hmid hpost hm₀ hAlice
      exact hNoAccept iw r S g pre mid post hb shown cl e c' hfit hSpqr
        hpre hmid hpost hm₀ hex_mv.1.2.1.2.1 hex_mv.1.2.1.2.2.1.1 hnb hnoleak_ms
        hpins wb hikA_eq hek_eq hct_eq hkeys_eq hpm
    | .network .. | .registerIdentity .. | .registerCorruptIdentity .. | .genSignedPrekey ..
    | .genPQPrekey .. | .genOneTimePrekey .. | .aliceStart .. | .messageEncrypt ..
    | .messageEncryptAbort .. | .exposeKey .. | .exposeSpqr .. | .exposeSkipped ..
    | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK ..
    | .breakDH | .breakKEM | .invertDH .. | .invertKEM .. =>
      cases hfits₂
  · rcases hcol with ⟨evs₁, ev, evs₂, g, ss, vis, hevs, hex_raw, hnec_raw⟩
    have hpt_lt32 : evSend.input.length < 32 := by
      dsimp only [evSend]
      rw [ptB_eq_ptMsg35,
          Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ptMsg35_length]
      decide
    rcases list_eq_three_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real hc hReal hwf rfl rfl hpt_lt32
        ⟨[], evInit, [.run evSend], g, ss, vis, rfl, hex_raw, hnec_raw⟩
    · injection hev with hev'; subst hev'
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real hc hReal hwf rfl rfl hpt_lt32
        ⟨[.run evInit], evSend, [], g, ss, vis, rfl, hex_raw, hnec_raw⟩
    · injection hev with hev'; subst hev'
      have hbf₂ : BreakFree [.run evInit, .run evSend] :=
        breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
      have hex := explainsClassical_of hex_raw hbf₂
      have hcol_recv := nextEventCollidesClassical_of hbf₂ hnec_raw
      have hnrc₂ : ¬ ReadCollisionCliClassical iw.1 r S g ss [.run evInit, .run evSend] :=
        not_readCollisionCliClassical_of_no_recv hno_recv₂
      rcases hmsg : msg38 with _ | ⟨tag, body⟩
      · rw [hmsg] at hp; cases hp
      · have htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
          intro h; apply hhead38; rw [hmsg, h]; rfl
        have hbob_nil : bobDoneBaseKeys (runTrace r ss) = [] :=
          bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hwf.1 hex.2.2.2 hno_recv₂
        dsimp only [NextEventCollidesClassical, evRecvGen] at hcol_recv
        rw [hmsg] at hcol_recv
        rcases hcol_recv.2 with ⟨htag_eq, _⟩ | ⟨p', hp', ⟨⟨ek, hek, _⟩, _⟩ | ⟨_, hpk⟩⟩
        · exact htag htag_eq
        · rw [hbob_nil] at hek; cases hek
        · rw [← hmsg, hp] at hp'; injection hp' with hp_eq; subst hp_eq
          obtain ⟨τ, ms, hex_cli, _, hnb, htr, hsalts, hpre_vis, hpt_vis⟩ :=
            xlate_inv_with_noBrk hwf schedFits_evInit_evSend hex hnrc₂
          obtain ⟨blk₁, hτ, hcs₁, _⟩ :=
            CliCoinSplit.explainsCli_init_send_decomp (by decide) cliCoins0_length hex_cli
          rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ; subst hτ
          obtain ⟨pre, mid, post, hb, shown, cl, e, c', hms, hpre, hmid, hpost, hm₀,
            _, hek₂, hct₂, hekK, hctK, hencK, hsm, hex_mv, hpins⟩ :=
            realPrefix38_decomp hw hfit hSpqr hnb hcs₁ hex_cli
          subst hms
          obtain ⟨x, hx, hnbsc⟩ := hNoBsc iw r S g blk₁ pre mid post hb shown cl e c'
            hfit hSpqr hpre hmid hpost hm₀ hek₂ hct₂ hekK hctK hencK hsm hex_mv hpins
          let tr₁ := (runMoves pre (setupTrace r)).1
          let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
          let tr₂ := (runMoves mid (m₀.next tr₁)).1
          let ms' := pre ++ m₀ :: mid ++
            .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
              (some (tr₁.length + 3, tr₁.length + 4)) :: post
          have htr' : runTraceMoves r ms' = runTrace r ss :=
            (CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
              (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
              (some (tr₁.length + 3, tr₁.length + 4))).symm.trans htr
          have hsalts' : honestSalts r ms' = honestSaltsOf r ss :=
            (honestSalts_split38_swap_eq r pre mid post m₀ r.alice (tr₁.length + 8) cl
              (tr₂.length + 2) (some (e, c'))
              (some (tr₁.length + 3, tr₁.length + 4))).symm.trans hsalts
          have hpre' : prefixTerms r (runTrace r ss) (runVis r ms') =
              prefixTerms r (runTrace r ss) vis :=
            prefixTerms_split38_swap_eq_of_init_send_poly hwf.1
              hex.2.2.2 rfl hpre hmid hpost hm₀ htr hpre_vis hpt_vis
          have hpt' : plaintextTerms (runVis r ms') = plaintextTerms vis :=
            (plaintextTerms_split38_swap_eq hwf.1 (some (e, c'))
              (some (tr₁.length + 3, tr₁.length + 4)) hpre hmid hpost).trans hpt_vis
          have hx_on : x ∈ preKeyRepresentationsOn iw.1 r S g (runTrace r ss) (tag :: body) := by
            rw [← hmsg]; rwa [← Symbolic.Proofs.Swarm.UA.XlateSteps.preKeyRepresentations_eq htr']
          exact hnbsc ((Symbolic.Proofs.Swarm.UA.XlateSteps.bobStartCollision_iff
            htr' hsalts' hpre' hpt').mpr (hpk.2 g ss vis hex hnrc₂ x hx_on))

/-! ## 10. One-Shot `MemoCollisionOn` Closer on `ms'` Using `noCandCollision38Bool` -/

theorem not_memoCollisionOn_ms'_of_extraCands
    {w : PQXDHSpqrSetup} {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat}
    {extraCs : List CandEntry} {newTerms : List DY.Bytes}
    (hw : SameSetupAsHB w)
    (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hns₀ : ∀ m ∈ pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post,
      m.isSetup = false)
    (hreach₀ : (runTraceMoves r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)).Reachable
      DY.Libsignal.Composed.reachability)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (hpins : RealCoins38 iw.1 S g (runMoves pre (setupTrace r)).1
      (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
        (runMoves pre (setupTrace r)).1)).1 cl)
    (hNew : ∀ t ∈ newTerms,
      ListCovers
        ([randTerm ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1).length 32])
        (shapeFn38 iw.1 S g (runMoves pre (setupTrace r)).1
          (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1 cl)
        (allDagCands38 ++ extraCs)
        (gamma' iw.1 S g t).memo)
    (hcheck : noCandCollision38Bool extraCs = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    ¬ MemoCollisionOn iw.1 r S g (fun u => u.AttackerKnows (runTraceMoves r ms'))
        (runTraceMoves r ms') (runVis r ms') newTerms [] := by
  intro tr₁ m₀ tr₂ ms'
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hA : r.alice = "alice" := hfit.2.2.1
  have hB : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = false := by
    have h := hfit.1.1.2.1
    rw [hw.hopk] at h
    exact h
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have htr_eq := CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
    (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
  have hns' : ∀ m ∈ ms', m.isSetup = false := by
    intro m hm
    simp only [ms', List.mem_append, List.mem_cons] at hm
    rcases hm with (hm_pre | rfl | hm_mid) | rfl | hm_post
    · exact hns₀ m (by simp [hm_pre])
    · exact hns₀ m₀ (by simp [m₀])
    · exact hns₀ m (by simp [hm_mid])
    · rfl
    · exact hns₀ m (by simp [hm_post])
  have hreach' : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability :=
    htr_eq ▸ hreach₀
  have ho_canon := canonicalOut_eq_iniAliceOut hNe tr₁
  have hstA_canon := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  have hsts : ∀ ls ∈ storedStates r (runTraceMoves r ms'),
      ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
             ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
        List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
    intro ls hls
    rcases CompRVariantFree38.storedStates_split38_cases rfl hpre hmid hpost' hm₀ hls with h1 | h2
    · rw [h1]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA hstA_canon).symm ▸
        List.mem_cons_self
    · rw [h2]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA
        (congrArg (fun s => CompPrefixInvEnc.encSt tr₂ s cl) hstA_canon)).symm ▸
        List.mem_cons_of_mem _ List.mem_cons_self
  have hsends : ∀ t ∈ ((runVis r ms').filter (·.kind == .send)).flatMap (·.terms),
      t ∈ proxyRoots38 tr₁ tr₂ cl := by
    intro t ht
    obtain ⟨v, hv_f, htv⟩ := List.mem_flatMap.mp ht
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rcases CompRVariantFree38.send_terms_split38_mem hNe rfl hpre hmid hpost' hm₀
        hv_mem (beq_iff_eq.mp hv_k) htv with rfl | rfl | rfl
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · have henc_eq : CompPrefixInvEnc.encOut tr₂
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) =
        CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl (tr₂.length + 2) :=
        congrArg (fun s => CompPrefixInvEnc.encOut tr₂ s cl (tr₂.length + 2)) hstA_canon
      rw [henc_eq]; dsimp only [proxyRoots38]; simp
  have hpts : plaintextTerms (runVis r ms') = [randTerm tr₂.length 32] := by
    unfold plaintextTerms
    have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8)
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
    rw [CompRVariantFree38.runVis_split38_eq hNe hpre hmid hpost',
        CompRVariantFree38.aliceStart_vis_eq, CompRVariantFree38.encrypt_vis_eq, henc,
        List.filter_append]
    have hf0 : ((aliceVis tr₁ (m₀.next tr₁) hb).take shown).filter (·.kind == .pt) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      rcases Symbolic.Swarm.CREF.xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;>
        (rw [hk]; decide)
    rw [hf0, List.nil_append]
    unfold encVis encSend
    rw [CompPrefixInvFresh.newRandoms_encNextTr, CompPrefixInvEnc.lastSent_encNextTr]
    have hcl_bne : (cl != 0) = true := bne_iff_ne.mpr hpins.hcl
    simp [encDraws, hcl_bne, rngEntry]; rfl
  have hb' : noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true :=
    (noCandCollision38Bool_eq extraCs).symm.trans hcheck
  exact not_memoCollisionOn_of_candHsBool_subset (newPts := [])
    hsts (fun _ hls => trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ cl hls) hsends
    (storedSecrets_sub_proxyRoots38 tr₁ tr₂ cl hNe hopk hA hB hns' hreach')
    hpts (by intro t ht; rcases List.mem_singleton.mp ht with rfl; dsimp only [proxyRoots38]; simp)
    (by simpa using listCovers_flatMap_of_forall hNew)
    (listCovers_proxyRoots38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    (anchors_mem_anchorSfxs38 hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    hb'

/-! ## 11. Reusable 3-Call Direct-ELF Real-Primitive `ImplHalf` (`ss_impl_half_real_of_three_calls_elf`) -/

section ImplHalfReal3Call

open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real bobFiles_real_eq
   cliSetupMatchesRealPinned_of_plausible commonFiles_alice_real_eq compRecordsReal
   compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn
   realAliceBaseFiles_eq_ssAliceBaseFiles realBobBaseFiles_eq_ssBobBaseFiles
   realBundle_eq_ssBundle ssInp0_eq_mkInp validRealCall0Files_alice_records_ne_none
   validRealCall0Files_cliFilePath validRealCall0Files_of_validCall0Files
   validRealCall0Files_scrub_bounded validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files canonicalPreKey_head_ne_whisper canonicalPreKey_of_check checkCanonicalPreKey
   checkRecvStdinBounded cliCoins0_eq_ssC0Coins cB_eq_ssC1Coins invertsGuarded_of_noInverts
   mkInp mkTurn ptB_eq_ssC1Pt scrubList scrub_filesOf_eq_filesOf_scrubList
   sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out ssAliceBaseFiles ssBobBaseFiles ssBundle
   ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2
   ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

private theorem nat_repr_one' : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem ssInp1_eq_mkInp' (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one']

private theorem ssInp2_eq_mkInp' (w : PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one']

/-- Generic 3-call (`init`, `send`, `recv`) direct-ELF real-primitive `ImplHalf` builder on
`elfRel` with zero `RealHooksAgreeOnInput` obligations and zero changes to `Files.lean` or
`ImplTrace.lean`. -/
theorem ss_impl_half_real_of_three_calls_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9) (hw : w.withOpk = false)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : RunEvent}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody CompSmallSubgroupTrace.sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (ssOut1 files1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (ssOut2 c2Out files2)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H evs := by
  have hv0 : ValidRealCall0Files files0 = true := validRealCall0Files_of_validCall0Files hValid0
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hopk_r : r.withOpk = false := hw
  have hFits : CliSetupMatchesRealPinned w (interp, realCliHooks) r :=
    cliSetupMatchesRealPinned_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← hEvs]
    have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles w :=
      (bobFiles_real_eq hPlaus hReal hSpkId hKpkId hw).trans
        (realBobBaseFiles_eq_ssBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      exact (List.mem_append.mp hx).elim
        (commonFiles_bob_cliFilePath hwf.1 x)
        (bobPreKeyFiles_cliFilePath hopk_r hSpkId hKpkId x)
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← hBobEq]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        exact (List.mem_append.mp hx).elim
          (commonFiles_bob_cliFilePath hwf.1 x)
          (bobPreKeyFiles_cliFilePath hopk_r hSpkId hKpkId x)
      · intro x hx
        exact (List.mem_append.mp hx).elim
          (commonFiles_bob_bounded hc.1 hwf x)
          (bobPreKeyFiles_bounded hc.1 hwf hopk_r x)
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
    have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : CompRX0SS38.bunBytes = bundleFast := by rw [CompRX0SS38.bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hv0)]
      rfl
    have hVal1 : ValidCall interp r t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, validRealCall0Files_scrub_bounded hv0, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hv0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
      rw [ssInp1_eq_mkInp']
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hv0)
        (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hv0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles w))
      (sentBody ssC1Out).toList false
    have hAfter1 : t1.after r ssCall1 0 ssC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real rfl rfl
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 (ssCall2 c2Msg ssC2Coins) := by
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hHeadNe :=
        Cheval26SmallSubgroupHighBitComp443.ImplTrace.canonicalPreKey_head_ne_whisper
          (canonicalPreKey_of_check hCanon)
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, ?_⟩⟩
      intro q hq
      have hPq2' := hPq2 q hq
      rwa [sentWireSS_eq_ssC1Out] at hPq2'
    have hInp2 : InputsFor (ssCall2 c2Msg ssC2Coins) (t2.dirs "bob")
        (ssInp2 w c2Msg ssC2Coins) := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [ssInp2_eq_mkInp']
      exact inputsFor_of_cliFilePaths (ssCall2 c2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf hopk_r x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← hEv1, ← hEv2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    exact CliTraces.done _
  · rw [← hEvs]
    apply invertsGuarded_of_noInverts
    unfold evInit evSend
    cases hEv2
    rfl

end ImplHalfReal3Call

end Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
