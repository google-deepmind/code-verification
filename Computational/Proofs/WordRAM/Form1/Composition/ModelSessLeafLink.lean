/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness -- proof-setup: allow-public-import mprimTightBudget appears in MPrimSessHonest
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import SessLeafMPrimLinkB, BhMPrimOrGameRAMWithin, sessMPrimLeafPredsEqOn, deqOnAnsAt, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn, reSampR2 appear in CompiledHaltedPrefixForNative
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs appears in public bridge theorems
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.ClassesInst

/-!
# Native Bank-`3` + Banks-`4..11` Session-Mixture Linker Interfaces (`ModelSessLeafLink`, SC6)

Untrusted, proofs only (`Computational/Proofs/`). Provides `SessMixMapsPurePreds`,
`sessMPrimLeafPredsEqOn_closedW`, `sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs`, joint
couplings (`deq_bind_of_joint`, `reSampR2_joint_prefixRed`), honest-answer predicates
(`SessHonestAns`, `MPrimSessHonest`), and the native 2-stage prefix/session chain interfaces.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalRAMPhase ramLinkFactor ramLoad ramProgramBits ramQueryPreOK ramStepWithin
  stepFuel supportAnsAt)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames (PRFPRNG)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSM (Fig8Adv)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (lMultiWireRedOfIds lWire)
open _root_.CryptoGames.SM (MakesAtMostQueries RecvResult admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes Fig8AdvDF FsMaps SessAdv SessionMaps bhE2ECostBudgetByKindN
  bhE2ECostBudgetMin bhKindCounts configRefuseEarlyBobCorr paramsIdsWithSpqr prefixAdvAvg
  prefixPrfAvg prefixPrgAvg sessionSchemeFixedSpk spkSwapHybridCount stageOneAsProbComp
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG SessPrimArgs
  SessionRAMFamily modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2
  prefixWire sessionRAMTimeMax sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  modelAddrBudget modelSessMPrimCap modelTimeSess mprimAnsBudget sessionDescH sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv)
open _root_.ReductionDsl (Mid isGameQuery)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval2_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  BhMPrimOrGameRAMWithin bhAnsBudgetTight deqOnAnsPred restrictAnsPred sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  stageOne_reSampR2_deq)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded RAMPhaseHaltsAt
  RAMStage2DoneHaltsByKind supportHonest)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (FsPrivMixInPreds
  FsSlotAuthMixInPreds SessLeafPreds SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.AbstractBridge (multiWireBranch_congr_advEqW_slot
  multiWireBranch_prefixAdvAvg_congr slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.ClassesInst (gRedBounded_eval_inr
  refuseCorrB0_makesAtMostQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes FsAgreeW FsCongrW
  FsPres PrgEq SessAgreeW SessCongrW SessPres WFits advEq_prefixAdvAvg_of_support
  prgEq_prefixPrgAvg_of_support)

/-! ## §1. `SessMixMapsPurePreds` & Unconditional `MakesAtMostQueries` Upgrades -/

section PureMixPreds

/-- Pure class-membership obligations for `sessionAdvantageMixAvgGMW` omitting the CKA/PRNG
`MakesAtMostQueries` conjuncts (which hold automatically on both `dslMaps` of
`v1SessionRedsHaltedClamped` and `(R o).toMaps`). -/
structure SessMixMapsPurePreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qep q : ℕ)
    (s : α → BitVec 256) (P : SessLeafPreds Pt ℓ) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim ((M o).simFig8 (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o)) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o)) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
            (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o))
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (refuseCorrB0 (A o))
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o)) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o)) ∧
        P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o))) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs) (fun o => (M o).fig8.redFSPriv i (privAdv o)) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs) (fun o => (M o).fig8.redFSPrivCoin i (privAdv o))
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) ∧
      P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) ∧
      P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        P.cka (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          P.prng (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o)) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
              (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))
  epoch0 : P.rootPrg (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o)))
  uniformStart : P.rootPrg (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))
  spkLeak : P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.spkLeakRed (s o) (A o))
  spkLeakU :
    P.extractPrf (prefixPrfAvg oa fun o =>
      (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
  hop2Prg :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.expandPrg (prefixPrgAvg oa fun o => (M o).spk.hop2PrgRedK j (s o) (A o))
  hop2Prf :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.hop2PrfRedK j (s o) (A o))

private theorem isQueryBoundP_prefixAdvAvg {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : (unifSpec + spec).Domain → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u))
    (oa : ProbComp α) (D : α → OracleComp (unifSpec + spec) β) {m : ℕ}
    (hD : ∀ o ∈ support oa, (D o).IsQueryBoundP p m) :
    (prefixAdvAvg oa D).IsQueryBoundP p m := by
  unfold prefixAdvAvg
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hD a (by simp)
  | query_bind n mx ih =>
      change ((liftM ((unifSpec + spec).query (.inl n)) : OracleComp (unifSpec + spec) _) >>=
          fun u => (liftM (mx u) : OracleComp (unifSpec + spec) α) >>= D).IsQueryBoundP p m
      rw [isQueryBoundP_query_bind_iff]
      simp only [hp n, ↓reduceIte]
      exact ⟨Or.inl not_false, fun u => ih u fun o ho => hD o (by simp; exact ⟨u, ho⟩)⟩

private theorem fwdU_inr_zero {ιW : Type} {W : OracleSpec ιW}
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hp0 : ∀ u, ¬ pOut (.inl u)) (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP pOut 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) :
    OracleComp (unifSpec + W) _).IsQueryBoundP pOut 0
  rw [isQueryBoundP_query_iff]; exact fun h => absurd h (hp0 u)

private theorem sessMixMapsInPreds_of_purePreds_dsl {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256) (qep q : ℕ)
    (P : SessLeafPreds Pt ℓ) (A : α → SessAdv ℓ)
    (hAQ : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hPure : SessMixMapsPurePreds oa ida idb qep q s P
      (fun o => dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
      A) :
    SessMixMapsInPreds oa ida idb qep q s P
      (fun o => dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
      A := by
  let M_dsl := fun o : α =>
    dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
  have hBnd := fun o : α =>
    v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  have hRefQ : ∀ o ∈ support oa, MakesAtMostQueries (refuseCorrB0 (A o)) q :=
    fun o ho => refuseCorrB0_makesAtMostQueries (A o) q (hAQ o ho)
  have evalInr {S_r : ReductionDsl.Sig} {O_r : ReductionDsl.Ops S_r} {ιW κ : Type}
      {W_r : OracleSpec ιW} {I_r : ReductionDsl.Iface S_r (unifSpec + W_r)}
      {G_r : OracleSpec κ} {Cd_r : ReductionDsl.GameCodec S_r G_r} {aOut out : ReductionDsl.Ty S_r}
      {R_r : ReductionDsl.CostedReduction O_r I_r G_r Cd_r .unit .unit aOut out}
      {mIn mOut B_r : ℕ} {pIn : (unifSpec + G_r).Domain → Prop} [DecidablePred pIn]
      {pOut : (unifSpec + W_r).Domain → Prop} [DecidablePred pOut]
      (hR : CryptoVerification.LibsignalSession.GRedBounded R_r (fun _ => 1) (fun _ => 0) mIn mOut B_r)
      {X : OracleComp (unifSpec + G_r) aOut.denote} (hX : X.IsQueryBoundP pIn mIn)
      (hpIn : ∀ t, isGameQuery t ↔ pIn t := by intro t; cases t <;> simp [isGameQuery])
      (hpOut : ∀ u, ¬ pOut (.inl u) := by intro _ h; simp at h)
      (hfwd : ∀ u, I_r.fwdU u = (query (spec := unifSpec + W_r) (.inl u) : OracleComp _ _) := by intro _; rfl) :
      (R_r.eval (fun _ => X) ()).IsQueryBoundP pOut mOut :=
    gRedBounded_eval_inr hR hX hpIn (fun u => by rw [hfwd u]; exact fwdU_inr_zero hpOut u) ()
  have mkCka : ∀ {St Cn Msg CK} (D : α → CryptoGames.CKA.Adversary St Cn Msg CK) {m},
      (∀ o ∈ support oa, CryptoGames.CKA.MakesAtMostQueries (D o) m) →
      CryptoGames.CKA.MakesAtMostQueries (prefixAdvAvg oa D) m := fun D _ hD =>
    isQueryBoundP_prefixAdvAvg (fun _ h => by simp at h) oa D hD
  have mkPrng : ∀ {St In Out} (D : α → PRFPRNG.Adversary St In Out) {m},
      (∀ o ∈ support oa, PRFPRNG.MakesAtMostQueries (D o) m) →
      PRFPRNG.MakesAtMostQueries (prefixAdvAvg oa D) m := fun D _ hD =>
    isQueryBoundP_prefixAdvAvg (fun _ h => by simp at h) oa D hD
  have hSimQ : ∀ o ∈ support oa, MakesAtMostQueries ((M_dsl o).simFig8 (refuseCorrB0 (A o))) q :=
    fun o ho => evalInr (hBnd o).2.2.2.1 (hRefQ o ho)
  have hChallQ : ∀ o ∈ support oa,
      MakesAtMostQueries ((M_dsl o).fig8.challSim ((M_dsl o).simFig8 (refuseCorrB0 (A o)))) q :=
    fun o ho => evalInr (hBnd o).2.1.1 (hSimQ o ho)
  have hPrivQ : ∀ i < (qep + 1) + 1, ∀ o ∈ support oa,
      MakesAtMostQueries ((M_dsl o).fig8.privRedB i ((M_dsl o).simFig8 (refuseCorrB0 (A o)))) q :=
    fun i hi o ho => evalInr ((hBnd o).2.1.2.1 i hi) (hSimQ o ho)
  have hDfSimQ : ∀ o ∈ support oa,
      ((M_dsl o).simDeliverForge (refuseCorrB0 (A o))).IsQueryBoundP (· matches Sum.inr _) q :=
    fun o ho => evalInr (hBnd o).2.2.2.2.1 (hRefQ o ho)
  have hChallDfQ : ∀ o ∈ support oa,
      ((M_dsl o).challSimDF ((M_dsl o).simDeliverForge (refuseCorrB0 (A o)))).IsQueryBoundP
        (· matches Sum.inr _) q :=
    fun o ho => evalInr (hBnd o).2.2.2.2.2.2.2.1 (hDfSimQ o ho)
  let hF := fun o => (hBnd o).2.1.2.2.2.2.2.2.2.2.2.2
  let hD := fun o => (hBnd o).2.2.2.2.2.2.2.2
  exact
    { fig8Auth := fun tL htL =>
        ⟨⟨mkCka _ fun o ho => ((hF o).1 tL htL _ (hChallQ o ho)).mono (by omega),
          (hPure.fig8Auth tL htL).1⟩,
         fun t ht =>
          ⟨⟨mkPrng _ fun o ho => (hF o).2.2.2.1 tL htL t ht _ (hChallQ o ho),
            ((hPure.fig8Auth tL htL).2 t ht).1⟩, ((hPure.fig8Auth tL htL).2 t ht).2⟩⟩
      fig8Priv := fun i hi =>
        let hi' := Finset.mem_range.mp hi
        ⟨fun tL htL =>
          ⟨⟨mkCka _ fun o ho => ((hF o).2.1 i hi' tL htL _ (hPrivQ i hi' o ho)).mono (by omega),
            ((hPure.fig8Priv i hi).1 tL htL).1⟩,
           ⟨mkCka _ fun o ho => ((hF o).2.2.1 i hi' tL htL _ (hPrivQ i hi' o ho)).mono (by omega),
            ((hPure.fig8Priv i hi).1 tL htL).2.1⟩,
           ⟨mkPrng _ fun o ho => ((hF o).2.2.2.2.1 i hi' tL htL _ (hPrivQ i hi' o ho)).mono (by omega),
            ((hPure.fig8Priv i hi).1 tL htL).2.2⟩⟩,
         (hPure.fig8Priv i hi).2.1, (hPure.fig8Priv i hi).2.2⟩
      hiddenSalt2 := fun t ht =>
        ⟨⟨mkCka _ fun o ho => evalInr ((hD o).1 t ht).1 (hChallDfQ o ho), (hPure.hiddenSalt2 t ht).1⟩,
         ⟨mkPrng _ fun o ho => ((hD o).2.2.2.1 t ht _ (hChallDfQ o ho)).1,
          (hPure.hiddenSalt2 t ht).2.1⟩, (hPure.hiddenSalt2 t ht).2.2⟩
      hiddenSalt3 := fun t ht =>
        ⟨⟨mkCka _ fun o ho => evalInr ((hD o).2.1 t ht).1 (hChallDfQ o ho), (hPure.hiddenSalt3 t ht).1⟩,
         ⟨mkPrng _ fun o ho => ((hD o).2.2.2.2.1 t ht _ (hChallDfQ o ho)).1,
          (hPure.hiddenSalt3 t ht).2.1⟩, (hPure.hiddenSalt3 t ht).2.2⟩
      hiddenSaltU := fun tL htL par hpar =>
        ⟨⟨mkCka _ fun o ho => evalInr ((hD o).2.2.1 tL htL par).1 (hChallDfQ o ho),
          (hPure.hiddenSaltU tL htL par hpar).1⟩,
         fun t ht =>
          ⟨⟨mkPrng _ fun o ho => ((hD o).2.2.2.2.2 tL htL par t ht _ (hChallDfQ o ho)).1,
            ((hPure.hiddenSaltU tL htL par hpar).2 t ht).1⟩,
           ((hPure.hiddenSaltU tL htL par hpar).2 t ht).2⟩⟩
      epoch0 := hPure.epoch0, uniformStart := hPure.uniformStart
      spkLeak := hPure.spkLeak, spkLeakU := hPure.spkLeakU
      hop2Prg := hPure.hop2Prg, hop2Prf := hPure.hop2Prf }

end PureMixPreds

/-! ## §2. `SessLeafPredsClosedW`, `sessMPrimLeafPredsEqOn_closedW`, and `SessionRAMLinkWAbs` Transfer -/

section LeafClosureAndRAMLink

/-- Left-closure of a `SessLeafPreds Pt ℓ` bundle under `AdvEq`, `multiWireBranch` `=ᵈ`, and
`PrgEq`. -/
structure SessLeafPredsClosedW {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (C : Crypto)
    (encT : Pt → PublicKey) (P : SessLeafPreds Pt ℓ) : Prop where
  cka : ∀ {L₁ L₂}, AdvEq L₁ L₂ → P.cka L₂ → P.cka L₁
  prng : ∀ {L₁ L₂}, AdvEq L₁ L₂ → P.prng L₂ → P.prng L₁
  chainPrg : ∀ {L₁ L₂ : PRGAdversary (BitVec 256 × BitVec 256)}, PrgEq L₁ L₂ →
    P.chainPrg L₂ → P.chainPrg L₁
  saltPrf : ∀ {L₁ L₂}, AdvEq L₁ L₂ → P.saltPrf L₂ → P.saltPrf L₁
  multiWireOtcca : ∀ {L₁ L₂},
    (∀ b, (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT L₁) =ᵈ
      (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT L₂)) →
    P.multiWireOtcca L₂ → P.multiWireOtcca L₁
  rootPrg : ∀ {L₁ L₂ : PRGAdversary (BitVec 256 × BitVec 256)}, PrgEq L₁ L₂ →
    P.rootPrg L₂ → P.rootPrg L₁
  extractPrf : ∀ {L₁ L₂}, AdvEq L₁ L₂ → P.extractPrf L₂ → P.extractPrf L₁
  expandPrg : ∀ {L₁ L₂ : PRGAdversary (BitVec 256 × BitVec 256)}, PrgEq L₁ L₂ →
    P.expandPrg L₂ → P.expandPrg L₁

/-- **Unconditional `SessLeafPredsClosedW` for `sessMPrimLeafPredsEqOn`.** -/
theorem sessMPrimLeafPredsEqOn_closedW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    (w T D q q_mprim : ℕ) :
    SessLeafPredsClosedW ℓ MP.sP.C MP.sP.encT (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim) where
  cka hEq := fun ⟨L', B_ram, hAdv, hQ, hB, hDeq⟩ => ⟨L', B_ram, hEq.trans hAdv, hQ, hB, hDeq⟩
  prng hEq := fun ⟨L', B_ram, hAdv, hQ, hB, hDeq⟩ => ⟨L', B_ram, hEq.trans hAdv, hQ, hB, hDeq⟩
  chainPrg hEq := fun ⟨B_ram, hB, hDeq⟩ => ⟨B_ram, hB, fun rc hrc => (hEq rc).trans (hDeq rc hrc)⟩
  saltPrf hEq := fun ⟨L', B_ram, hAdv, hB, hDeq⟩ => ⟨L', B_ram, hEq.trans hAdv, hB, hDeq⟩
  multiWireOtcca hEq := fun ⟨L', B_ram, hBr, hB, hDeq⟩ =>
    ⟨L', B_ram, fun b => (hEq b).trans (hBr b), hB, hDeq⟩
  rootPrg hEq := fun ⟨B_ram, hB, hDeq⟩ => ⟨B_ram, hB, fun rc hrc => (hEq rc).trans (hDeq rc hrc)⟩
  extractPrf hEq := fun ⟨L', B_ram, hAdv, hB, hDeq⟩ => ⟨L', B_ram, hEq.trans hAdv, hB, hDeq⟩
  expandPrg hEq := fun ⟨B_ram, hB, hDeq⟩ => ⟨B_ram, hB, fun rc hrc => (hEq rc).trans (hDeq rc hrc)⟩

private theorem fsSlotAuthMixInPreds_of_congrW {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    {ℓ n qR : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
    {α : Type} {C : Crypto} {encT : Pt → PublicKey} {P : SessLeafPreds Pt ℓ}
    (hCl : SessLeafPredsClosedW ℓ C encT P) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot)
    (hKcSlot : ∀ X, K.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    {oa : ProbComp α} {ida idb : α → IdentityKey} {M M' : α → FsMaps Pt ℓ}
    {A A' : Bool → Bool → α → FsAdv Pt ℓ}
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hPr : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ stage la, ∀ o ∈ support oa, AdvEqW WF.fs (A stage la o) (A' stage la o))
    (hK : ∀ stage la, ∀ o ∈ support oa, K.fs (A' stage la o))
    (hIn : FsSlotAuthMixInPreds oa ida idb qR P M A) :
    FsSlotAuthMixInPreds oa ida idb qR P M' A' := by
  have hc := fun b l o (ho : o ∈ support oa) =>
    (hAg o ho).chain (hCg o ho) (hPr o ho) (hA b l o ho) (hK b l o ho)
  exact ⟨fun j hj =>
    let hj' := Finset.mem_range.mp hj
    ⟨hCl.chainPrg (prgEq_prefixPrgAvg_of_support oa _ _ fun o ho => ((hc false _ o ho).2.2.1 j hj').symm) (hIn.1 j hj).1,
     hCl.saltPrf (advEq_prefixAdvAvg_of_support oa _ _ fun o ho => ((hc false _ o ho).2.2.2.2.2.1 j hj' _).symm) (hIn.1 j hj).2⟩,
    fun la => hCl.multiWireOtcca (fun b =>
      multiWireBranch_prefixAdvAvg_congr C ℓ encT oa _ _ b fun o ho => by
        have hpk := (hPr o ho).pubRed _ (hK true la o ho)
        obtain ⟨X₀, hX₀, hQ₀⟩ := hKcSlot _ ((hPr o ho).multiRedAuth la _ hpk)
        exact (multiWireBranch_congr_advEqW_slot C ℓ n encT (ida o, idb o) hSlotWF
          (((hCg o ho).multiRedAuth la hpk (hc true la o ho).1).trans ((hAg o ho).multiRedAuth la _ hpk)) hX₀ hQ₀ b).symm)
      (hIn.2 la)⟩

private theorem fsPrivMixInPreds_of_congrW {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    {ℓ n qR : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
    {α : Type} {C : Crypto} {encT : Pt → PublicKey} {P : SessLeafPreds Pt ℓ}
    (hCl : SessLeafPredsClosedW ℓ C encT P) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot)
    (hKcSlot : ∀ X, K.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    {oa : ProbComp α} {ida idb : α → IdentityKey} {M M' : α → FsMaps Pt ℓ}
    {A A' : α → FsAdv Pt ℓ}
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hPr : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ o ∈ support oa, AdvEqW WF.fs (A o) (A' o))
    (hK : ∀ o ∈ support oa, K.fs (A' o))
    (hIn : FsPrivMixInPreds oa ida idb qR P M A) :
    FsPrivMixInPreds oa ida idb qR P M' A' := by
  have hc := fun o (ho : o ∈ support oa) => (hAg o ho).chain (hCg o ho) (hPr o ho) (hA o ho) (hK o ho)
  exact ⟨fun j hj =>
    let hj' := Finset.mem_range.mp hj
    ⟨hCl.chainPrg (prgEq_prefixPrgAvg_of_support oa _ _ fun o ho => ((hc o ho).2.1 j hj').symm) (hIn.1 j hj).1,
     hCl.saltPrf (advEq_prefixAdvAvg_of_support oa _ _ fun o ho => ((hc o ho).2.2.2.1 j hj' _).symm) (hIn.1 j hj).2⟩,
    fun la => hCl.multiWireOtcca (fun b =>
      multiWireBranch_prefixAdvAvg_congr C ℓ encT oa _ _ b fun o ho => by
        have hpk := (hPr o ho).pubRed _ (hK o ho)
        obtain ⟨X₀, hX₀, hQ₀⟩ := hKcSlot _ ((hPr o ho).multiRed la _ hpk)
        exact (multiWireBranch_congr_advEqW_slot C ℓ n encT (ida o, idb o) hSlotWF
          (((hCg o ho).multiRed la hpk (hc o ho).1).trans ((hAg o ho).multiRed la _ hpk)) hX₀ hQ₀ b).symm)
      (hIn.2 la)⟩

private theorem sessMixMapsPurePreds_of_congrW {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    {ℓ n qep q : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {α : Type}
    {C : Crypto} {encT : Pt → PublicKey} {P : SessLeafPreds Pt ℓ}
    (hCl : SessLeafPredsClosedW ℓ C encT P) (hSlotWF : slotMultiWireAnsFit ℓ WF.slot)
    (hKcSlot : ∀ X, K.slot X → ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    {oa : ProbComp α} {ida idb : α → IdentityKey} {s : α → BitVec 256}
    {M M' : α → SessionMaps Pt ℓ} {A : α → SessAdv ℓ}
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hPr : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hRef : ∀ X, K.sess X → K.sess (refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o))
    (hIn : SessMixMapsPurePreds oa ida idb qep q s P M A) :
    SessMixMapsPurePreds oa ida idb qep q s P M' A := by
  have hK' : ∀ o ∈ support oa, K.sess (refuseCorrB0 (A o)) := fun o ho => hRef _ (hK o ho)
  have hSim := fun o (ho : o ∈ support oa) => (hAg o ho).simChain (hCg o ho) (hPr o ho) (hK' o ho)
  have hDf := fun o (ho : o ∈ support oa) => (hAg o ho).dfChain (hCg o ho) (hPr o ho) (hK' o ho)
  have hFsSlot := fun {X X' : Bool → Bool → α → FsAdv Pt ℓ}
      (hX : ∀ st la, ∀ o ∈ support oa, AdvEqW WF.fs (X st la o) (X' st la o))
      (hKX : ∀ st la, ∀ o ∈ support oa, K.fs (X' st la o)) =>
    fsSlotAuthMixInPreds_of_congrW (ida := ida) (idb := idb) hCl hSlotWF hKcSlot
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hPr o ho).fs) hX hKX
  have hFsPriv := fun {X X' : α → FsAdv Pt ℓ}
      (hX : ∀ o ∈ support oa, AdvEqW WF.fs (X o) (X' o))
      (hKX : ∀ o ∈ support oa, K.fs (X' o)) =>
    fsPrivMixInPreds_of_congrW (ida := ida) (idb := idb) hCl hSlotWF hKcSlot
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hPr o ho).fs) hX hKX
  have hAdv := fun {ι : Type} {spec : OracleSpec ι} {β : Type} {Q : OracleComp (unifSpec + spec) β → Prop}
      (hQ : ∀ {L₁ L₂}, AdvEq L₁ L₂ → Q L₂ → Q L₁) {D₁ D₂ : α → _}
      (h : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) =>
    hQ (advEq_prefixAdvAvg_of_support oa _ _ fun o ho => (h o ho).symm)
  have hPrg := fun {Q : PRGAdversary (BitVec 256 × BitVec 256) → Prop}
      (hQ : ∀ {L₁ L₂}, PrgEq L₁ L₂ → Q L₂ → Q L₁) {D₁ D₂ : α → _}
      (h : ∀ o ∈ support oa, PrgEq (D₁ o) (D₂ o)) =>
    hQ (prgEq_prefixPrgAvg_of_support oa _ _ fun o ho => (h o ho).symm)
  exact
    { fig8Auth := fun tL htL =>
        ⟨hAdv hCl.cka (fun o ho => ((hCg o ho).fig8.redCKAAuth tL htL (hSim o ho).2.2.2.1 (hSim o ho).2.2.1).trans
            ((hAg o ho).fig8.redCKAAuth tL htL _ (hSim o ho).2.2.2.1)) (hIn.fig8Auth tL htL).1,
         fun t ht =>
          ⟨hAdv hCl.prng (fun o ho => ((hCg o ho).fig8.redPRNGAuth tL htL t ht (hSim o ho).2.2.2.1 (hSim o ho).2.2.1).trans
              ((hAg o ho).fig8.redPRNGAuth tL htL t ht _ (hSim o ho).2.2.2.1)) ((hIn.fig8Auth tL htL).2 t ht).1,
           fun j hj =>
            let hj' := Finset.mem_range.mp hj
            hFsSlot (fun st la o ho =>
              ((hCg o ho).fig8.redFSAuth tL htL t ht j hj' st la (hSim o ho).2.2.2.1 (hSim o ho).2.2.1).trans
                ((hAg o ho).fig8.redFSAuth tL htL t ht j hj' st la _ (hSim o ho).2.2.2.1))
              (fun st la o ho => (hPr o ho).fig8.redFSAuth tL htL t ht j hj' st la _ (hSim o ho).2.2.2.1)
              (((hIn.fig8Auth tL htL).2 t ht).2 j hj)⟩⟩
      fig8Priv := fun i hi =>
        let hi' := Finset.mem_range.mp hi
        let hpv := fun o (ho : o ∈ support oa) => (hSim o ho).2.2.2.2 i hi'
        ⟨fun tL htL =>
          ⟨hAdv hCl.cka (fun o ho => ((hCg o ho).fig8.redCKAPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
              ((hAg o ho).fig8.redCKAPriv i hi' tL htL _ (hpv o ho).2)) ((hIn.fig8Priv i hi).1 tL htL).1,
           hAdv hCl.cka (fun o ho => ((hCg o ho).fig8.redCKAPrivU i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
              ((hAg o ho).fig8.redCKAPrivU i hi' tL htL _ (hpv o ho).2)) ((hIn.fig8Priv i hi).1 tL htL).2.1,
           hAdv hCl.prng (fun o ho => ((hCg o ho).fig8.redPRNGPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
              ((hAg o ho).fig8.redPRNGPriv i hi' tL htL _ (hpv o ho).2)) ((hIn.fig8Priv i hi).1 tL htL).2.2⟩,
         hFsPriv (fun o ho => ((hCg o ho).fig8.redFSPriv i hi' (hpv o ho).2 (hpv o ho).1).trans
            ((hAg o ho).fig8.redFSPriv i hi' _ (hpv o ho).2))
          (fun o ho => (hPr o ho).fig8.redFSPriv i hi' _ (hpv o ho).2) (hIn.fig8Priv i hi).2.1,
         hFsPriv (fun o ho => ((hCg o ho).fig8.redFSPrivCoin i hi' (hpv o ho).2 (hpv o ho).1).trans
            ((hAg o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2))
          (fun o ho => (hPr o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2) (hIn.fig8Priv i hi).2.2⟩
      hiddenSalt2 := fun t ht =>
        ⟨hAdv hCl.cka (fun o ho => ((hCg o ho).B_cka2 t ht (hDf o ho).2 (hDf o ho).1).trans
            ((hAg o ho).B_cka2 t ht _ (hDf o ho).2)) (hIn.hiddenSalt2 t ht).1,
         hAdv hCl.prng (fun o ho => ((hCg o ho).B_prng2 t ht (hDf o ho).2 (hDf o ho).1).trans
            ((hAg o ho).B_prng2 t ht _ (hDf o ho).2)) (hIn.hiddenSalt2 t ht).2.1,
         fun j hj =>
          let hj' := Finset.mem_range.mp hj
          hFsSlot (fun st la o ho => ((hCg o ho).B_fs2 t ht j hj' st la (hDf o ho).2 (hDf o ho).1).trans
              ((hAg o ho).B_fs2 t ht j hj' st la _ (hDf o ho).2))
            (fun st la o ho => (hPr o ho).B_fs2 t ht j hj' st la _ (hDf o ho).2)
            ((hIn.hiddenSalt2 t ht).2.2 j hj)⟩
      hiddenSalt3 := fun t ht =>
        ⟨hAdv hCl.cka (fun o ho => ((hCg o ho).B_cka3 t ht (hDf o ho).2 (hDf o ho).1).trans
            ((hAg o ho).B_cka3 t ht _ (hDf o ho).2)) (hIn.hiddenSalt3 t ht).1,
         hAdv hCl.prng (fun o ho => ((hCg o ho).B_prng3 t ht (hDf o ho).2 (hDf o ho).1).trans
            ((hAg o ho).B_prng3 t ht _ (hDf o ho).2)) (hIn.hiddenSalt3 t ht).2.1,
         fun j hj =>
          let hj' := Finset.mem_range.mp hj
          hFsSlot (fun st la o ho => ((hCg o ho).B_fs3 t ht j hj' st la (hDf o ho).2 (hDf o ho).1).trans
              ((hAg o ho).B_fs3 t ht j hj' st la _ (hDf o ho).2))
            (fun st la o ho => (hPr o ho).B_fs3 t ht j hj' st la _ (hDf o ho).2)
            ((hIn.hiddenSalt3 t ht).2.2 j hj)⟩
      hiddenSaltU := fun tL htL par hpar =>
        ⟨hAdv hCl.cka (fun o ho => ((hCg o ho).B_cka_u tL htL par (hDf o ho).2 (hDf o ho).1).trans
            ((hAg o ho).B_cka_u tL htL par _ (hDf o ho).2)) (hIn.hiddenSaltU tL htL par hpar).1,
         fun t ht =>
          ⟨hAdv hCl.prng (fun o ho => ((hCg o ho).B_prng_u tL htL par t ht (hDf o ho).2 (hDf o ho).1).trans
              ((hAg o ho).B_prng_u tL htL par t ht _ (hDf o ho).2)) ((hIn.hiddenSaltU tL htL par hpar).2 t ht).1,
           fun j hj =>
            let hj' := Finset.mem_range.mp hj
            hFsSlot (fun st la o ho => ((hCg o ho).B_fs_u tL htL par t ht j hj' st la (hDf o ho).2 (hDf o ho).1).trans
                ((hAg o ho).B_fs_u tL htL par t ht j hj' st la _ (hDf o ho).2))
              (fun st la o ho => (hPr o ho).B_fs_u tL htL par t ht j hj' st la _ (hDf o ho).2)
              (((hIn.hiddenSaltU tL htL par hpar).2 t ht).2 j hj)⟩⟩
      epoch0 := hPrg hCl.rootPrg (fun o ho => (hAg o ho).epoch0Red _ (hK' o ho)) hIn.epoch0
      uniformStart := hPrg hCl.rootPrg (fun o ho => (hAg o ho).uniformStartRed _ (hK' o ho)) hIn.uniformStart
      spkLeak := hAdv hCl.extractPrf (fun o ho => (hAg o ho).spkLeakRed _ _ (hK o ho)) hIn.spkLeak
      spkLeakU := hAdv hCl.extractPrf (fun o ho =>
        ((hCg o ho).spkLeakRedU fun x => (hAg o ho).spkLeakRed x _ (hK o ho)).trans
          ((hAg o ho).spkLeakRedU _ ((hPr o ho).spkLeakRed _ (hK o ho)))) hIn.spkLeakU
      hop2Prg := fun j hj => hPrg hCl.expandPrg
        (fun o ho => (hAg o ho).hop2PrgRedK j (Finset.mem_range.mp hj) _ _ (hK o ho)) (hIn.hop2Prg j hj)
      hop2Prf := fun j hj => hAdv hCl.extractPrf
        (fun o ho => (hAg o ho).hop2PrfRedK j (Finset.mem_range.mp hj) _ _ (hK o ho)) (hIn.hop2Prf j hj) }

/-- **Full `SessMixMapsInPreds` on `dslMaps` of `v1SessionRedsHaltedClamped` from SC4's
`SessionRAMLinkWAbs` + `SessMixMapsPurePreds` on `(D_sess …).toMaps` (zero `.ok` hypothesis).** -/
theorem sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n qep q : ℕ} {α : Type}
    {WF : Crypto → ℕ → ℕ → WFits Pt ℓ} {D_sess : SessionRAMFamily Pt}
    {Kc : Crypto → ℕ → ℕ → Classes Pt ℓ}
    (hLink : SessionRAMLinkWAbs ℓ w n WF D_sess Kc)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hInj : Function.Injective encT)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW_sess : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSlotWF : slotMultiWireAnsFit ℓ (WF C qep q).slot)
    (hKcSlot : ∀ X, (Kc C qep q).slot X →
      ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀)
    {P : SessLeafPreds Pt ℓ} (hCl : SessLeafPredsClosedW ℓ C encT P)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256) (A : α → SessAdv ℓ)
    (hAQ : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hAFit : ∀ o ∈ support oa, AllGameQueriesFit n (A o))
    (hToMaps : SessMixMapsPurePreds oa ida idb qep q s P
      (fun o => (D_sess C K (ida o) (idb o) Dh encPt encT decT 0 qep q).toMaps
        (Pt := Pt) (ℓ := ℓ) ⟨C, K, Dh, encPt, encT, decT, 0⟩ w q qep) A) :
    SessMixMapsInPreds oa ida idb qep q s P
      (fun o => dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
      A :=
  sessMixMapsInPreds_of_purePreds_dsl C K Dh encPt encT decT oa ida idb s qep q P A hAQ
    (sessMixMapsPurePreds_of_congrW hCl hSlotWF hKcSlot
      (fun o _ => hLink.congr C K (ida o) (idb o) Dh encPt encT decT qep q hℓ hq32 hW_sess)
      (fun o _ => hLink.agree C K (ida o) (idb o) Dh encPt encT decT qep q hInj hℓ hq32 hW_sess)
      (fun o _ => hLink.pres C K (ida o) (idb o) Dh encPt encT decT qep q hℓ hq32 hW_sess)
      (hLink.refuse C qep q)
      (fun o ho => hLink.adv C qep q (A o) (hAQ o ho) (hAFit o ho))
      hToMaps)

end LeafClosureAndRAMLink

/-! ## §3. Joint `ProbComp` Coupling and `reSampR2` Bridge -/

section JointCoupling

/-- Joint `ProbComp` bind congruence (`oa₁ >>= f₁ =ᵈ oa₂ >>= f₂`) from a coupling `J`. -/
theorem deq_bind_of_joint {α β γ : Type}
    {oa₁ : ProbComp α} {oa₂ : ProbComp β} (J : ProbComp (α × β))
    (hJ₁ : Prod.fst <$> J =ᵈ oa₁) (hJ₂ : Prod.snd <$> J =ᵈ oa₂)
    (f₁ : α → ProbComp γ) (f₂ : β → ProbComp γ)
    (hf : ∀ p ∈ support J, f₁ p.1 =ᵈ f₂ p.2) :
    (oa₁ >>= f₁) =ᵈ (oa₂ >>= f₂) :=
  (by simpa only [bind_map_left, Function.comp_def] using
      EvalDistEq.bind hJ₁.symm fun o₁ => EvalDistEq.refl (f₁ o₁) : (oa₁ >>= f₁) =ᵈ (J >>= fun p => f₁ p.1)).trans
    ((let : MeasurableSpace γ := ⊤
      evalDistEq_iff_evalDist_eq.mpr
        (OracleComp.evalDist_bind_congr_of_support J _ _ fun p hp => (hf p hp).evalDist_eq)).trans
      (by simpa only [bind_map_left, Function.comp_def] using
        EvalDistEq.bind hJ₂ fun o₂ => EvalDistEq.refl (f₂ o₂)))

/-- **Unconditional diagonal `ProbComp` coupling from `reSampR2 (e2eSessionReSampFn …)` to
un-resampled `Re.prefixRed k`** (proving identical `PrefixCtx` and unguarded `AdvEq` on Stage 2). -/
theorem reSampR2_joint_prefixRed {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem} {qep : ℕ}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (qTot : ℕ) (flip : Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
    let oa_dsl : ProbComp (PrefixCtx × MidT) :=
      stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let oa_rs : ProbComp (PrefixCtx × MidT) :=
      stageOneAsProbComp
        ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
          (fun _ => B_A) () qTot false)
    ∃ J : ProbComp ((PrefixCtx × MidT) × (PrefixCtx × MidT)),
      Prod.fst <$> J =ᵈ oa_dsl ∧
      Prod.snd <$> J =ᵈ oa_rs ∧
      ∀ p ∈ support J,
        p.1.1 = p.2.1 ∧
        AdvEq ((Re.prefixRed k).eval2 p.1.2 flip qTot false)
          ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
            p.2.2 flip qTot false) := by
  intro Re MidT oa_dsl oa_rs
  refine ⟨(fun o : PrefixCtx × MidT => (o, o)) <$> oa_rs, ?_, ?_, fun p hp => ?_⟩
  · rw [Functor.map_map]; change id <$> oa_rs =ᵈ oa_dsl; rw [id_map]
    exact stageOne_reSampR2_deq w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false
  · rw [Functor.map_map]; change id <$> oa_rs =ᵈ oa_rs; rw [id_map]
  · rw [support_map, Set.mem_image] at hp; obtain ⟨o, -, rfl⟩ := hp
    exact ⟨rfl, (eval2_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampR_deq w hw0)
      (Re.prefixRed k) o.2 flip qTot false).symm⟩

end JointCoupling

/-! ## §4. `w = 64`-Satisfiable Native Prefix & Chain Interfaces -/

section NativePrefixAndAssembly

/-- Word-width `.nat`-field well-formedness on `SessG ℓ` answers. -/
@[expose] def SessAnsWordWF (ℓ : ℕ) :
    (smq : (SessG ℓ).Domain) → (SessG ℓ).Range smq → Prop
  | .inl (.inl (.inl _)), _ => True
  | .inl (.inl (.inr _)), r =>
      ∀ t i m, r = some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
  | .inl (.inr _), r =>
      ∀ t i m, r = some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
  | .inr _, r =>
      ∀ g, r = some g →
        g.epoch < 2 ^ 32 ∧ g.chainEpochs.length < 2 ^ 32 ∧ ∀ e ∈ g.chainEpochs, e < 2 ^ 32

/-- Per-query honest `SessG ℓ` answer-bit budget matching `bhAnsBudgetTight`'s `.inr` arms. -/
@[expose] def sessHonestAnsBudget (ℓ : ℕ) : (SessG ℓ).Domain → ℕ
  | .inl (.inl (.inr _)) | .inl (.inr _) => 8 * ℓ + 1024
  | _ => 18 * ℓ + 2 ^ 26

theorem sessHonestAnsBudget_le (ℓ : ℕ) (smq : (SessG ℓ).Domain) :
    sessHonestAnsBudget ℓ smq ≤ 18 * ℓ + 2 ^ 26 := by
  rcases smq with (((_ | _) | _) | _) | _ <;> dsimp only [sessHonestAnsBudget] <;> omega

theorem sessHonestAnsBudget_eq_bhAnsBudgetTight (S : Setup) (ℓ sid : ℕ)
    (smq : (SessG ℓ).Domain) :
    sessHonestAnsBudget ℓ smq = bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩) := by
  rcases smq with (((_ | _) | _) | _) | _ <;> rfl

/-- Honest `SessG ℓ` answer predicate (`sessHonestAnsBudget ℓ` bits and `SessAnsWordWF ℓ`). -/
@[expose] def SessHonestAns (ℓ : ℕ) (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq) : Prop :=
  ShortAnsAt (SessG ℓ) (sessHonestAnsBudget ℓ) smq r ∧ SessAnsWordWF ℓ smq r

/-- Honest Stage-1/Stage-2 challenger answer predicate on `MPrimG ℓ Pt + SessG ℓ`. -/
@[expose] def MPrimSessHonest (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) → (MPrimG ℓ Pt + SessG ℓ).Range q → Prop
  | .inl pq, r => ShortAnsAt (MPrimG ℓ Pt) (mprimTightBudget ℓ) pq r
  | .inr smq, r => SessHonestAns ℓ smq r

theorem sessAnsWordWF_imp_bhAnsWordWFSat {w : ℕ} (hw64 : 64 ≤ w) (S : Setup) (ℓ : ℕ)
    (sid : ℕ) (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq)
    (h : SessAnsWordWF ℓ smq r) :
    BhAnsWordWFSat w S ℓ (.inr ⟨sid, smq⟩) r := by
  have h32 : 2 ^ 32 ≤ 2 ^ (w - 32) := Nat.pow_le_pow_right (by decide) (by omega)
  have h33 : 2 ^ 33 ≤ 2 ^ (w - 31) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases smq with (((_ | _) | _) | _) | _
  · trivial
  · trivial
  · exact fun t i m hr => let ⟨ht, hi⟩ := h t i m hr; ⟨lt_of_lt_of_le ht h32, lt_of_lt_of_le hi h33⟩
  · exact fun t i m hr => let ⟨ht, hi⟩ := h t i m hr; ⟨lt_of_lt_of_le ht h32, lt_of_lt_of_le hi h33⟩
  · exact fun g hr => let ⟨he, hl, ha⟩ := h g hr
      ⟨lt_of_lt_of_le he h32, lt_of_lt_of_le hl h32, fun e hm => lt_of_lt_of_le (ha e hm) h32⟩

@[expose] def modelSessChalPreds (ℓ : ℕ) (Pt : Type) :
    Fin 2 → (MPrimG ℓ Pt + SessG ℓ).Domain → Bool
  | 0, .inr _ => true
  | 1, .inl _ => true
  | _, _ => false

/-- Stage-2 post-resume per-kind halting & canonical-query certificate allowing early `outBits = []`
abort under `ansW₂`. -/
@[expose] def RAMStage2PostLoopHaltsOrAbortByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)
    (qPostK : Fin K → ℕ) (qFin n S : ℕ)
    (ansW₂ : W_chal₂.Domain → ℕ) (x₂ : In₂)
    (qBufOK₂ : ℕ → List Bool → Prop := fun _ _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.finishP R.tFin ansW₂
            snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.finishP R.tFin ansW₂
            snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
          (qPostK k) S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (outBits = [] ∨
              (outBits = BitCodec.encode (w.game.decR t outBits) ∧
                RAMStage2PostLoopHaltsOrAbortByKind w R wd M K qPostK qFin n S ansW₂ x₂ qBufOK₂
                  fuel (Function.update rem k (rem k - 1)) snap')))
          snap (w.game.encQ t) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.handlePostP
            (stepFuel wd R.tPost R.tPostK w.game t) ansW₂ snap (w.game.encQ t)))

/-- Stage-2 `resumeP` + `RAMStage2PostLoopHaltsOrAbortByKind` from a paused snapshot. -/
@[expose] def RAMStage2PausedHaltsOrAbortByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (qRes : ℕ) (qPostK : Fin K → ℕ) (qFin n nIO S : ℕ)
    (ansW₂ : W_chal₂.Domain → ℕ) (t : G.Domain) (snap : RAMSnapshot R.r)
    (qBufOK₂ : ℕ → List Bool → Prop := fun _ _ => True) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₂ wd M R.resumeP R.tRes qRes S ansW₂
      (fun respBits snap₁ =>
        (∀ a ∈ snap₁.touched, a < S) ∧
        (respBits = [] ∨
          (respBits = BitCodec.encode (w.game.decR t respBits) ∧
            RAMStage2PostLoopHaltsOrAbortByKind w R wd M K qPostK qFin n S ansW₂ x₂ qBufOK₂
              qFuel₂ rem snap₁)))
      snap (w.cIn₂.encode x₂) ∧
    (M = RAMMacros.none →
      RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.resumeP R.tRes ansW₂
        snap (w.cIn₂.encode x₂))

/-- Coupled Stage-1 + Stage-2 worst-case per-kind halting & canonical-query certificate allowing
`outBits = []` guard aborts under `ansW₂`. -/
@[expose] def RAMStage1LoopHaltsOrAbortByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True)
    (qBufOK₁ : ℕ → List Bool → Prop := fun _ _ => True)
    (qBufOK₂ : ℕ → List Bool → Prop := fun _ _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap' ∧
            (M = RAMMacros.none →
              ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
                RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.finishP R.tFin ansW₂
                  snap' (w.cAOut.encode b ++ w.cIn₂.encode x₂)))
          snap (w.cAOut.encode b) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₁ wd qBufOK₁ R.chDoneP R.tCD ansW₁
            snap (w.cAOut.encode b))
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap' ∧
            (M = RAMMacros.none →
              ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
                RAMPhaseCanonQueriesWhere W_chal₂ wd qBufOK₂ R.finishP R.tFin ansW₂
                  snap' (w.cAOut.encode b ++ w.cIn₂.encode x₂)))
          snap (w.cAOut.encode b) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₁ wd qBufOK₁ R.chDoneP R.tCD ansW₁
            snap (w.cAOut.encode b))) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
          (qPreK k) S ansW₁
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            match outBits with
            | true :: chBits =>
                (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
                RAMStage2PausedHaltsOrAbortByKind w R wd M K qFuel₂
                  (Function.update rem k (rem k - 1)) qRes qPostK qFin n nIO S ansW₂ t snap'
                  qBufOK₂
            | false :: respBits =>
                respBits = BitCodec.encode (w.game.decR t respBits) ∧
                RAMStage1LoopHaltsOrAbortByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
                  n nIO S ansW₁ ansW₂ chOK qBufOK₁ qBufOK₂ fuel
                  (Function.update rem k (rem k - 1)) snap'
            | [] => True)
          snap (w.game.encQ t) ∧
        (M = RAMMacros.none →
          RAMPhaseCanonQueriesWhere W_chal₁ wd qBufOK₁ R.handlePreP
            (stepFuel wd R.tPre R.tPreK w.game t) ansW₁ snap (w.game.encQ t)))

/-- End-to-end 2-stage worst-case per-kind chain halting & canonical-query certificate. -/
@[expose] def RAMStage1ChainHaltsOrAbortByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin K → ℕ)
    (n nIO S : ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True)
    (qBufOK₁ : ℕ → List Bool → Prop := fun _ _ => True)
    (qBufOK₂ : ℕ → List Bool → Prop := fun _ _ => True) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₁ wd M R.initP R.tInit qInit S ansW₁
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < S) ∧
        (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsOrAbortByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
          n nIO S ansW₁ ansW₂ chOK qBufOK₁ qBufOK₂ qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁) ∧
    (M = RAMMacros.none →
      RAMPhaseCanonQueriesWhere W_chal₁ wd qBufOK₁ R.initP R.tInit ansW₁
        (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁))

/-- Per-query honest-response Stage-2 post-resume certificate (`respOK t (w.game.decR t p.1)`). -/
@[expose] def RAMStage2PostLoopHonestRespPred {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (respOK : (t : G.Domain) → G.Range t → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₂
            (evalRAMPhase (spec := W_chal₂) wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          respOK t (w.game.decR t p.1) ∧
          RAMStage2PostLoopHonestRespPred w R wd M K n respOK honestW₂ fuel
            (Function.update rem k (rem k - 1)) p.2

/-- Per-query honest-response Stage-2 `resumeP` + `handlePostP` certificate. -/
@[expose] def RAMStage2PausedHonestRespPred {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (n : ℕ) (respOK : (t : G.Domain) → G.Range t → Prop)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (ch : Ch) (t : G.Domain) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, honestIn₂ ch x₂ →
    ∀ p₁ ∈ supportHonest honestW₂
        (evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
      p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧
      respOK t (w.game.decR t p₁.1) ∧
      RAMStage2PostLoopHonestRespPred w R wd M K n respOK honestW₂ qFuel₂ rem p₁.2

/-- Per-query honest-response Stage-1 + Stage-2 game-response certificate. -/
@[expose] def RAMStage1LoopHonestRespPred {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ n : ℕ)
    (respOK : (t : G.Domain) → G.Range t → Prop)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.handlePreP
              (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
          match p.1 with
          | true :: chBits =>
              chOK (w.cCh.decodeOut chBits) ∧
              RAMStage2PausedHonestRespPred w R wd M K qFuel₂ (Function.update rem k (rem k - 1))
                n respOK honestIn₂ honestW₂ (w.cCh.decodeOut chBits) t p.2
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              respOK t (w.game.decR t respBits) ∧
              RAMStage1LoopHonestRespPred w R wd M K qFuel₂ n respOK honestIn₂ honestW₁ honestW₂
                chOK fuel (Function.update rem k (rem k - 1)) p.2
          | [] => False)

/-- End-to-end honest-challenger 2-stage game-response canonicality & per-query `respOK` fit. -/
@[expose] def RAMStage1ChainHonestRespPred {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (n : ℕ) (respOK : (t : G.Domain) → G.Range t → Prop)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, honestIn₁ x₁ →
    ∀ p₀ ∈ supportHonest honestW₁
        (evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn₁.encode x₁)),
      RAMStage1LoopHonestRespPred w R wd M K qFuel₂ n respOK honestIn₂ honestW₁ honestW₂ chOK
        qFuel₁ counts p₀.2

/-- Step-inductive halting certificate exposing `(c'.time, c'.queries)` at `.halt`. -/
@[expose] def ramRunHaltsStepAtTimed {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → Prop) :
    ℕ → RAMCfg r → Prop
  | 0, _ => False
  | fuel + 1, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' => ramRunHaltsStepAtTimed spec w p maxTime Q S ansBudget memOK post fuel c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries

/-- Phase-level counterpart of `ramRunHaltsStepAtTimed`. -/
@[expose] def RAMPhaseHaltsStepAtTimed {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsStepAtTimed spec w p T Q S ansBudget memOK post T c₀

/-- **`w = 64`-satisfiable compiled 2-stage `redsHalted.prefixRed k` transducer certificate.** -/
@[expose] def CompiledHaltedPrefixForNative {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ) (hWin : RAMWordWindow w),
    modelWireMin ≤ n →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
    ∀ k < qStart,
      ∃ R : TwoStageRAMTransducer,
        R.descBits ≤ 2 ^ 50 ∧
        250 * R.descBits + 2 ^ 21 ≤ D_comp ∧
        R.r ≤ 256 ∧
        (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤
            2 * (modelRAMTime S ℓ qep b qStart qs nIO +
              modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif +
            16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
              qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
          2 * T_split +
            16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
              counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          R.tPre ≤ T_unif ∧
          R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧
          RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO
            S_R ansChal ansChal (fun _ => True)
            (fun _ bs => bs.head? = some false)
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq)) ∧
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True)
          (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
        (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S oa b qStart qs →
          AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
          (∀ j : Fin 2,
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![0, c] j)) ∧
          (∀ p ∈ support
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
            ∀ (flip : Bool) (j : Fin 2),
              IsQueryBoundP
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![qs k, c] j))) ∧
        (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S B_A b qStart qs →
          AllGameQueriesFit nIO B_A →
          ∀ flip : Bool,
            let hw0 := pos_of_ramWordWindow hWin
            let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
            let oa_rs := stageOneAsProbComp
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
                (fun _ => B_A) () qTot false)
            ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
              Prod.fst <$> J =ᵈ oa_rs ∧
              Prod.snd <$> J =ᵈ oa_raw ∧
              ∀ p ∈ support J,
                p.1.1 = p.2.1 ∧
                deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                  ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                    p.1.2 flip qTot false)
                  (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip))

/-- **Two-stage native `< 4 * 2 ^ (w - 4)` representation of `(prefixStage1, prefixStage2)`.** -/
@[expose] def PrefixSessMPrimRAMWithin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
  (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
  ∃ (r : ℕ) (p₁ p₂ : RAMProgram r) (encSt : St → RAMSnapshot r) (Sp : ℕ),
    ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
    RAMPhaseHaltsStepAtTimed (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_ki c_pref Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ : ℕ,
          t₁ + T₂ ≤ T_ki ∧
          q₁ + c₂ ≤ c_pref ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false)
      p₁ T_ki (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r) [] ∧
    (∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) ∧
    (∃ (ctx₀ : PrefixCtx)
        (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
        (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
      (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
      IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase w RAMMacros.none p₁ T_ki (RAMSnapshot.empty r) [])
        (Prod.map id encSt <$> g₁) ∧
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
      (∀ o ∈ support g₁,
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_ki (encSt o.2) [] >>=
            fun out => pure (decodeOrDefault false out))
          (g₂ o)) ∧
      (∀ o ∈ support oa_ram,
        eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
          (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))))

/-- **Banks-`4..11` pre-composed Session mixture chain membership.** -/
@[expose] def SessionPrefixChainInLeafClasses {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_ki D_B c_pref : ℕ),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
    Fits w D_B →
    ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
      PrefixSessMPrimRAMWithin ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let T_H := sessionTimeH ℓ qep qInst T_ki n
      let D_H := sessionDescH D_sess D_B
      let c_H := c_pref + sessionPrimCap ℓ qep qInst
      SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
        (fun o => (D w nIO hWin C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps
          P_args w q qep)
        A_sm_ram ∧
      ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
        SessionRAMLinkWAbs ℓ w nIO WF (D w nIO hWin) Kc ∧
        slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
        ∀ X, (Kc C qep q).slot X →
          ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀

/-- Single-challenger `gameRTrackHalted` congruence under `deqOnAnsPred (SessHonestAns ℓ)`. -/
@[expose] def GameRTrackHaltedHonestAns {Pt : Type} (ℓ : ℕ) : Prop :=
  ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (qep qMax : ℕ),
    2 * (qMax + 1) + 25002 < 2 ^ 32 →
    ∀ (s : BitVec 256) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
      (A₁ A₂ : SessAdv ℓ),
      MakesAtMostQueries A₁ qMax →
      MakesAtMostQueries A₂ qMax →
      deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁ A₂ →
      gameRTrackHalted sampledSessionPqrOf C.F K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
          3 qep (configRefuseEarlyBobCorr decT encT) A₁ =ᵈ
        gameRTrackHalted sampledSessionPqrOf C.F K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
          3 qep (configRefuseEarlyBobCorr decT encT) A₂

/-- **`w = 64`-satisfiable Session-mixture bound linker (`SessLeafMPrimBoundB`).** -/
@[expose] def SessLeafMPrimBoundB {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in c_B : ℕ),
    RAMWordWindow w →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n →
    RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO →
    Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_sess := modelTimeSess S ℓ qep b qStart qs T_B n
    let D_sessH := sessionDescH D_sess D_B
    let cSess := c_B + modelSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      AllGameQueriesFit nIO B_A →
      BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A →
      ∀ k < qStart, ∀ flip : Bool,
        let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
        let A_sm_dsl := fun o : PrefixCtx × _ => (Re.prefixRed k).eval2 o.2 flip qTot false
        ∃ (St : Type) (oa_ram : ProbComp (PrefixCtx × St))
          (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          𝒟[oa_dsl >>= fun o =>
              Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_dsl o)].boolBias ≤
            𝒟[oa_ram >>= fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_ram o)].boolBias ∧
          (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
          SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
            (fun o => dslMaps (qs k)
              (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K o.1.1 o.1.2.1 Dh encPt encT decT 0
                qep (qs k)))
            A_sm_ram

end NativePrefixAndAssembly

end Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
