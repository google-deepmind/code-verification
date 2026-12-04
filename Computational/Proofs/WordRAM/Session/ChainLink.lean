/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg -- proof-setup: allow-public-import spkHop2PrgProgHaltedTier1/spkHop2PrfProgHaltedTier1 appear in v1SpkHaltedTier1
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg -- proof-setup: allow-public-import spkLeakRedHaltedTier1 appears in v1SpkHaltedTier1
public import Computational.Proofs.WordRAM.Session.AbstractBridge -- proof-setup: allow-public-import SessionChainInLeafClasses/SessionSecureAbstract appear in public bridge theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs/FsSlice/Fig8Slice/OuterDFSlice appear in public combiner theorems
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import RefuseParams/refuseCorrB0Transducer appear in sessionRefuseParams theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode -- proof-setup: allow-public-import v1SessionRedsHaltedClamped/qepClamp projections
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.ToMapsCongr
import Mathlib.Tactic.Ring

/-!
# Tier-1 SPK Session Combiner, Concrete `RefuseCorrB0` Instantiation, and L2 Chain Link (`Session/ChainLink`)

**Not trusted.** Provides the SC4 top-level Session assembly connecting:

1. **Tier-1 SPK `SpkCostedReds` bundle (`v1SpkHaltedTier1`) & exact `.eval` agreement (§1)**:
   * Avoids `SpkTier2Keys`'s `.mulK (2 ^ 64)` and `> 2 ^ 192` packed `Ty.tbl` keys by compiling
     `spkLeakRedHaltedTier1`, `spkLeakRedUAtomicProg`, `spkHop2PrgProgHaltedTier1`, and
     `spkHop2PrfProgHaltedTier1` at `qepClamp qep q = min qep (q + 4)`.
   * Proves `spkDslMaps_v1SpkHaltedTier1_eq_clamped`: under `Function.Injective encT`, `ℓ < 10 ^ 6`,
     and `MakesAtMostQueries X q`, all 4 `spkDslMaps` fields of `v1SpkHaltedTier1` equal those of
     `(v1SessionRedsHaltedClamped …).spk` identically (`=`).
2. **`SpkOuterCoinSliceTier1`, `compileSessionFamilyTier1`, & `sessionRAMLinkWAbs_of_slices_tier1` (§2)**:
   * Packages Tier-1 SPK (`SpkCompileAgree` via `wOpSamp` primitive-call cap, zero `R.totalCost ≤
     spkHopBudget` side condition) + `OuterCoinSimHoles` with `FsSlice` (`SC2`), `Fig8Slice` (`SC3`),
     and `OuterDFSlice` (`AR`), discharging `SessPresNatFitStrict8`, `SessPresQueryFit14`, and
     `SessPresSimClamped` automatically from `SessPresQueryFitProofs.sessPresNatAndQueryFit_clamped`
     and producing `SessionRAMLinkWAbs` directly.
3. **Concrete Session `refuseCorrB0Transducer` instantiation (`sessionRefuseParams`) (§3)**:
   * Instantiates `RefuseParams` at `ctCap = 128 * ℓ + 2 ^ 27` (`n`-independent, matching
     `spkSessRespCap ℓ`) and `nAns = sessionGameAnsBound ℓ qep n`, proving unconditionally:
     - `sessionRefuseParams_boundsOK`: `BoundsOK (2 ^ (w - 4))` across all `w ∈ [64, 192]` and all `n`
       from `RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n)`,
     - `sessionRefuseParams_stepTime_le`: `16 + q * stepBudget + 16 ≤ sessionStepTimeMax ℓ qep q n`,
     - `sessionRefuseTransducer_descBits_lt`: `descBits < 2 ^ 20`,
     - `sessionRefuse_evalKernel_eq`, `sessionRefuse_haltsStep`, and `sessionRefuse_canonQueries`.
4. **Master Lemma 2 bridge (`SessionTier1AllSlices` → `SessionSecureAbstract ℓ`) (§4)**:
   * Connects `(SpkOuterCoinSliceTier1, FsSlice, Fig8Slice, OuterDFSlice)` +
     `SessionChainInLeafClasses sessionAdviceBudget ℓ` directly to `SessionSecureAbstract ℓ` (and
     exposes the paired `(SessionRAMLinkWAbs, SessionPrefixChainInLeafClasses)` family witness for
     Lemma 3 `ModelSessLeafLink`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (extractPRF)
open CryptoGames.Ratchet.LibsignalInst (lWire ratchetKeyAdmissible)
open CryptoGames.SM (Adversary GameState MakesAtMostQueries boolEq_eval corrR orE_eval)
open CryptoVerification.E2E (Bytes SessionMaps SpkCostedReds SpkMaps configRefuseEarlyBobCorr
  deliverSpk evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid hop2Unif idsOf
  injectSpk oracleImplR_preserves_b paramsIdsWithSpqr sessionSchemeU spkSwapHybridCount
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.Abstract (SessionSecureAbstract fsRatchetCostBudgetA
  ratchetCostBudgetA ratchetFsAdapterBudgetA sessionAdviceBudget sessionAnsSlack sessionCostSum
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH spkHopBudgetA
  spkLeakRedUBudgetA)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SessG SessPrimArgs SessionRAMFamily
  SessionRAMReds SlotG fsQ gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum wordsFor)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (BV256 Comp CostedReduction Expr atomicSessionOps bind_congr_of_mem_support'
  e2eSessionCodec extractPtPrfIface)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsEnc)
open Computational.Proofs.E2E.HaltedSpkDefs (SpkTrackHaltedM challRTrackHalted_support
  deliverSpkTrackHalted hop2PrfRedKTrackHalted hop2PrgRedKTrackHalted liftSpkNoTrackM
  spkLeakRedTrackHalted spkOracleImplTrackHalted transmitRTrackHalted_support)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVal wk1Comp_eval)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  hop2GameTrackRed_eval redCoinToPrf_hop2GameTrackRed_prgCoinMode spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrfProgHalted_eval_of_inj spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1 spkHop2PrgProgHalted_eval_of_inj)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2HaltedStTy
  hop2InitPrfTrackC hstBase)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal spkLeakRedRInProgHalted_eval)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (SpkHaltedStepInv
  deliverPostTrack spkHaltedEnc spkInitHaltedC_eval_and_inv spkInitHaltedImpl spkStepHaltedC
  spkStepHaltedC_eval_and_inv spkStepTrackRef)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_bind
  e2eSessionCodec_rdec_liftVal_smRenc eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad compCoinToPrf
  compCoinToPrf_eval_eq_liftM compCoinToPrf_wk1Comp draw256Coin_eval eval_redCoinToPrf prfOracleMode
  prfOracleMode_evalSpec prgCoinMode prgLiftedMode prgLiftedMode_evalSpec stAux)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted
  mkSpkCostedRedsHalted_hop2PrfRedK_of_lt mkSpkCostedRedsHalted_hop2PrgRedK_of_lt
  mkSpkCostedRedsHalted_spkLeakRed mkSpkCostedRedsHalted_spkLeakRedU qepClamp)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  challRTrackHalted initKemFailTrack transmitRTrackHalted)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Session.AbstractBridge (SessionChainInLeafClasses
  sessionSecureAbstractAt_of_family)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps spkDslMaps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Reds compileOuterDF)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles
  OuterDFUnliftSimHoles fig8CompileAgree_clamped outerDFCompileAgree_clamped)
open Computational.Proofs.WordRAM.Session.FsReSamp (compileFsRAMRedsR)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstSimRW fsToMaps_agreeW_instR_session)
open Computational.Proofs.WordRAM.Session.LinkInst (SessionCompileParams SessionFamilyParams
 pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (DslInterCongrW Fig8Slice FsSlice OuterDFSlice
 SessionRAMLinkWAbs relaxClassesWF sessAgreeW_relaxClassesWF
 sessCongrW_relaxClassesWF sessPres_relaxClassesWF_clamped sessionClassesAbs sessionClassesAbs_adv
 sessionClassesAbs_refuse sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq Classes FsAgreeW PrgEq SessAgreeW
  SessCongrW WFits)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (LoopInv RefuseParams
  evalKernel_eq_lift_refuseCorrB0 finProg finProg_canonQueries finProg_haltsStep handleProg
  handleProg_canonQueries handleProg_haltsStep initProg initProg_canonQueries initProg_haltsStep
  liftSessToPrim rRefuse refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt refuseHonestOnly
  refuseWire)
open Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs (sessPresNatAndQueryFit_clamped)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinRedParams OuterCoinSimHoles
 SpkCompileAgree SpkRedParams compileOuterCoin compileSpkReds)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_hop2PrfRedK_of_lt
  v1SessionRedsHaltedClamped_hop2PrgRedK_of_lt v1SessionRedsHaltedClamped_spkLeakRed
  v1SessionRedsHaltedClamped_spkLeakRedU)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (sessCongr_of_toMaps)

namespace Computational.Proofs.WordRAM.Session.ChainLink

/-! ## §1. Tier-1 SPK `SpkCostedReds` bundle & exact `.eval` agreement with `v1SessionRedsHaltedClamped` -/

section Tier1SpkEval

private def uncurryStateT {S₁ S₂ : Type} {M : Type → Type} [Monad M] {α : Type}
    (m : StateT S₁ (StateT S₂ M) α) : StateT (S₁ × S₂) M α :=
  StateT.mk fun st => (fun z => (z.1.1, (z.1.2, z.2))) <$> ((m.run st.1).run st.2)

private theorem simulateQ_uncurryStateT_run {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
    {S₁ S₂ α : Type}
    (impl : QueryImpl spec₁ (StateT S₁ (StateT S₂ (OracleComp spec₂))))
    (oa : OracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (simulateQ (fun qy => uncurryStateT (impl qy)) oa).run (s₁, s₂) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (((simulateQ impl oa).run s₁).run s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind qy k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, uncurryStateT, StateT.run_mk, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
    congr 1; funext z
    simpa only [uncurryStateT, id_eq, map_eq_bind_pure_comp, Function.comp_def] using
      ih z.1.1 z.1.2 z.2

private theorem spkOracleImplTrackHalted_run_inr_aux {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey)
    (qep : ℕ) (s : BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (((spkOracleImplTrackHalted P K ℓ Dh encT decT qep s (.inr sq)).run st).run trk) =
      spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep s sq st trk := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  rcases trk with ⟨tk, hw⟩
  change (((spkOracleImplTrackHalted P K ℓ Dh encT decT qep s (.inr sq)).run st).run
      ((tk, hw) : KemFailSessionTrack P.C.F Bytes)) = _
  rcases sq with (((x | x) | ⟨Q, w⟩) | x) | x
  · rfl
  · rfl
  · unfold spkOracleImplTrackHalted deliverSpkTrackHalted liftSpkNoTrackM spkStepTrackRef
      deliverPostTrack
    simp only [StateT.run_bind, StateT.run_mk, StateT.run_lift, StateT.run_get,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨res, st'⟩ => ?_
    cases res with
    | none => simp; rfl
    | some r =>
      cases r with
      | accepted _ _ _ =>
        cases hfind : hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
          (simp; rfl)
      | rejected => simp; rfl
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]; rfl
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]; rfl

private theorem spkOracleImplTrackHalted_preserves_b_aux {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey)
    (qep : ℕ) (s : BitVec 256)
    (qy : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes)
    {z : ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range qy ×
      GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes}
    (hz : z ∈ support (((spkOracleImplTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s qy).run st).run trk)) :
    z.1.2.b = st.b := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  rcases qy with n | sq
  · change z ∈ support (((liftM
        (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
        fun a => pure (a, trk)) >>= fun p => pure ((p.1, st), p.2)) at hz
    simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, -, rfl⟩
    rfl
  · rw [spkOracleImplTrackHalted_run_inr_aux C K Dh encT decT idA idB qep s sq st trk] at hz
    rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, c⟩) | ⟨party, c⟩) | party
    · change z ∈ support (liftM (((transmitRTrackHalted C.F K (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (party, m, optR)).run st).run trk)) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases transmitRTrackHalted_support C.F K (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (party, m, optR) st trk hz with hz0 | hz1
      · exact congrArg (fun x => x.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inl (.inl (party, m, optR))))) st hz1
    · change z ∈ support (liftM (((challRTrackHalted C.F K (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (party, m0, m1, optR)).run st).run trk)) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases challRTrackHalted_support C.F K (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (party, m0, m1, optR) st trk hz with hz0 | hz1
      · exact congrArg (fun x => x.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT)
          (.inl (.inl (.inl (.inr (party, m0, m1, optR))))) st hz1
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      simp only [deliverSpk, StateT.run_bind, StateT.run_get, pure_bind] at hout
      by_cases hwin : st.win
      · simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout; rfl
      · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hout
        cases htr : st.inTransit party.other c with
        | none =>
          simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
          subst hout; rfl
        | some rec_ =>
          simp only [htr, StateT.run_bind, StateT.run_lift, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hout
          rcases hout with ⟨⟨rc, st0⟩, ⟨_, -, h0⟩, ⟨res, st1⟩, ⟨_, -, h1⟩, hout⟩
          have hst0 : st0 = st := (Prod.mk.inj h0).2; subst st0
          have hst1 : st1 = st := (Prod.mk.inj h1).2; subst st1
          rcases res with _ | ⟨st', t', i', m'⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
            subst hout; rfl
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hout
            subst hout; rfl
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      simp only [injectSpk, StateT.run_bind, StateT.run_get, pure_bind] at hout
      by_cases href :
          st.win || (st.inTransit party.other c).isSome || !(st.safeInj 3) ||
            !(ratchetKeyAdmissible protoSignalCodec decT encT c)
      · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout; rfl
      · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        rcases hout with ⟨⟨rc, st0⟩, ⟨_, -, h0⟩, ⟨res, st1⟩, ⟨_, -, h1⟩, hout⟩
        have hst0 : st0 = st := (Prod.mk.inj h0).2; subst st0
        have hst1 : st1 = st := (Prod.mk.inj h1).2; subst st1
        rcases res with _ | ⟨st', t', i', m'⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
          subst hout; rfl
        · dsimp only at hout
          split_ifs at hout
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
            subst hout; rfl
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hout
            subst hout; rfl
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hout
            subst hout; rfl
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      change out ∈ support (liftM (corrR (configRefuseEarlyBobCorr decT encT) party st)) at hout
      rw [← liftComp_eq_liftM, support_liftComp] at hout
      exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (.inr party) st hout

theorem spkLeakRedHaltedTier1_eval_pub {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)
    (ℓ q qep : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).eval
        (fun _ => A) s =
      spkLeakRedTrackHalted (Pt := Pt) (ℓ := ℓ) K
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep s A := by
  unfold spkLeakRedHaltedTier1
  simp only [hℓ, ↓reduceIte]
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let spkImpl : QueryImpl (unifSpec +
      CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (SpkTrackHaltedM C.F Pt ℓ) :=
    spkOracleImplTrackHalted P K ℓ Dh encT decT qep s
  let so := fun qy => uncurryStateT (spkImpl qy)
  let enc := spkHaltedEnc (ℓ := ℓ) (Pt := Pt) (F := C.F) s
  let Inv : ℕ → GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes → Prop :=
    fun m gst => m ≤ q ∧ SpkHaltedStepInv (ℓ := ℓ) C K (q - m) gst
  have hinitBoth := spkInitHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam s
  have hsim := eval_eq_simulateQ_of_enc
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep)
    enc Inv
    (spkInitHaltedImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB)
    so
    (fun s₁ b' => pure (s₁.1.b == b' || s₁.1.win))
    q s
    hinitBoth.1
    (fun r hr => by
      refine ⟨Nat.le_refl q, ?_⟩
      rw [Nat.sub_self]
      exact hinitBoth.2 r hr)
    (fun n gst => by
      rcases gst with ⟨gs, trk⟩
      change (fun z : (Fin (n + 1) × GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
          KemFailSessionTrack C.F Bytes => (z.1.1, (z.1.2, z.2))) <$>
        (((liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, trk)) >>= fun p => pure ((p.1, gs), p.2)) =
        ((liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, (gs, trk)))
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind])
    (fun m sq gst hs => by
      rcases gst with ⟨gs, trk⟩
      have hQ : SpkHaltedStepInv (ℓ := ℓ) C K q (gs, trk) := hs.2.mono (by omega)
      have hstep := spkStepHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
        q (q - (m + 1)) qep s gs trk sq hQ hs.2
      have hinr : (so (.inr sq)).run (gs, trk) =
          (fun z => (z.1.1, (z.1.2, z.2))) <$>
            spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep s sq gs trk := by
        dsimp only [so, spkImpl, uncurryStateT, StateT.run_mk]
        exact congrArg (fun m => (fun z => (z.1.1, (z.1.2, z.2))) <$> m)
          (spkOracleImplTrackHalted_run_inr_aux C K Dh encT decT idA idB qep s sq gs trk)
      refine ⟨?_, ?_⟩
      · change (do
            let p ← (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
              (.cons (enc (gs, trk)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil))
            pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) =
          Prod.map id enc <$> (so (.inr sq)).run (gs, trk)
        rw [hstep.1, hinr]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map, id_eq]
        refine bind_congr fun z => congrArg pure ?_
        exact Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq z.1.1) rfl
      · intro r hr
        rw [hinr, support_map, Set.mem_image] at hr
        rcases hr with ⟨z, hz, rfl⟩
        have hz' := hstep.2 z hz
        refine ⟨by omega, ?_⟩
        have heq : q - (m + 1) + 1 = q - m := by omega
        exact heq ▸ hz')
    (fun s₁ b' _ => by
      dsimp only [spkLeakRedRInProgHaltedReal, Comp.eval]
      simp [orE_eval, boolEq_eval, e2eGsEnc, liftVal, Expr.eval, Expr.v0, Expr.v1, enc, spkHaltedEnc])
    (fun {m n} gst hmn hn => ⟨by omega, hn.2.mono (by omega)⟩)
    (fun _ => A)
    (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]
  unfold spkLeakRedTrackHalted spkInitHaltedImpl
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  refine bind_congr fun ck0 => ?_
  refine bind_congr fun rest => ?_
  refine bind_congr fun stA => ?_
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => P.initB ⟨0, ck0, s, rest.1, rest.2⟩, b := b }
  let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F rest.2, [])
  change (do
      let z ← (simulateQ (fun qy => uncurryStateT (spkImpl qy)) A).run (initSt, tr₀)
      pure (z.2.1.b == z.1 || z.2.1.win)) =
    (do
      let z ← (((simulateQ spkImpl A).run initSt).run tr₀)
      pure (b == z.1.1 || z.1.2.win))
  rw [simulateQ_uncurryStateT_run spkImpl A initSt tr₀]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr_of_mem_support' (((simulateQ spkImpl A).run initSt).run tr₀) ?_
  intro ⟨⟨b', finalSt⟩, finalTr⟩ hr
  have hb_pres : ∀ {α : Type}
      {oa : OracleComp (unifSpec +
        CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α}
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (trk : KemFailSessionTrack C.F Bytes)
      (z : (α × GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes),
      z ∈ support (((simulateQ spkImpl oa).run gs).run trk) →
      z.1.2.b = gs.b := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro gs trk z hz0
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz0
      subst hz0; rfl
    | query_bind qy mx ih =>
      intro gs trk z hz0
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hz0
      obtain ⟨⟨⟨u, s'⟩, trk'⟩, hst, hz0⟩ := hz0
      have hs' : s'.b = gs.b :=
        spkOracleImplTrackHalted_preserves_b_aux C K Dh encT decT idA idB qep s qy gs trk hst
      exact (ih u s' trk' z hz0).trans hs'
  have hbEq : finalSt.b = b := hb_pres initSt tr₀ ((b', finalSt), finalTr) hr
  dsimp only [initSt] at hbEq ⊢
  rw [hbEq]

theorem spkHop2PrgProgHaltedTier1_eval_pub {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)
    (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrgRedKTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encPt encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  funext chall; dsimp only [evalSpkSwapPrgHybrid]
  unfold spkHop2PrgProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte, spkHop2PrgProgHaltedReal]
  let prfReal : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp :=
    fun I => pure ((extractPRF C.F encPt).tag chall.1 I)
  rw [eval_redCoinToPrf
      (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k)
      prfReal (fun _ => A) (s, chall),
    redCoinToPrf_hop2GameTrackRed_prgCoinMode C K Dh encPt encT decT idA idB lam q qep k,
    hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      prgLiftedMode_evalSpec q qep k s chall A hA]
  rfl

theorem spkHop2PrfProgHaltedTier1_eval_pub {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)
    (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrfRedKTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  dsimp only [evalSpkSwapPrfHybrid]
  unfold spkHop2PrfProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte]
  let RG := hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k
  have hinit :
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).eval
        (.cons s .nil) =
      (do
        let r ← hop2Unif (Pt := Pt)
        let c ← hop2Unif (Pt := Pt)
        RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfTrackC, RG, hop2GameTrackRed, prfOracleMode, compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]
    simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, wk1Comp_eval]
    rfl
  dsimp only [CostedReduction.eval, spkHop2PrfProgHaltedReal, RG, hop2GameTrackRed] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold hop2PrfRedKTrackHalted
  refine bind_congr fun r => bind_congr fun c => ?_
  exact hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    prfOracleMode_evalSpec q qep k s (r, c) A hA

/-- **Tier-1 SPK `SpkCostedReds` bundle (`v1SpkHaltedTier1`)**:
uses `spkLeakRedHaltedTier1`, `spkLeakRedUAtomicProg`, `spkHop2PrgProgHaltedTier1`, and
`spkHop2PrfProgHaltedTier1` at `qepClamp qep q = min qep (q + 4)`, avoiding `SpkTier2Keys`
(`.mulK (2 ^ 64)` and `> 2 ^ 192` packed `Ty.tbl` keys) across all `w ∈ [64, 192]`. -/
@[expose] def v1SpkHaltedTier1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam :=
  mkSpkCostedRedsHalted
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q))
    (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    (fun k => spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
      (qepClamp qep q) k)
    (fun k => spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
      (qepClamp qep q) k)

/-- **Exact `=` agreement of `spkDslMaps (v1SpkHaltedTier1 …)` with `v1SessionRedsHaltedClamped`**
under `Function.Injective encT`, `ℓ < 10 ^ 6`, and `MakesAtMostQueries X q`. -/
theorem spkDslMaps_v1SpkHaltedTier1_eq_clamped {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (hInj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6) :
    let m₁ : SpkMaps Pt ℓ :=
      spkDslMaps (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    let m₂ : SpkMaps Pt ℓ :=
      spkDslMaps (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk
    (∀ s X, MakesAtMostQueries X q → m₁.spkLeakRed s X = m₂.spkLeakRed s X) ∧
    (∀ F, m₁.spkLeakRedU F = m₂.spkLeakRedU F) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, MakesAtMostQueries X q →
      m₁.hop2PrgRedK j s X = m₂.hop2PrgRedK j s X) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, MakesAtMostQueries X q →
      m₁.hop2PrfRedK j s X = m₂.hop2PrfRedK j s X) := by
  intro m₁ m₂
  refine ⟨fun s X hQ => ?_, fun F => ?_, fun j hj s X hQ => ?_, fun j hj s X hQ => ?_⟩
  · dsimp only [m₁, m₂, spkDslMaps, evalSpkLeakRed, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_spkLeakRed,
      v1SessionRedsHaltedClamped_spkLeakRed ℓ C K idA idB Dh encPt encT decT lam qep q,
      spkLeakRedHaltedTier1_eval_pub C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) s X
        hQ hℓ,
      spkLeakRedRInProgHalted_eval C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) s X
        hQ hℓ]
  · dsimp only [m₁, m₂, spkDslMaps, evalSpkLeakRedU, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_spkLeakRedU,
      v1SessionRedsHaltedClamped_spkLeakRedU ℓ C K idA idB Dh encPt encT decT lam qep q]
  · dsimp only [m₁, m₂, spkDslMaps, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj,
      v1SessionRedsHaltedClamped_hop2PrgRedK_of_lt ℓ C K idA idB Dh encPt encT decT lam qep q hj,
      spkHop2PrgProgHaltedTier1_eval_pub C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) j
        s X hj hQ hℓ,
      spkHop2PrgProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) j
        s X hInj hj hQ hℓ]
  · dsimp only [m₁, m₂, spkDslMaps, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj,
      v1SessionRedsHaltedClamped_hop2PrfRedK_of_lt ℓ C K idA idB Dh encPt encT decT lam qep q hj,
      spkHop2PrfProgHaltedTier1_eval_pub C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) j
        s X hj hQ hℓ,
      spkHop2PrfProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) j
        s X hInj hj hQ hℓ]

end Tier1SpkEval

/-! ## §2. `SpkOuterCoinSliceTier1`, `compileSessionFamilyTier1`, & `sessionRAMLinkWAbs_of_slices_tier1` -/

section Tier1Combiner

/-- **Compile `SessionRAMReds` using Tier-1 SPK (`v1SpkHaltedTier1`)** for `.spk` and
`v1SessionRedsHaltedClamped` for `.fig8`, `.fs`, `.outerDF`, and `.outerCoin`. -/
@[expose] def compileSessionRedsTier1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {w : ℕ} (_hw : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (P : SessionCompileParams ℓ Pt w _hw C K Dh encPt encT decT lam) :
    SessionRAMReds :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let dDF := compileOuterDF w R P.outerDF
  let dCoin := compileOuterCoin w R P.outerCoin
  { spk := compileSpkReds w R_spk P.spk
    fig8 := compileFig8Reds w R.fig8 P.fig8
    fs := compileFsRAMRedsR ℓ Pt C encT w _hw P.fs R.fs
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := dCoin.epoch0Red
    uniformStartRed := dCoin.uniformStartRed
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- **Tier-1 compiled `SessionRAMFamily Pt`**. -/
@[expose] def compileSessionFamilyTier1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (PF : SessionFamilyParams ℓ Pt w hw) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    compileSessionRedsTier1 hw C K idA idB Dh encPt encT decT lam qep q
      (PF C K idA idB Dh encPt encT decT lam qep q)

/-- **Tier-1 Slice 1 (`SC4`): `Spk` (via `v1SpkHaltedTier1` + `wOpSamp` `SpkCompileAgree`) +
`OuterCoin` (6 reductions).**
Eliminates `SpkTier2Keys` and requires zero `R.totalCost ≤ spkHopBudget` hypothesis. -/
structure SpkOuterCoinSliceTier1 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  spk : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → SpkRedParams ℓ Pt C K Dh encPt encT decT lam
  outerCoin : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam
  agree_spk : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        SpkCompileAgree w q qep
          (sessionClassesAbs Pt ℓ w n q).sess (sessionClassesAbs Pt ℓ w n q).prfFam
          (compileSpkReds w R_spk (spk C K idA idB Dh encPt encT decT 0 qep q))
          R_spk
  sim_outerCoin : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        OuterCoinSimHoles (pos_of_ramWordWindow hWin) q
          (sessionClassesAbs Pt ℓ w n q).sess
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
          (outerCoin C K idA idB Dh encPt encT decT 0 qep q)

/-- Assemble `SessionFamilyParams` from `SpkOuterCoinSliceTier1`, `FsSlice`, `Fig8Slice`, and
`OuterDFSlice`. -/
@[expose] def assembleFamilyParamsTier1 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} {hWin : RAMWordWindow w}
    (s1 : SpkOuterCoinSliceTier1 (Pt := Pt) ℓ w n hWin)
    (s2 : FsSlice (Pt := Pt) ℓ w n hWin)
    (s3 : Fig8Slice (Pt := Pt) ℓ w n hWin)
    (s4 : OuterDFSlice (Pt := Pt) ℓ w n hWin) :
    SessionFamilyParams ℓ Pt w (pos_of_ramWordWindow hWin) :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    { spk := s1.spk C K idA idB Dh encPt encT decT lam qep q
      fig8 := s3.fig8 C K idA idB Dh encPt encT decT lam qep q
      fs := s2.fs C K idA idB Dh encPt encT decT lam qep q
      outerDF := s4.outerDF C K idA idB Dh encPt encT decT lam qep q
      outerCoin := s1.outerCoin C K idA idB Dh encPt encT decT lam qep q }

end Tier1Combiner

/-! ## §3. Concrete Session instantiation of `refuseCorrB0Transducer` (`sessionRefuseParams`) -/

section SessionRefuseInst

/-- `n`-independent honest `.transmit`/`.chall` ciphertext bit cap (`128 * ℓ + 2 ^ 27`, matching
`spkSessRespCap ℓ`). -/
@[expose] def sessionRefuseCtCap (ℓ : ℕ) : ℕ := 128 * ℓ + 2 ^ 27

/-- Concrete `RefuseParams` at Session parameters `(ℓ, w, n, qep, q)`. -/
@[expose] def sessionRefuseParams (ℓ w n qep q : ℕ) : RefuseParams where
  ctCap := sessionRefuseCtCap ℓ
  w := w
  n := n
  nAns := sessionGameAnsBound ℓ qep n
  q := q

/-- **`BoundsOK (2 ^ (w - 4))` holds unconditionally for `sessionRefuseParams`** across the entire
`RAMWordWindow w` (`64 ≤ w ≤ 192`) and for arbitrary `n`, given `ℓ < 10 ^ 6`,
`2 * (q + 1) + 25002 < 2 ^ 32`, and `RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO`. -/
theorem sessionRefuseParams_boundsOK {ℓ w n qep q T_A : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n)) :
    (sessionRefuseParams ℓ w n qep q).BoundsOK (2 ^ (w - 4)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let M := sessionRefuseParams ℓ w n qep q
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  have hnAns_le : n + sessionAnsSlack ℓ qep = nAns := rfl
  have hnIO_eq : nAns + 2 ^ 23 = nIO := rfl
  have hnAns_pos : 1 ≤ nAns := by
    change 1 ≤ n + sessionAnsSlack ℓ qep
    unfold sessionAnsSlack; omega
  have hPow4 : 16 * 2 ^ (w - 4) = 2 ^ w := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hWidthLt : (16 * sessionTimeH ℓ qep q T_A n + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    dsimp only [nIO]
    exact Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega)
  have hStepGe : 1024 * nIO ≤ sessionStepTimeMax ℓ qep q n := by
    change 1024 * nIO ≤ ramTime (sessionCostSum ℓ qep q) (q + 2) nIO
    unfold ramTime ramQueryIOK
    have h1 : 1 * nIO ≤ (q + 2 + 1) * (nIO + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.one_mul] at h1
    omega
  have hTimeGe : 8192 * nIO ≤ sessionTimeH ℓ qep q T_A n := by
    unfold sessionTimeH; dsimp only; omega
  have hProdGe : 16 * (532480 * nIO) ≤ (16 * sessionTimeH ℓ qep q T_A n + nIO + 1) * (w + 1) := by
    calc 16 * (532480 * nIO)
        = (16 * (8192 * nIO)) * 65 := by omega
      _ ≤ (16 * sessionTimeH ℓ qep q T_A n + nIO + 1) * (w + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
  have hnIOLt : 532480 * nIO < 2 ^ (w - 4) := by omega
  have hCtLt : sessionRefuseCtCap ℓ + 1 < 2 ^ 28 := by
    unfold sessionRefuseCtCap; omega
  have hQLt : q < 2 ^ 31 := by omega
  have hWF1 : wordsFor w n ≤ n := wordsFor_le_self w n
  have hWF2 : wordsFor w (1 + n) ≤ 1 + n := wordsFor_le_self w (1 + n)
  have hWF3 : wordsFor w (1 + n + nAns) ≤ 1 + n + nAns := wordsFor_le_self w (1 + n + nAns)
  have hWF4 : wordsFor w nAns ≤ nAns := wordsFor_le_self w nAns
  have hWF5 : wordsFor w (sessionRefuseCtCap ℓ) ≤ sessionRefuseCtCap ℓ :=
    wordsFor_le_self w (sessionRefuseCtCap ℓ)
  have hQMul : q * (wordsFor w (sessionRefuseCtCap ℓ) + 1) < 2 ^ 59 := by
    have h1 : q * (wordsFor w (sessionRefuseCtCap ℓ) + 1) ≤ q * (sessionRefuseCtCap ℓ + 1) :=
      Nat.mul_le_mul_left q (by omega)
    have h2 : q * (sessionRefuseCtCap ℓ + 1) < 2 ^ 31 * 2 ^ 28 :=
      Nat.mul_lt_mul_of_lt_of_lt hQLt hCtLt
    omega
  have hMemBound : M.memTop ≤ 5 * nIO + q * (wordsFor w (sessionRefuseCtCap ℓ) + 1) + 2 ^ 34 := by
    unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
      RefuseParams.scratchCBase RefuseParams.outBufBase RefuseParams.pairBufBase
      RefuseParams.qBufBase RefuseParams.inEnd
    dsimp only [M, sessionRefuseParams, nAns, nIO] at hWF3 hWF4 hnAns_le hnIO_eq ⊢
    change _ + _ ≤ 5 * sessionIOBound ℓ qep n + _ + 2 ^ 34
    omega
  refine
    { w_ge := hw64
      w_le := hw192
      nAns_pos := hnAns_pos
      mem_le := by
        dsimp only [M] at hMemBound
        omega
      bank_le := le_rfl
      bits_fit := by
        dsimp only [sessionRefuseParams]
        change 1 + n + nAns + sessionRefuseCtCap ℓ + 16 < 2 ^ w
        omega }

/-- **Phase halting (`RAMPhaseHaltsStepAt`) at `bankSize = 2 ^ (w - 4)` for `sessionRefuseParams`**
(parametric in any primitive oracle `Prim`, covering both L2 `sessPrimSpec` and L3/CLI `MPrimGA`). -/
theorem sessionRefuse_haltsStep {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ℓ w n qep q T_A : ℕ} {bPrim : Prim.Domain → ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n))
    (hNE : ShortAnsNonemptyAt Prim bPrim) :
    let M := sessionRefuseParams ℓ w n qep q
    let bank := 2 ^ (w - 4)
    RAMPhaseHaltsStepAt (Prim + SessG ℓ) w (initProg M) 16 0 bank
      (ansBudgetSum bPrim (fun _ => M.nAns))
      (fun s => ∀ a ∈ s, a < bank)
      (fun out σ => out = [] ∧ LoopInv M bank q σ)
      (RAMSnapshot.empty rRefuse) (BitCodec.encode ()) ∧
    (∀ qRem snap, LoopInv M bank qRem snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (Prim + SessG ℓ) w (finProg M) 16 0 bank
        (ansBudgetSum bPrim (fun _ => M.nAns))
        (fun s => ∀ a ∈ s, a < bank)
        (fun out _ => out = [b])
        snap (BitCodec.encode b)) ∧
    (∀ qRem snap, LoopInv M bank (qRem + 1) snap →
      ∀ gq : (SessG ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        RAMPhaseHaltsStepAt (Prim + SessG ℓ) w (handleProg M) M.stepBudget 1 bank
          (ansBudgetSum bPrim (fun _ => M.nAns))
          (fun s => ∀ a ∈ s, a < bank)
          (fun _ σ => LoopInv M bank qRem σ)
          snap (BitCodec.encode gq)) := by
  have hB := sessionRefuseParams_boundsOK hℓ hq32 hWin hW
  exact
    ⟨initProg_haltsStep _ hB hNE,
     fun _ snap hLp b => finProg_haltsStep _ hB hNE snap hLp b,
     fun _ snap hLp gq hqFit => handleProg_haltsStep _ hB hNE snap hLp gq hqFit⟩

end SessionRefuseInst

/-! ## §4. Master Lemma 2 Bridge (`SessionTier1AllSlices` → `SessionSecureAbstract ℓ`) -/

section MasterBridge

/-- **Complete 4-lane + linker bundle for Abstract Lemma 2 (`SessionSecureAbstract ℓ`)** using
`compileSessionFamilyTier1`:
1. `s1`: `SC4`'s `SpkOuterCoinSliceTier1` (`v1SpkHaltedTier1` + `epoch0Red`/`uniformStartRed`),
2. `s2`: `SC2`'s `FsSlice` (9 FS reductions),
3. `s3`: `SC3`'s `Fig8Slice` (10 Figure-8 reductions),
4. `s4`: `AR`'s `OuterDFSlice` (`simFig8`, `simDeliverForge`, `challSimDF`, `B_*`),
5. `chainLeaf`: `SessionChainInLeafClasses sessionAdviceBudget ℓ` on the assembled
   `compileSessionFamilyTier1` family (via `SC1`'s `TransducerCompose` + `TCH`'s `Compile/Touched`
   + `sessionRefuseParams`). -/
structure SessionTier1AllSlices {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) where
  s1 : ∀ w n (hWin : RAMWordWindow w), SpkOuterCoinSliceTier1 (Pt := Pt) ℓ w n hWin
  s2 : ∀ w n (hWin : RAMWordWindow w), FsSlice (Pt := Pt) ℓ w n hWin
  s3 : ∀ w n (hWin : RAMWordWindow w), Fig8Slice (Pt := Pt) ℓ w n hWin
  s4 : ∀ w n (hWin : RAMWordWindow w), OuterDFSlice (Pt := Pt) ℓ w n hWin
  chainLeaf :
    SessionChainInLeafClasses sessionAdviceBudget ℓ
      (fun w n hWin =>
        compileSessionFamilyTier1 (pos_of_ramWordWindow hWin)
          (assembleFamilyParamsTier1 (s1 w n hWin) (s2 w n hWin) (s3 w n hWin) (s4 w n hWin)))

end MasterBridge

end Computational.Proofs.WordRAM.Session.ChainLink
