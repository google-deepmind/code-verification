/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed -- proof-setup: allow-public-import SessionS1StaticBounds, SessionS1ExtraWordBounds, SessionS1SpkExtraWordBounds, and SessionS1PhaseSpecs appear in public closed S1 theorems and ground witnesses
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkExtra
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

/-!
# Unconditionally Closed Slice `s1` (`#25`–`#29` + `spkLeakRedU`) Phase Specs & Ground `X25519Pt` Witnesses (`BankedSessionSpecsS1Close`)

**Not trusted.** Unconditionally closes all 6 Slice `s1` transducers (`spkLeakRed` `#27`,
`spkLeakRedU` `#26b`, `hop2PrgRedK` `#28`, `hop2PrfRedK` `#29`, `epoch0Red` `#25`, and
`uniformStartRed` `#26`) of `dynSessionRAMRedsTight` with **zero open hypothesis bundles**:

1. **`§1` `nAns_sess`-Generalized Closed `SessionS1PhaseSpecs` (`dynSessionRAMRedsTight_s1PhaseSpecs_closed_at`
   & `dynSessionRAMRedsTight_s1PhaseSpecs_closed`)**:
   * Supports any `nAns_sess ≥ sessionGameAnsBound ℓ qep 0` (`sessionAnsSlack ℓ qep`), serving
     both `#61` (`nAns_sess = sessionGameAnsBound ℓ qep n_red`) and `#67`
     (`nAns_sess = sessionGameAnsBound ℓ qep n < sessionGameAnsBound ℓ qep n_red`) out of the box.
2. **`§2` Closed `0`-Binder Ground `X25519Pt` + `cliSessPrimsA 999999` Witnesses at `ℓ = 999999`**:
   * Regime A (`w = 64, n_red = 2 ^ 20, ℓ = 999999, q = 100, qep = 105`) and Regime B
     (`w = 192, n_red = 2 ^ 130, ℓ = 999999, q = 2 ^ 30, qep = 2 ^ 30 + 5`, `ramWireMax < 2 ^ 130`,
     `0` `ramWireMax` hypotheses) ground `X25519Pt` witnesses covering `sessPhaseTimeStd` &
     `k_quad` absorption, `SessionS1StaticBounds`, `SessionS1SpkExtraWordBounds`,
     `SessionS1ExtraWordBounds`, `dynSessionRAMRedsTight_s1PhaseSpecs_closed_at`, and
     `dynSessionRAMRedsTight_s1PhaseSpecs_closed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Close

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkHopBudgetN spkLeakRedUBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (cliSessPrimsA ptPrfAnsBudget sessGameAnsBudget
  sessionCostSum sessionGameAnsBound sessionTimeH sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow ramWireMax)
open _root_.ReductionDsl (Comp CostedReduction Ops Sig Ty Var atomicSessionOps atomicSig
  e2eSessionCodec extractPtPrfBaseIface extractPtPrfIface liftRen)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (queries_hop2InitPrfTrackC
  queries_hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (prfOracleMode)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (lawful_x25519Pt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (sessAllPrimCap_le_spkOpCapTight
  wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessCoin1Spec
  sessPhaseTimeStd sessQueryMaxPtPrf sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  dynPatchInitOnlyRed_init_queries_eq liftStaticC_queries_eq patchIdsInComp_queries_eq)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 (SessionS1PhaseSpecs
  SessionS1StaticBounds hop2Coin_s1Phases_budget hop2PtPrf_s1Phases_budget
  sessCoinTight_s1Phases_budget sessGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base
  (dynSessionRAMRedsTight_s1_fuel_le dynSpkLeakRedU_s1RuntimePhases sessionCostSum_absorbs_kQuad
  sessionTimeH_absorbs_eight_hops_kQuad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed
  (dynEpoch0Red_s1ExtraWords dynSessionRAMRedsTight_s1StaticBounds dynUniformStartRed_s1ExtraWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkExtra
  (dynHop2PrfRedK_runtimeBounds_explicit dynHop2PrfRedK_s1ExtraWords_of_cap
  dynHop2PrgRedK_runtimeBounds_explicit dynHop2PrgRedK_s1ExtraWords_of_cap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra
  (dynSpkLeakRed_s1Spec_closed_at dynSpkLeakRed_s1Spec_closed_budget)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey elimDynComp_queries
  liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynPatchInitOnlyRed dynUniformStartRed elimDynInitOnlyRed mkInitOnlyDynRed
  patchIdsInComp)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynHop2PrfRedKTier1_redOps_spqrSplit dynHop2PrgRedKTier1_redOps_spqrSplit
  dynUniformStartRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynEpoch0Red_sessHonestAns
  dynEpoch0Red_size_and_costs dynEpoch0Red_tightRuntime dynEpoch0Red_wOpSamp_le
  dynHop2PrfRedKTier1_size_and_costs dynHop2PrfRedKTier1_totalQueries_le
  dynHop2PrfRedKTier1_wOpSampNonPtEq_le dynHop2PrgRedKTier1_size_and_costs
  dynHop2PrgRedKTier1_wOpSampNonPtEq_le dynSessionRAMRedsTight dynSessionRAMRedsTight_regs_bounds
  dynUniformStartRed_sessHonestAns dynUniformStartRed_size_and_costs
  dynUniformStartRed_tightRuntime dynUniformStartRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessBaseRed liftSessCoinBaseRed
  sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseReSampFn)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB ramWidthOK_of_mul_lt_pow)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (ptEqTagBase? ptEqTagCoin? unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfAnsPredTight
  spkFlatInputTy2048_dynInTy_bv256 spkFlatInputTy2048_dynInTy_hop2Chall
  spkFlatInputTy2048_dynInTy_prod_bv256 spkOpCapTight)

/-! ## §1. `nAns_sess`-Generalized Closed Slice `s1` Specs (`#25`–`#29` + `spkLeakRedU`) -/

section ClosedSpecsAt


/-- **Closed `#28` (`hop2PrgRedK`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynHop2PrgRedK_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessCoin1Spec ℓ Pt (SessG ℓ)
        ansSess n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
        w n_red q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q).spk.hop2PrgRedK j)
        (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) (Pt := Pt)
    C K Dh encPt encT decT lam w hw0 n_red qep q).2.2.1
  have hStat := dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM
    C K Dh encPt encT decT lam
  intro j hj
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨wExI, wExS, hwTot, hwI, hwS⟩ := dynHop2PrgRedK_s1ExtraWords_of_cap hLaw hPtFixed hPt768
    hWin hWRAM hℓ C K Dh encPt encT decT lam bPrim hbPrimHi hj
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    dynHop2PrgRedKTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey
    defaultIdKey lam ℓ q (qepClamp qep q) j
  have hR₀ : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hQF0 : (unqueryPtEqR (J := reSampI _
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) ptEqTagCoin?
      (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
        (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)))).finish.queries
      (fun _ => 1) (fun _ => 0) = 0 :=
    congrArg (fun R₁ => (unqueryPtEqR (J := reSampI _
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) ptEqTagCoin?
      (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
        (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R₁))).finish.queries
      (fun _ => 1) (fun _ => 0)) hR₀
  have hPh := hop2Coin_s1Phases_budget (qep := qep) hLaw hPtFixed hPt768 hWin hℓ hAnsSess hWRAM
    (spkFlatInputTy2048_dynInTy_hop2Chall ℓ w n_red Pt hWin.2)
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (dynHop2PrgRedKTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q hj)
    hSz hcI hcS hcF
    (dynHop2PrgRedK_runtimeBounds_explicit hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)
    (dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    hQF0 bPrim hbPrimNE hbPrimHi hwTot hwI hwS
  exact ⟨(hReg j).1, (hReg j).2, (hStat.hop2PrgRedK j hj).1, (hStat.hop2PrgRedK j hj).2, hPh⟩

/-- **Closed `#28` (`hop2PrgRedK`) `SessCoin1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
across all `j < spkSwapHybridCount` (`0` residual hypotheses). -/
theorem dynHop2PrgRedK_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessCoin1Spec ℓ Pt (SessG ℓ)
        (fun _ => nAns_sess) n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
        w n_red q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q).spk.hop2PrgRedK j)
        (fun _ => True) (fun _ _ => True) bPrim :=
  dynHop2PrgRedK_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Closed `#29` (`hop2PrfRedK`) `SessAdv1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynHop2PrfRedK_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
        ansSess n_red
        ptPrfAnsBudget sessQueryMaxPtPrf
        ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
        w n_red q q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q).spk.hop2PrfRedK j)
        (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) (Pt := Pt)
    C K Dh encPt encT decT lam w hw0 n_red qep q).2.2.2.1
  have hStat := dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM
    C K Dh encPt encT decT lam
  intro j hj
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨wExI, wExS, hwTot, hwI, hwS⟩ := dynHop2PrfRedK_s1ExtraWords_of_cap hLaw hPtFixed hPt768
    hWin hWRAM hℓ C K Dh encPt encT decT lam bPrim hbPrimHi hj
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    dynHop2PrfRedKTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey
    defaultIdKey lam ℓ q (qepClamp qep q) j
  have hR₀ : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hQI : (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).init.queries
      (fun _ => 1) (fun _ => 0) ≤ 4 := by
    dsimp only [dynHop2PrfRedKTier1]
    rw [dynPatchInitOnlyRed_init_queries_eq]
    change R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 4
    rw [hR₀]; dsimp only [spkHop2PrfProgHaltedReal]
    rw [queries_hop2InitPrfTrackC]; decide
  have hQS : (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).handle.queries
      (fun _ => 1) (fun _ => 0) ≤ 2 := by
    change R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2
    rw [hR₀]
    have hstep := queries_hop2StepTrackC (ℓ := ℓ) C K Dh encPt encT decT lam
      (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      q (qepClamp qep q) j
    dsimp only [prfOracleMode] at hstep
    exact hstep.trans (by decide)
  have hQF0 : (unqueryPtEqR (J := reSampI _
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)) ptEqTagBase?
      (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)))).finish.queries
      (fun _ => 1) (fun _ => 0) = 0 :=
    congrArg (fun R₁ => (unqueryPtEqR (J := reSampI _
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)) ptEqTagBase?
      (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R₁))).finish.queries
      (fun _ => 1) (fun _ => 0)) hR₀
  obtain ⟨hQOut, hPh⟩ := hop2PtPrf_s1Phases_budget hLaw hPtFixed hPt768 hWin hℓ hAnsSess hWRAM primImpl
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n_red Pt hWin.2)
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (dynHop2PrfRedKTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q hj)
    hSz hcI hcS hcF
    (dynHop2PrfRedK_runtimeBounds_explicit hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)
    (dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    hQI hQS hQF0
    (dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT lam qep q hj)
    bPrim hbPrimNE hbPrimHi hwTot hwI hwS
  exact ⟨(hReg j).1, (hReg j).2,
    (hStat.hop2PrfRedK j hj).1, (hStat.hop2PrfRedK j hj).2, hQOut, hPh⟩

/-- **Closed `#29` (`hop2PrfRedK`) `SessAdv1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
across all `j < spkSwapHybridCount` (`0` residual hypotheses). -/
theorem dynHop2PrfRedK_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
        (fun _ => nAns_sess) n_red
        ptPrfAnsBudget sessQueryMaxPtPrf
        ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
        w n_red q q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q).spk.hop2PrfRedK j)
        (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim :=
  dynHop2PrfRedK_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Closed `#25` (`epoch0Red`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynEpoch0Red_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).epoch0Red
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hRegEpoch0, _, _⟩ :=
    dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n_red qep q
  have hStat := dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM
    C K Dh encPt encT decT lam
  obtain ⟨wExI, wExS, wExF, hwTot, hwI, hwS, hwF⟩ :=
    dynEpoch0Red_s1ExtraWords hWin hLaw hPtFixed hℓ hq32 hWRAM C K Dh encPt encT decT lam
      bPrim hbPrimHi
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ :=
    dynEpoch0Red_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  let hRun := dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam
    qep q hℓ hq32 hWRAM
  have hPh := sessCoinTight_s1Phases_budget (qep := qep) (c_map := ratchetCostBudgetN q (qep + 1))
    hLaw hPtFixed hWin hℓ hAnsSess hWRAM
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n_red Pt hWin.2)
    (SessHonestAns (sessRefuseCtCap ℓ) w)
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynEpoch0Red_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF hRun
    (fun x fuel gq s hk hgq hR hsFit =>
      dynEpoch0Red_sessHonestAns hLaw hPt768 hWin hWRAM hℓ hq32 rfl hRun x fuel gq s hk hgq hR
        hsFit)
    (dynEpoch0Red_wOpSamp_le C K Dh encPt encT decT lam qep q)
    bPrim hbPrimNE hbPrimHi (wExI := wExI) (wExS := wExS) (wExF := wExF) hwTot hwI hwS hwF
  exact ⟨hRegEpoch0.1, hRegEpoch0.2, hStat.epoch0Red.1, hStat.epoch0Red.2, hPh⟩

/-- **Closed `#25` (`epoch0Red`) `SessCoin1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
(`0` residual hypotheses). -/
theorem dynEpoch0Red_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).epoch0Red
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim :=
  dynEpoch0Red_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Closed `#26` (`uniformStartRed`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynUniformStartRed_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      ansSess n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).uniformStartRed
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hRegUnif, _⟩ :=
    dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n_red qep q
  have hStat := dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM
    C K Dh encPt encT decT lam
  obtain ⟨wExI, wExS, wExF, hwTot, hwI, hwS, hwF⟩ :=
    dynUniformStartRed_s1ExtraWords hWin hLaw hPtFixed hℓ hq32 hWRAM C K Dh encPt encT decT lam
      bPrim hbPrimHi
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ :=
    dynUniformStartRed_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  let hRun := dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam
    qep q hℓ hq32 hWRAM
  have hPh := sessCoinTight_s1Phases_budget (qep := qep) (c_map := ratchetCostBudgetN q (qep + 1))
    hLaw hPtFixed hWin hℓ hAnsSess hWRAM
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n_red Pt hWin.2)
    (SessHonestAns (sessRefuseCtCap ℓ) w)
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynUniformStartRed_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF hRun
    (fun x fuel gq s hk hgq hR hsFit =>
      dynUniformStartRed_sessHonestAns hLaw hPt768 hWin hWRAM hℓ hq32 rfl hRun x fuel gq s hk
        hgq hR hsFit)
    (dynUniformStartRed_wOpSamp_le C K Dh encPt encT decT lam qep q)
    bPrim hbPrimNE hbPrimHi (wExI := wExI) (wExS := wExS) (wExF := wExF) hwTot hwI hwS hwF
  exact ⟨hRegUnif.1, hRegUnif.2, hStat.uniformStartRed.1, hStat.uniformStartRed.2, hPh⟩

/-- **Closed `#26` (`uniformStartRed`) `SessCoin1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
(`0` residual hypotheses). -/
theorem dynUniformStartRed_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).uniformStartRed
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim :=
  dynUniformStartRed_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Unconditionally closed Slice `s1` `SessionS1PhaseSpecs` assembler at arbitrary
`nAns_sess ≥ sessionGameAnsBound ℓ qep 0`** (`0` open hypothesis bundles, supporting both `#61` and
`#67` `SessionPrefixChainInLeafClasses` out of the box). -/
theorem dynSessionRAMRedsTight_s1PhaseSpecs_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessionS1PhaseSpecs ℓ Pt w n_red qep q primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
      nAns_sess bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hRegU := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
    n_red qep q).2.1
  have hStatU := (dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM
    C K Dh encPt encT decT lam).spkLeakRedU
  obtain ⟨hQOutU, hPhU⟩ := dynSpkLeakRedU_s1RuntimePhases hLaw hPtFixed hWin hℓ hWRAM primImpl
    C K Dh encPt encT decT lam bPrim hbPrimLo
  exact
    { spkLeakRed := dynSpkLeakRed_s1Spec_closed_at hLaw hPtFixed hWin hℓ hnAns hq32 hWRAM
        primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      spkLeakRedU := ⟨hRegU.1, hRegU.2, hStatU.1, hStatU.2, hQOutU, hPhU⟩
      hop2PrgRedK := dynHop2PrgRedK_s1Spec_closed_at hLaw hPtFixed hWin hℓ hnAns hWRAM
        C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      hop2PrfRedK := dynHop2PrfRedK_s1Spec_closed_at hLaw hPtFixed hWin hℓ hnAns hWRAM primImpl
        C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      epoch0Red := dynEpoch0Red_s1Spec_closed_at hLaw hPtFixed hWin hℓ hnAns hq32 hWRAM
        C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      uniformStartRed := dynUniformStartRed_s1Spec_closed_at hLaw hPtFixed hWin hℓ hnAns hq32 hWRAM
        C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi }

end ClosedSpecsAt

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Close
