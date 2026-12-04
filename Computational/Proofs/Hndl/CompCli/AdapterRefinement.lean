/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.CompCli.HndlBadKemBound -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.CompCli.HndlOomHopA -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
import Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBCoreAux
import Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBCore
import Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBAux
import Computational.Proofs.LibsignalCli.CliPqAdapterDefs
import Computational.Proofs.LibsignalCli.CliPqAdapterCoupling
import Computational.Proofs.LibsignalCli.CliPqKeyIndStep
import Computational.Proofs.LibsignalCli.CliPqStartStep
import Computational.Proofs.LibsignalCli.CliPqAdapterSmStep
import Computational.Proofs.LibsignalCli.MainHaltedCoupling
import Computational.Proofs.LibsignalCli.MainHaltedOnline
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# HNDL Binary-to-Model Refinement (Unmodified Lemma-4 Reuse)

Proves that any CLI runner satisfying the existing unmodified `CliSpecPqxdh` or
`CliSpecPqxdhOrExcusedAbort` specification (including the verified AArch64 ELF binary via Lemma 4,
`libsignal_cli_pq_binary_correct`) refines the session-tracked HNDL model experiment
`bhE2EHndlExpWithKiSessionTracked`, with zero changes to `LibsignalBinary/` or Lemma 4:

1. **Hop B (`cliPqHndlExpProjCoinLogged_good_val_le_e2eCoinLogged`)**: couples the send-coin-logged
   HNDL projected CLI experiment to `cliHndlE2EExpWithKiCoinLogged`, reusing all unmodified
   step bridges on non-`.revealDhSecrets` queries and discharging `.revealDhSecrets` directly
   from `CliKeyIndStateRel`.
2. **Online tracker coupling (`cliHndlE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr`)**:
   couples `cliHndlE2EExpWithKiCoinLogged` outside `KemFailBad` to
   `bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K)`.
3. **Exact Lemma-4 reuse theorems (`cliRun_hndl_refines_model`,
   `cliRun_hndl_refines_model_excused`)**: bounds `CliPqxdhHndlAdvantage` by
   `𝒟[bhE2EHndlExpWithKiSessionTracked ...].boolBias + kemDecapsFailureTerm + 2 * CliKemFailProbHndl`
   (plus `2 * CliPqxdhHndlFlagProb ... (CliPqxdhExcusedAbort exc run W)` in the excused form).
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey)
open CryptoGames.SM (ConfigR GameState corrR deliverR injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdh CliSpecPqxdhOrExcusedAbort Inputs)
open CryptoVerification.E2E (BHDrvM BHDrvMode BHE2EDrvState BHE2ESmResp BHModelInst BhShallowRed
  Bytes CliAdapterDrvRel CliAdapterState CliE2ERemoteIdInv CliGameAdversary
  CliGameAdversaryPerInstanceBounded CliKeyIndStateRel CliPqxdhExcusedAbort CliSpkBundleRel L_bh
  MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds ModelDriverBase ModelDriverInstanceMeta
  ModelDriverState PEParams SampledSessionKey UnreachedPqxdhPrimitives bhDecodePreKeyMsgE
  bhDrvInstClean bhDrvKiQueryOk bhDrvWon_eq_bhE2EDrvWon_of_cliRel bhE2EDrvInstClean bhE2EDrvWon
  bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhE2EStepLocalSm bhFwdU bhGameSpec bhIsBobAcceptSMResp
  bhIsBobRecvSMQuery bhIsInstQueryWithSpqr bhKiRefusedByInstMeta bhNoExtWithSpqr bhNoOpkRespPromoted bhPackSmResp
  bhShallowAdapterGameStep bhShallowAdapterImpl bhShallowQueryTarget bhTargetGameSpec
  bhUnpackSmResp cliAdapterDrvRel_init cliAdapterDrvRemoteIdInv_of_cliE2ERemoteIdInv
  cliAdapterInitState cliClause2BadKemBool cliDrvCtl cliDrvImpl cliE2ERemoteIdInv_init
  cliGameAdversaryReassoc cliGameSmSpec cliGameSpec cliKeyIndStepBridgeProp_holds
  cliSmStepBridgeProp_holds cliStartStepBridgeProp_holds cliUnifStepBridgeProp_holds
  cliCoinsTape? compositionLocalStart configRefuseEarlyBobCorr deliverRM driverSomeInstanceWon
  injectRM liftQueryImplStateT2 liftStateT modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (CoinLogM
  bhE2EStepLocalSmCoinLogged cliDrvImplCoinLogged cliDrvSMCoinLogged cliE2EDrvImplWithCoinLogged
  kemFailBad_sendTapesOfInputs sendTapesOfInputs)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBCoreAux (
  cliComposedAdapterImplWithCoinLogged cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2
  cliComposedAdapterImplWithCoinLogged_preserves_remoteIdInv
  cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 forgetCoinS2_cliDrvImplCoinLogged writerT_run_liftCoinS2
  writerT_run_liftM_prob)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBCore (cliAdapterCoinStepCoupled
  cliAdapterCoinStepCoupled_of_empty_log cliAdapterCoinStepCoupled_ret
  evalDist_bind_coinCoupled_le evalDist_bind_true_eq_probExpect_hopB probExpect_add_hopB)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBAux (
  cliDrvSMCoinLogged_adapter_coupling_ch cliDrvSMCoinLogged_adapter_coupling_tr)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker
  validSessionHaltTracker_kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedCoupling (AgreeInv PreservesInvBad
  ProjectsToHalted ProjectsToLogged ValidBadLog bhDecodeSmWireQuery bhE2ELocalStartSessionTracked
  oracleHaltedLogged oracleHaltedLogged_proj oracleLoggedTracked oracleLoggedTracked_proj
  validBadLog_kemFailBadLog)
open Computational.Proofs.LibsignalCli.MainHaltedOnline (oracleHaltedLogged_step
  oracleLoggedTracked_step oracleLogged_agree_halted)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun
  patchRun_eq_of_not)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliKemFailProbHndlFullPcs
  CliPqxdhHndlAdvantage CliPqxdhHndlFlagProb CliPqxdhHndlFullPcsAdvantage CliPqxdhHndlFullPcsFlagProb
  allTestedSessionsFreshHndl bhE2EHndlDrvImplWithSessionTracked bhE2EHndlExpWithKiSessionTracked
  bhHndlDrvKeyInd bhHndlDrvKiQueryOk cliHndlDrvImplCoinLogged cliHndlDrvImplProj
  cliHndlE2EDrvImplWithCoinLogged cliHndlE2EExpWithKiCoinLogged cliHndlFullPcsRunBadKemExp
  cliHndlRunBadKemExp cliPqHndlExpFlagged cliPqHndlExpProjCoinLogged cliPqHndlFullPcsExpFlagged
  cliPqHndlFullPcsExpProjCoinLogged guardPostCorrCli pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.CompCli.HndlBadKemBound (probExpect_simulateQ_cliHndlBadKem_eq_one_of_bad
  two_mul_cliHndlBadKemProb_modelPrims_le_kemCorrTerm
  two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTerm)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (cliGameAdversaryPerInstanceBounded_guardPostCorrCli
  cliPqHndlAdvantage_le_add_kemFail cliPqHndlAdvantage_le_add_kemFail_and_badProb
  cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli cliPqHndlExpFlagged_sendTapes_eq_projCoinLogged
  cliPqHndlFullPcsAdvantage_le_add_kemFail cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb
  cliPqHndlFullPcsExpFlagged_sendTapes_eq_projCoinLogged)

namespace Computational.Proofs.Hndl.CompCli.AdapterRefinement

/-! ## 1. HNDL composed adapter and `.revealDhSecrets` step bridge -/

/-- Single-step coin-logged adapter query implementation over `cliHndlE2EDrvImplWithCoinLogged`. -/
@[expose] def cliHndlAdapterStepImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhGameSpec S ℓ (BitVec 512))
      (StateT (CliAdapterState S) (StateT (BHE2EDrvState S ℓ) CoinLogM)) := fun q =>
  StateT.mk fun σ_ad =>
    simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT)
      ((bhShallowAdapterImpl S ℓ (BitVec 512) q).run σ_ad)

/-- Composed coin-logged HNDL adapter implementation over `cliGameSpec`. -/
@[expose] def cliHndlComposedAdapterImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (cliGameSpec S ℓ (BitVec 512))
      (StateT (CliAdapterState S) (StateT (BHE2EDrvState S ℓ) CoinLogM)) := fun q =>
  match q with
  | .inl (.inl (.inl n)) =>
    cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT (.inl n)
  | .inl (.inl (.inr kq)) =>
    cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT (.inr (.inl (.inl kq)))
  | .inl (.inr cq) =>
    cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT (.inr (.inl (.inr cq)))
  | .inr dq =>
    cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT (.inr (.inr dq))

private theorem pqxdhKeyIndImpl1KeyHndl_eq_real_of_ne {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (kq : SignalPqxdh.KeyIndQuery S)
    (hne : kq ≠ .revealDhSecrets) :
    pqxdhKeyIndImpl1KeyHndl S P kq = SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq := by
  cases kq with
  | revealDhSecrets => exact False.elim (hne rfl)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ => rfl

private theorem bhHndlDrvKiQueryOk_eq_of_ne {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (base : ModelDriverBase S) (kq : SignalPqxdh.KeyIndQuery S)
    (hne : kq ≠ .revealDhSecrets) :
    bhHndlDrvKiQueryOk P base kq = bhDrvKiQueryOk P base kq := by
  cases kq with
  | revealDhSecrets => exact False.elim (hne rfl)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ => rfl

private theorem compositionLocalStart_hndl_eq_real {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S) :
    compositionLocalStart (pqxdhKeyIndImpl1KeyHndl S P) C K bMode? σ sid =
      compositionLocalStart (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K bMode? σ sid := by
  unfold compositionLocalStart
  cases bhE2EGuard σ sid with
  | none => rfl
  | some g => rfl

private theorem cliHndlE2EDrvImplWithCoinLogged_eq_real_of_ne
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (tq : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (hne : tq ≠ .inr (.inl (.inl .revealDhSecrets))) :
    cliHndlE2EDrvImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT tq =
      cliE2EDrvImplWithCoinLogged P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT tq := by
  rcases tq with n | ((kq | ctlq) | ⟨i, sq⟩)
  · rfl
  · have hkne : kq ≠ .revealDhSecrets := fun h => hne (by subst h; rfl)
    ext σ
    unfold cliHndlE2EDrvImplWithCoinLogged cliE2EDrvImplWithCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      bhHndlDrvKiQueryOk_eq_of_ne P σ.toModelDriverBase kq hkne,
      pqxdhKeyIndImpl1KeyHndl_eq_real_of_ne P kq hkne]
  · cases ctlq with
    | startDR sid =>
      ext σ
      unfold cliHndlE2EDrvImplWithCoinLogged cliE2EDrvImplWithCoinLogged
      simp only [StateT.run_bind, StateT.run_get, pure_bind,
        compositionLocalStart_hndl_eq_real P C K]
  · rfl

private def isRevealDhTarget {S : SignalPqxdh.Setup} {ℓ : ℕ} :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool
  | .inr (.inl (.inl .revealDhSecrets)) => true
  | _ => false

private theorem isRevealDhTarget_eq_false_of_ne {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {tq : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain}
    (hne : tq ≠ .inr (.inl (.inl .revealDhSecrets))) :
    isRevealDhTarget tq = false := by
  rcases tq with _ | ((kq | _) | _)
  · rfl
  · cases kq <;> first | exact False.elim (hne rfl) | rfl
  · rfl
  · rfl

private theorem ne_of_isRevealDhTarget_eq_false {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {tq : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain}
    (hf : isRevealDhTarget tq = false) :
    tq ≠ .inr (.inl (.inl .revealDhSecrets)) := by
  intro h; subst h; cases hf

private theorem simulateQ_eq_of_no_revealDh
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    {impl₁ impl₂ : QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) m}
    (hEq : ∀ tq, tq ≠ .inr (.inl (.inl .revealDhSecrets)) → impl₁ tq = impl₂ tq)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (hNoRev : OracleComp.IsQueryBoundP oa (fun tq => isRevealDhTarget tq = true) 0) :
    simulateQ impl₁ oa = simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]
  | query_bind tq k ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hNoRev
    have hf : isRevealDhTarget tq = false := by
      rcases hNoRev.1 with h | h
      · exact Bool.eq_false_iff.mpr h
      · exact absurd h (Nat.not_lt_zero 0)
    have hne : tq ≠ .inr (.inl (.inl .revealDhSecrets)) := ne_of_isRevealDhTarget_eq_false hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hNoRev
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rw [hEq tq hne]
    exact congrArg (_ >>= ·) (funext fun r => ih r (hNoRev.2 r))

private theorem isQueryBoundP_zero_of_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (tq : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (hne : tq ≠ .inr (.inl (.inl .revealDhSecrets)))
    (k : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range tq →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (hk : ∀ r, OracleComp.IsQueryBoundP (k r)
      (fun q => isRevealDhTarget q = true) 0) :
    OracleComp.IsQueryBoundP ((liftM (OracleSpec.query tq) :
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>= k)
      (fun q => isRevealDhTarget q = true) 0 := by
  have hf : isRevealDhTarget tq = false := isRevealDhTarget_eq_false_of_ne hne
  rw [OracleComp.isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [hf]), fun r => by simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hk r⟩

private theorem bhShallowAdapterImpl_no_revealDh_of_ne {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (gq : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain)
    (hne : gq ≠ .inr (.inl (.inl .revealDhSecrets))) (σ_ad : CliAdapterState S) :
    OracleComp.IsQueryBoundP ((bhShallowAdapterImpl S ℓ (BitVec 512) gq).run σ_ad)
      (fun tq => isRevealDhTarget tq = true) 0 := by
  have hpure : ∀ {α : Type} (a : α),
      OracleComp.IsQueryBoundP (pure a : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
        (fun tq => isRevealDhTarget tq = true) 0 := fun _ =>
    OracleComp.isQueryBoundP_pure _ _ _
  have hqt : ∀ {α : Type} (tq : (bhTargetGameSpec S ℓ (BitVec 512)).Domain),
      (Sum.inr tq : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) ≠
        .inr (.inl (.inl .revealDhSecrets)) →
      ∀ (k : (bhTargetGameSpec S ℓ (BitVec 512)).Range tq →
          OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α),
      (∀ r, OracleComp.IsQueryBoundP (k r)
        (fun q => isRevealDhTarget q = true) 0) →
      OracleComp.IsQueryBoundP (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) tq >>= k)
        (fun q => isRevealDhTarget q = true) 0 := by
    intro α tq htq k hk
    change OracleComp.IsQueryBoundP
      ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr tq)) :
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>= k) _ 0
    exact isQueryBoundP_zero_of_step (.inr tq) htq k hk
  rcases gq with n | ((kq | ctlq) | ⟨i, sq⟩)
  · dsimp only [bhShallowAdapterImpl, bhFwdU, StateT.run]
    exact isQueryBoundP_zero_of_step (.inl n) (by simp) _ (fun _ => hpure _)
  · have hkne : (Sum.inr (.inl (.inl kq)) : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) ≠
        .inr (.inl (.inl .revealDhSecrets)) := by
      intro h
      exact hne (by cases h; rfl)
    dsimp only [bhShallowAdapterImpl, bhShallowAdapterGameStep, StateT.run]
    exact hqt (.inl (.inl kq)) hkne _ (fun _ => hpure _)
  · cases ctlq with
    | startDR sid =>
      dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep]
      exact hqt (.inl (.inr (.startDR sid))) (by simp) _ fun idx? => by
        cases idx? with
        | none => exact hpure _
        | some _ =>
          cases (CryptoVerification.E2E.bhShallowStepMirrorGuard (Sum.inr (σ_ad.2.2, sid))).2 <;>
            exact hpure _
  · dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep]
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    all_goals
      try cases p
    all_goals
      dsimp only []
      repeat (first
        | exact hpure _
        | exact hqt _ (by simp) _ (fun _ => by
            repeat (first | exact hpure _ | split))
        | split)

private theorem cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (hne : q ≠ .inl (.inl (.inr .revealDhSecrets))) :
    cliHndlComposedAdapterImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT q =
      cliComposedAdapterImplWithCoinLogged P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT q := by
  have hStep : ∀ (gq : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain),
      gq ≠ .inr (.inl (.inl .revealDhSecrets)) →
      cliHndlAdapterStepImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT gq =
        Computational.Proofs.LibsignalCli.CliKemFailCouplingHopBCoreAux.cliAdapterStepImplWithCoinLogged
          P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT gq := by
    intro gq hgq
    ext σ_ad σ_e2e
    exact congrArg (fun m => m.run σ_e2e)
      (simulateQ_eq_of_no_revealDh
        (fun tq htq => cliHndlE2EDrvImplWithCoinLogged_eq_real_of_ne P C K qep decT encT tq htq)
        ((bhShallowAdapterImpl S ℓ (BitVec 512) gq).run σ_ad)
        (bhShallowAdapterImpl_no_revealDh_of_ne gq hgq σ_ad))
  rcases q with ((n | kq) | cq) | dq
  · exact hStep (.inl n) (by simp)
  · have hkne : kq ≠ .revealDhSecrets := fun h => hne (by subst h; rfl)
    exact hStep (.inr (.inl (.inl kq))) (by intro h; cases h; exact hkne rfl)
  · exact hStep (.inr (.inl (.inr cq))) (by simp)
  · exact hStep (.inr (.inr dq)) (by simp)

private theorem cliHndlDrvImplCoinLogged_eq_real_of_ne
    (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (hne : q ≠ .inl (.inl (.inr .revealDhSecrets))) :
    cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT ext mode q =
      cliDrvImplCoinLogged S ℓ P run W qep decT encT ext mode q := by
  rcases q with ((n | kq) | cq) | dq
  · rfl
  · cases kq with
    | revealDhSecrets => exact False.elim (hne rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
    | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
    | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ => rfl
  · rfl
  · rfl

private theorem cliHndlDrvImplProj_eq_real_of_ne
    (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (hne : q ≠ .inl (.inl (.inr .revealDhSecrets))) :
    cliHndlDrvImplProj S ℓ P run W qep decT encT ext mode q =
      cliDrvImpl S ℓ P run W qep decT encT ext mode q := by
  rcases q with ((n | kq) | cq) | dq
  · rfl
  · cases kq with
    | revealDhSecrets => exact False.elim (hne rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
    | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
    | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ => rfl
  · rfl
  · rfl

private theorem cliHndlDrvImplCoinLogged_revealDhSecrets_run
    (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) :
    WriterT.run (((cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT ext mode
        (.inl (.inl (.inr .revealDhSecrets)))).run ds).run st) =
      pure (((SignalPqxdh.KeyIndResponse.dhSecretsResp
        (st.principals.map fun x => x.2.secIKA0)
        (st.spkBundles.map fun x => x.2.spkSk)
        (st.opkEntries.map fun x => x.2.opkSk)
        (st.sessions.map fun s => s.ekASk), ds), st), []) := by
  change WriterT.run (liftM (((bhHndlDrvKeyInd S ℓ P false .revealDhSecrets).run ds).run st) : CoinLogM _) = _
  rw [writerT_run_liftM_prob]
  have hbase : ((bhHndlDrvKeyInd S ℓ P false .revealDhSecrets).run ds).run st =
      pure ((SignalPqxdh.KeyIndResponse.dhSecretsResp
        (st.principals.map fun x => x.2.secIKA0)
        (st.spkBundles.map fun x => x.2.spkSk)
        (st.opkEntries.map fun x => x.2.opkSk)
        (st.sessions.map fun s => s.ekASk), ds), st) := by
    simp [bhHndlDrvKeyInd, SignalPqxdh.pqxdhKeyIndImpl, StateT.run_get, StateT.run_lift]
  rw [hbase, map_pure]

private theorem cliHndlDrvImplProj_revealDhSecrets_run
    (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) :
    (((cliHndlDrvImplProj S ℓ P run W qep decT encT ext mode
        (.inl (.inl (.inr .revealDhSecrets)))).run ds).run st) =
      pure ((SignalPqxdh.KeyIndResponse.dhSecretsResp
        (st.principals.map fun x => x.2.secIKA0)
        (st.spkBundles.map fun x => x.2.spkSk)
        (st.opkEntries.map fun x => x.2.opkSk)
        (st.sessions.map fun s => s.ekASk), ds), st) := by
  simp [cliHndlDrvImplProj, SignalPqxdh.pqxdhKeyIndImpl, StateT.run_lift, StateT.run_get]

private theorem cliHndlComposedAdapterImplWithCoinLogged_revealDhSecrets_run
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    WriterT.run (((cliHndlComposedAdapterImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P)
        C K qep decT encT (.inl (.inl (.inr .revealDhSecrets)))).run σ_ad).run σ_e2e) =
      pure (((SignalPqxdh.KeyIndResponse.dhSecretsResp
        (σ_e2e.st.principals.map fun x => x.2.secIKA0)
        (σ_e2e.st.spkBundles.map fun x => x.2.spkSk)
        (σ_e2e.st.opkEntries.map fun x => x.2.opkSk)
        (σ_e2e.st.sessions.map fun s => s.ekASk), σ_ad), σ_e2e), []) := by
  change WriterT.run ((simulateQ (cliHndlE2EDrvImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P)
      C K qep decT encT)
      ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inl (.inl .revealDhSecrets)))).run σ_ad)).run
        σ_e2e) = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleSpec.query_def,
    OracleQuery.input, OracleQuery.cont, simulateQ_pure, StateT.run_pure]
  dsimp only [cliHndlE2EDrvImplWithCoinLogged, bhHndlDrvKiQueryOk, pqxdhKeyIndImpl1KeyHndl,
    SignalPqxdh.pqxdhKeyIndImpl]
  simp only [Bool.false_eq_true, ↓reduceIte, WriterT.run_bind, WriterT.run_pure, map_pure]
  rfl

private theorem spkBundles_map_spkSk_eq_of_rel
    {l₁ l₂ : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    (h : List.Forall₂ CliSpkBundleRel l₁ l₂) :
    l₁.map (fun x => x.2.spkSk) = l₂.map (fun x => x.2.spkSk) := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.map_cons, hab.2.1, ih]

private theorem cliHndlRevealDhSecrets_coinStepCoupled
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) :
    let P := modelPrims X W
    cliAdapterCoinStepCoupled X W b qStart qs_rem
      (WriterT.run (((cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT ext mode
          (.inl (.inl (.inr .revealDhSecrets)))).run ds_cli).run st_cli))
      (WriterT.run (((cliHndlComposedAdapterImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P)
          W.C W.Q.K qep decT encT (.inl (.inl (.inr .revealDhSecrets)))).run σ_ad).run σ_e2e)) := by
  intro P
  rw [cliHndlDrvImplCoinLogged_revealDhSecrets_run,
    cliHndlComposedAdapterImplWithCoinLogged_revealDhSecrets_run]
  have hResp :
      SignalPqxdh.KeyIndResponse.dhSecretsResp
        (st_cli.principals.map fun x => x.2.secIKA0)
        (st_cli.spkBundles.map fun x => x.2.spkSk)
        (st_cli.opkEntries.map fun x => x.2.opkSk)
        (st_cli.sessions.map fun s => s.ekASk) =
      SignalPqxdh.KeyIndResponse.dhSecretsResp
        (σ_e2e.st.principals.map fun x => x.2.secIKA0)
        (σ_e2e.st.spkBundles.map fun x => x.2.spkSk)
        (σ_e2e.st.opkEntries.map fun x => x.2.opkSk)
        (σ_e2e.st.sessions.map fun s => s.ekASk) := by
    rw [hRel.st_rel.principals_eq, spkBundles_map_spkSk_eq_of_rel hRel.st_rel.spkBundles_rel,
      CryptoVerification.E2E.opkEntries_map_opkSk_eq_of_rel hRel.st_rel.opkEntries_rel, hRel.st_rel.sessions_eq]
  rw [hResp]
  exact cliAdapterCoinStepCoupled_ret _ st_cli ds_cli σ_ad σ_e2e [] hRel

private theorem forgetCoinS2_cliHndlDrvImplCoinLogged
    (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (mode : BHDrvMode S)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) :
    Prod.fst <$> WriterT.run (((cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT ext mode q).run ds).run st) =
      ((cliHndlDrvImplProj S ℓ P run W qep decT encT ext mode q).run ds).run st := by
  by_cases hq : q = .inl (.inl (.inr .revealDhSecrets))
  · subst hq
    rw [cliHndlDrvImplCoinLogged_revealDhSecrets_run, cliHndlDrvImplProj_revealDhSecrets_run,
      map_pure]
  · rw [cliHndlDrvImplCoinLogged_eq_real_of_ne S ℓ P run W qep decT encT ext mode q hq,
      cliHndlDrvImplProj_eq_real_of_ne S ℓ P run W qep decT encT ext mode q hq]
    exact congrArg (fun m => (m.run ds).run st)
      (forgetCoinS2_cliDrvImplCoinLogged S ℓ P run W qep decT encT ext mode q)

private theorem cliHndlComposedAdapterImplWithCoinLogged_preserves_remoteIdInv
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ)
    (hInv : CliE2ERemoteIdInv σ_e2e) :
    ∀ yw ∈ support (WriterT.run
        (((cliHndlComposedAdapterImplWithCoinLogged P (pqxdhKeyIndImpl1KeyHndl S P)
            C K qep decT encT q).run σ_ad).run σ_e2e)),
      CliE2ERemoteIdInv yw.1.2 := by
  by_cases hq : q = .inl (.inl (.inr .revealDhSecrets))
  · subst hq
    rw [cliHndlComposedAdapterImplWithCoinLogged_revealDhSecrets_run]
    intro yw hyw
    simp only [support_pure, Set.mem_singleton_iff] at hyw
    subst hyw
    exact hInv
  · rw [cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne P C K qep decT encT q hq]
    exact cliComposedAdapterImplWithCoinLogged_preserves_remoteIdInv P
      (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT q σ_ad σ_e2e hInv

private theorem simulateQ_cliHndlE2EDrvImplWithCoinLogged_L_bh_run
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (σ_e2e : BHE2EDrvState S ℓ) :
    (simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT)
      ((L_bh decT encT).eval (fun _ => cliGameAdversaryReassoc A) ())).run σ_e2e =
    (fun p => (p.1.1, p.2)) <$>
      (((simulateQ (cliHndlComposedAdapterImplWithCoinLogged P ki C K qep decT encT) A.run).run
        (cliAdapterInitState S)).run σ_e2e) := by
  have hAdRun : ∀ {α : Type} (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) α)
      (σ_ad : CliAdapterState S) (σ₀ : BHE2EDrvState S ℓ),
      (simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT)
        ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) oa).run σ_ad)).run σ₀ =
      (((simulateQ (cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT) oa).run σ_ad).run σ₀) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro σ_ad σ₀; simp only [simulateQ_pure, StateT.run_pure]
    | query_bind q mx ih =>
      intro σ_ad σ₀
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      dsimp only [cliHndlAdapterStepImplWithCoinLogged]
      exact bind_congr fun ⟨⟨r, σ_ad'⟩, σ_e2e'⟩ => ih r σ_ad' σ_e2e'
  have hReassoc : simulateQ (cliHndlAdapterStepImplWithCoinLogged P ki C K qep decT encT)
      (cliGameAdversaryReassoc A) =
      simulateQ (cliHndlComposedAdapterImplWithCoinLogged P ki C K qep decT encT) A.run := by
    unfold cliGameAdversaryReassoc; generalize A.run = oa
    induction oa using OracleComp.inductionOn with
    | pure a => simp only [simulateQ_pure]
    | query_bind q mx ih =>
      rcases q with ((n | kq) | cq) | dq <;> {
        simp only [simulateQ_bind, simulateQ_query, OracleSpec.query_def,
          cliHndlComposedAdapterImplWithCoinLogged, ih]
        rfl
      }
  have hEval :
      (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => cliGameAdversaryReassoc A) () =
      Prod.fst <$>
        ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) (cliGameAdversaryReassoc A)).run
          (cliAdapterInitState S)) := by
    dsimp [BhShallowRed.eval, L_bh]
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [hEval]
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  rw [hAdRun, hReassoc]

private theorem allTestedSessionsFreshHndl_eq_of_cliKeyIndStateRel
    {S : SignalPqxdh.Setup} {P : SignalPqxdh.Primitives}
    {st_cli st_e2e : SignalPqxdh.KeyIndState S}
    (hRel : CliKeyIndStateRel P st_cli st_e2e) :
    allTestedSessionsFreshHndl P st_cli = allTestedSessionsFreshHndl P st_e2e := by
  unfold allTestedSessionsFreshHndl
  rw [← hRel.principals_eq, ← hRel.sessions_eq, ← hRel.respSessions_eq]
  have hSess :
      (st_cli.sessions.all fun s =>
        !s.tested || SignalPqxdh.isKeyIndInitStillFresh P false st_cli.principals
          st_cli.spkBundles st_cli.respSessions s) =
      (st_cli.sessions.all fun s =>
        !s.tested || SignalPqxdh.isKeyIndInitStillFresh P false st_cli.principals
          st_e2e.spkBundles st_cli.respSessions s) := rfl
  have hResp :
      (st_cli.respSessions.all fun r =>
        !r.tested || SignalPqxdh.isKeyIndRespStillFresh P false st_cli.principals
          st_cli.spkBundles st_cli.sessions r) =
      (st_cli.respSessions.all fun r =>
        !r.tested || SignalPqxdh.isKeyIndRespStillFresh P false st_cli.principals
          st_e2e.spkBundles st_cli.sessions r) := by
    have hEqAll : ∀ {α : Type} (l : List α) (p q : α → Bool),
        (∀ r ∈ l, p r = q r) → l.all p = l.all q := by
      intro α l p q h
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp [List.all_cons, h a List.mem_cons_self,
          ih (fun r hr => h r (List.mem_cons_of_mem a hr))]
    refine hEqAll st_cli.respSessions _ _ fun r hr => ?_
    rw [hRel.resp_not_tested r hr]
    rfl
  rw [hSess, hResp]

private theorem evalDist_cliHndlPostObs_eq_of_rel
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {x : (Bool × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S}
    {y : (Bool × CliAdapterState S) × BHE2EDrvState S ℓ}
    (hr : x.1.1 = y.1.1)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem x.2 x.1.2 y.1.2 y.2) :
    𝒟[if !allTestedSessionsFreshHndl (modelPrims X W) x.2 then ($ᵗ Bool : ProbComp Bool)
      else pure (x.1.1 == b || driverSomeInstanceWon x.1.2 b)] =
    𝒟[if !allTestedSessionsFreshHndl (modelPrims X W) y.2.st then ($ᵗ Bool : ProbComp Bool)
      else pure (y.1.1 == b || bhE2EDrvWon y.2 b)] := by
  rw [hr, allTestedSessionsFreshHndl_eq_of_cliKeyIndStateRel hRel.st_rel,
    bhDrvWon_eq_bhE2EDrvWon_of_cliRel hRel]

/-! ## 2. Hop B: send-coin-logged HNDL CLI-to-model coupling -/

private theorem simulateQ_query_bind_run₂_hndl {ι : Type} {ospec : OracleSpec ι}
    {σ₁ σ₂ α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl ospec (StateT σ₁ (StateT σ₂ m)))
    (q : ospec.Domain) (oa : ospec.Range q → OracleComp ospec α)
    (s₁ : σ₁) (s₂ : σ₂) :
    (((simulateQ impl ((liftM (OracleSpec.query q) : OracleComp ospec _) >>= oa)).run s₁).run s₂) =
      ((((impl q).run s₁).run s₂) >>= fun z =>
        ((simulateQ impl (oa z.1.1)).run z.1.2).run z.2) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]

private theorem writerT_run_simulateQ_query_bind_cont_hndl {ι : Type} {ospec : OracleSpec ι}
    {σ₁ σ₂ α γ : Type}
    (impl : QueryImpl ospec (StateT σ₁ (StateT σ₂ CoinLogM)))
    (q : ospec.Domain) (oa : ospec.Range q → OracleComp ospec α)
    (s₁ : σ₁) (s₂ : σ₂)
    (G : List (BitVec 512) → (((α × σ₁) × σ₂) × List (BitVec 512)) → ProbComp γ)
    (hAssoc : ∀ acc z w₁ w₂, G acc (z, w₁ ++ w₂) = G (acc ++ w₁) (z, w₂))
    (acc : List (BitVec 512)) :
    (WriterT.run (((simulateQ impl ((liftM (OracleSpec.query q) : OracleComp ospec _) >>= oa)).run s₁).run s₂) >>=
        G acc) =
      (WriterT.run (((impl q).run s₁).run s₂) >>= fun zw =>
        WriterT.run (((simulateQ impl (oa zw.1.1.1)).run zw.1.1.2).run zw.1.2) >>=
          G (acc ++ zw.2)) := by
  rw [simulateQ_query_bind_run₂_hndl]
  simp only [WriterT.run_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  congr 1; funext ⟨z, w₁⟩
  congr 1; funext ⟨z', w₂⟩
  change G acc (z', w₁ ++ w₂) = G (acc ++ w₁) (z', w₂)
  exact hAssoc acc z' w₁ w₂

private theorem isQueryBoundP_congr_pred_hndl {ι α : Type} {spec : OracleSpec ι}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (h : ∀ q, p₁ q ↔ p₂ q) {n : ℕ}
    (oa : OracleComp spec α) :
    oa.IsQueryBoundP p₁ n ↔ oa.IsQueryBoundP p₂ n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => simp [OracleComp.IsQueryBoundP]
  | query_bind q oa ih =>
    simp only [OracleComp.isQueryBoundP_query_bind_iff]
    by_cases hp : p₁ q
    · have hp₂ : p₂ q := (h q).mp hp
      simp only [hp, hp₂, ↓reduceIte, not_true_eq_false, false_or]
      exact and_congr_right' (forall_congr' fun u => ih u)
    · have hp₂ : ¬ p₂ q := fun h2 => hp ((h q).mpr h2)
      simp only [hp, hp₂, ↓reduceIte, not_false_eq_true, true_or, true_and]
      exact forall_congr' fun u => ih u

private theorem simulateQ_cliHndlDrvImplCoinLogged_adapter_coupling_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hKeyInd : CryptoVerification.E2E.CliKeyIndStepBridgeProp S ℓ X W qep decT encT)
    (hStart : CryptoVerification.E2E.CliStartStepBridgeProp S ℓ run X W qep decT encT)
    (hSm : CryptoVerification.E2E.CliSmStepBridgeProp S ℓ run X W qep decT encT)
    (b val : Bool) (qStart : ℕ)
    (obs_cli : ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) → ProbComp Bool)
    (obs_ad : ((α × CliAdapterState S) × BHE2EDrvState S ℓ) → ProbComp Bool)
    (hObs : ∀ {n : ℕ} {qs_rem : ℕ → ℕ} x y, x.1.1 = y.1.1 →
      CliAdapterDrvRel S ℓ X W b n qs_rem x.2 x.1.2 y.1.2 y.2 →
      𝒟[obs_cli x] = 𝒟[obs_ad y])
    (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (acc : List (BitVec 512))
    {n qStart_rem : ℕ} {qs_rem : ℕ → ℕ}
    (hn : n + qStart_rem ≤ qStart)
    (hb_start : OracleComp.IsQueryBoundP oa (fun q => q matches .inl (.inr _)) qStart_rem)
    (hb_inst : ∀ k < qStart,
      OracleComp.IsQueryBoundP oa
        (fun q => bhIsInstQueryWithSpqr k q) (qs_rem k))
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b n qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e) :
    let P := modelPrims X W
    let impl_cli_log := cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT
      bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
    let impl_cli := cliHndlDrvImplProj S ℓ P run W qep decT encT
      bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
    let impl_ad_log := cliHndlComposedAdapterImplWithCoinLogged P
      (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT
    let G_cli : List (BitVec 512) →
        (((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) →
        ProbComp Bool :=
      fun acc0 xw => obs_cli xw.1 >>= fun out =>
        pure (if W.Q.K.KemFailBad
          ((acc0 ++ xw.2).map coinBytes)
          then false else (out == val))
    let G_ad : List (BitVec 512) →
        (((α × CliAdapterState S) × BHE2EDrvState S ℓ) × List (BitVec 512)) →
        ProbComp Bool :=
      fun acc0 yw => obs_ad yw.1 >>= fun out =>
        pure (if W.Q.K.KemFailBad
          ((acc0 ++ yw.2).map coinBytes)
          then false else (out == val))
    let F_bad : ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) → ProbComp Bool :=
      fun x => pure (cliClause2BadKemBool S P x.2 x.1.2)
    𝒟[WriterT.run (((simulateQ impl_cli_log oa).run ds_cli).run st_cli) >>= G_cli acc] {true} ≤
      𝒟[WriterT.run (((simulateQ impl_ad_log oa).run σ_ad).run σ_e2e) >>= G_ad acc] {true} +
        𝒟[(((simulateQ impl_cli oa).run ds_cli).run st_cli) >>= F_bad] {true} := by
  intro P impl_cli_log impl_cli impl_ad_log G_cli G_ad F_bad
  induction oa using OracleComp.inductionOn
      generalizing acc n qStart_rem qs_rem st_cli ds_cli σ_ad σ_e2e with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure, pure_bind]
    have hEq : 𝒟[G_cli acc (((a, ds_cli), st_cli), ∅)] {true} =
        𝒟[G_ad acc (((a, σ_ad), σ_e2e), ∅)] {true} := by
      dsimp only [G_cli, G_ad]
      rw [evalDist_bind_true_eq_probExpect_hopB, evalDist_bind_true_eq_probExpect_hopB]
      unfold SignalPqxdh.Security.probExpect
      rw [hObs ((a, ds_cli), st_cli) ((a, σ_ad), σ_e2e) rfl hRel]
    rw [hEq]
    exact le_self_add
  | query_bind q oa ih =>
    by_cases hBad : cliClause2BadKemBool S P st_cli ds_cli = true
    · have hBadOne :
          𝒟[(((simulateQ impl_cli ((liftM (OracleSpec.query q) : OracleComp _ _) >>= oa)).run ds_cli).run st_cli) >>=
              F_bad] {true} = 1 := by
        rw [evalDist_bind_true_eq_probExpect_hopB]
        exact probExpect_simulateQ_cliHndlBadKem_eq_one_of_bad S ℓ P run W qep
          decT encT (fun _ _ _ _ _ => some b) ((liftM (OracleSpec.query q) : OracleComp _ _) >>= oa) st_cli ds_cli hBad
      rw [hBadOne]
      exact (MeasureTheory.measure_le_one _ _).trans le_add_self
    · have hGood : cliClause2BadKemBool S P st_cli ds_cli = false := Bool.eq_false_iff.mpr hBad
      have hForget : Prod.fst <$> WriterT.run (((impl_cli_log q).run ds_cli).run st_cli) =
          ((impl_cli q).run ds_cli).run st_cli :=
        forgetCoinS2_cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT
          bhNoExtWithSpqr (fun _ _ _ _ _ => some b) q ds_cli st_cli
      have hRemPost : ∀ yw ∈ support (WriterT.run (((impl_ad_log q).run σ_ad).run σ_e2e)),
          CliE2ERemoteIdInv yw.1.2 :=
        cliHndlComposedAdapterImplWithCoinLogged_preserves_remoteIdInv P
          W.C W.Q.K qep decT encT q σ_ad σ_e2e hRem
      rw [writerT_run_simulateQ_query_bind_cont_hndl impl_cli_log q oa ds_cli st_cli G_cli
            (fun acc0 z w₁ w₂ => by dsimp only [G_cli]; simp only [List.append_assoc]) acc,
          writerT_run_simulateQ_query_bind_cont_hndl impl_ad_log q oa σ_ad σ_e2e G_ad
            (fun acc0 z w₁ w₂ => by dsimp only [G_ad]; simp only [List.append_assoc]) acc,
          simulateQ_query_bind_run₂_hndl impl_cli q oa ds_cli st_cli, bind_assoc]
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hb_start
      have hb_inst' : ∀ k < qStart,
          (¬ (bhIsInstQueryWithSpqr k q = true) ∨ 0 < qs_rem k) ∧
          ∀ u, OracleComp.IsQueryBoundP (oa u)
            (fun q' => bhIsInstQueryWithSpqr k q')
            (if bhIsInstQueryWithSpqr k q = true then
               qs_rem k - 1 else qs_rem k) := by
        intro k hk
        simpa only [OracleComp.isQueryBoundP_query_bind_iff] using hb_inst k hk
      rcases q with ((uq | kq) | ctlq) | ⟨i, sq⟩
      · have hStep : cliAdapterCoinStepCoupled X W b n qs_rem
            (WriterT.run (((impl_cli_log (.inl (.inl (.inl uq)))).run ds_cli).run st_cli))
            (WriterT.run (((impl_ad_log (.inl (.inl (.inl uq)))).run σ_ad).run σ_e2e)) := by
          dsimp only [impl_cli_log, impl_ad_log]
          rw [cliHndlDrvImplCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ _ _ _ _ (by simp),
            cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ (by simp)]
          exact cliAdapterCoinStepCoupled_of_empty_log
            (cliUnifStepBridgeProp_holds S ℓ X W qep decT encT hRel uq)
            (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                  bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                  writerT_run_liftCoinS2]; rfl)
            (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                  (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                  writerT_run_liftCoinS2])
        refine evalDist_bind_coinCoupled_le hForget hStep hRemPost _ _ _
          (fun xw yw hr hw hRel' hRem' => ?_)
        rw [← hr, ← hw]
        refine ih xw.1.1.1 (acc ++ xw.2) hn ?_ ?_ hRel' hRem'
        · simpa using hb_start.2 xw.1.1.1
        · intro k hk
          have hcond : @bhIsInstQueryWithSpqr S ℓ (BitVec 512) k
              (.inl (.inl (.inl uq))) = false := rfl
          simpa only [hcond, Bool.false_eq_true, ↓reduceIte] using (hb_inst' k hk).2 xw.1.1.1
      · have hStep : cliAdapterCoinStepCoupled X W b n qs_rem
            (WriterT.run (((impl_cli_log (.inl (.inl (.inr kq)))).run ds_cli).run st_cli))
            (WriterT.run (((impl_ad_log (.inl (.inl (.inr kq)))).run σ_ad).run σ_e2e)) := by
          by_cases hkq : kq = .revealDhSecrets
          · subst hkq
            exact cliHndlRevealDhSecrets_coinStepCoupled run X W qep decT encT
              bhNoExtWithSpqr (fun _ _ _ _ _ => some b) hRel
          · have hqne : (Sum.inl (Sum.inl (Sum.inr kq)) : (cliGameSpec S ℓ (BitVec 512)).Domain) ≠
                .inl (.inl (.inr .revealDhSecrets)) := fun h => hkq (by cases h; rfl)
            dsimp only [impl_cli_log, impl_ad_log]
            rw [cliHndlDrvImplCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ _ _ _ _ hqne,
              cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ hqne]
            exact cliAdapterCoinStepCoupled_of_empty_log
              (hKeyInd hRel hRem hGood kq)
              (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                    bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                    writerT_run_liftCoinS2]; rfl)
              (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                    writerT_run_liftCoinS2])
        refine evalDist_bind_coinCoupled_le hForget hStep hRemPost _ _ _
          (fun xw yw hr hw hRel' hRem' => ?_)
        rw [← hr, ← hw]
        refine ih xw.1.1.1 (acc ++ xw.2) hn ?_ ?_ hRel' hRem'
        · simpa using hb_start.2 xw.1.1.1
        · intro k hk
          have hcond : @bhIsInstQueryWithSpqr S ℓ (BitVec 512) k
              (.inl (.inl (.inr kq))) = false := rfl
          simpa only [hcond, Bool.false_eq_true, ↓reduceIte] using (hb_inst' k hk).2 xw.1.1.1
      · cases ctlq with
        | startDR sid =>
          have hpos : 0 < qStart_rem := by
            rcases hb_start.1 with hnot | hpos
            · exfalso; exact hnot rfl
            · exact hpos
          have hRelSucc : CliAdapterDrvRel S ℓ X W b (n + 1) qs_rem st_cli ds_cli σ_ad σ_e2e :=
            hRel.mono_qStart (Nat.le_succ n)
          have hLenLt : ds_cli.bhInsts.length < n + 1 :=
            Nat.lt_succ_of_le hRel.insts_len_le
          have hStep : cliAdapterCoinStepCoupled X W b (n + 1) qs_rem
              (WriterT.run (((impl_cli_log (.inl (.inr (.startDR sid)))).run ds_cli).run st_cli))
              (WriterT.run (((impl_ad_log (.inl (.inr (.startDR sid)))).run σ_ad).run σ_e2e)) := by
            dsimp only [impl_cli_log, impl_ad_log]
            rw [cliHndlDrvImplCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ _ _ _ _ (by simp),
              cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ (by simp)]
            exact cliAdapterCoinStepCoupled_of_empty_log
              (hStart hRelSucc hRem hGood hLenLt sid)
              (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                    bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                    writerT_run_liftCoinS2]; rfl)
              (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                    writerT_run_liftCoinS2])
          refine evalDist_bind_coinCoupled_le hForget hStep hRemPost _ _ _
            (fun xw yw hr hw hRel' hRem' => ?_)
          rw [← hr, ← hw]
          refine ih xw.1.1.1 (acc ++ xw.2) (n := n + 1) (qStart_rem := qStart_rem - 1)
            (by omega) ?_ ?_ hRel' hRem'
          · simpa using hb_start.2 xw.1.1.1
          · intro k hk
            have hcond : @bhIsInstQueryWithSpqr S ℓ (BitVec 512) k
                (.inl (.inr (.startDR sid))) = false := rfl
            simpa only [hcond, Bool.false_eq_true, ↓reduceIte] using (hb_inst' k hk).2 xw.1.1.1
      · have hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i := by
          intro hi
          have hi_lt : i < qStart := by have := hRel.insts_len_le; omega
          rcases (hb_inst' i hi_lt).1 with hnot | hpos
          · exfalso; apply hnot; simp [bhIsInstQueryWithSpqr]
          · exact hpos
        have hStep : cliAdapterCoinStepCoupled X W b n (Function.update qs_rem i (qs_rem i - 1))
            (WriterT.run (((impl_cli_log (.inr ⟨i, sq⟩)).run ds_cli).run st_cli))
            (WriterT.run (((impl_ad_log (.inr ⟨i, sq⟩)).run σ_ad).run σ_e2e)) := by
          dsimp only [impl_cli_log, impl_ad_log]
          rw [cliHndlDrvImplCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ _ _ _ _ (by simp),
            cliHndlComposedAdapterImplWithCoinLogged_eq_real_of_ne _ _ _ _ _ _ _ (by simp)]
          rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
          · exact cliDrvSMCoinLogged_adapter_coupling_tr qep decT encT
              bhNoExtWithSpqr hCli hℓ hRel
              (cliAdapterDrvRemoteIdInv_of_cliE2ERemoteIdInv hRem)
              i p m r hq_pos
          · exact cliDrvSMCoinLogged_adapter_coupling_ch qep decT encT
              bhNoExtWithSpqr hCli hℓ hRel
              (cliAdapterDrvRemoteIdInv_of_cliE2ERemoteIdInv hRem)
              i p m0 m1 r hq_pos
          · exact cliAdapterCoinStepCoupled_of_empty_log
              (hSm hRel hRem hGood i (.inl (.inl (.inr (p, c)))) hq_pos)
              (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                    bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                    writerT_run_liftCoinS2]; rfl)
              (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                    writerT_run_liftCoinS2])
          · exact cliAdapterCoinStepCoupled_of_empty_log
              (hSm hRel hRem hGood i (.inl (.inr (p, c))) hq_pos)
              (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                    bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                    writerT_run_liftCoinS2]; rfl)
              (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                    writerT_run_liftCoinS2])
          · exact cliAdapterCoinStepCoupled_of_empty_log
              (hSm hRel hRem hGood i (.inr p) hq_pos)
              (by rw [cliDrvImplCoinLogged_nonSend_eq_liftCoinS2 S ℓ P run W qep decT encT
                    bhNoExtWithSpqr (fun _ _ _ _ _ => some b) _ rfl,
                    writerT_run_liftCoinS2]; rfl)
              (by rw [cliComposedAdapterImplWithCoinLogged_nonSend_eq_liftCoinS2 P
                    (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) W.C W.Q.K qep decT encT _ rfl,
                    writerT_run_liftCoinS2])
        refine evalDist_bind_coinCoupled_le hForget hStep hRemPost _ _ _
          (fun xw yw hr hw hRel' hRem' => ?_)
        rw [← hr, ← hw]
        refine ih xw.1.1.1 (acc ++ xw.2) hn ?_ ?_ hRel' hRem'
        · simpa using hb_start.2 xw.1.1.1
        · intro k hk
          have h := (hb_inst' k hk).2 xw.1.1.1
          have hcond :
              (if @bhIsInstQueryWithSpqr S ℓ (BitVec 512) k
                    (.inr ⟨i, sq⟩) = true then
                 qs_rem k - 1
               else qs_rem k) =
              Function.update qs_rem i (qs_rem i - 1) k := by
            by_cases hki : k = i
            · subst hki; simp [bhIsInstQueryWithSpqr, Function.update]
            · have hik : (i == k) = false := beq_false_of_ne (Ne.symm hki)
              simp [bhIsInstQueryWithSpqr, Function.update, hki, hik]
          rwa [hcond] at h

private theorem cliPqHndlFullPcsExpProjCoinLogged_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt γ : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (p : Bool × List (BitVec 512) → ProbComp γ) :
    (cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A >>= p) =
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      WriterT.run (((simulateQ (cliHndlDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT
          bhNoExtWithSpqr (fun _ _ _ _ _ => some b)) A.run).run {}).run
        (SignalPqxdh.KeyIndState.empty S true)) >>= fun xw =>
        (if !allTestedSessionsFreshHndl (modelPrims X W) xw.1.2 then
           ($ᵗ Bool : ProbComp Bool)
         else pure (xw.1.1.1 == b || driverSomeInstanceWon xw.1.1.2 b)) >>=
          fun out => p (out, xw.2)) := by
  have h_emp : (∅ : List (BitVec 512)) = [] := rfl
  unfold cliPqHndlFullPcsExpProjCoinLogged
  simp only [WriterT.run_bind, writerT_run_liftM_prob, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind, List.nil_append]
  congr 1; funext b; congr 1; funext ⟨⟨⟨b', ds⟩, st⟩, w⟩
  split_ifs <;>
    simp only [writerT_run_liftM_prob, WriterT.run_pure, h_emp, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind, List.append_nil]

private theorem cliHndlE2EExpWithKiCoinLogged_L_bh_bind
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt γ : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (p : Bool × List (BitVec 512) → ProbComp γ) :
    (cliHndlE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) >>= p) =
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      WriterT.run (((simulateQ (cliHndlComposedAdapterImplWithCoinLogged P ki C K qep decT encT)
          A.run).run (cliAdapterInitState S)).run
        { b := b, st := SignalPqxdh.KeyIndState.empty S true }) >>= fun yw =>
        (if !allTestedSessionsFreshHndl P yw.1.2.st then
           ($ᵗ Bool : ProbComp Bool)
         else pure (yw.1.1.1 == b || bhE2EDrvWon yw.1.2 b)) >>=
          fun out => p (out, yw.2)) := by
  have h_emp : (∅ : List (BitVec 512)) = [] := rfl
  unfold cliHndlE2EExpWithKiCoinLogged
  simp only [WriterT.run_bind, writerT_run_liftM_prob, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind, List.nil_append]
  congr 1; funext b
  rw [simulateQ_cliHndlE2EDrvImplWithCoinLogged_L_bh_run P ki C K qep decT encT A
    { b := b, st := SignalPqxdh.KeyIndState.empty S true }]
  simp only [map_eq_bind_pure_comp, Function.comp_def, WriterT.run_bind, WriterT.run_pure,
    h_emp, bind_assoc, pure_bind, List.append_nil]
  congr 1; funext ⟨⟨⟨b', σ_ad⟩, σ_e2e⟩, w⟩
  split_ifs <;>
    simp only [writerT_run_liftM_prob, WriterT.run_pure, h_emp, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind, List.append_nil]

private theorem prEvent_good_val_eq_evalDist_bind_hndl (K : MlKem) (val : Bool)
    (oa : ProbComp (Bool × List (BitVec 512))) :
    Pr{let w ← oa}[w.1 = val ∧ ¬ (K.KemFailBad (w.2.map coinBytes) = true)] =
      𝒟[oa >>= fun w => pure (if K.KemFailBad (w.2.map coinBytes) then false else (w.1 == val))]
        {true} := by
  let f : Bool × List (BitVec 512) → Bool :=
    fun w => if K.KemFailBad (w.2.map coinBytes) then false else (w.1 == val)
  have hcongr :
      Pr{let w ← oa}[w.1 = val ∧ ¬ (K.KemFailBad (w.2.map coinBytes) = true)] =
        Pr{let w ← oa}[f w = true] :=
    prEvent_congr oa _ _ fun w => by
      dsimp only [f]
      cases K.KemFailBad (w.2.map coinBytes) <;> simp [beq_iff_eq]
  rw [hcongr, ← prEvent_map oa f (fun b => b = true),
      prEvent_eq_evalDist_singleton (f <$> oa) true, map_eq_bind_pure_comp]
  rfl

/-- Hop B for the full-PCS HNDL-handshake game: bounds the good-log probability in
`cliPqHndlFullPcsExpProjCoinLogged` by that in `cliHndlE2EExpWithKiCoinLogged true` (at `L_bh A`)
plus `cliHndlFullPcsRunBadKemExp`, permitting unrestricted Double Ratchet `corr-P` queries. -/
theorem cliPqHndlFullPcsExpProjCoinLogged_good_val_le_e2eCoinLogged
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_Lbh := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    Pr{let w ← cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] ≤
      Pr{let w ← cliHndlE2EExpWithKiCoinLogged true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
      𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true} := by
  intro P B_Lbh
  have hinj : Function.Injective encT := fun x y hxy =>
    Option.some.inj (by rw [← hdec x, ← hdec y, hxy])
  have hb_start0 : OracleComp.IsQueryBoundP A.run
      (fun q => q matches .inl (.inr _)) qStart :=
    (isQueryBoundP_congr_pred_hndl (fun q => by rcases q with ((_ | _) | _) | _ <;> exact Iff.rfl)
      A.run).mp hA.2.1
  let pGood : Bool × List (BitVec 512) → ProbComp Bool :=
    fun w => pure (if W.Q.K.KemFailBad (w.2.map coinBytes) then false else (w.1 == val))
  rw [prEvent_good_val_eq_evalDist_bind_hndl W.Q.K val
        (cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A),
      prEvent_good_val_eq_evalDist_bind_hndl W.Q.K val
        (cliHndlE2EExpWithKiCoinLogged true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh)]
  change 𝒟[cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A >>= pGood] {true} ≤
    𝒟[cliHndlE2EExpWithKiCoinLogged true S P
        (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh >>= pGood] {true} +
      𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true}
  rw [cliPqHndlFullPcsExpProjCoinLogged_bind run X W qep decT encT A pGood,
      cliHndlE2EExpWithKiCoinLogged_L_bh_bind P (pqxdhKeyIndImpl1KeyHndl S P)
        W.C W.Q.K qep decT encT A pGood]
  unfold cliHndlFullPcsRunBadKemExp
  dsimp only [P]
  rw [evalDist_bind_true_eq_probExpect_hopB ($ᵗ Bool),
      evalDist_bind_true_eq_probExpect_hopB ($ᵗ Bool),
      evalDist_bind_true_eq_probExpect_hopB ($ᵗ Bool),
      ← probExpect_add_hopB]
  refine SignalPqxdh.Security.probExpect_mono_of_support ($ᵗ Bool) _ _ (fun b_chal _ => ?_)
  exact simulateQ_cliHndlDrvImplCoinLogged_adapter_coupling_le run X W qep decT encT
    hCli hℓ
    (cliKeyIndStepBridgeProp_holds S ℓ X W hK_tot hP qep decT encT)
    (cliStartStepBridgeProp_holds S ℓ run X W hCli hK_tot hP Dh encPt encT decT qep hℓ
      hDh hX hdec hinj hdum hz hD)
    (cliSmStepBridgeProp_holds S ℓ run X W hCli hK_tot hP Dh encPt encT decT qep hℓ
      hDh hX hdec hinj hdum hz hD)
    b_chal val qStart
    (fun x => if !allTestedSessionsFreshHndl (modelPrims X W) x.2 then
                ($ᵗ Bool : ProbComp Bool)
              else pure (x.1.1 == b_chal || driverSomeInstanceWon x.1.2 b_chal))
    (fun y => if !allTestedSessionsFreshHndl (modelPrims X W) y.2.st then
                ($ᵗ Bool : ProbComp Bool)
              else pure (y.1.1 == b_chal || bhE2EDrvWon y.2 b_chal))
    (fun x y hr hRel => evalDist_cliHndlPostObs_eq_of_rel hr hRel)
    A.run [] (n := 0) (qStart_rem := qStart) (qs_rem := qs)
    (Nat.zero_add qStart).le hb_start0 hA.2.2
    (cliAdapterDrvRel_init S ℓ X W b_chal 0 qs)
    (cliE2ERemoteIdInv_init S ℓ b_chal true)

/-- Hop B for the Forward-Secrecy HNDL game (`guardPostCorrCli A`): bounds the good-log probability
in `cliPqHndlExpProjCoinLogged` by that in `cliHndlE2EExpWithKiCoinLogged true`
(at `L_bh (guardPostCorrCli A)`) plus `cliHndlRunBadKemExp`. -/
theorem cliPqHndlExpProjCoinLogged_good_val_le_e2eCoinLogged
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_Lbh := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    Pr{let w ← cliPqHndlExpProjCoinLogged S run X W ℓ qep decT encT A}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] ≤
      Pr{let w ← cliHndlE2EExpWithKiCoinLogged true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
      𝒟[cliHndlRunBadKemExp S P run W ℓ qep decT encT A] {true} :=
  cliPqHndlFullPcsExpProjCoinLogged_good_val_le_e2eCoinLogged S ℓ run X W hCli hK_tot hP
    Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs (guardPostCorrCli A)
    (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA) val

/-- Combines Hop A and Hop B for `cliPqHndlFullPcsExpFlagged`. -/
theorem cliPqHndlFullPcsExpFlagged_good_val_le_e2eCoinLogged
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run₀ : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run₀ X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_Lbh := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    Pr{let z ← cliPqHndlFullPcsExpFlagged S run₀ X W ℓ qep decT encT A}[
        z.1 = val ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
      Pr{let w ← cliHndlE2EExpWithKiCoinLogged true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
      𝒟[cliHndlFullPcsRunBadKemExp S P run₀ W ℓ qep decT encT A] {true} := by
  intro P B_Lbh
  have hProj :=
    cliPqHndlFullPcsExpFlagged_sendTapes_eq_projCoinLogged S run₀ X W ℓ qep decT encT A hCli hℓ
  have hL :
      Pr{let z ← cliPqHndlFullPcsExpFlagged S run₀ X W ℓ qep decT encT A}[
          z.1 = val ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] =
        Pr{let p ← Prod.map id sendTapesOfInputs <$>
            cliPqHndlFullPcsExpFlagged S run₀ X W ℓ qep decT encT A}[
          p.1 = val ∧ ¬ (W.Q.K.KemFailBad p.2 = true)] := by
    rw [prEvent_map]
    exact prEvent_congr _ _ _ fun z => by
      dsimp only [Prod.map, id]
      rw [kemFailBad_sendTapesOfInputs]
  have hR :
      Pr{let p ← Prod.map id (List.map coinBytes) <$>
            cliPqHndlFullPcsExpProjCoinLogged S run₀ X W ℓ qep decT encT A}[
          p.1 = val ∧ ¬ (W.Q.K.KemFailBad p.2 = true)] =
        Pr{let w ← cliPqHndlFullPcsExpProjCoinLogged S run₀ X W ℓ qep decT encT A}[
          w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] := by
    rw [prEvent_map]
    exact prEvent_congr _ _ _ fun w => Iff.rfl
  rw [hL, hProj, hR]
  exact cliPqHndlFullPcsExpProjCoinLogged_good_val_le_e2eCoinLogged S ℓ run₀ X W hCli hK_tot hP
    Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val

/-- Combines Hop A and Hop B for `cliPqHndlExpFlagged`. -/
theorem cliPqHndlExpFlagged_good_val_le_e2eCoinLogged
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run₀ : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run₀ X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_Lbh := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    Pr{let z ← cliPqHndlExpFlagged S run₀ X W ℓ qep decT encT A}[
        z.1 = val ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
      Pr{let w ← cliHndlE2EExpWithKiCoinLogged true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K ℓ qep decT encT B_Lbh}[
        w.1 = val ∧ ¬ (W.Q.K.KemFailBad (w.2.map coinBytes) = true)] +
      𝒟[cliHndlRunBadKemExp S P run₀ W ℓ qep decT encT A] {true} := by
  rw [cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsExpFlagged_good_val_le_e2eCoinLogged S ℓ run₀ X W hCli hK_tot hP
    Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs (guardPostCorrCli A)
    (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA) val

/-! ## 3. Online `SessionHaltTracker` coupling for HNDL -/

private def liftProb2H {σ Coins α : Type} (c : ProbComp α) :
    StateT σ (StateT (List Coins) ProbComp) α :=
  StateT.lift (StateT.lift c)

private theorem liftProb2H_run {σ Coins α : Type} (c : ProbComp α) (s : σ) (gLog : List Coins) :
    ((liftProb2H c).run s).run gLog = (fun a => ((a, s), gLog)) <$> c := by
  dsimp [liftProb2H, StateT.lift, StateT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem liftProb2H_agreeInv {σ Coins α : Type}
    (good : List Coins → Prop) (Inv : σ → List Coins → Prop) (c : ProbComp α) :
    AgreeInv good Inv (liftProb2H c) (liftProb2H c) :=
  AgreeInv.refl
    { pres_bad := fun s gLog hbad z hz => by
        rw [liftProb2H_run, support_map] at hz
        rcases hz with ⟨a, _, rfl⟩; exact hbad
      pres_inv := fun s gLog hinv z hz => by
        rw [liftProb2H_run, support_map] at hz
        rcases hz with ⟨a, _, rfl⟩; exact hinv }

private theorem liftProb2H_projLogged {σ τ Coins α : Type} (c : ProbComp α) :
    ProjectsToLogged (σ := σ) (τ := τ) (Coins := Coins)
      (liftProb2H c) (liftM c : StateT σ (WriterT (List Coins) ProbComp) α) := by
  intro s tracks gLog
  rw [liftProb2H_run]
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, StateT.run,
    WriterT.liftTell, WriterT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem liftProb2H_projHalted {σH Coins α : Type} (c : ProbComp α) :
    ProjectsToHalted (σH := σH) (Coins := Coins)
      (liftProb2H c) (liftM c : StateT σH ProbComp α) := by
  intro s gLog
  rw [liftProb2H_run]
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, StateT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem prEvent_map_eq_hndl {α β : Type} (f : α → β) (c : ProbComp α) (P : β → Prop) :
    Pr{let y ← f <$> c}[P y] = Pr{let x ← c}[P (f x)] := by
  simp only [Functor.map_map]

private theorem bhE2ELocalStartSessionTracked_proj_hndl {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (sid : SignalPqxdh.SessionId S) :
    (fun p => (p.1, p.2.1)) <$>
        bhE2ELocalStartSessionTracked initTrack ki C K bMode? (σ, tracks) sid =
      compositionLocalStart ki C K bMode? σ sid := by
  unfold bhE2ELocalStartSessionTracked compositionLocalStart
  dsimp only
  cases bhE2EGuard σ sid with
  | none => simp
  | some g =>
    rcases g with ⟨_, _, u, j⟩
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
    refine bind_congr fun ⟨kr1, st1⟩ => ?_
    cases kr1 with
    | drKeyResp dk => simp
    | _ => simp

private theorem bhE2ELocalStartSessionTracked_support_hndl {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (sid : SignalPqxdh.SessionId S)
    {p : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support (bhE2ELocalStartSessionTracked initTrack ki C K bMode? (σ, tracks) sid))
    {t : τ} (ht : t ∈ p.2.2) :
    t ∈ tracks ∨ ∃ k, t = initTrack k := by
  unfold bhE2ELocalStartSessionTracked at hp
  dsimp only at hp
  cases h : bhE2EGuard σ sid with
  | none =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact .inl ht
  | some g =>
    rcases g with ⟨_, _, u, j⟩
    simp only [h, support_bind, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨⟨kr1, st1⟩, _, hp⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨kr2, st2⟩, _, ac, _, rfl⟩
      dsimp only at ht
      split at ht
      · rcases List.mem_append.mp ht with hm | hm
        · exact .inl hm
        · exact .inr ⟨_, List.mem_singleton.mp hm⟩
      · exact .inl ht
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact .inl ht

private theorem bhE2EStepLocalSmCoinLogged_eq_decode_hndl {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    bhE2EStepLocalSmCoinLogged C K qep decT encT σ i q = (do
      if !bhE2EDrvInstClean σ i then return ((none, none, none), σ)
      else
        match σ.insts[i]?, σ.instMeta[i]? with
        | some d, some im =>
          if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
            let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
            let σ' := { σ with instMeta := σ.instMeta.set i imCorr }
            return ((none, none, none), σ')
          else
            match d.gs with
            | none => return ((none, none, none), σ)
            | some gs =>
              match bhDecodeSmWireQuery im d q with
              | none => return ((none, none, none), σ)
              | some q' =>
                let spqr := spqrV1SessionUniformCoins C.F K
                let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                let (r, gs') ← (CryptoVerification.E2E.oracleImplRM
                  (CryptoVerification.E2E.smSchemeCoinLogged sch) (2 + 1) qep cfg q').run gs
                let accepted := bhIsBobAcceptSMResp q' r
                let im' := if !im.bobAccepted && accepted then
                    { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                  else im
                let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                                   instMeta := σ.instMeta.set i im' }
                return (bhPackSmResp q' r, σ1)
        | _, _ => return ((none, none, none), σ)) := by
  unfold bhE2EStepLocalSmCoinLogged
  cases bhE2EDrvInstClean σ i
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases σ.insts[i]? with
    | none => rfl
    | some d =>
      cases σ.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        cases (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => rfl
          | some gs =>
            dsimp only
            rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
            · rfl
            · rfl
            · cases P
              · dsimp [bhDecodeSmWireQuery]; cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · dsimp [bhDecodeSmWireQuery]
                cases im.bobAccepted
                · simp only [Bool.not_false, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
            · cases P
              · dsimp [bhDecodeSmWireQuery]; cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · dsimp [bhDecodeSmWireQuery]
                cases im.bobAccepted
                · simp only [Bool.not_false, ↓reduceIte]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
            · rfl
        · rfl

private def stepLocalSmCoreH {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (i : ℕ)
    (q q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) :
    StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp)
      ((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q) := do
  let spqr := spqrV1SessionUniformCoins C.F K
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
  let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
  let tr₀ := (tracks[i]?).getD (initTrack default)
  let gLog ← StateT.lift get
  let z ← liftProb2H (((ora sch cfg q').run gs).run (tr₀, gLog))
  let r := z.1.1
  let gs' := z.1.2
  let tr' := z.2.1
  let gLog' := z.2.2
  let accepted := bhIsBobAcceptSMResp q' r
  let im' := if !im.bobAccepted && accepted then
      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
    else im
  let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                     instMeta := σ.instMeta.set i im' }
  set (σ1, tracks.set i tr')
  StateT.lift (set gLog')
  return bhUnpackSmResp q (bhPackSmResp q' r)

private def stepLocalSmCoupledH {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp)
      ((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q) := do
  let σH ← get
  let σ := σH.1
  let tracks := σH.2
  if !bhE2EDrvInstClean σ i then return bhUnpackSmResp q (none, none, none)
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
        let σ' := { σ with instMeta := σ.instMeta.set i imCorr }
        set (σ', tracks)
        return bhUnpackSmResp q (none, none, none)
      else
        match d.gs with
        | none => return bhUnpackSmResp q (none, none, none)
        | some gs =>
          match bhDecodeSmWireQuery im d q with
          | none => return bhUnpackSmResp q (none, none, none)
          | some q' => stepLocalSmCoreH initTrack ora C K decT encT σ tracks i q q' d im gs
    | _, _ => return bhUnpackSmResp q (none, none, none)

private def drvImplCoupledHndl {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp)) := fun q =>
  match q with
  | .inl n => liftProb2H (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftProb2H ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftProb2H (bhE2ELocalStartSessionTracked initTrack ki C K (some σH.1.b) σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => stepLocalSmCoupledH initTrack ora C K decT encT i sq

private def bhE2EHndlDrvImplWithSessionTrackedCoupling {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhHndlDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftM ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftM (bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← liftM
      (Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
        T C K qep decT encT σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

private def bhE2EHndlExpWithKiSessionTrackedCoupling {τ : Type} {ℓ : ℕ}
    (T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', σH) ←
    (simulateQ (bhE2EHndlDrvImplWithSessionTrackedCoupling T P ki C K qep decT encT) B).run
      ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  if !allTestedSessionsFreshHndl P σH.1.st then $ᵗ Bool
  else return (b' == b || bhE2EDrvWon σH.1 b)

private theorem stepLocalSmCoupledH_run_some {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (gLog : List (BitVec 512))
    (i : ℕ) (q q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) :
    (((stepLocalSmCoreH initTrack ora C K decT encT σ tracks i q q' d im gs).run
        (σ, tracks)).run gLog) =
      (fun z =>
          let r := z.1.1
          let gs' := z.1.2
          let tr' := z.2.1
          let gLog' := z.2.2
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
              { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
            else im
          let σ1 := { σ with insts := σ.insts.set i { d with gs := some gs' },
                             instMeta := σ.instMeta.set i im' }
          ((bhUnpackSmResp q (bhPackSmResp q' r), (σ1, tracks.set i tr')), gLog')) <$>
        (((ora (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
            (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT)
            q').run gs).run ((tracks[i]?).getD (initTrack default), gLog)) := by
  dsimp only [stepLocalSmCoreH, liftProb2H, StateT.lift, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem drvImplLoggedHndl_proj {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    ProjectsToLogged
      (drvImplCoupledHndl T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT t) := by
  intro σ tracks gLog
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · exact liftProb2H_projLogged _ σ tracks gLog
  · dsimp only [drvImplCoupledHndl, cliHndlE2EDrvImplWithCoinLogged]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (!bhHndlDrvKiQueryOk P σ.toModelDriverBase kq)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;>
        simp [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, liftProb2H_run,
          WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, bind_assoc, List.append_nil]
    · simp [WriterT.run_pure, List.append_nil]
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupledHndl, cliHndlE2EDrvImplWithCoinLogged]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, WriterT.run_bind, WriterT.run_pure, liftProb2H_run, writerT_run_liftM_prob]
      rw [← bhE2ELocalStartSessionTracked_proj_hndl T.init ki C K (some σ.b) σ tracks sid]
      simp [map_eq_bind_pure_comp, bind_assoc, List.append_nil]
  · dsimp only [drvImplCoupledHndl, stepLocalSmCoupledH, cliHndlE2EDrvImplWithCoinLogged]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, WriterT.run_bind, StateT.run_lift]
    rw [bhE2EStepLocalSmCoinLogged_eq_decode_hndl]
    cases bhE2EDrvInstClean σ i
    · simp [WriterT.run_pure, List.append_nil]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases σ.insts[i]? with
      | none => simp [WriterT.run_pure, List.append_nil]
      | some d =>
        cases σ.instMeta[i]? with
        | none => simp [WriterT.run_pure, List.append_nil]
        | some im =>
          dsimp only
          cases (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases d.gs with
            | none => simp [WriterT.run_pure, List.append_nil]
            | some gs =>
              dsimp only
              cases bhDecodeSmWireQuery im d sq with
              | none => simp [WriterT.run_pure, List.append_nil]
              | some q' =>
                dsimp only
                rw [stepLocalSmCoupledH_run_some]
                let spqr := spqrV1SessionUniformCoins C.F K
                let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                let tr₀ := (tracks[i]?).getD (T.init default)
                let post (r : _) (gs' : _) : BHE2ESmResp ℓ × BHE2EDrvState S ℓ :=
                  let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                    else im
                  (bhPackSmResp q' r,
                    { σ with insts := σ.insts.set i { d with gs := some gs' },
                             instMeta := σ.instMeta.set i im' })
                have hlhs :
                    (fun z => ((z.1.1, z.1.2.1), z.2)) <$>
                      ((fun z =>
                        ((bhUnpackSmResp sq (post z.1.1 z.1.2).1,
                          ((post z.1.1 z.1.2).2, tracks.set i z.2.1)), z.2.2)) <$>
                        (((oracleLoggedTracked T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) =
                    (fun y : ((_ × _) × List (BitVec 512)) =>
                        ((bhUnpackSmResp sq (post y.1.1 y.1.2).1, (post y.1.1 y.1.2).2), y.2)) <$>
                      ((fun z => (z.1, z.2.2)) <$>
                        (((oracleLoggedTracked T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) := by
                  simp [Functor.map_map]
                change (fun z => ((z.1.1, z.1.2.1), z.2)) <$>
                    ((fun z =>
                      ((bhUnpackSmResp sq (post z.1.1 z.1.2).1,
                        ((post z.1.1 z.1.2).2, tracks.set i z.2.1)), z.2.2)) <$>
                      (((oracleLoggedTracked T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) = _
                rw [hlhs, oracleLoggedTracked_proj]
                simp [WriterT.run_bind, WriterT.run_pure, StateT.run_set,
                  StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
                  List.append_nil, spqr, sch, cfg, post]
          · simp [WriterT.run_pure, StateT.run_set, StateT.run_pure, List.append_nil]

private theorem drvImplHaltedHndl_proj {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    ProjectsToHalted
      (drvImplCoupledHndl T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (bhE2EHndlDrvImplWithSessionTrackedCoupling T P ki C K qep decT encT t) := by
  intro σH gLog
  rcases σH with ⟨σ, tracks⟩
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · exact liftProb2H_projHalted _ (σ, tracks) gLog
  · dsimp only [drvImplCoupledHndl, bhE2EHndlDrvImplWithSessionTrackedCoupling]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (!bhHndlDrvKiQueryOk P σ.toModelDriverBase kq)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;>
        simp [StateT.run_bind, StateT.run_set, StateT.run_pure, liftProb2H_run,
          map_eq_bind_pure_comp, bind_assoc]
    · simp
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupledHndl, bhE2EHndlDrvImplWithSessionTrackedCoupling]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, liftProb2H_run]
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
        StateT.lift, StateT.run]
      simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [drvImplCoupledHndl, stepLocalSmCoupledH,
      bhE2EHndlDrvImplWithSessionTrackedCoupling,
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bhE2EDrvInstClean σ i
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases σ.insts[i]? with
      | none => simp
      | some d =>
        cases σ.instMeta[i]? with
        | none => simp
        | some im =>
          dsimp only
          cases (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases d.gs with
            | none => simp
            | some gs =>
              dsimp only
              cases bhDecodeSmWireQuery im d sq with
              | none => simp
              | some q' =>
                dsimp only
                rw [stepLocalSmCoupledH_run_some]
                let spqr := spqrV1SessionUniformCoins C.F K
                let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
                let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
                let tr₀ := (tracks[i]?).getD (T.init default)
                let post (r : _) (gs' : _) (tr' : τ) :=
                  let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d }
                    else im
                  (bhUnpackSmResp sq (bhPackSmResp q' r),
                    ({ σ with insts := σ.insts.set i { d with gs := some gs' },
                              instMeta := σ.instMeta.set i im' },
                     tracks.set i tr'))
                have hlhs :
                    Prod.fst <$>
                      ((fun z => (post z.1.1 z.1.2 z.2.1, z.2.2)) <$>
                        (((oracleHaltedLogged T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) =
                    (fun y : (_ × _) × τ => post y.1.1 y.1.2 y.2) <$>
                      ((fun z => (z.1, z.2.1)) <$>
                        (((oracleHaltedLogged T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) := by
                  simp [Functor.map_map]
                change Prod.fst <$>
                    ((fun z => (post z.1.1 z.1.2 z.2.1, z.2.2)) <$>
                      (((oracleHaltedLogged T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) = _
                rw [hlhs, oracleHaltedLogged_proj]
                simp [StateT.run_bind, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
                  bind_assoc, spqr, sch, cfg, tr₀, post]
          · simp [StateT.run_set, StateT.run_pure]

private theorem drvImplCoupledHndl_agreeInv {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker badGlobal T TrInv)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    AgreeInv (fun w => badGlobal w = false)
      (fun (σH : BHE2EDrvState S ℓ × List τ) gLog => ∀ tr ∈ σH.2, TrInv tr gLog)
      (drvImplCoupledHndl T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (drvImplCoupledHndl T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
        P ki C K decT encT t) := by
  let good : List (BitVec 512) → Prop := fun w => badGlobal w = false
  let DrvInv : BHE2EDrvState S ℓ × List τ → List (BitVec 512) → Prop :=
    fun σH gLog => ∀ tr ∈ σH.2, TrInv tr gLog
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · dsimp only [drvImplCoupledHndl]
    exact liftProb2H_agreeInv good DrvInv _
  · dsimp only [drvImplCoupledHndl]
    refine AgreeInv.refl
      { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => ?_
        pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => ?_ }
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases h1 : (!bhHndlDrvKiQueryOk P σ.toModelDriverBase kq)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz
        cases h2 : bhKiRefusedByInstMeta σ.instMeta kq
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftProb2H_run,
            StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            Function.comp_apply, support_bind, Set.mem_iUnion, exists_prop, support_pure,
            Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hbad
        · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hbad
      · simp only [h1, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hbad
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases h1 : (!bhHndlDrvKiQueryOk P σ.toModelDriverBase kq)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz
        cases h2 : bhKiRefusedByInstMeta σ.instMeta kq
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftProb2H_run,
            StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            Function.comp_apply, support_bind, Set.mem_iUnion, exists_prop, support_pure,
            Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact hinv
        · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hinv
      · simp only [h1, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hinv
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupledHndl]
      refine AgreeInv.refl
        { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => ?_
          pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => ?_ }
      · simp only [StateT.run_bind, StateT.run_get, pure_bind, liftProb2H_run, StateT.run_set,
          StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
          support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hbad
      · simp only [StateT.run_bind, StateT.run_get, pure_bind, liftProb2H_run, StateT.run_set,
          StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
          support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨p, hp, rfl⟩
        intro tr htr
        rcases bhE2ELocalStartSessionTracked_support_hndl T.init ki C K (some σ.b) σ tracks sid hp htr with
          hmem | ⟨k, rfl⟩
        · exact hinv tr hmem
        · exact hT.inv_init k gLog
  · dsimp only [drvImplCoupledHndl]
    have hpres (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
          (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes → QueryImpl _ _)
        (hstep : ∀ sch cfg q' gs tr₀ gLog z,
          z ∈ support (((ora sch cfg q').run gs).run (tr₀, gLog)) →
          (z.2.2 = gLog ∨ ∃ c, z.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv z.2.1 z.2.2)) :
        PreservesInvBad good DrvInv (stepLocalSmCoupledH T.init ora C K decT encT i sq) := by
      refine { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => ?_,
               pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => ?_ }
      · dsimp only [stepLocalSmCoupledH] at hz
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hclean : bhE2EDrvInstClean σ i
        · simp only [hclean, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hz; subst hz; exact hbad
        · simp only [hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
          cases hinst : σ.insts[i]? with
          | none =>
            simp only [hinst, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hbad
          | some d =>
            cases him : σ.instMeta[i]? with
            | none =>
              simp only [hinst, him, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact hbad
            | some im =>
              simp only [hinst, him] at hz
              cases hcorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d)
              · simp only [hcorr, Bool.false_eq_true, ↓reduceIte] at hz
                cases hgs : d.gs with
                | none =>
                  simp only [hgs, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
                  subst hz; exact hbad
                | some gs =>
                  simp only [hgs] at hz
                  cases hdec : bhDecodeSmWireQuery im d sq with
                  | none =>
                    simp only [hdec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
                    subst hz; exact hbad
                  | some q' =>
                    simp only [hdec] at hz
                    rw [stepLocalSmCoupledH_run_some, support_map] at hz
                    rcases hz with ⟨w, hw, rfl⟩
                    rcases (hstep _ _ q' gs _ gLog w hw).1 with heq | ⟨c, heq⟩
                    · dsimp only [good]; rw [heq]; exact hbad
                    · dsimp only [good]; rw [heq]
                      exact fun hg => hbad (hBad.snoc_false gLog c hg)
              · simp only [hcorr, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                  pure_bind, support_pure, Set.mem_singleton_iff] at hz
                subst hz; exact hbad
      · dsimp only [stepLocalSmCoupledH] at hz
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
        cases hclean : bhE2EDrvInstClean σ i
        · simp only [hclean, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hz; subst hz; exact hinv
        · simp only [hclean, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
          cases hinst : σ.insts[i]? with
          | none =>
            simp only [hinst, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hinv
          | some d =>
            cases him : σ.instMeta[i]? with
            | none =>
              simp only [hinst, him, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact hinv
            | some im =>
              simp only [hinst, him] at hz
              cases hcorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d)
              · simp only [hcorr, Bool.false_eq_true, ↓reduceIte] at hz
                cases hgs : d.gs with
                | none =>
                  simp only [hgs, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
                  subst hz; exact hinv
                | some gs =>
                  simp only [hgs] at hz
                  cases hdec : bhDecodeSmWireQuery im d sq with
                  | none =>
                    simp only [hdec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
                    subst hz; exact hinv
                  | some q' =>
                    simp only [hdec] at hz
                    rw [stepLocalSmCoupledH_run_some, support_map] at hz
                    rcases hz with ⟨w, hw, rfl⟩
                    have htr₀ : TrInv ((tracks[i]?).getD (T.init default)) gLog := by
                      cases hget : tracks[i]? with
                      | none => simpa using hT.inv_init default gLog
                      | some tr => simpa using hinv tr (List.mem_of_getElem? hget)
                    obtain ⟨hg, htr'⟩ := hstep _ _ q' gs _ gLog w hw
                    intro t ht
                    rcases List.mem_or_eq_of_mem_set ht with hmem | rfl
                    · rcases hg with heq | ⟨c, heq⟩
                      · rw [heq]; exact hinv t hmem
                      · rw [heq]; exact hT.inv_mono c (hinv t hmem)
                    · exact htr' htr₀
              · simp only [hcorr, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                  pure_bind, support_pure, Set.mem_singleton_iff] at hz
                subst hz; exact hinv
    refine
      { pres₁ := hpres _ fun sch cfg q' gs tr₀ gLog z hz =>
          oracleLoggedTracked_step hT sch (2 + 1) qep cfg q' gs tr₀ gLog hz
        pres₂ := hpres _ fun sch cfg q' gs tr₀ gLog z hz =>
          oracleHaltedLogged_step hT sch (2 + 1) qep cfg q' gs tr₀ gLog hz
        agree := fun ⟨σ, tracks⟩ gLog hinv _ p => ?_ }
    dsimp only [stepLocalSmCoupledH]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bhE2EDrvInstClean σ i
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases σ.insts[i]? with
      | none => simp only
      | some d =>
        cases σ.instMeta[i]? with
        | none => simp only
        | some im =>
          dsimp only
          cases (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases d.gs with
            | none => simp only
            | some gs =>
              dsimp only
              cases bhDecodeSmWireQuery im d sq with
              | none => simp only
              | some q' =>
                dsimp only
                rw [stepLocalSmCoupledH_run_some, stepLocalSmCoupledH_run_some,
                  prEvent_map_eq_hndl, prEvent_map_eq_hndl]
                have htr₀ : TrInv ((tracks[i]?).getD (T.init default)) gLog := by
                  cases hget : tracks[i]? with
                  | none => simpa using hT.inv_init default gLog
                  | some tr => simpa using hinv tr (List.mem_of_getElem? hget)
                exact oracleLogged_agree_halted hT _ (2 + 1) qep _ q' gs _ gLog htr₀ _
          · simp only [↓reduceIte]

private theorem cliHndlE2EExpWithKiCoinLogged_good_le_sessionTrackedCoupling_pr
    {τ : Type} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker badGlobal T TrInv)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (val : Bool) :
    Pr{let w ← cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
        w.1 = val ∧ badGlobal w.2 = false] ≤
      Pr{let b ← bhE2EHndlExpWithKiSessionTrackedCoupling T secb S P ki C K qep decT encT B}[
        b = val] := by
  let fin (b b' : Bool) (σ : BHE2EDrvState S ℓ) : ProbComp Bool :=
    if !allTestedSessionsFreshHndl P σ.st then $ᵗ Bool else return (b' == b || bhE2EDrvWon σ b)
  let implL := drvImplCoupledHndl T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
    P ki C K decT encT
  let implH := drvImplCoupledHndl T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
    P ki C K decT encT
  let bodyL (b : Bool) :
      StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp) Bool := do
    let b' ← simulateQ implL B
    let σH ← get
    liftProb2H (fin b b' σH.1)
  let bodyH (b : Bool) :
      StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp) Bool := do
    let b' ← simulateQ implH B
    let σH ← get
    liftProb2H (fin b b' σH.1)
  let s₀ (b : Bool) : BHE2EDrvState S ℓ := { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
  have hLHS :
      cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B =
        (($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (fun z => (z.1.1, z.2)) <$> (((bodyL b).run (s₀ b, [])).run [])) := by
    unfold cliHndlE2EExpWithKiCoinLogged
    simp only [WriterT.run_bind, writerT_run_liftM_prob, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply, List.nil_append]
    congr 1; funext b
    have hsim := ProjectsToLogged.simulateQ implL
      (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT)
      (drvImplLoggedHndl_proj T P ki C K qep decT encT) B (s₀ b) [] []
    have hsim' :
        ((simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run (s₀ b)).run =
          (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (((simulateQ implL B).run (s₀ b, [])).run []) := by
      simpa [List.nil_append] using hsim.symm
    dsimp only [s₀] at hsim'
    rw [hsim']
    dsimp only [bodyL]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, liftProb2H_run,
      map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
    congr 1; funext z
    dsimp only [fin]
    cases allTestedSessionsFreshHndl P z.1.2.1.st <;>
      simp [WriterT.run_pure, map_eq_bind_pure_comp, bind_assoc, List.append_nil]
  have hRHS :
      bhE2EHndlExpWithKiSessionTrackedCoupling T secb S P ki C K qep decT encT B =
        (($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (fun z => z.1.1) <$> (((bodyH b).run (s₀ b, [])).run [])) := by
    unfold bhE2EHndlExpWithKiSessionTrackedCoupling
    congr 1; funext b
    have hsim := ProjectsToHalted.simulateQ implH
      (bhE2EHndlDrvImplWithSessionTrackedCoupling T P ki C K qep decT encT)
      (drvImplHaltedHndl_proj T P ki C K qep decT encT) B (s₀ b, []) []
    rw [← hsim]
    dsimp only [bodyH, fin]
    simp [StateT.run_bind, StateT.run_get, liftProb2H_run, map_eq_bind_pure_comp, bind_assoc]
  rw [hLHS, hRHS, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono fun b => ?_
  rw [prEvent_map_eq_hndl, prEvent_map_eq_hndl]
  have hAgree : AgreeInv (fun w => badGlobal w = false)
      (fun (σH : BHE2EDrvState S ℓ × List τ) gLog => ∀ tr ∈ σH.2, TrInv tr gLog)
      (bodyL b) (bodyH b) :=
    AgreeInv.bind
      (AgreeInv.simulateQ implL implH
        (drvImplCoupledHndl_agreeInv hBad hT P ki C K qep decT encT) B)
      fun b' => AgreeInv.bind (AgreeInv.get _ _) fun σH => liftProb2H_agreeInv _ _ (fin b b' σH.1)
  have heq := hAgree.agree (s₀ b, []) [] (fun _ h => nomatch h) hBad.nil_false
    (fun z => z.1.1 = val)
  dsimp only at heq ⊢
  rw [heq]
  exact prEvent_mono _ _ _ fun _ h => h.1

/-! ### `SessionHaltTracker` bridge (`MainHaltedCoupling` to `MainHaltedPrefixCore`) -/

private def toCouplingTrackerH {St Msg Coins C Key τ : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker St Msg Coins C Key τ where
  init := T.init
  checkSend s₁ P coins tr :=
    let r := T.onSend s₁ P coins tr
    (r.1, r.2.1)
  commitSend s₁ P coins ct tr :=
    (T.onSend s₁ P coins tr).2.2 ct
  onDeliver := T.onDeliver

private theorem validSessionHaltTracker_toCouplingTrackerH {St Msg Coins C Key τ : Type}
    {badGlobal : List Coins → Bool}
    {T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.ValidSessionHaltTracker badGlobal T TrInv) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker badGlobal
      (toCouplingTrackerH T) TrInv where
  inv_init := hT.inv_init
  inv_mono := hT.inv_mono
  inv_deliver := hT.inv_deliver
  send_good := hT.send_good

private theorem liftM_state_run_h {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_h {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s := by
  change (liftM (m.run s) : StateT τ ProbComp (α × σ)).run tr = _
  exact liftM_state_run_h (m.run s) tr

private theorem rawState_run_h {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl

private theorem raw_set_bind_h {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β) (tr : τ) :
    (set x >>= f) tr = (f ()).run x := rfl

private theorem raw_pure_comp_h {τ α β : Type} (g : α → β) (a : α) (tr : τ) :
    ((pure ∘ g) a : StateT τ ProbComp β).run tr = pure (g a, tr) := rfl

private theorem raw_pure_apply_h {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem deliverRM_smSchemeTrackState_eq_h {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm)
        cfg q =
      liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_h]
  unfold deliverRM deliverR Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_h, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases _hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      dsimp only <;> split_ifs <;>
      simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]

private theorem injectRM_smSchemeTrackState_eq_h {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm)
        Δ qep cfg =
      fun q => liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_h]
  unfold injectRM injectR Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run_h, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases _hrecv : sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      dsimp only <;> (try split_ifs) <;>
      simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

private theorem transmitRSessionTracked_coupling_eq_prefixCore_h
    {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
        (toCouplingTrackerH T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked
        T sm Δ qep cfg := by
  rcases T with ⟨init, onSend, onDeliver⟩
  funext ⟨P, m, r⟩; funext s tr
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked toCouplingTrackerH
  dsimp only
  change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_h,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases _hep : s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
  cases hbad : (onSend s₁ P coins tr).1 <;>
    (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
     simp [hbad, raw_set_bind_h, raw_pure_apply_h, rawState_run_h, StateT.run_bind,
        StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
        bind_assoc])

private theorem challRSessionTracked_coupling_eq_prefixCore_h
    {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
        (toCouplingTrackerH T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked
        T sm Δ qep cfg := by
  rcases T with ⟨init, onSend, onDeliver⟩
  funext ⟨P, m₀, m₁, r⟩; funext s tr
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked toCouplingTrackerH
  dsimp only
  change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_h,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases _hep : s.epMgmt Δ qep P bad with _ | s₁ <;> dsimp only
  cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases hbad : (onSend s₁ P coins tr).1 <;>
    (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
     simp [hbad, raw_set_bind_h, raw_pure_apply_h, rawState_run_h, StateT.run_bind,
        StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
        bind_assoc])

private theorem deliverRSessionTracked_coupling_eq_prefixCore_h
    {Key St Msg Coins RCoins C τ : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
        (toCouplingTrackerH T) sm cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked T sm cfg := by
  funext ⟨P, c⟩
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked
  simp only [deliverRM_smSchemeTrackState_eq_h]
  ext s tr
  simp only [toCouplingTrackerH, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, liftStateT_run_state_h, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  simp [rawState_run_h]

private theorem oracleImplRSessionTracked_coupling_eq_prefixCore_h
    {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
        (toCouplingTrackerH T) sm Δ qep cfg =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked
        T sm Δ qep cfg := by
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.oracleImplRSessionTracked
  rw [transmitRSessionTracked_coupling_eq_prefixCore_h,
    challRSessionTracked_coupling_eq_prefixCore_h,
    deliverRSessionTracked_coupling_eq_prefixCore_h,
    injectRM_smSchemeTrackState_eq_h]

private theorem bhE2EStepLocalSmSessionTracked_coupling_eq_prefixCore_h
    {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
        (toCouplingTrackerH T) C K qep decT encT σH i q =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked
        T C K qep decT encT σH i q := by
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2EStepLocalSmSessionTracked
  dsimp only
  by_cases hClean : (!bhE2EDrvInstClean σH.1 i) = true
  · simp only [hClean, ↓reduceIte]
  · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
    cases σH.1.insts[i]? with
    | none => rfl
    | some d =>
      cases σH.1.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        by_cases hEarly : (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σH.1 d) = true
        · simp only [hEarly, ↓reduceIte]
        · simp only [hEarly, Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => rfl
          | some _ =>
            have hInit : (toCouplingTrackerH T).init = T.init := rfl
            simp only [hInit, oracleImplRSessionTracked_coupling_eq_prefixCore_h]
            rcases q with (((_ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _
            · rfl
            · rfl
            · cases P <;> dsimp only [bhDecodeSmWireQuery]
              · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · cases im.bobAccepted
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
            · cases P <;> dsimp only [bhDecodeSmWireQuery]
              · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
              · cases im.bobAccepted
                · rfl
                · cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ => dsimp only; first | rfl | (split_ifs <;> rfl)
            · rfl

private theorem bhE2EHndlExpWithKiSessionTracked_coupling_eq_prefixCore
    {τ : Type} {ℓ : ℕ}
    (T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhE2EHndlExpWithKiSessionTrackedCoupling (toCouplingTrackerH T) secb S P ki C K qep
        decT encT B =
      bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  unfold bhE2EHndlExpWithKiSessionTrackedCoupling bhE2EHndlExpWithKiSessionTracked
  have hdrv :
      bhE2EHndlDrvImplWithSessionTrackedCoupling (toCouplingTrackerH T) P ki C K qep decT encT =
        bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT := by
    funext q
    rcases q with _ | ((_ | _) | ⟨_, _⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [bhE2EHndlDrvImplWithSessionTrackedCoupling, bhE2EHndlDrvImplWithSessionTracked]
      simp only [bhE2EStepLocalSmSessionTracked_coupling_eq_prefixCore_h]
  rw [hdrv]

/-- Online coupling for the HNDL E2E model experiment: good-log outcomes in
`cliHndlE2EExpWithKiCoinLogged` have probability at most that in `bhE2EHndlExpWithKiSessionTracked`. -/
private theorem cliHndlE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
    {τ : Type} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker
      (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.ValidSessionHaltTracker badGlobal T TrInv)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (val : Bool) :
    Pr{let w ← cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
        w.1 = val ∧ ¬ (badGlobal w.2 = true)] ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT B] {val} := by
  have hcongr :
      Pr{let w ← cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
          w.1 = val ∧ ¬ (badGlobal w.2 = true)] =
        Pr{let w ← cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
          w.1 = val ∧ badGlobal w.2 = false] :=
    prEvent_congr _ _ _ fun _ => by simp
  rw [hcongr]
  have h := cliHndlE2EExpWithKiCoinLogged_good_le_sessionTrackedCoupling_pr hBad
    (validSessionHaltTracker_toCouplingTrackerH hT) secb S P ki C K qep decT encT B val
  rw [bhE2EHndlExpWithKiSessionTracked_coupling_eq_prefixCore,
    prEvent_eq_evalDist_singleton _ val] at h
  exact h

/-! ## 4. Exact Lemma-4 reuse theorems (`cliRun_hndl_refines_model`) -/

/-- Good-log coupling from `cliPqHndlFullPcsExpFlagged` directly to `bhE2EHndlExpWithKiSessionTracked`
using unmodified `CliSpecPqxdh run₀ X W`, permitting unrestricted Double Ratchet `corr-P` queries. -/
theorem cliPqHndlFullPcsExpFlagged_good_val_le_sessionTracked
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run₀ : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run₀ X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    Pr{let z ← cliPqHndlFullPcsExpFlagged S run₀ X W ℓ qep decT encT A}[
        z.1 = val ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A] {val} +
      𝒟[cliHndlFullPcsRunBadKemExp S P run₀ W ℓ qep decT encT A] {true} := by
  intro P B_A
  have h1 := cliPqHndlFullPcsExpFlagged_good_val_le_e2eCoinLogged S ℓ run₀ X W hCli hK_tot hP
    Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val
  have h2 := cliHndlE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
    (validBadLog_kemFailBadLog W.Q.K)
    (validSessionHaltTracker_kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ)
      (C := Bytes) W.C.F W.Q.K)
    true S P (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A val
  exact h1.trans (add_le_add h2 le_rfl)

/-- Good-log coupling from `cliPqHndlExpFlagged` directly to `bhE2EHndlExpWithKiSessionTracked`
using unmodified `CliSpecPqxdh run₀ X W`. -/
theorem cliPqHndlExpFlagged_good_val_le_sessionTracked
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run₀ : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run₀ X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs)
    (val : Bool) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    Pr{let z ← cliPqHndlExpFlagged S run₀ X W ℓ qep decT encT A}[
        z.1 = val ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A] {val} +
      𝒟[cliHndlRunBadKemExp S P run₀ W ℓ qep decT encT A] {true} := by
  rw [cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsExpFlagged_good_val_le_sessionTracked S ℓ run₀ X W hCli hK_tot hP
    Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs (guardPostCorrCli A)
    (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA) val

/-- **Exact Lemma-4 reuse theorem (full-PCS HNDL-handshake, strict `CliSpecPqxdh`):** any CLI runner
satisfying the unmodified `CliSpecPqxdh run X W` refines the session-tracked HNDL model experiment
`bhE2EHndlExpWithKiSessionTracked` with unrestricted Double Ratchet `corr-P` queries and
`.revealDhSecrets` enabled on the handshake. -/
theorem cliRun_hndlFullPcs_refines_model
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    CliPqxdhHndlFullPcsAdvantage S run X W ℓ qep decT encT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndlFullPcs S run X W ℓ qep decT encT A := by
  intro P B_A
  have hAdv := cliPqHndlFullPcsAdvantage_le_add_kemFail S run X W ℓ qep decT encT A
    (bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
      (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A)
    (𝒟[cliHndlFullPcsRunBadKemExp S P run W ℓ qep decT encT A] {true})
    (fun val => cliPqHndlFullPcsExpFlagged_good_val_le_sessionTracked S ℓ run X W hCli hK_tot hP
      Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val)
  have hKem := two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run W decT encT
    δ_kem hKemBin A
  exact hAdv.trans (add_le_add (add_le_add le_rfl hKem) le_rfl)

/-- **Exact Lemma-4 reuse theorem (full-PCS HNDL-handshake, with excused aborts):** any CLI runner
satisfying the unmodified `CliSpecPqxdhOrExcusedAbort exc run X W` refines
`bhE2EHndlExpWithKiSessionTracked` via `patchRun`, with unrestricted Double Ratchet `corr-P`
queries and `.revealDhSecrets` enabled on the handshake. -/
theorem cliRun_hndlFullPcs_refines_model_excused
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdhOrExcusedAbort exc run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    CliPqxdhHndlFullPcsAdvantage S run X W ℓ qep decT encT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndlFullPcs S run X W ℓ qep decT encT A +
        2 * CliPqxdhHndlFullPcsFlagProb S run X W ℓ qep decT encT A
          (CliPqxdhExcusedAbort exc run W) := by
  intro P B_A
  let run₀ := patchRun exc run X W
  have hCli₀ : CliSpecPqxdh run₀ X W := cliSpecPq_patchRun hCli
  have hrun : ∀ i, ¬ CliPqxdhExcusedAbort exc run W i → run i = run₀ i :=
    fun i hi => (patchRun_eq_of_not hi).symm
  have hAdv := cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀)
    X W ℓ qep decT encT A
    (bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
      (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A)
    (𝒟[cliHndlFullPcsRunBadKemExp S P run₀ W ℓ qep decT encT A] {true})
    hrun
    (fun val => cliPqHndlFullPcsExpFlagged_good_val_le_sessionTracked S ℓ run₀ X W hCli₀ hK_tot hP
      Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val)
  have hKem := two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run₀ W decT encT
    δ_kem hKemBin A
  exact hAdv.trans (add_le_add (add_le_add (add_le_add le_rfl hKem) le_rfl) le_rfl)

/-- **Exact Lemma-4 reuse theorem (strict `CliSpecPqxdh`):** any CLI runner satisfying the
unmodified `CliSpecPqxdh run X W` refines the session-tracked HNDL model experiment
`bhE2EHndlExpWithKiSessionTracked`, with zero modifications to `LibsignalBinary/` or Lemma 4. -/
theorem cliRun_hndl_refines_model
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdh run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    CliPqxdhHndlAdvantage S run X W ℓ qep decT encT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S run X W ℓ qep decT encT A := by
  intro P B_A
  have hAdv := cliPqHndlAdvantage_le_add_kemFail S run X W ℓ qep decT encT A
    (bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
      (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A)
    (𝒟[cliHndlRunBadKemExp S P run W ℓ qep decT encT A] {true})
    (fun val => cliPqHndlExpFlagged_good_val_le_sessionTracked S ℓ run X W hCli hK_tot hP
      Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val)
  have hKem := two_mul_cliHndlBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run W decT encT
    δ_kem hKemBin A
  exact hAdv.trans (add_le_add (add_le_add le_rfl hKem) le_rfl)

/-- **Exact Lemma-4 reuse theorem (with excused aborts):** any CLI runner satisfying the
unmodified `CliSpecPqxdhOrExcusedAbort exc run X W` (as delivered by `CliPqxdhBinaryCorrect` /
`libsignal_cli_pq_binary_correct`) refines `bhE2EHndlExpWithKiSessionTracked` via `patchRun`,
with zero modifications to `LibsignalBinary/` or Lemma 4. -/
theorem cliRun_hndl_refines_model_excused
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdhOrExcusedAbort exc run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh W.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    CliPqxdhHndlAdvantage S run X W ℓ qep decT encT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S run X W ℓ qep decT encT A +
        2 * CliPqxdhHndlFlagProb S run X W ℓ qep decT encT A
          (CliPqxdhExcusedAbort exc run W) := by
  intro P B_A
  let run₀ := patchRun exc run X W
  have hCli₀ : CliSpecPqxdh run₀ X W := cliSpecPq_patchRun hCli
  have hrun : ∀ i, ¬ CliPqxdhExcusedAbort exc run W i → run i = run₀ i :=
    fun i hi => (patchRun_eq_of_not hi).symm
  have hAdv := cliPqHndlAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀)
    X W ℓ qep decT encT A
    (bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
      (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep decT encT B_A)
    (𝒟[cliHndlRunBadKemExp S P run₀ W ℓ qep decT encT A] {true})
    hrun
    (fun val => cliPqHndlExpFlagged_good_val_le_sessionTracked S ℓ run₀ X W hCli₀ hK_tot hP
      Dh encPt encT decT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA val)
  have hKem := two_mul_cliHndlBadKemProb_modelPrims_le_kemCorrTerm S ℓ qep X run₀ W decT encT
    δ_kem hKemBin A
  exact hAdv.trans (add_le_add (add_le_add (add_le_add le_rfl hKem) le_rfl) le_rfl)

end Computational.Proofs.Hndl.CompCli.AdapterRefinement
