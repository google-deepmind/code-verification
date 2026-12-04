/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn, eqOnAnsPred, restrictAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessMixMapsPurePreds appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred, flatAbortLongQueries appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliSpec, flatCliTotalTime appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import flatCliProlLen, flatCliStage1Raw appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliProlSubGlue, flatCliSubLen, flatCliStage2Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsTightRaw, relocTransducer2BitsTightRaw appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 -- proof-setup: allow-public-import FlatSessBaseEnv appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly -- proof-setup: allow-public-import FlatSessRelocCaps, flatSessChainGlue appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv appears in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded -- proof-setup: allow-public-import dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import hybImpl appears in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem2
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim

/-!
# Flat Bank-`0..3` CLI 2-Stage Session Prologue & Tight `8`-Hop Session Chain Facade (`FlatSessionPrologueCli`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Top-level public facade combining:
* The Bank-`0..3` flat 2-stage CLI prologue & Stage-2 coroutine (`FlatSessionPrologueCli*`,
  covering `A → R₁ (adapter) → R₂ (prefixRed)` with Catch-C `outBits = []` early-abort, independent
  per-kind remaining query budgets `Fin K₀ → ℕ` and `Fin K₁ → ℕ`, split-aware amortized time across
  all three layers, and hardware Stage-2 `SessGA` query cap `Q_G2_tot = q`);
* The shared tight-relocation `Fin 8` Session chain engine (`FlatSessionPrologueChain{1,2,3}` +
  `FlatSessionPrologueAssembly`, leaving Banks `4..11` to the existing 8-stage `BankedChainStages`
  engine without extending `Fin 8` to `Fin 10`).

### Main Exported Theorems
1. `flatCliSession_baseEnv`: constructs `FlatSessBaseEnv` at description-bit base
   `D_base = ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + flatCliProlSubGlue`
   (exponent **1** on `ramLinkFactor = 2^10`, down from `2^30`).
2. `flatCliSession_sessMixMapsPurePreds_cap`: parametric in any caps `ramProgramBits p_A ≤ D_A`,
   `relocTransducer1BitsTight R₁ ≤ c_adaptReloc`, `relocTransducer2BitsTight R₂ ≤ c_prefReloc`,
   and `C : FlatSessRelocCaps R_sess qep q`, closing all `35` leaves of `SessMixMapsPurePreds` at:
   `D_sessH = ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + C.maxPathReloc + flatCliSessGlue`
   (`flatCliSessGlue = flatCliProlSubGlue + flatSessChainGlue = 506,000 + 4,010,000 = 4,516,000`).
3. `flatCliSession_sessMixMapsPurePreds`: exact specialization at `D_A = ramProgramBits p_A`,
   `c_adaptReloc = relocTransducer1BitsTight R₁`, `c_prefReloc = relocTransducer2BitsTight R₂`.
4. `flatCliSession_sessMixMapsPurePreds_raw`: raw `(bits, length, qSites, hSites)` specialization
   using `relocTransducer1BitsTightRaw` and `relocTransducer2BitsTightRaw` for one-line integration.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx SessG SessionRAMReds sessionWireMin)
open _root_.MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec OracleRAMTransducer RAMMacros
  RAMProgram RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum eqOnAnsAt evalOracleRAM natFieldBits
  ramInstrBits ramLinkFactor ramProgramBits restrictAnsAt wordsFor)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred restrictAnsPred
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (prefixChainSlot_ext)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal isQueryBoundP_mono_pred
  isQueryBoundP_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff simPrimAdv
  simPrimCoin)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessionRedsPhaseSpecs
  encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybImpl hybS0CapBudget
  liftMPrimToHybS0 liftMPrimToHybS0_zero_inr shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (flatRShift)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (
  FlatModelNoAbortPred allGameQueriesFit_flatAbortLongQueries
  eqOnAnsAt_flatAbortLongQueries_of_shortWhere eqOnAnsPred_of_eqOnAnsAt flatAbortLongQueries
  flatMPrimPred flatPrefPredCoin flatPrefPredSum flatSessPred hybImpl_shortAnsAt
  isQueryBoundP_flatAbortLongQueries isQueryBoundP_simPrimAdv_capInrChal
  simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM
  simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliSpec flatCliDfltCtx flatCliInitP0 flatCliInitP0_pres flatCliMinCost flatCliPrimStepCost1
  flatCliPrimStepCost2 flatCliRemTime flatCliStage1Fixed flatCliTotalTime)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliProlLen
  flatCliStage1Comp flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C (flatCliPrologue_adv
  flatCliPrologue_coin)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliProlSubGlue
  flatCliSkel flatCliStage2Comp flatCliStage2Comp_short flatCliStage2Raw flatCliSubLen
  flatCli_combined_bits_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C (flatCliAdvSub_adv
  flatCliAdvSub_coin subMatchesSkel_flatCli_adv subMatchesSkel_flatCli_coin)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1 (
  flatCliProl_noChal_adv flatCliProl_noChain_adv flatCliProl_noChain_coin
  flatCliProl_prefixQueries_le_adv flatCliProl_prefixQueries_le_coin flatCliStage1Raw_zero_inr)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem2 (
  flatCli_honest_stage1_probComp_eq_pre flatCli_honest_stage1_support_inv_pre
  flatCli_honest_stage2_comp_eq_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue (isQueryBoundP_capInrChal_left
  isQueryBoundP_liftMPrimToHybS0_pref isQueryBoundP_stage2Comp_noChain
  mem_support_restrictAnsAt_of_mem_support_stageOne_zero_inr)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  relocTransducer1BitsTightRaw relocTransducer1BitsTight_le_raw relocTransducer2BitsTightRaw
  relocTransducer2BitsTight_le_raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2 (flatHybPrefPredCoin
  flatHybPrefPredSum isQueryBoundP_qbind_c)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 (FlatSessBaseEnv)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly (FlatSessRelocCaps
  flatSessChainGlue flatSessMixMapsPurePreds)

/-! ## §1. Glue Constant & Monotonicity / Query-Bound Helpers -/

section Helpers

/-- Total fixed advice-bit glue for the flat Bank-`0..3` CLI 2-stage Session chain
(`flatCliProlSubGlue + flatSessChainGlue = 506,000 + 4,010,000 = 4,516,000` bits). -/
@[expose] def flatCliSessGlue : ℕ := flatCliProlSubGlue + flatSessChainGlue

private theorem flatCliPrimStepCost1_mono {c₁ c₂ : ℕ} (R₁ : OracleRAMTransducer) (h : c₁ ≤ c₂) :
    flatCliPrimStepCost1 c₁ R₁ ≤ flatCliPrimStepCost1 c₂ R₁ := by
  unfold flatCliPrimStepCost1
  omega

private theorem flatCliPrimStepCost2_mono {c₁ c₂ : ℕ} (R₂ : TwoStageRAMTransducer) (h : c₁ ≤ c₂) :
    flatCliPrimStepCost2 c₁ R₂ ≤ flatCliPrimStepCost2 c₂ R₂ := by
  unfold flatCliPrimStepCost2
  omega

private theorem flatCliRemTime_mono_cb {r_A : ℕ}
    {w c₁ c₂ n_A nAns_A n_1 nAns_1 n_sess nAns_sess
      tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem qG2Rem wP2Rem tARem qARem : ℕ}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (h : c₁ ≤ c₂) :
    flatCliRemTime w c₁ n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem qG2Rem wP2Rem tARem qARem ≤
    flatCliRemTime w c₂ n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem qG2Rem wP2Rem tARem qARem := by
  unfold flatCliRemTime
  have hp1 := Nat.mul_le_mul_right qP1Rem (flatCliPrimStepCost1_mono R₁ h)
  have hp2 := Nat.mul_le_mul_right qP2Rem (flatCliPrimStepCost2_mono R₂ h)
  omega

private theorem flatCliMinCost_mono_cb {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    {w c₁ c₂ T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
      qG_init Q_P2_tot Q_G2_tot n_sess nAns_sess qG_fin : ℕ}
    {ans_A : G₀.Domain → ℕ}
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop) (R₂ : TwoStageRAMTransducer)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (h : c₁ ≤ c₂) :
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w c₁ T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
      g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone o ≤
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w c₂ T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
      g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone o := by
  classical
  unfold flatCliMinCost
  cases hm : o.2 with
  | aborted => exact le_rfl
  | done b₂ snap₂ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨tR2, qP2, wP2, hV, hC⟩ := Nat.find_spec h2
        have hle := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
          (tR1Rem := 0) (qP1Rem := 0) (qG1Rem := 0) (wP1Rem := 0)
          (tR2Rem := tR2) (qP2Rem := qP2) (qG2Rem := Q_G2_tot) (wP2Rem := wP2)
          (tARem := 0) (qARem := 0) p_A R₁ R₂ h
        exact Nat.add_le_add_right
          (Nat.find_min' h1 ⟨tR2, qP2, wP2, hV, le_trans hle hC⟩) 100
      · exfalso; apply h2
        rcases h1 with ⟨_, tR2, qP2, wP2, hV, _⟩
        exact ⟨_, tR2, qP2, wP2, hV, le_rfl⟩
      · omega
      · exact le_rfl
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hC⟩ := Nat.find_spec h2
        have hle := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
          (tR1Rem := tR1) (qP1Rem := qP1) (qG1Rem := qG1) (wP1Rem := wP1)
          (tR2Rem := tR2) (qP2Rem := qP2) (qG2Rem := Q_G2_tot) (wP2Rem := wP2)
          (tARem := T_A) (qARem := Q_A) p_A R₁ R₂ h
        have hMin := Nat.find_min' h1
          ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_trans hle hC⟩
        omega
      · exfalso; apply h2
        rcases h1 with ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, _⟩
        exact ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
      · omega
      · exact le_rfl
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hC⟩ := Nat.find_spec h2
        have hle := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
          (tR1Rem := tR1) (qP1Rem := qP1) (qG1Rem := qG1) (wP1Rem := wP1)
          (tR2Rem := tR2) (qP2Rem := qP2) (qG2Rem := Q_G2_tot) (wP2Rem := wP2)
          (tARem := T_A - c_A.time) (qARem := Q_A - c_A.queries) p_A R₁ R₂ h
        have hMin := Nat.find_min' h1
          ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_trans hle hC⟩
        omega
      · exfalso; apply h2
        rcases h1 with ⟨_, rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, _⟩
        exact ⟨_, rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
      · omega
      · exact le_rfl
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hC⟩ := Nat.find_spec h2
        have hle := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
          (tR1Rem := tR1) (qP1Rem := qP1) (qG1Rem := qG1) (wP1Rem := wP1)
          (tR2Rem := tR2) (qP2Rem := qP2) (qG2Rem := Q_G2_tot) (wP2Rem := wP2)
          (tARem := 0) (qARem := 0) p_A R₁ R₂ h
        have hMin := Nat.find_min' h1
          ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_trans hle hC⟩
        omega
      · exfalso; apply h2
        rcases h1 with ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, _⟩
        exact ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
      · omega
      · exact le_rfl

private theorem flatCliTotalTime_le_58_adv {r_A : ℕ}
    {w callerBase T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot
      n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess : ℕ}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (hCB : callerBase ≤ 58) :
    flatCliTotalTime w callerBase 0 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      false p_A R₁ R₂ ≤
    flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      true p_A R₁ R₂ := by
  unfold flatCliTotalTime flatCliStage1Fixed
  have hRem := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
    (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
    (tR1Rem := T_R1_tot) (qP1Rem := Q_P1_tot) (qG1Rem := Q_G1_tot) (wP1Rem := W_P1_tot)
    (tR2Rem := T_R2_tot) (qP2Rem := Q_P2_tot) (qG2Rem := Q_G2_tot) (wP2Rem := W_P2_tot)
    (tARem := T_A) (qARem := Q_A) p_A R₁ R₂ hCB
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

private theorem flatCliTotalTime_le_58_coin {r_A : ℕ}
    {w callerBase T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot
      n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess : ℕ}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (hCB : callerBase ≤ 58) :
    flatCliTotalTime w callerBase 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      true p_A R₁ R₂ ≤
    flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      true p_A R₁ R₂ := by
  unfold flatCliTotalTime
  have hRem := flatCliRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
    (n_1 := n_1) (nAns_1 := nAns_1) (n_sess := n_sess) (nAns_sess := nAns_sess)
    (tR1Rem := T_R1_tot) (qP1Rem := Q_P1_tot) (qG1Rem := Q_G1_tot) (wP1Rem := W_P1_tot)
    (tR2Rem := T_R2_tot) (qP2Rem := Q_P2_tot) (qG2Rem := Q_G2_tot) (wP2Rem := W_P2_tot)
    (tARem := T_A) (qARem := Q_A) p_A R₁ R₂ hCB
  omega

end Helpers

/-! ## §2. CLI 2-Stage `FlatSessBaseEnv` & Public Tight-Advice Session Theorems -/

section FlatCliSessionPublic

/-! ## §3. Unconditional Flat-RAM Self-Target `FlatSessBaseEnv` & Predicate-Guarded Honest Coupling -/

set_option maxHeartbeats 1000000 in
/-- Unconditional CLI `FlatSessBaseEnv` targeting the flat RAM's own Stage-1/Stage-2 distribution
`(oa_ram, flatAbortLongQueries nIO false ∘ simPrimAdv (hybImpl MP) (SessGA ℓ) ∘ flatCliStage2Comp)`:
requires **zero** `FlatModelNoAbort`, **zero** `hBaseAq`, and **zero** `hBaseFit`! -/
noncomputable def flatCliSession_baseEnv_on
    {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K₀ K₁ w n qep q qInst T_ki c_pref D_A c_adaptReloc c_prefReloc : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
      qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot W_P2_tot nChMax : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ}
    (hLawPt : LawfulBitCodec Pt)
    (kPt : ℕ) (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
    (p_A : RAMProgram r_A) (dOut : Bool)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      q W_P2_tot nChMax (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
      (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatCliProlLen true p_A R₁ R₂ + flatCliSubLen p_A R₁ R₂ < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocAdapt : relocTransducer1BitsTight R₁ ≤ c_adaptReloc)
    (hRelocPref : relocTransducer2BitsTight R₂ ≤ c_prefReloc)
    (hQP_cPref : Q_P1_tot + Q_P2_tot ≤ c_pref)
    (hQP_Tki : Q_P1_tot + Q_P2_tot ≤ T_ki)
    (hTimeBudget :
      flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
          T_R2_tot Q_P2_tot q W_P2_tot n_A nAns_A n_1 nAns_1 nChMax
          (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) true p_A R₁ R₂ +
        18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + 1000) :
    FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki)
      (D_base := ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + flatCliProlSubGlue)
      (c_pref := c_pref)
      (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)))
      (fun o => flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
            qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
            qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
            Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone o))) := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let slotW := sessionChainSlotWords w ℓ q nIO
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt
  have hSlotLo : wordsFor w (2 * nIO + 4096) ≤ slotW := by
    dsimp only [slotW]; unfold sessionChainSlotWords
    exact le_trans (wordsFor_mono w (by
      have : 4096 ≤ 2 ^ 29 * (q + 3) :=
        le_trans (by decide : 4096 ≤ 2 ^ 29 * 3) (Nat.mul_le_mul_left _ (by omega))
      omega)) (Nat.le_add_right _ 16)
  obtain ⟨_, _, _, hSlot512, hBank512, _⟩ := prefixChainSlot_ext hWin hW hSlotLo
  have hNw512 : 1 + wordsFor w 512 < immCapC := by
    have hw64 : 64 ≤ w := hWin.1
    have hwf : wordsFor w 512 ≤ 512 := by
      unfold wordsFor
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hwf 1) (by unfold immCapC; decide)
  have hCBImm : ∀ callerBase, callerBase ≤ 58 → callerBase < immCapC := fun cb hcb =>
    lt_of_le_of_lt hcb (by unfold immCapC; decide)
  let oa_ctx : ProbComp (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
  let J : ProbComp (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r × FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
    (fun o => (o, o)) <$> oa_ctx
  have hJ1 : Prod.fst <$> J =ᵈ oa_ctx := by
    dsimp only [J]; rw [Functor.map_map]; simp
  have hJ2 : Prod.snd <$> J =ᵈ oa_ctx := by
    dsimp only [J]; rw [Functor.map_map]; simp
  have hJMem : ∀ p ∈ support J, p.1 = p.2 := by
    intro p hp
    dsimp only [J] at hp
    rw [support_map, Set.mem_image] at hp
    rcases hp with ⟨o, _, rfl⟩
    rfl
  have hStage2Eq_all : ∀ p ∈ support J,
      eqOnAnsAt (spec := SessG ℓ) (fun _ => nAns)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
          (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
            qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
            qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
            Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone p.2))
        (flatAbortLongQueries nIO false
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
            (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
              qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
              qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
              Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone p.1))) := by
    intro p hp
    rw [hJMem p hp]
    exact eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
      (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatCliStage2Comp_short S p.2)
  exact
    { hLawPt := hLawPt
      kPt := kPt
      hkPt := hkPt
      hPtEq := hPtEq
      hP := hP
      hSpqr := hSpqr
      hWin := hWin
      hℓ := hℓ
      hqInst := hqInst
      hq32 := hq32
      hnMin := hnMin
      hW := hW
      hBaseAq := fun o _ =>
        isQueryBoundP_mono_pred
          (isQueryBoundP_flatAbortLongQueries nIO false _
            (isQueryBoundP_simPrimAdv_capInrChal (hybImpl (w := w) MP) q _))
          (by rintro (_ | _) h <;> simp at h ⊢) le_rfl
      hBaseFit := fun o _ => allGameQueriesFit_flatAbortLongQueries nIO false _
      r_base := flatRShift + r_A
      hr_base := hrA
      Ctx := FlatCliCtx G₀ G₁ r_A R₁.r R₂.r
      ctxOf := Prod.fst
      dfltCtx := flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx
      initP0 := flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotW T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1
        kindOf1 counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
      hInitP0_pres := fun o _ _ _ _ hInit hMem hReg =>
        flatCliInitP0_pres G_geom S.hSlot768 S.hSlotQA S.hSlotG1 p_A kindOf0 counts0 R₁ hr₁ ws₁
          ansG1 kindOf1 counts1 g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂
          InvR1 InvPaused InvDone o hInit hMem (funext hReg)
      hInitP0_ctx := fun o m r hInit => by
        have h2 := hInit.2
        rw [encode_prefixCtx_length o.1] at h2
        exact h2
      baseSkel_adv := flatCliSkel G_geom false flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall 0
        (Q_P1_tot + Q_P2_tot)
      baseSkel_coin := flatCliSkel G_geom true flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall 0
        (Q_P1_tot + Q_P2_tot)
      baseCodeLenMax := flatCliSubLen p_A R₁ R₂
      prolCodeLenMax := flatCliProlLen true p_A R₁ R₂
      baseInstrBits := 512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000
      prolInstrBits := 512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000
      hBaseCallers_adv := le_rfl
      hBaseCallers_coin := le_rfl
      hBaseCodeLen_adv := le_rfl
      hBaseCodeLen_coin := le_rfl
      hCodeLenTotal := hCodeLen
      hBaseInstr_adv := le_rfl
      hBaseInstr_coin := le_rfl
      hDescBase := by
        have hComb := flatCli_combined_bits_le p_A R₁ R₂
        have hMul := Nat.mul_le_mul_left ramLinkFactor hDA
        linarith
      baseSub_adv := fun W_leaf _ _ bChal o =>
        flatCliAdvSub_adv G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S 0 o
      baseSub_coin := fun o =>
        flatCliAdvSub_coin G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S 0 o
      hBaseMatch_adv := fun W_leaf _ _ bChal o =>
        subMatchesSkel_flatCli_adv G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S 0 0 o
      hBaseMatch_coin := fun o =>
        subMatchesSkel_flatCli_coin G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S 0 0 o
      hBaseInstrDflt_adv := le_rfl
      hBaseInstrDflt_coin := le_rfl
      hBaseAIn_adv := fun _ _ _ _ _ => rfl
      hBaseAIn_coin := fun _ => rfl
      baseTime := fun o =>
        flatCliMinCost (Pt := Pt) (ℓ := ℓ) w 0 T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
          g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot q nIO nAns
          InvR1 InvPaused InvDone o
      hBaseTime_adv := fun _ _ _ _ _ => le_rfl
      hBaseTime_coin := fun _ => le_rfl
      stage2PrefBound := fun o q_sub =>
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
            (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
              qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
              qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
              Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))
          flatMPrimPred q_sub
      hBasePref_adv := fun W_leaf _ _ bChal o q_sub hSub => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
                qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
                qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
                Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))))
          (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub
        exact isQueryBoundP_capInrChal_left
          (fun _ h => by simp [flatHybPrefPredSum, liftPred] at h)
          q _ (isQueryBoundP_liftMPrimToHybS0_pref _ hSub)
      hBasePref_coin := fun o q_sub hSub => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
                qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
                qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
                Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))))
          (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub
        exact isQueryBoundP_capInrChal_left
          (fun _ h => by simp [flatHybPrefPredSum, liftPred] at h)
          q _ (isQueryBoundP_liftMPrimToHybS0_pref _ hSub)
      hBaseNoChain_adv := fun W_leaf _ _ bChal o => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
                qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
                qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
                Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))))
          (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessGA ℓ).Domain =>
            match d with | .inl (.inr _) => true | _ => false) q' = true) 0
        exact isQueryBoundP_mono_pred (isQueryBoundP_stage2Comp_noChain q _)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl
      hBaseNoChain_coin := fun o => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
                qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
                qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
                Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))))
          (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessGA ℓ).Domain =>
            match d with | .inl (.inr _) => true | _ => false) q' = true) 0
        exact isQueryBoundP_mono_pred (isQueryBoundP_stage2Comp_noChain q _)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl
      Q_P_tot := Q_P1_tot + Q_P2_tot
      hQP_le_cPref := hQP_cPref
      hQP_le_Tki := hQP_Tki
      prol_adv := fun W_leaf _ _ bChal d hd callerBase hCB chainExtraTime =>
        flatCliPrologue_adv G_geom hd p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S
          callerBase chainExtraTime 0 (hCBImm callerBase hCB)
      prol_coin := fun d hd callerBase hCB chainExtraTime =>
        flatCliPrologue_coin G_geom hd hSlot512 hBank512 hNw512
          p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1
          g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S
          callerBase chainExtraTime 0 (hCBImm callerBase hCB)
      hProl_adv_numCallers := fun _ _ _ _ _ _ _ _ _ => rfl
      hProl_coin_numCallers := fun _ _ _ _ _ => rfl
      hProl_adv_callerBase := fun _ _ _ _ _ _ _ _ _ => rfl
      hProl_coin_callerBase := fun _ _ _ _ _ => rfl
      hProl_adv_codeLen := fun _ _ _ _ _ _ _ _ _ => by
        change flatCliProlLen false p_A R₁ R₂ ≤ flatCliProlLen true p_A R₁ R₂
        simp only [flatCliProlLen, Bool.false_eq_true, ↓reduceIte]
        omega
      hProl_coin_codeLen := fun _ _ _ _ _ => le_rfl
      hProl_adv_instrBits := fun _ _ _ _ _ _ _ _ _ => le_rfl
      hProl_coin_instrBits := fun _ _ _ _ _ => le_rfl
      hProl_adv_subTime := fun _ _ _ _ _ _ callerBase _ chainExtraTime o =>
        Nat.add_le_add_right
          (flatCliMinCost_mono_cb p_A kindOf0 counts0 R₁ ws₁ ansG1 kindOf1 counts1
            g1KindInit qG_step g1KindStep g1KindFin R₂ InvR1 InvPaused InvDone o
            (Nat.zero_le callerBase))
          chainExtraTime
      hProl_coin_subTime := fun _ _ callerBase _ chainExtraTime o =>
        Nat.add_le_add_right
          (flatCliMinCost_mono_cb p_A kindOf0 counts0 R₁ ws₁ ansG1 kindOf1 counts1
            g1KindInit qG_step g1KindStep g1KindFin R₂ InvR1 InvPaused InvDone o
            (Nat.zero_le callerBase))
          chainExtraTime
      hProl_adv_totalBudget := fun _ _ _ _ _ _ callerBase hCB chainExtraTime => by
        change flatCliTotalTime w callerBase 0 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
            T_R2_tot Q_P2_tot q W_P2_tot n_A nAns_A n_1 nAns_1 nChMax nIO nAns false p_A R₁ R₂ +
            chainExtraTime + 18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
          T_ki + q * (84 * (nIO + 1) + 1600) + chainExtraTime + 1000
        have hMono := flatCliTotalTime_le_58_adv (w := w) (T_A := T_A) (Q_A := Q_A)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (T_R2_tot := T_R2_tot) (Q_P2_tot := Q_P2_tot) (Q_G2_tot := q) (W_P2_tot := W_P2_tot)
          (n_A := n_A) (nAns_A := nAns_A) (n_1 := n_1) (nAns_1 := nAns_1) (nChMax := nChMax)
          (n_sess := nIO) (nAns_sess := nAns) p_A R₁ R₂ hCB
        dsimp only [nIO, nAns] at hMono ⊢
        omega
      hProl_coin_totalBudget := fun _ _ callerBase hCB chainExtraTime => by
        change flatCliTotalTime w callerBase 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
            T_R2_tot Q_P2_tot q W_P2_tot n_A nAns_A n_1 nAns_1 nChMax nIO nAns true p_A R₁ R₂ +
            chainExtraTime + 18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
          T_ki + q * (84 * (nIO + 1) + 1600) + chainExtraTime + 1000
        have hMono := flatCliTotalTime_le_58_coin (w := w) (T_A := T_A) (Q_A := Q_A)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (T_R2_tot := T_R2_tot) (Q_P2_tot := Q_P2_tot) (Q_G2_tot := q) (W_P2_tot := W_P2_tot)
          (n_A := n_A) (nAns_A := nAns_A) (n_1 := n_1) (nAns_1 := nAns_1) (nChMax := nChMax)
          (n_sess := nIO) (nAns_sess := nAns) p_A R₁ R₂ hCB
        dsimp only [nIO, nAns] at hMono ⊢
        omega
      hProl_adv_noChal := fun W_leaf _ _ bChal _ _ _ _ _ =>
        flatCliProl_noChal_adv (W_leaf := W_leaf) (ansLeaf := bChal) p_A R₁ ws₁ R₂ ws₂ dfltCtx
      hProl_adv_noChain := fun W_leaf _ _ bChal _ _ _ _ _ =>
        isQueryBoundP_mono_pred
          (flatCliProl_noChain_adv (W_leaf := W_leaf) (ansLeaf := bChal) p_A R₁ ws₁ R₂ ws₂ dfltCtx)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred, hybChainOfSum] at h ⊢) le_rfl
      hProl_coin_noChain := fun _ _ _ _ _ _ =>
        isQueryBoundP_mono_pred (flatCliProl_noChain_coin p_A R₁ ws₁ R₂ ws₂ dfltCtx)
          (by rintro (_ | (_ | _)) h <;> simp [liftPred, hybChainOfId] at h ⊢) le_rfl
      hProl_adv_pref := fun W_leaf _ _ bChal _ _ _ _ _ K hK =>
        isQueryBoundP_mono_pred
          (flatCliProl_prefixQueries_le_adv (W_leaf := W_leaf) (bChal := bChal) S K
            (fun o q_sub hSub => isQueryBoundP_mono_pred (hK o q_sub hSub)
              (by rintro (_ | ((_ | _) | _)) h <;>
                simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢) le_rfl))
          (by rintro (_ | ((_ | _) | _)) h <;>
            simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢) le_rfl
      hProl_coin_pref := fun _ _ _ _ _ K hK _ =>
        isQueryBoundP_mono_pred
          (flatCliProl_prefixQueries_le_coin S K
            (fun o q_sub hSub => isQueryBoundP_mono_pred (hK o q_sub hSub)
              (by rintro (_ | (_ | _)) h <;>
                simp [flatHybPrefPredCoin, flatPrefPredCoin, liftPred] at h ⊢) le_rfl))
          (by rintro (_ | (_ | _)) h <;>
            simp [flatHybPrefPredCoin, flatPrefPredCoin, liftPred] at h ⊢) le_rfl
      oa_ctx := oa_ctx
      J := J
      hJ1 := hJ1
      hJ2 := hJ2
      hJ_ctx := fun p hp => by rw [hJMem p hp]
      hProlSim_adv := fun W_leaf _ _ bChal _ _ _ _ _ =>
        simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM MP hPtLe hP hSpqr W_leaf _ _
          (flatCliStage1Raw_zero_inr S)
      hProlSim_coin := fun _ _ _ _ _ _ =>
        simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq MP hPtLe hP hSpqr _ _
          (flatCliStage1Raw_zero_inr S)
      hStage2Eq_adv := fun _ _ _ _ p hp => hStage2Eq_all p hp
      hStage2Eq_coin := fun p hp => hStage2Eq_all p hp }

/-- **Unconditional Flat-RAM Self-Target CLI 2-Stage → Session Theorem (Cap-Parametric):**
closes all `35` leaves of `SessMixMapsPurePreds` directly on the flat CLI RAM's own Stage-1/Stage-2
distribution with **zero** `FlatModelNoAbort`, **zero** `hBaseAq`, and **zero** `hBaseFit`. -/
theorem flatCliSession_sessMixMapsPurePreds_on_cap
    {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K₀ K₁ w n qep q qInst T_ki c_pref D_A c_adaptReloc c_prefReloc : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
      qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot W_P2_tot nChMax : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ}
    (hLawPt : LawfulBitCodec Pt)
    (kPt : ℕ) (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
    (p_A : RAMProgram r_A) (dOut : Bool)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      q W_P2_tot nChMax (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
      (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatCliProlLen true p_A R₁ R₂ + flatCliSubLen p_A R₁ R₂ < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocAdapt : relocTransducer1BitsTight R₁ ≤ c_adaptReloc)
    (hRelocPref : relocTransducer2BitsTight R₂ ≤ c_prefReloc)
    (hQP_cPref : Q_P1_tot + Q_P2_tot ≤ c_pref)
    (hQP_Tki : Q_P1_tot + Q_P2_tot ≤ T_ki)
    (hTimeBudget :
      flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
          T_R2_tot Q_P2_tot q W_P2_tot n_A nAns_A n_1 nAns_1 nChMax
          (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) true p_A R₁ R₂ +
        18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + 1000)
    {R_sess : SessionRAMReds}
    (C : FlatSessRelocCaps R_sess qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q
      (CryptoVerification.E2E.RAM.SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam).impl
      R_sess (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ)) :
    let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
    let A_sm_ram : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → SessAdv ℓ := fun o =>
      flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
            qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
            qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
            Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone o))
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q) ∧
    (∀ o ∈ support oa_ram, AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram o)) ∧
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + C.maxPathReloc + flatCliSessGlue)
        q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt
        ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩
        w q qep y.1.1 y.1.2.1 R_sess)
      A_sm_ram := by
  let E := flatCliSession_baseEnv_on MP hLawPt kPt hkPt hPtEq hP hSpqr hWin hℓ hqInst hq32 hnMin
    hW G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip S hrA hCodeLen hDA hRelocAdapt hRelocPref
    hQP_cPref hQP_Tki hTimeBudget
  have hMain := flatSessMixMapsPurePreds E C hSpecs
  have hDEq :
      (ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + flatCliProlSubGlue) +
        C.maxPathReloc + flatSessChainGlue =
      ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + C.maxPathReloc + flatCliSessGlue := by
    unfold flatCliSessGlue; omega
  rw [hDEq] at hMain
  exact ⟨E.hBaseAq, E.hBaseFit, hMain⟩

/-- Predicate-guarded honest coupling between the flat CLI RAM `(oa_ram, A_sm_ram)` and the nested
two-stage kernel `(R₂.eval1Kernel (R₁.evalKernel ...), R₂.eval2Kernel)` under `eqOnAnsPred ansPred`
(e.g. `SessHonestAns ℓ`), requiring only `FlatModelNoAbortPred`! -/
theorem flatCliSession_honest_coupling_pred
    {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K₀ K₁ w n qep q : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
      qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot W_P2_tot nChMax : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ}
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))}
    {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
    {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
    {g1KindFin : Fin K₁ → Prop}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {HPre : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
    {HPaused : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
    {HPost : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      q W_P2_tot nChMax (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
      (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (ansPred : (sq : (SessGA ℓ).Domain) → (SessGA ℓ).Range sq → Prop)
    (hPredShort : ∀ sq a, ansPred sq a →
      ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) sq a)
    (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂
      (fun _ => sessionGameAnsBound ℓ qep n) ansPred InvPre InvPaused InvPost HPre HPaused HPost)
    (hSessQB : ∀ y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R₂.eval1Kernel w RAMMacros.none ws₂
          (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
            (R₁.evalKernel w RAMMacros.none ws₁
              (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
          () qFuel₁))),
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (R₂.eval2Kernel w RAMMacros.none ws₂ y.2 flip qFuel₂)))
        (fun q' => q'.isRight = true) q) :
    let oa_kernel := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (R₂.eval1Kernel w RAMMacros.none ws₂
        (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
          (R₁.evalKernel w RAMMacros.none ws₁
            (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
        () qFuel₁))
    let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
    let A_sm_ram : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → SessAdv ℓ := fun o =>
      flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
            qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
            qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
            Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone o))
    ∃ J : ProbComp ((PrefixCtx × RAMTransducerMid G₁ Bool R₂.r) × FlatCliCtx G₀ G₁ r_A R₁.r R₂.r),
      Prod.fst <$> J =ᵈ oa_kernel ∧
      Prod.snd <$> J =ᵈ oa_ram ∧
      ∀ p ∈ support J,
        p.1.1 = p.2.1 ∧
        eqOnAnsPred (spec := SessGA ℓ) ansPred
          (A_sm_ram p.2)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (R₂.eval2Kernel w RAMMacros.none ws₂ p.1.2 flip qFuel₂)) := by
  intro oa_kernel oa_ram A_sm_ram
  let fMid : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → PrefixCtx × RAMTransducerMid G₁ Bool R₂.r :=
    Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁)
  let J : ProbComp ((PrefixCtx × RAMTransducerMid G₁ Bool R₂.r) × FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
    (fun o => (fMid o, o)) <$> oa_ram
  have hPush : fMid <$> oa_ram = oa_kernel :=
    flatCli_honest_stage1_probComp_eq_pre MP hPtLe hP hSpqr S hNoAb.hInitH hNoAb.hPreNoAbort
  refine ⟨J, ?_, ?_, ?_⟩
  · dsimp only [J]; rw [Functor.map_map]; change fMid <$> oa_ram =ᵈ _; rw [hPush]
  · dsimp only [J]; rw [Functor.map_map]; simp
  · intro p hp
    dsimp only [J] at hp
    rw [support_map, Set.mem_image] at hp
    rcases hp with ⟨o, ho, rfl⟩
    refine ⟨rfl, ?_⟩
    have hHoRes : o ∈ support (simulateQ
        (restrictAnsAt (spec := SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))) :=
      mem_support_restrictAnsAt_of_mem_support_stageOne_zero_inr MP hPtLe hP hSpqr
        (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)
        (flatCliStage1Raw_zero_inr S) o ho
    have hValid := flatCli_honest_stage1_support_inv_pre MP hPtLe hP hSpqr S
      hNoAb.hInitH hNoAb.hPreNoAbort o hHoRes
    have hMemK : fMid o ∈ support oa_kernel := by
      rw [← hPush, support_map]; exact Set.mem_image_of_mem fMid ho
    have hDrop : eqOnAnsPred (spec := SessGA ℓ) ansPred (A_sm_ram o)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
            qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
            qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
            Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone o)) :=
      eqOnAnsPred_of_eqOnAnsAt hPredShort
        (eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
          (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatCliStage2Comp_short S o)).symm
    exact hDrop.trans
      (flatCli_honest_stage2_comp_eq_pred MP hPtLe hP hSpqr S ansPred hPredShort hNoAb o hValid
        (hSessQB (fMid o) hMemK))

end FlatCliSessionPublic

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
