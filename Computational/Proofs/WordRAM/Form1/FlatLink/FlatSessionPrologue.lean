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
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import FlatModelSpec, flatModelProlLen, flatModelTotalTime appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A -- proof-setup: allow-public-import flatModelProlSubGlue, flatModelSubLen, flatModelStage2Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred, flatAbortLongQueries appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 -- proof-setup: allow-public-import FlatSessBaseEnv appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly -- proof-setup: allow-public-import FlatSessRelocCaps, flatSessChainGlue appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv appears in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded -- proof-setup: allow-public-import dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import hybImpl appears in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2B
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase

/-!
# Flat Bank-`0..3` Session Prologue & Tight `8`-Hop Session Chain Facade (`FlatSessionPrologue`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Top-level public facade combining:
* The Bank-`0..3` flat composed-model prologue & Stage-2 coroutine (`FlatSessionPrologueModel*`,
  supporting Catch-C `outBits = []` early-abort, per-kind remaining query budgets `Fin K → ℕ`,
  split-aware amortized time, and hardware Stage-2 `SessGA` query cap `Q_G_tot = q`);
* The shared tight-relocation `Fin 8` Session chain engine (`FlatSessionPrologueChain{1,2,3}` +
  `FlatSessionPrologueAssembly`, leaving Banks `4..11` to the existing 8-stage `BankedChainStages`
  engine without extending `Fin 8` to `Fin 10`).

### Main Exported Theorems
1. `flatModelSession_sessMixMapsPurePreds_cap`: parametric in any caps `ramProgramBits p_A ≤ D_A`,
   `relocTransducer2BitsTight R ≤ c_prefReloc`, and `C : FlatSessRelocCaps R_sess qep q`, proving
   all `35` leaves of `SessMixMapsPurePreds` at description-bit bound:
   `D_sessH = ramLinkFactor * D_A + c_prefReloc + C.maxPathReloc + flatModelSessGlue`
   (exponent **1** on `ramLinkFactor = 2^10`, down from `2^20`, with `flatModelSessGlue = 4,345,026`).
2. `flatModelSession_sessMixMapsPurePreds`: exact specialization at `D_A = ramProgramBits p_A` and
   `c_prefReloc = relocTransducer2BitsTight R`.
3. `flatModelSession_sessMixMapsPurePreds_raw`: raw `(bits, length, qSites, hSites)` specialization
   using `relocTransducer2BitsTightRaw` so final integration plugs in concrete bounds in one line.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx SessG SessionRAMReds sessionWireMin)
open _root_.MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec RAMMacros RAMProgram
  RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum eqOnAnsAt evalOracleRAM natFieldBits ramInstrBits ramLinkFactor
  ramProgramBits restrictAnsAt wordsFor)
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
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainGeom_of_widthOK
  sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessionRedsPhaseSpecs
  encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybImpl hybS0CapBudget
  liftMPrimToHybS0 liftMPrimToHybS0_zero_inr shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (flatRShift)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelCtx FlatModelMid
  FlatModelSpec flatModelDfltCtx flatModelInitP0 flatModelInitP0_pres flatModelMinCost
  flatModelPrimStepCost flatModelProlLen flatModelPrologue_adv flatModelPrologue_coin
  flatModelRemTime flatModelStage1Comp flatModelStage1Fixed flatModelStage1Raw flatModelTotalTime)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (flatModelProlSubGlue
  flatModelSkel flatModelStage2Comp flatModelStage2Comp_short flatModelStage2Raw flatModelSubLen
  flatModel_combined_bits_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2B (flatModelAdvSub_adv
  flatModelAdvSub_coin subMatchesSkel_flatModel_adv subMatchesSkel_flatModel_coin)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (
  FlatModelNoAbortPred allGameQueriesFit_flatAbortLongQueries
  eqOnAnsAt_flatAbortLongQueries_of_shortWhere eqOnAnsPred_of_eqOnAnsAt flatAbortLongQueries
  flatMPrimPred flatModelProl_noChal_adv flatModelProl_noChain_adv flatModelProl_noChain_coin
  flatModelProl_prefixQueries_le_adv flatModelProl_prefixQueries_le_coin
  flatModelStage1Raw_zero_inr flatModel_honest_stage1_probComp_eq_pre
  flatModel_honest_stage1_support_inv_pre flatModel_honest_stage2_comp_eq_pred flatPrefPredCoin
  flatPrefPredSum flatSessPred hybImpl_shortAnsAt isQueryBoundP_flatAbortLongQueries
  isQueryBoundP_simPrimAdv_capInrChal simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM
  simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 (FlatSessBaseEnv
  flatHybPrefPredCoin flatHybPrefPredSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly (FlatSessRelocCaps
  flatSessChainGlue flatSessMixMapsPurePreds)

/-! ## §1. Glue Constant & Monotonicity / Query-Bound Helpers -/

section Helpers

/-- Total fixed advice-bit glue for the flat Bank-`0..3` composed-model Session chain
(`flatModelProlSubGlue + flatSessChainGlue = 335,026 + 4,010,000 = 4,345,026` bits). -/
@[expose] def flatModelSessGlue : ℕ := flatModelProlSubGlue + flatSessChainGlue

@[expose] def relocTransducer2BitsTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 443 * len + 4929 * qSites + 1409 * hSites + 3036

private theorem relocTransducer2BitsTight_le_raw (R : TwoStageRAMTransducer) {bits len qSites hSites : ℕ}
    (hB : ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ bits)
    (hL : R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ len)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
        (advQuerySitesAux 0 R.resumeP).length + (advQuerySitesAux 0 R.handlePostP).length +
        (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.finishP).length ≤ qSites)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
        (advHaltSitesAux 0 R.resumeP).length + (advHaltSitesAux 0 R.handlePostP).length +
        (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.finishP).length ≤ hSites) :
    relocTransducer2BitsTight R ≤ relocTransducer2BitsTightRaw bits len qSites hSites := by
  unfold relocTransducer2BitsTight RelocTight.relocPhaseBitsTight relocTransducer2BitsTightRaw; omega

private theorem isQueryBoundP_qbind_c {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : spec.Domain) (mx : spec.Range q → OracleComp spec α)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx) P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ r : spec.Range q, IsQueryBoundP (mx r) P (if P q then n - 1 else n) :=
  OracleComp.isQueryBoundP_query_bind_iff P q mx n

private theorem flatModelPrimStepCost_mono {c₁ c₂ : ℕ} (R : TwoStageRAMTransducer) (h : c₁ ≤ c₂) :
    flatModelPrimStepCost c₁ R ≤ flatModelPrimStepCost c₂ R := by
  unfold flatModelPrimStepCost
  omega

private theorem flatModelRemTime_mono_cb {r_A : ℕ}
    {w c₁ c₂ n_A nAns_A n_sess nAns_sess T_R_tot Q_P_tot Q_G_tot W_P_tot T_A Q_A : ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (h : c₁ ≤ c₂) :
    flatModelRemTime w c₁ n_A nAns_A n_sess nAns_sess p_A R T_R_tot Q_P_tot Q_G_tot W_P_tot T_A Q_A ≤
      flatModelRemTime w c₂ n_A nAns_A n_sess nAns_sess p_A R T_R_tot Q_P_tot Q_G_tot W_P_tot T_A Q_A := by
  unfold flatModelRemTime
  have hp := flatModelPrimStepCost_mono R h
  have hMul := Nat.mul_le_mul_right Q_P_tot hp
  omega

private theorem flatModelMinCost_mono_cb {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w c₁ c₂ T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess : ℕ}
    {ans_A : G.Domain → ℕ}
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K) (R : TwoStageRAMTransducer)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r) (h : c₁ ≤ c₂) :
    flatModelMinCost w c₁ T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
      p_A kindOf R InvPaused InvDone o ≤
    flatModelMinCost w c₂ T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
      p_A kindOf R InvPaused InvDone o := by
  classical
  unfold flatModelMinCost
  cases hm : o.2 with
  | aborted => exact le_rfl
  | done b snap₂ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨tRem, qPRem, wPRem, hq, hi, hc⟩ := Nat.find_spec h2
        have hle := flatModelRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_sess := n_sess) (nAns_sess := nAns_sess) (T_R_tot := tRem) (Q_P_tot := qPRem)
          (Q_G_tot := Q_G_tot) (W_P_tot := wPRem) (T_A := 0) (Q_A := 0) p_A R h
        exact Nat.add_le_add_right
          (Nat.find_min' h1 ⟨tRem, qPRem, wPRem, hq, hi, le_trans hle hc⟩) 100
      · exfalso; apply h2
        rcases h1 with ⟨_, tRem, qPRem, wPRem, hq, hi, _⟩
        exact ⟨_, tRem, qPRem, wPRem, hq, hi, le_rfl⟩
      · omega
      · exact le_rfl
  | paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
      dsimp only
      split_ifs with h1 h2
      · obtain ⟨rem, tRem, qPRem, wPRem, hq, hi, hp, hc⟩ := Nat.find_spec h2
        have hle := flatModelRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
          (n_sess := n_sess) (nAns_sess := nAns_sess) (T_R_tot := tRem) (Q_P_tot := qPRem)
          (Q_G_tot := Q_G_tot) (W_P_tot := wPRem) (T_A := T_A - c_A.time)
          (Q_A := Q_A - c_A.queries) p_A R h
        exact Nat.add_le_add_right
          (Nat.find_min' h1 ⟨rem, tRem, qPRem, wPRem, hq, hi, hp, le_trans hle hc⟩) 200
      · exfalso; apply h2
        rcases h1 with ⟨_, rem, tRem, qPRem, wPRem, hq, hi, hp, _⟩
        exact ⟨_, rem, tRem, qPRem, wPRem, hq, hi, hp, le_rfl⟩
      · omega
      · exact le_rfl

private theorem flatModelTotalTime_le_58_adv {r_A : ℕ}
    {w callerBase T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot n_A nAns_A nChMax n_sess nAns_sess : ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hCB : callerBase ≤ 58) :
    flatModelTotalTime w callerBase 0 T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
      n_A nAns_A nChMax n_sess nAns_sess false p_A R ≤
    flatModelTotalTime w 58 512 T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
      n_A nAns_A nChMax n_sess nAns_sess true p_A R := by
  unfold flatModelTotalTime flatModelStage1Fixed
  have hRem := flatModelRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
    (n_sess := n_sess) (nAns_sess := nAns_sess) (T_R_tot := T_R_tot) (Q_P_tot := Q_P_tot)
    (Q_G_tot := Q_G_tot) (W_P_tot := W_P_tot) (T_A := T_A) (Q_A := Q_A) p_A R hCB
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

private theorem flatModelTotalTime_le_58_coin {r_A : ℕ}
    {w callerBase T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot n_A nAns_A nChMax n_sess nAns_sess : ℕ}
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hCB : callerBase ≤ 58) :
    flatModelTotalTime w callerBase 512 T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
      n_A nAns_A nChMax n_sess nAns_sess true p_A R ≤
    flatModelTotalTime w 58 512 T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
      n_A nAns_A nChMax n_sess nAns_sess true p_A R := by
  unfold flatModelTotalTime
  have hRem := flatModelRemTime_mono_cb (w := w) (n_A := n_A) (nAns_A := nAns_A)
    (n_sess := n_sess) (nAns_sess := nAns_sess) (T_R_tot := T_R_tot) (Q_P_tot := Q_P_tot)
    (Q_G_tot := Q_G_tot) (W_P_tot := W_P_tot) (T_A := T_A) (Q_A := Q_A) p_A R hCB
  omega

theorem isQueryBoundP_capInrChal_left {ιP ιW : Type}
    {Prim : OracleSpec.{0, 0} ιP} {W : OracleSpec.{0, 0} ιW}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bPrim : Prim.Domain → ℕ} {bW : W.Domain → ℕ}
    {P : (unifSpec + (Prim + W)).Domain → Prop} [DecidablePred P]
    (hP_notW : ∀ wq, ¬ P (.inr (.inr wq)))
    (cap : ℕ) (X : OracleComp (unifSpec + (Prim + W)) Bool) {q_sub : ℕ}
    (hX : IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim bW)) X) P q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim bW)) (capInrChal cap X)) P q_sub := by
  induction X using OracleComp.inductionOn generalizing cap q_sub with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hX ⊢
        rw [isQueryBoundP_qbind_c] at hX ⊢; exact ⟨hX.1, fun r => ih r cap (hX.2 r)⟩
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX ⊢
        rw [isQueryBoundP_qbind_c] at hX ⊢; exact ⟨hX.1, fun a => ih a.1 cap (hX.2 a)⟩
      · cases cap with
        | zero => exact isQueryBoundP_pure _ _ _
        | succ cap' =>
            simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX ⊢
            rw [isQueryBoundP_qbind_c] at hX ⊢
            simp only [hP_notW wq, ↓reduceIte] at hX ⊢
            exact ⟨Or.inl not_false, fun a => ih a.1 cap' (hX.2 a)⟩

theorem isQueryBoundP_liftMPrimToHybS0_pref {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) {q_sub : ℕ}
    (hX : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatMPrimPred q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansSess)) (liftMPrimToHybS0 w ℓ X))
      (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub := by
  induction X using OracleComp.inductionOn generalizing q_sub with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hX ⊢
        rw [isQueryBoundP_qbind_c] at hX ⊢
        refine ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun r => ?_⟩
        simpa [liftMPrimToHybS0, flatMPrimPred, flatHybPrefPredSum, liftPred] using ih r (by simpa [flatMPrimPred] using hX.2 r)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX
        rw [isQueryBoundP_qbind_c] at hX
        change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansSess))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inl (.inl ⟨pq⟩))) :
              OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) _) >>= fun u => liftMPrimToHybS0 w ℓ (mx u)))
          (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_c]
        refine ⟨Or.inr (hX.1.resolve_left (by simp [flatMPrimPred])), fun a => ?_⟩
        have hSh := (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).1
          ((shortAnsAt_sum_inl_iff (W₁ := HybS0 w ℓ Pt) (W₂ := SessGA ℓ) (hybS0CapBudget w ℓ) ansSess (.inl ⟨pq⟩) a.1).1 a.2)
        have h2 := hX.2 ⟨a.1, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) ansSess pq a.1).2 hSh⟩
        simpa [flatMPrimPred, flatHybPrefPredSum, liftPred] using ih a.1 (by simpa [flatMPrimPred] using h2)
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX ⊢
        rw [isQueryBoundP_qbind_c] at hX ⊢
        refine ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun a => ?_⟩
        simpa [liftMPrimToHybS0, flatMPrimPred, flatHybPrefPredSum, liftPred] using ih a.1 (by simpa [flatMPrimPred] using hX.2 a)

theorem isQueryBoundP_stage2Comp_noChain {Pt : Type} [BitCodec Pt] {w ℓ nAns : ℕ}
    (cap : ℕ) (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (capInrChal cap (liftMPrimToHybS0 w ℓ X)))
      (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessGA ℓ).Domain =>
        match d with | .inl (.inr _) => true | _ => false) q' = true) 0 :=
  isQueryBoundP_capInrChal_left (fun _ h => by simp [liftPred] at h) cap _
    (isQueryBoundP_mono_pred (liftMPrimToHybS0_zero_inr (w := w) (ℓ := ℓ) (nAns := nAns) (Pt := Pt) X)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)

theorem stageOneAsProbComp_liftM_unif {ℓ : ℕ} {β : Type} (u : ProbComp β) :
    stageOneAsProbComp (ℓ := ℓ) (liftM u : OracleComp (unifSpec + SessGA ℓ) β) = u := by
  rw [← liftComp_eq_liftM (mx := u)]
  induction u using OracleComp.inductionOn with
  | pure _ => simp [stageOneAsProbComp, simulateQ_pure]
  | query_bind q mx ih =>
      unfold stageOneAsProbComp at ih ⊢
      change simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl q)) >>= fun v => liftComp (mx v) _) = _
      rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

theorem mem_support_restrictAnsAt_of_mem_support_stageOne_zero_inr
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0) :
    ∀ a ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)),
      a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  induction X using OracleComp.inductionOn with
  | pure _ => intro x hx; simpa [stageOneAsProbComp, simulateQ_pure] using hx
  | query_bind q mx ih =>
      intro x hx
      rcases q with u | (pq | sq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hZero
        rw [isQueryBoundP_qbind_c] at hZero
        simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query, simMPrimAdv] at hx
        obtain ⟨v, _, hxv⟩ := (mem_support_bind_iff _ _ _).1 hx
        simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ih v (by simpa [flatSessPred] using hZero.2 v) x hxv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hZero
        rw [isQueryBoundP_qbind_c] at hZero
        rw [simulateQ_bind, simulateQ_spec_query] at hx ⊢; rw [simulateQ_bind]
        have hBind : ∀ {γ : Type} (ma : OracleComp (unifSpec + SessGA ℓ) γ) (mb : γ → OracleComp (unifSpec + SessGA ℓ) α),
            stageOneAsProbComp (ma >>= mb) = stageOneAsProbComp ma >>= fun v => stageOneAsProbComp (mb v) :=
          fun ma mb => simulateQ_bind _ ma mb
        rw [hBind] at hx
        have hStep : ∀ (qM : (MPrimGA ℓ Pt).Domain) (im : ProbComp ((MPrimGA ℓ Pt).Range qM))
            (mx' : (MPrimGA ℓ Pt).Range qM → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α),
            (∀ b ∈ support im, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) qM b) →
            (∀ a : { b // ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (.inl qM) b },
              ∀ y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (mx' a.1))),
                y ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (mx' a.1)))) →
            x ∈ support (stageOneAsProbComp (liftM im : OracleComp (unifSpec + SessGA ℓ) _) >>= fun b =>
              stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (mx' b))) →
            x ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) (liftM im) >>= fun b =>
              simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (mx' b))) := by
          intro qM im mx' hFit hIH hIn
          rw [stageOneAsProbComp_liftM_unif] at hIn
          obtain ⟨b, hb, hxb⟩ := (mem_support_bind_iff _ _ _).1 hIn
          rw [AutoFlatlinkQuery.aflSimulateQ_restrictAnsAt_liftM_probComp]
          exact (mem_support_bind_iff _ _ _).2 ⟨b, by rw [← liftComp_eq_liftM, support_liftComp]; exact hb,
            hIH ⟨b, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) ansSess qM b).2 (hFit b hb)⟩ x hxb⟩
        rcases pq with p | p
        · exact hStep (.inl p) _ mx (hMp (.inl p)) (fun a => ih a.1 (by simpa [flatSessPred] using hZero.2 a)) (by simpa [simMPrimAdv] using hx)
        · exact hStep (.inr p) _ mx (hMp (.inr p)) (fun a => ih a.1 (by simpa [flatSessPred] using hZero.2 a)) (by simpa [simMPrimAdv] using hx)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hZero
        rw [isQueryBoundP_qbind_c] at hZero
        rcases hZero.1 with hF | hLt; exact False.elim (hF (by simp [flatSessPred])); omega

end Helpers

/-! ## §2. Composed-Model `FlatSessBaseEnv` & Public Tight-Advice Session Theorems -/

section FlatModelSessionPublic

/-! ## §3. Unconditional Flat-RAM Self-Target `FlatSessBaseEnv` & Predicate-Guarded Honest Coupling -/

set_option maxHeartbeats 800000 in
/-- Unconditional `FlatSessBaseEnv` targeting the flat RAM's own Stage-1/Stage-2 distribution
`(oa_ram, flatAbortLongQueries nIO false ∘ simPrimAdv (hybImpl MP) (SessGA ℓ) ∘ flatModelStage2Comp)`:
requires **zero** `FlatModelNoAbort`, **zero** `hBaseAq`, and **zero** `hBaseFit`! -/
noncomputable def flatModelSession_baseEnv_on
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K w n qep q qInst T_ki c_pref D_A c_prefReloc : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot W_P_tot nChMax : ℕ}
    {ans_A : G.Domain → ℕ}
    (hLawPt : LawfulBitCodec Pt)
    (kPt : ℕ) (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
    (p_A : RAMProgram r_A) (dOut : Bool)
    (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot q W_P_tot nChMax (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvPre InvPaused InvDone InvPost InvFin)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatModelProlLen true p_A R + flatModelSubLen p_A R < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocPref : relocTransducer2BitsTight R ≤ c_prefReloc)
    (hQP_cPref : Q_P_tot ≤ c_pref)
    (hQP_Tki : Q_P_tot ≤ T_ki)
    (hTimeBudget :
      flatModelTotalTime w 58 512 T_A Q_A T_R_tot Q_P_tot q W_P_tot n_A nAns_A nChMax
          (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) true p_A R +
        18 * Q_P_tot + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + 1000) :
    FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := ramLinkFactor * D_A + c_prefReloc + flatModelProlSubGlue)
      (c_pref := c_pref)
      (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx)))
      (fun o => flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone o))) := by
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
  let oa_ctx : ProbComp (FlatModelCtx G r_A R.r) :=
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))
  let J : ProbComp (FlatModelCtx G r_A R.r × FlatModelCtx G r_A R.r) :=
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
          (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone p.2))
        (flatAbortLongQueries nIO false
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
            (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
              InvPaused InvDone p.1))) := by
    intro p hp
    rw [hJMem p hp]
    exact eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
      (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatModelStage2Comp_short S p.2)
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
      Ctx := FlatModelCtx G r_A R.r
      ctxOf := Prod.fst
      dfltCtx := flatModelDfltCtx G r_A R.r dfltCtx
      initP0 := flatModelInitP0 (w := w) (slotWords := slotW) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone
      hInitP0_pres := fun o _ _ _ _ hInit hMem hReg =>
        flatModelInitP0_pres G_geom S.hSlot768 S.hSlotQA p_A kindOf R hr₂ InvPaused InvDone
          o hInit hMem (funext hReg)
      hInitP0_ctx := fun o m r hInit => by
        have h2 := hInit.2
        rw [encode_prefixCtx_length o.1] at h2
        exact h2
      baseSkel_adv := flatModelSkel G_geom false flip p_A R hr₂ S.hQGSessSmall 0 Q_P_tot
      baseSkel_coin := flatModelSkel G_geom true flip p_A R hr₂ S.hQGSessSmall 0 Q_P_tot
      baseCodeLenMax := flatModelSubLen p_A R
      prolCodeLenMax := flatModelProlLen true p_A R
      baseInstrBits := 512 * (p_A.map ramInstrBits).sum +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.resumeP +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.handlePostP +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.finishP +
        170000
      prolInstrBits := 512 * (p_A.map ramInstrBits).sum +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.initP +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.handlePreP +
        Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.relocPhaseBitsTight R.chDoneP +
        165000
      hBaseCallers_adv := le_rfl
      hBaseCallers_coin := le_rfl
      hBaseCodeLen_adv := le_rfl
      hBaseCodeLen_coin := le_rfl
      hCodeLenTotal := hCodeLen
      hBaseInstr_adv := le_rfl
      hBaseInstr_coin := le_rfl
      hDescBase := by
        have hComb := flatModel_combined_bits_le p_A R
        have hMul := Nat.mul_le_mul_left ramLinkFactor hDA
        linarith
      baseSub_adv := fun W_leaf _ _ bChal o =>
        flatModelAdvSub_adv G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S 0 o
      baseSub_coin := fun o =>
        flatModelAdvSub_coin G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S 0 o
      hBaseMatch_adv := fun W_leaf _ _ bChal o =>
        subMatchesSkel_flatModel_adv G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S 0 0 o
      hBaseMatch_coin := fun o =>
        subMatchesSkel_flatModel_coin G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S 0 0 o
      hBaseInstrDflt_adv := le_rfl
      hBaseInstrDflt_coin := le_rfl
      hBaseAIn_adv := fun _ _ _ _ _ => rfl
      hBaseAIn_coin := fun _ => rfl
      baseTime := fun o =>
        flatModelMinCost w 0 T_A Q_A Sp_A Q_P_tot q n_A nAns_A nIO nAns ans_A
          p_A kindOf R InvPaused InvDone o
      hBaseTime_adv := fun _ _ _ _ _ => le_rfl
      hBaseTime_coin := fun _ => le_rfl
      stage2PrefBound := fun o q_sub =>
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
            (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
              InvPaused InvDone o))
          flatMPrimPred q_sub
      hBasePref_adv := fun W_leaf _ _ bChal o q_sub hSub => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
                InvPaused InvDone o))))
          (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub
        exact isQueryBoundP_capInrChal_left (fun _ h => by simp [flatHybPrefPredSum, liftPred] at h)
          q _ (isQueryBoundP_liftMPrimToHybS0_pref _ hSub)
      hBasePref_coin := fun o q_sub hSub => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
                InvPaused InvDone o))))
          (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub
        exact isQueryBoundP_capInrChal_left (fun _ h => by simp [flatHybPrefPredSum, liftPred] at h)
          q _ (isQueryBoundP_liftMPrimToHybS0_pref _ hSub)
      hBaseNoChain_adv := fun W_leaf _ _ bChal o => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
                InvPaused InvDone o))))
          (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessGA ℓ).Domain =>
            match d with | .inl (.inr _) => true | _ => false) q' = true) 0
        exact isQueryBoundP_mono_pred (isQueryBoundP_stage2Comp_noChain q _)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl
      hBaseNoChain_coin := fun o => by
        change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            (capInrChal q (liftMPrimToHybS0 w ℓ
              (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
                InvPaused InvDone o))))
          (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessGA ℓ).Domain =>
            match d with | .inl (.inr _) => true | _ => false) q' = true) 0
        exact isQueryBoundP_mono_pred (isQueryBoundP_stage2Comp_noChain q _)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl
      Q_P_tot := Q_P_tot
      hQP_le_cPref := hQP_cPref
      hQP_le_Tki := hQP_Tki
      prol_adv := fun W_leaf _ _ bChal d hd callerBase hCB chainExtraTime =>
        flatModelPrologue_adv G_geom hd p_A dOut kindOf counts R hr₂ ws dfltCtx flip S
          callerBase chainExtraTime 0 (hCBImm callerBase hCB)
      prol_coin := fun d hd callerBase hCB chainExtraTime =>
        flatModelPrologue_coin G_geom hd hSlot512 hBank512 hNw512
          p_A dOut kindOf counts R hr₂ ws dfltCtx flip S
          callerBase chainExtraTime 0 (hCBImm callerBase hCB)
      hProl_adv_numCallers := fun _ _ _ _ _ _ _ _ _ => rfl
      hProl_coin_numCallers := fun _ _ _ _ _ => rfl
      hProl_adv_callerBase := fun _ _ _ _ _ _ _ _ _ => rfl
      hProl_coin_callerBase := fun _ _ _ _ _ => rfl
      hProl_adv_codeLen := fun _ _ _ _ _ _ _ _ _ => by
        change flatModelProlLen false p_A R ≤ flatModelProlLen true p_A R
        simp only [flatModelProlLen, Bool.false_eq_true, ↓reduceIte]
        omega
      hProl_coin_codeLen := fun _ _ _ _ _ => le_rfl
      hProl_adv_instrBits := fun _ _ _ _ _ _ _ _ _ => le_rfl
      hProl_coin_instrBits := fun _ _ _ _ _ => le_rfl
      hProl_adv_subTime := fun _ _ _ _ _ _ callerBase _ chainExtraTime o =>
        Nat.add_le_add_right
          (flatModelMinCost_mono_cb p_A kindOf R InvPaused InvDone o (Nat.zero_le callerBase))
          chainExtraTime
      hProl_coin_subTime := fun _ _ callerBase _ chainExtraTime o =>
        Nat.add_le_add_right
          (flatModelMinCost_mono_cb p_A kindOf R InvPaused InvDone o (Nat.zero_le callerBase))
          chainExtraTime
      hProl_adv_totalBudget := fun _ _ _ _ _ _ callerBase hCB chainExtraTime => by
        change flatModelTotalTime w callerBase 0 T_A Q_A T_R_tot Q_P_tot q W_P_tot
            n_A nAns_A nChMax nIO nAns false p_A R + chainExtraTime + 18 * Q_P_tot + 16 ≤
          T_ki + q * (84 * (nIO + 1) + 1600) + chainExtraTime + 1000
        have hMono := flatModelTotalTime_le_58_adv (w := w) (T_A := T_A) (Q_A := Q_A)
          (T_R_tot := T_R_tot) (Q_P_tot := Q_P_tot) (Q_G_tot := q) (W_P_tot := W_P_tot)
          (n_A := n_A) (nAns_A := nAns_A) (nChMax := nChMax) (n_sess := nIO) (nAns_sess := nAns)
          p_A R hCB
        dsimp only [nIO, nAns] at hMono ⊢
        omega
      hProl_coin_totalBudget := fun _ _ callerBase hCB chainExtraTime => by
        change flatModelTotalTime w callerBase 512 T_A Q_A T_R_tot Q_P_tot q W_P_tot
            n_A nAns_A nChMax nIO nAns true p_A R + chainExtraTime + 18 * Q_P_tot + 16 ≤
          T_ki + q * (84 * (nIO + 1) + 1600) + chainExtraTime + 1000
        have hMono := flatModelTotalTime_le_58_coin (w := w) (T_A := T_A) (Q_A := Q_A)
          (T_R_tot := T_R_tot) (Q_P_tot := Q_P_tot) (Q_G_tot := q) (W_P_tot := W_P_tot)
          (n_A := n_A) (nAns_A := nAns_A) (nChMax := nChMax) (n_sess := nIO) (nAns_sess := nAns)
          p_A R hCB
        dsimp only [nIO, nAns] at hMono ⊢
        omega
      hProl_adv_noChal := fun W_leaf _ _ bChal _ _ _ _ _ =>
        flatModelProl_noChal_adv (W_leaf := W_leaf) (ansLeaf := bChal) p_A R ws dfltCtx
      hProl_adv_noChain := fun W_leaf _ _ bChal _ _ _ _ _ =>
        isQueryBoundP_mono_pred
          (flatModelProl_noChain_adv (W_leaf := W_leaf) (ansLeaf := bChal) p_A R ws dfltCtx)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred, hybChainOfSum] at h ⊢) le_rfl
      hProl_coin_noChain := fun _ _ _ _ _ _ =>
        isQueryBoundP_mono_pred (flatModelProl_noChain_coin p_A R ws dfltCtx)
          (by rintro (_ | (_ | _)) h <;> simp [liftPred, hybChainOfId] at h ⊢) le_rfl
      hProl_adv_pref := fun W_leaf _ _ bChal _ _ _ _ _ K hK =>
        isQueryBoundP_mono_pred
          (flatModelProl_prefixQueries_le_adv (W_leaf := W_leaf) (bChal := bChal) S K
            (fun o q_sub hSub => isQueryBoundP_mono_pred (hK o q_sub hSub)
              (by rintro (_ | ((_ | _) | _)) h <;>
                simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢) le_rfl))
          (by rintro (_ | ((_ | _) | _)) h <;>
            simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢) le_rfl
      hProl_coin_pref := fun _ _ _ _ _ K hK _ =>
        isQueryBoundP_mono_pred
          (flatModelProl_prefixQueries_le_coin S K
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
          (flatModelStage1Raw_zero_inr S)
      hProlSim_coin := fun _ _ _ _ _ _ =>
        simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq MP hPtLe hP hSpqr _ _
          (flatModelStage1Raw_zero_inr S)
      hStage2Eq_adv := fun _ _ _ _ p hp => hStage2Eq_all p hp
      hStage2Eq_coin := fun p hp => hStage2Eq_all p hp }

/-- **Unconditional Flat-RAM Self-Target Model → Session Theorem (Cap-Parametric):**
closes all `35` leaves of `SessMixMapsPurePreds` directly on the flat RAM's own Stage-1/Stage-2
distribution with **zero** `FlatModelNoAbort`, **zero** `hBaseAq`, and **zero** `hBaseFit`. -/
theorem flatModelSession_sessMixMapsPurePreds_on_cap
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K w n qep q qInst T_ki c_pref D_A c_prefReloc : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot W_P_tot nChMax : ℕ}
    {ans_A : G.Domain → ℕ}
    (hLawPt : LawfulBitCodec Pt)
    (kPt : ℕ) (hkPt : kPt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
    (p_A : RAMProgram r_A) (dOut : Bool)
    (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot q W_P_tot nChMax (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvPre InvPaused InvDone InvPost InvFin)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatModelProlLen true p_A R + flatModelSubLen p_A R < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocPref : relocTransducer2BitsTight R ≤ c_prefReloc)
    (hQP_cPref : Q_P_tot ≤ c_pref)
    (hQP_Tki : Q_P_tot ≤ T_ki)
    (hTimeBudget :
      flatModelTotalTime w 58 512 T_A Q_A T_R_tot Q_P_tot q W_P_tot n_A nAns_A nChMax
          (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) true p_A R +
        18 * Q_P_tot + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + 1000)
    {R_sess : SessionRAMReds}
    (C : FlatSessRelocCaps R_sess qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q
      (CryptoVerification.E2E.RAM.SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam).impl
      R_sess (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ)) :
    let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))
    let A_sm_ram : FlatModelCtx G r_A R.r → SessAdv ℓ := fun o =>
      flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone o))
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q) ∧
    (∀ o ∈ support oa_ram, AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram o)) ∧
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (ramLinkFactor * D_A + c_prefReloc + C.maxPathReloc + flatModelSessGlue)
        q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt
        ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩
        w q qep y.1.1 y.1.2.1 R_sess)
      A_sm_ram := by
  let E := flatModelSession_baseEnv_on MP hLawPt kPt hkPt hPtEq hP hSpqr hWin hℓ hqInst hq32 hnMin
    hW G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S hrA hCodeLen hDA hRelocPref
    hQP_cPref hQP_Tki hTimeBudget
  have hMain := flatSessMixMapsPurePreds E C hSpecs
  have hDEq :
      (ramLinkFactor * D_A + c_prefReloc + flatModelProlSubGlue) + C.maxPathReloc + flatSessChainGlue =
      ramLinkFactor * D_A + c_prefReloc + C.maxPathReloc + flatModelSessGlue := by
    unfold flatModelSessGlue; omega
  rw [hDEq] at hMain
  exact ⟨E.hBaseAq, E.hBaseFit, hMain⟩

/-- Predicate-guarded honest coupling between the flat Model RAM `(oa_ram, A_sm_ram)` and the
two-stage kernel `(R.eval1Kernel, R.eval2Kernel)` under `eqOnAnsPred ansPred` (e.g.
`SessHonestAns ℓ`), requiring only `FlatModelNoAbortPred`! -/
theorem flatModelSession_honest_coupling_pred
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_A K w n qep q : ℕ}
    {T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot W_P_tot nChMax : ℕ}
    {ans_A : G.Domain → ℕ}
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))}
    {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {HPre : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
    {HPaused : G.Domain → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
    {HPost : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot q W_P_tot nChMax (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
      InvPre InvPaused InvDone InvPost InvFin)
    (ansPred : (sq : (SessGA ℓ).Domain) → (SessGA ℓ).Range sq → Prop)
    (hPredShort : ∀ sq a, ansPred sq a →
      ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) sq a)
    (hNoAb : FlatModelNoAbortPred MP w n_A kindOf counts R ws flip qFuel₁ qFuel₂
      (fun _ => sessionGameAnsBound ℓ qep n) ansPred InvPre InvPaused InvPost HPre HPaused HPost)
    (hSessQB : ∀ y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R.eval1Kernel w RAMMacros.none ws
          (fun _ => evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) () qFuel₁))),
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (R.eval2Kernel w RAMMacros.none ws y.2 flip qFuel₂)))
        (fun q' => q'.isRight = true) q) :
    let oa_kernel := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (R.eval1Kernel w RAMMacros.none ws
        (fun _ => evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) () qFuel₁))
    let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))
    let A_sm_ram : FlatModelCtx G r_A R.r → SessAdv ℓ := fun o =>
      flatAbortLongQueries (sessionIOBound ℓ qep n) false
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone o))
    ∃ J : ProbComp ((PrefixCtx × RAMTransducerMid G Bool R.r) × FlatModelCtx G r_A R.r),
      Prod.fst <$> J =ᵈ oa_kernel ∧
      Prod.snd <$> J =ᵈ oa_ram ∧
      ∀ p ∈ support J,
        p.1.1 = p.2.1 ∧
        eqOnAnsPred (spec := SessGA ℓ) ansPred
          (A_sm_ram p.2)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (R.eval2Kernel w RAMMacros.none ws p.1.2 flip qFuel₂)) := by
  intro oa_kernel oa_ram A_sm_ram
  let fMid : FlatModelCtx G r_A R.r → PrefixCtx × RAMTransducerMid G Bool R.r :=
    Prod.map id (FlatModelMid.toRAMMid (G := G) w T_A p_A dOut)
  let J : ProbComp ((PrefixCtx × RAMTransducerMid G Bool R.r) × FlatModelCtx G r_A R.r) :=
    (fun o => (fMid o, o)) <$> oa_ram
  have hPush : fMid <$> oa_ram = oa_kernel :=
    flatModel_honest_stage1_probComp_eq_pre MP hPtLe hP hSpqr S hNoAb.hInitH hNoAb.hPreNoAbort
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
          (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx))) :=
      mem_support_restrictAnsAt_of_mem_support_stageOne_zero_inr MP hPtLe hP hSpqr
        (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx) (flatModelStage1Raw_zero_inr S) o ho
    have hValid := flatModel_honest_stage1_support_inv_pre MP hPtLe hP hSpqr S
      hNoAb.hInitH hNoAb.hPreNoAbort o hHoRes
    have hMemK : fMid o ∈ support oa_kernel := by
      rw [← hPush, support_map]; exact Set.mem_image_of_mem fMid ho
    have hDrop : eqOnAnsPred (spec := SessGA ℓ) ansPred (A_sm_ram o)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
          (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot q n_A ans_A qFuel₂ p_A kindOf R ws flip
            InvPaused InvDone o)) :=
      eqOnAnsPred_of_eqOnAnsAt hPredShort
        (eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
          (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatModelStage2Comp_short S o)).symm
    exact hDrop.trans
      (flatModel_honest_stage2_comp_eq_pred MP hPtLe hP hSpqr S ansPred hPredShort hNoAb o hValid
        (hSessQB (fMid o) hMemK))

end FlatModelSessionPublic

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue
