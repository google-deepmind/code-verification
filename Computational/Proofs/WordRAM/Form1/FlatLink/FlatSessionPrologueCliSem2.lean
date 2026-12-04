/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, FlatCliMid, FlatCliSpec, FlatCliDoneValid, FlatCliPausedInitValid, FlatCliPausedHandleValid, FlatCliPausedFinValid appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import flatCliStage1Raw appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliStage2Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import hybImpl appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Honest-Semantics Bridges (`FlatSessionPrologueCliSem2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the honest-answer semantic correspondence connecting `flatCliStage1Raw` /
`flatCliStage2Comp` directly to the nested two-stage kernel `R₂.eval1Kernel` / `R₂.eval2Kernel`:
1. `FlatCliStage2ValidH`: Honest-path Stage-2 validity predicate on `FlatCliCtx`.
2. `flatCli_honest_stage1_probComp_eq_pre` & `flatCli_honest_stage1_support_inv_pre`:
   Stage-1 `stageOneAsProbComp` correspondence and support invariant.
3. `flatCli_honest_stage2_comp_eq_pred`:
   Predicate-guarded Stage-2 `eqOnAnsPred` correspondence including `capInrChal Q_G2_tot` and
   `liftMPrimToHybS0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem2

open OracleComp OracleSpec
open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep RAMTransducerMid ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM
  evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open SessionPrim (sessPrimImpl)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (
  advContOfCfg_at_nonquery advContOfCfg_at_query adv_query_step_next
  isQueryBoundP_bind_zero_left isQueryBoundP_liftComp_unif_zero pc_isSome_of_noFault
  r1_query_step_next ramKindBudgetAt_step_nonquery ramKindBudgetAt_step_query
  ramStepWithin_det_of_nonQueryNonRand ramStepWithin_rand_classify runRAMHandleLoop_liftComp_bind
  runRAMHandleLoop_query_succ runRAMHandleLoop_query_zero runRAMHandleLoop_rand
  runRAMStage1Loop_liftComp_bind runRAMStage1Loop_query_succ runRAMStage1Loop_query_zero
  runRAMStage1Loop_rand shortAnsNonemptyAt_sum simMPrimAdv_inl_bind simMPrimAdv_inl_eq_liftComp
  simMPrimAdv_inr_bind simMPrimAdv_liftM_inl simulateQ_restrictAnsAt_liftComp_unif
  simulateQ_restrictAnsPred_liftComp_unif simulateQ_simMPrimAdv_liftComp_unif
  supportAnsAt_ramStepWithin_nonquery_eq support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (hybImpl liftMPrimToHybS0
  simPrimAdv_hybImpl_liftMPrimToHybS0)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (ramRunHaltsFlat
  ramRunHaltsFlat_counters_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelPausedAdvOK
  RAMKindBudgetAt advContOfCfg advQueryCont zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred
  advContOfCfg_eq_evalOracleRAM eqOnAnsPred_cap_lift_of_raw
  mem_supportAnsAt_of_mem_support_simMPrimAdv mem_supportAnsAt_of_mem_support_simMPrimAdv_pred
  ramRunHaltsFlat_exists_halt ramStepWithin_nonquery_bind_congr
  stageOneAsProbComp_map_eq_of_eqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliDoneValid FlatCliMid FlatCliPausedFinValid FlatCliPausedHandleValid
  FlatCliPausedInitValid FlatCliPausedR1OK FlatCliSpec RemDecN flatCliDfltCtx flatR1QBufOK
  r1PhaseContOfCfg r1PhaseQueryCont r1TailFromLoop remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliStage1AdvLoop flatCliStage1FinRun flatCliStage1R1Run flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliStage2AdvLoop
  flatCliStage2Comp flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin flatCliStage2Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1 (
  flatCliStage1Raw_zero_inr)

/-! ## §1. Stage-2 Validity Predicate & FlatCli-Specific Step Helpers -/

section CommHelpers

/-- Honest-path Stage-2 validity predicate on `o : FlatCliCtx` carrying `HPaused g1q rem₁ snap₂`
inside each paused branch (matching the exact guards of `flatCliStage2Raw` and ruling out
`.aborted`). -/
@[expose] def FlatCliStage2ValidH {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (HPaused : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : Prop :=
  match o.2 with
  | .done _ snap₂ =>
      ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
          Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
          InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
        HPaused g1q rem₁ snap₂
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
          R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
          g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
        HPaused g1q rem₁ snap₂
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
          qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
        HPaused g1q rem₁ snap₂
  | .aborted => False

private theorem r1PhaseContOfCfg_at_query {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁}
    {ptr len outR outLen : Fin r₁} {q : (MPrimGA ℓ Pt + G₁).Domain} {rem : List Bool}
    (hp : p₁[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T₁)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ (fuel + 1) c =
      ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G₁)) (.inr q) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) ((MPrimGA ℓ Pt + G₁).Range q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        let c' : RAMCfg r₁ :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen bits.length,
                     writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
          if c'.time ≤ T₁ then r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel c'
          else pure ([], RAMSnapshot.empty r₁)
        else pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₁ by omega,
    ↓reduceIte, hFit, hDec, bind_assoc]
  refine bind_congr fun ans => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
    · simp only [h1.1, h1.2, and_self, h2, ↓reduceIte, pure_bind, Finset.union_assoc]; rfl
    · simp only [h1.1, h1.2, and_self, h2, ↓reduceIte, pure_bind]
  · simp only [h1, ↓reduceIte, pure_bind]

private theorem r1PhaseContOfCfg_at_nonquery {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁} :
    r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ (fuel + 1) c =
      (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel c'
        | .halt out c' => pure (out, ⟨c'.data, c'.touched⟩)
        | .fault => pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin
  rw [bind_assoc]; refine bind_congr fun st => ?_
  cases st with | next _ => rfl | halt _ _ => simp only [pure_bind] | fault => rfl

private theorem flatCliStage1R1Run_nonquery {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ fuel qF1 : ℕ} {β : Type}
    {p₁ : RAMProgram r₁} {R₂ : TwoStageRAMTransducer}
    {fPre : G₁.Domain → ℕ} {decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q}
    {onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg r₁ → ℕ →
      Fin r₁ → Fin r₁ → Fin r₁ → Fin r₁ → ℕ → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β}
    {onFZ : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β}
    {onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β}
    {onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β}
    {c : RAMCfg r₁} {snap₂ : RAMSnapshot R₂.r} {instr : RAMInstr r₁}
    (hp : p₁[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort onHalt (fuel + 1) c qF1 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort onHalt fuel c' qF1 snap₂
        | .halt out c' => onHalt out c' qF1 snap₂
        | .fault => onAbort) := by
  conv_lhs => unfold flatCliStage1R1Run; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage2R1Run_nonquery {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ fuel qF2 : ℕ}
    {p₁ : RAMProgram r₁} {R₂ : TwoStageRAMTransducer}
    {fPost : G₁.Domain → ℕ} {decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q} {flip : Bool}
    {onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    {c : RAMCfg r₁} {snap₂ : RAMSnapshot R₂.r} {instr : RAMInstr r₁}
    (hp : p₁[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt (fuel + 1) c qF2 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c' qF2 snap₂
        | .halt out c' => onHalt out c' qF2 snap₂
        | .fault => pure false) := by
  conv_lhs => unfold flatCliStage2R1Run; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage1AdvLoop_nonquery {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A fuelA qFA qF1 : ℕ}
    {p_A : RAMProgram r_A} {R₁ : OracleRAMTransducer}
    {fStep1 : G₀.Domain → ℕ} {decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q}
    {R₂ : TwoStageRAMTransducer}
    {fPre2 : G₁.Domain → ℕ} {decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q}
    {dfltCtx : PrefixCtx} {c_A : RAMCfg r_A} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
      (fuelA + 1) c_A qFA snap₁ qF1 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
            fuelA c_A' qFA snap₁ qF1 snap₂
        | .halt out _ => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx
            (decodeOrDefault false out) snap₁ qF1 snap₂
        | .fault => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qF1 snap₂) := by
  conv_lhs => unfold flatCliStage1AdvLoop; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage2AdvLoop_nonquery {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A fuelA qFA qF2 : ℕ}
    {p_A : RAMProgram r_A} {R₁ : OracleRAMTransducer}
    {fStep1 : G₀.Domain → ℕ} {decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q}
    {R₂ : TwoStageRAMTransducer}
    {fPost : G₁.Domain → ℕ} {decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q}
    {flip : Bool} {c_A : RAMCfg r_A} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip
      (fuelA + 1) c_A qFA snap₁ qF2 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip
            fuelA c_A' qFA snap₁ qF2 snap₂
        | .halt out _ => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip
            (decodeOrDefault false out) snap₁ qF2 snap₂
        | .fault => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip false snap₁ qF2 snap₂) := by
  conv_lhs => unfold flatCliStage2AdvLoop; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

end CommHelpers

/-! ## §2. Shared Context for Stage-1 & Stage-2 Honest-Semantics Bridges -/

section FlatCliSem2

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess : ℕ}
  {ans_A : G₀.Domain → ℕ}
  {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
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
  (MP : ModelPrimBundle ℓ Pt)
  (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
  (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin)

include MP hPtLe hP hSpqr S

/-! ### Stage-1 Honest-Semantics Bridge & Support Invariant -/

section Stage1

variable
  (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPre (fuel + 1) rem tRem qPRem wPRem snap →
    HPre (fuel + 1) rem snap →
    0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
    ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game gq) snap (BitCodec.encode gq)))),
      List.casesOn p.1 False (fun b _ => Bool.casesOn b
        (HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)
        (HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)))

include hPreNoAb

private theorem flatCliStage1R1Run_honest_eq
    (p₁ : RAMProgram R₁.r) (T₁ qG_max : ℕ) (g1KindOK : Fin K₁ → Prop) (rem₁_0 : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP → qG ≤ qG_max)
    (hKindB : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool)
    (hPauseEq : ∀ g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1,
      Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
        simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (onPause g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1) =
        pure (decodeOrDefault dfltCtx chBits,
          .paused g1q snap₂' fun ans₁ =>
            simulateQ (simMPrimAdv ℓ Pt MP G₁)
              (r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c ptr1 len1 outR1 outLen1 g1q ans₁ >>=
                tail)))
    (hHaltEq : ∀ out c' qP qG wP qF1' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP →
      RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPre qF1' rem₁' tR2' qP2' wP2' snap₂' → HPre qF1' rem₁' snap₂' →
      eqOnAnsAt (spec := SessGA ℓ) ansSess
        (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (onHalt out c' qF1' snap₂'))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
            ws₂.game ws₂.cCh ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁) (tail (out, ⟨c'.data, c'.touched⟩))) qF1' snap₂'))) :
    ∀ (fuelR1 qP qG wP qF1 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (c : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuelR1 qP qG wP c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c →
      RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      eqOnAnsAt (spec := SessGA ℓ) ansSess
        (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
              (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause
              (fun snap₂' => do
                let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
                pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
              (pure (zeroPrefixCtx, .aborted)) onHalt fuelR1 c qF1 snap₂))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
            ws₂.game ws₂.cCh ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁)
              (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail))
            qF1 snap₂)) := by
  have hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
    mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hNE := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  intro fuelR1
  induction fuelR1 with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF1 tR2 qP2 wP2 rem₁ c snap₂ hH hC hDecR1 hInvPre hHPre
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hNext⟩ := r1_query_step_next hp hH hC
        have hBufInfo := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
        rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        cases q with
        | inl pq =>
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false := by
              rw [hBufInfo]; rfl
            unfold flatCliStage1R1Run
            simp only [hp, hPre, hFit, hDec, ↓reduceIte, map_eq_bind_pure_comp, simulateQ_bind,
              simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp, runRAMStage1Loop_liftComp_bind,
              simulateQ_simMPrimAdv_liftComp_unif, bind_assoc]
            unfold eqOnAnsAt; simp only [simulateQ_bind, simulateQ_restrictAnsAt_liftComp_unif]
            refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
            have haS : a ∈ support ((primImpl MP.P +
                sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
              rwa [support_liftComp] at ha
            obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
              hNext a ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ pq a).2 (hMp pq a haS))
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte] at hHN
            simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
            have hIH := ih _ _ _ qF1 tR2 qP2 wP2 rem₁ _ snap₂ hHN hCN hDecR1 hInvPre hHPre
            unfold eqOnAnsAt at hIH
            simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hIH
        | inr g1q =>
            obtain ⟨hG1K, hG1Len, _, hBsEq⟩ := hBufInfo
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some true := by
              rw [hBsEq]; rfl
            change eqOnAnsAt (spec := SessGA ℓ) ansSess
              (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
                simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
                  (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
                    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause _ _ onHalt (f + 1) c qF1 snap₂))
              (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
                (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
                  ws₂.game ws₂.cCh ws₂.cAOut
                  ((OracleSpec.query (spec := unifSpec + G₁) (.inr g1q) : OracleComp (unifSpec + G₁) (G₁.Range g1q)) >>=
                    fun ans₁ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
                      (r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T₁ p₁ f c ptr len outR outLen g1q ans₁ >>= tail))
                  qF1 snap₂))
            cases qF1 with
            | zero =>
                unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_zero]
                simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hAOutDef, S.hWire2.hAOutEnc,
                  S.hWire2.hChDec, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
                rfl
            | succ qF1' =>
                obtain ⟨a₀, ha₀⟩ := S.hShortNEG1 g1q
                obtain ⟨_, _, _, _, hHN₀, _⟩ :=
                  hNext a₀ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q a₀).2 ha₀)
                have hB0 : (some true == some false) = false := rfl
                simp only [hHead, hB0, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN₀
                obtain ⟨_, _, _, _, qGH, _, _, hQGLe, hPostH⟩ := ramRunHaltsFlat_exists_halt hNE hHN₀
                have hQGLt : qG < qG_max := by have := hPostB _ _ _ _ _ _ hPostH; omega
                have hPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKindB hDecR1 hQGLt hG1K
                unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_succ]
                simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hGameEnc,
                  map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
                unfold eqOnAnsAt; simp only [simulateQ_bind]
                refine oracleComp_bind_congr_support _ _ _ fun ⟨outBits, snap₂'⟩ hres => ?_
                have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
                obtain ⟨_, _, _, _, _, _, _, _, hMatch⟩ :=
                  support_evalRAMPhase_of_haltsFlat (S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hPos hG1Len).1
                    (outBits, snap₂') hInS
                cases outBits with
                | nil =>
                    exact False.elim (hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len ([], snap₂') hres)
                | cons b rest =>
                    cases b with
                    | true =>
                        have _ : HPaused g1q (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) snap₂' :=
                          hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len (true :: rest, snap₂') hres
                        have hP := hPauseEq g1q rest snap₂' c f ptr len outR outLen
                          ((advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c.pc))
                        dsimp only
                        rw [← simulateQ_bind, ← map_eq_bind_pure_comp, hP, simulateQ_pure,
                          simulateQ_pure, simulateQ_pure, S.hWire2.hChDec]
                        simp only [simulateQ_bind]; rfl
                    | false =>
                        have hHStep : HPre qF1' (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) snap₂' :=
                          hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len (false :: rest, snap₂') hres
                        rcases hMatch with ⟨hRLen, hPairEnc, hInvNext⟩
                        have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q rest) :=
                          shortAnsAt_of_pair_encode_append hRLen hPairEnc
                        obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
                          hNext (ws₂.game.decR g1q rest)
                            ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q _).2 hShort1)
                        simp only [hHead, hB0, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
                        simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
                        have hIH := ih _ _ _ qF1' _ _ _ _ _ snap₂' hHN hCN
                          (remDecN_step hKindB hDecR1 hQGLt hG1K) hInvNext hHStep
                        unfold eqOnAnsAt at hIH
                        simpa only [r1PhaseQueryCont, hF1, hF2, and_self, hT1, ↓reduceIte,
                          map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hIH
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        rw [flatCliStage1R1Run_nonquery hp hNQ, r1PhaseContOfCfg_at_nonquery]
        exact ramStepWithin_nonquery_bind_congr (MPrimGA ℓ Pt + G₁) (MPrimGA ℓ Pt + SessGA ℓ)
          (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1)
          (fun X => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
            (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
              simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
          (fun Y => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
                ws₂.game ws₂.cCh ws₂.cAOut (simulateQ (simMPrimAdv ℓ Pt MP G₁) (Y >>= tail)) qF1 snap₂)))
          _ _ hp hNQ (hH.2.2.2.2.2 .fault)
          (fun n k₂ k₁ hk => by
            simp only [bind_assoc, simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
            simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
            exact bind_congr fun v => by simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hk v)
          (fun c' hInS => by
            have hHN := hH.2.2.2.2.2 (.next c') hInS; simp only [hp] at hHN
            have hHN' : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
                post₁ f qP qG wP c' := by
              cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => exact hHN
            exact ih qP qG wP qF1 tR2 qP2 wP2 rem₁ c' snap₂ hHN' (hC.2 (.next c') hInS) hDecR1 hInvPre hHPre)
          (fun out c' hInS => by
            simp only [pure_bind]
            exact hHaltEq out c' qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂
              (hH.2.2.2.2.2 (.halt out c') hInS).2.2.2.2 hDecR1 hInvPre hHPre)

private theorem flatCliStage1FinRun_honest_eq
    {fuelA_r tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    {b₁ : Bool} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hIR1 : InvR1 fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 snap₂) (hHPre : HPre qF1 rem₁ snap₂) :
    eqOnAnsAt (spec := SessGA ℓ) ansSess
      (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
        simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
          ws₂.game ws₂.cCh ws₂.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP G₁) do
            let (outFin, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none
              R₁.finishP R₁.tFin snap₁ (ws₁.cAOut.encode b₁)
            pure (ws₁.cOut.decodeOut outFin))
          qF1 snap₂)) := by
  obtain ⟨⟨c₀, hLoad, hRun⟩, hCan⟩ := S.hR1Fin fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  unfold flatCliStage1FinRun; rw [hLoad, S.hWire1.hAOutEnc b₁]
  have hEval : evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.finishP R₁.tFin snap₁ [b₁] =
      r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w R₁.tFin R₁.finishP R₁.tFin c₀ := by
    unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad]; rfl
  rw [hEval]
  refine flatCliStage1R1Run_honest_eq MP hPtLe hP hSpqr S hPreNoAb R₁.finishP R₁.tFin qG_fin g1KindFin
    rem₁ _ (fun _ _ _ _ _ _ h => h.2.2.2.1)
    (S.hR1FinKindBound fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _ _
    (fun p => pure (ws₁.cOut.decodeOut p.1))
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
    (fun out c' _ _ _ qF1' _ _ _ _ snap₂' _ _ _ _ => by
      unfold eqOnAnsAt
      simp only [simulateQ_pure, runRAMStage1Loop, OracleComp.construct_pure,
        S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hChDec,
        map_eq_bind_pure_comp, simulateQ_bind, bind_assoc, pure_bind]; rfl)
    R₁.tFin 0 0 0 qF1 tR2 qP2 wP2 rem₁ c₀ snap₂ hRun (hCan c₀ hLoad) (RemDecN.zero rem₁) hIP hHPre

private theorem flatCliStage1AdvLoop_honest_eq :
    ∀ (fuelA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 : ℕ)
      (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ)
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      eqOnAnsAt (spec := SessGA ℓ) ansSess
        (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (flatCliStage1AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR R₂
              (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
              fuelA c_A qFA snap₁ qF1 snap₂))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
            ws₂.game ws₂.cCh ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁)
              (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
                (advContOfCfg (G := G₀) w T_A p_A dOut fuelA c_A) qFA snap₁))
            qF1 snap₂)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  intro fuelA
  induction fuelA with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂ hHA hCA hKA hIR1 hIP hHPre
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, g0q, hDec, hEncLen, hNextA⟩ := adv_query_step_next hw0 hp hHA hCA S.hLawG0
        obtain ⟨hPos0, hKindNext⟩ := ramKindBudgetAt_step_query hKA hp hPre hFit hDec
        rw [advContOfCfg_at_query hp hPre hFit hDec]
        cases qFA with
        | zero =>
            unfold flatCliStage1AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_zero]
            simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire1.hAOutDef]
            exact flatCliStage1FinRun_honest_eq MP hPtLe hP hSpqr S hPreNoAb hIR1 hIP hHPre
        | succ qFA' =>
            obtain ⟨⟨c_R1_0, hLoad1, hHR1⟩, hCan1⟩ :=
              S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen
            unfold flatCliStage1AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_succ]
            simp only [hp, hPre, hFit, hDec, hLoad1, ↓reduceIte, S.hWire1.hGameEnc, bind_assoc]
            have hEval : evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) snap₁ (BitCodec.encode g0q) =
                r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₁.handleP
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c_R1_0 := by
              unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad1]; rfl
            rw [hEval]
            refine flatCliStage1R1Run_honest_eq MP hPtLe hP hSpqr S hPreNoAb R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) (qG_step g0q) (g1KindStep g0q)
              rem₁ _ (fun _ _ _ _ _ _ h => h.2.2.2.1)
              (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen) _ _
              (fun p => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
                (advQueryCont w T_A p_A dOut f c_A ptr len outR outLen g0q (ws₁.game.decR g0q p.1))
                qFA' p.2)
              (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
              (fun outR1 c_R1' _ _ _ qF1' rem₁' tR2' qP2' wP2' snap₂' hPost1 hDec' hIP' hHPre' => by
                obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPost1
                have hShort0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen hPairEnc
                obtain ⟨hF1, hF2, hTA', _, hHANext, hCANext⟩ := hNextA _ hShort0
                dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hTA', ↓reduceIte]
                exact ih qFA' _ _ _ _ qF1' tR2' qP2' wP2' _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩
                  snap₂' hHANext hCANext (hKindNext _ hShort0 hF1 hF2 hTA') (hIR1Next rem₁' hDec') hIP' hHPre')
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF1 tR2 qP2 wP2 rem₁
              c_R1_0 snap₂ hHR1 (hCan1 c_R1_0 hLoad1) (RemDecN.zero rem₁) hIP hHPre
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        rw [flatCliStage1AdvLoop_nonquery hp hNQ, advContOfCfg_at_nonquery]
        exact ramStepWithin_nonquery_bind_congr G₀ (MPrimGA ℓ Pt + SessGA ℓ)
          (ans₁ := ans_A)
          (fun X => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
            (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
              simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
          (fun Y => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game) R₂.chDoneP R₂.tCD
                ws₂.game ws₂.cCh ws₂.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G₁) (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ Y qFA snap₁))
                qF1 snap₂)))
          _ _ hp hNQ (hHA.2.2.2.2.2 .fault)
          (fun n k₂ k₁ hk => by
            unfold r1TailFromLoop
            simp only [bind_assoc, runRAMHandleLoop_rand, simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
            simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
            exact bind_congr fun v => by
              simpa only [r1TailFromLoop, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
          (fun c_A' hInG => ih qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂
            (hHA.2.2.2.2.2 (.next c_A') hInG) (hCA.2 (.next c_A') hInG)
            (ramKindBudgetAt_step_nonquery hKA hNoQ hInG) hIR1 hIP hHPre)
          (fun outBits _ hInG => by
            obtain ⟨y, _, hDecY⟩ := (hHA.2.2.2.2.2 (.halt outBits _) hInG).2.2.2.2
            have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
            dsimp only; rw [hDecY, hDecEq]; unfold r1TailFromLoop
            simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
            exact flatCliStage1FinRun_honest_eq MP hPtLe hP hSpqr S hPreNoAb hIR1 hIP hHPre)

private theorem flatCli_honest_stage1_eq_pre
    (hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.initP R₂.tInit
            (RAMSnapshot.empty R₂.r) []))),
      HPre qFuel₁ counts1 p.2) :
    eqOnAnsAt (spec := SessGA ℓ) ansSess
      (Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
        simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R₂.eval1Kernel w RAMMacros.none ws₂
          (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
            (R₁.evalKernel w RAMMacros.none ws₁
              (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
          () qFuel₁)) := by
  unfold flatCliStage1Raw MainSecurity.TwoStageRAMTransducer.eval1Kernel eqOnAnsAt
  simp only [S.hWire2.hIn1Enc, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
  refine oracleComp_bind_congr_support _ _ _ fun ⟨_, snap₂_0⟩ hres => ?_
  have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
  obtain ⟨_, _, _, _, _, _, _, _, hInv0⟩ := support_evalRAMPhase_of_haltsFlat S.hR2Init.1 (_, snap₂_0) hInS
  obtain ⟨c_R1_0, hLoad1, hHR1⟩ := S.hR1Init.1
  obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
  rw [hLoad1]; simp only [hLA]
  unfold MainSecurity.OracleRAMTransducer.evalKernel; simp only [S.hWire1.hInEnc]
  have hEval1 : evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.initP R₁.tInit
      (RAMSnapshot.empty R₁.r) [] =
      r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w R₁.tInit R₁.initP R₁.tInit c_R1_0 := by
    unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad1]; rfl
  rw [hEval1]
  have hIH := flatCliStage1R1Run_honest_eq MP hPtLe hP hSpqr S hPreNoAb R₁.initP R₁.tInit qG_init
    g1KindInit counts1 _ (fun _ _ _ _ _ _ h => h.2.2.2.1) S.hR1InitKindBound
    (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
      pure (decodeOrDefault dfltCtx chBits,
        .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
    (fun _ c_R1' qFuel₁' snap₂' =>
      flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
        ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
        T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
    (fun p => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
      (evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) qFuelA p.2)
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
    (fun _ c_R1' _ _ _ qF1' rem₁' tR2' qP2' wP2' snap₂' hPost0 hDec' hIP' hHPre' => by
      rw [← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
      exact flatCliStage1AdvLoop_honest_eq MP hPtLe hP hSpqr S hPreNoAb T_A qFuelA _ _ _ _ qF1'
        tR2' qP2' wP2' counts0 rem₁' c_A0 ⟨c_R1'.data, c_R1'.touched⟩ snap₂'
        hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) (hPost0.2.2.2.2.2 rem₁' hDec') hIP' hHPre')
    R₁.tInit 0 0 0 qFuel₁ _ _ _ counts1 c_R1_0 snap₂_0
    hHR1 (S.hR1Init.2 c_R1_0 hLoad1) (RemDecN.zero counts1) hInv0 (hInitH (_, snap₂_0) hres)
  unfold eqOnAnsAt r1TailFromLoop at hIH
  simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hIH

private theorem flatCliStage1R1Run_support_inv
    (p₁ : RAMProgram R₁.r) (T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ) (g1KindOK : Fin K₁ → Prop)
    (rem₁_0 : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKindB : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (hPauseOK : ∀ g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1
      qP_u qG_u wP_u tR2' qP2' wP2' rem₁',
      c.time ≤ tR1_0 → qP_u ≤ qP1_0 → qG_u + 1 ≤ qG1_0 → wP_u ≤ wP1_0 →
      qP2' ≤ Q_P2_tot → InvPaused g1q rem₁' tR2' qP2' wP2' snap₂' → HPaused g1q rem₁' snap₂' →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁' post₁ →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (onPause g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1))),
        FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o)
    (hHaltOK : ∀ out c' qP qG wP qF1' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      qP2' ≤ Q_P2_tot → InvPre qF1' rem₁' tR2' qP2' wP2' snap₂' → HPre qF1' rem₁' snap₂' →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (onHalt out c' qF1' snap₂'))),
        FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o) :
    ∀ (fuelR1 qP qG wP qF1 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (c : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuelR1 qP qG wP c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c →
      RemDecN g1KindOK qG rem₁_0 rem₁ → qP2 ≤ Q_P2_tot →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause
            (fun snap₂' => do
              let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
                w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
              pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
            (pure (zeroPrefixCtx, .aborted)) onHalt fuelR1 c qF1 snap₂))),
        FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o := by
  have hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
    mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hNE := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  intro fuelR1
  induction fuelR1 with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF1 tR2 qP2 wP2 rem₁ c snap₂ hH hC hDecR1 hqP2 hInvPre hHPre o ho
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hNext⟩ := r1_query_step_next hp hH hC
        have hBufInfo := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
        unfold flatCliStage1R1Run at ho; simp only [hp, hPre, hFit, hDec, ↓reduceIte] at ho
        cases q with
        | inl pq =>
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false := by
              rw [hBufInfo]; rfl
            simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp,
              simulateQ_restrictAnsAt_liftComp_unif] at ho
            rcases (mem_support_bind_iff _ _ _).1 ho with ⟨a, ha, ho'⟩
            have haS : a ∈ support ((primImpl MP.P +
                sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
              rwa [support_liftComp] at ha
            obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
              hNext a ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ pq a).2 (hMp pq a haS))
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte] at hHN
            simp only [hF1, hF2, and_self, hT1, ↓reduceIte] at ho'
            exact ih _ _ _ qF1 tR2 qP2 wP2 rem₁ _ snap₂ hHN hCN hDecR1 hqP2 hInvPre hHPre o ho'
        | inr g1q =>
            obtain ⟨hG1K, hG1Len, _, hBsEq⟩ := hBufInfo
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some true := by
              rw [hBsEq]; rfl
            cases qF1 with
            | zero =>
                simp only [simulateQ_bind] at ho
                rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨chBits, snap₂''⟩, hres, ho'⟩
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
                have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
                obtain ⟨tU, qP', _, wP', _, _, hqP', _, _, hDone⟩ :=
                  support_evalRAMPhase_of_haltsFlat (S.hR2CD 0 rem₁ tR2 qP2 wP2 snap₂ false hInvPre).1
                    (chBits, snap₂'') hInS
                exact ⟨tR2 - tU, qP2 - qP', wP2 - wP', by omega, hDone⟩
            | succ qF1' =>
                obtain ⟨a₀, ha₀⟩ := S.hShortNEG1 g1q
                obtain ⟨_, _, _, _, hHN₀, _⟩ :=
                  hNext a₀ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q a₀).2 ha₀)
                have hB : (some true == some false) = false := rfl
                simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN₀
                obtain ⟨htLe, hqPLe, hqGLe, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE
                  (fun _ _ _ _ _ _ h => ⟨(hPostB _ _ _ _ _ _ h).1, (hPostB _ _ _ _ _ _ h).2.1,
                    (hPostB _ _ _ _ _ _ h).2.2.1, (hPostB _ _ _ _ _ _ h).2.2.2.2⟩) hHN₀
                obtain ⟨_, _, hqGMaxLe, _⟩ := ramRunHaltsFlat_counters_le hNE
                  (fun _ _ _ _ _ _ h => ⟨(hPostB _ _ _ _ _ _ h).1, (hPostB _ _ _ _ _ _ h).2.1,
                    (hPostB _ _ _ _ _ _ h).2.2.2.1, (hPostB _ _ _ _ _ _ h).2.2.2.2⟩) hHN₀
                dsimp only at htLe
                have hQGLt : qG < qG_max := by omega
                have hPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKindB hDecR1 hQGLt hG1K
                simp only [simulateQ_bind] at ho
                rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨outBits, snap₂'⟩, hres, ho'⟩
                have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
                obtain ⟨tU, qP', _, wP', _, _, hqP', _, hMatch⟩ :=
                  support_evalRAMPhase_of_haltsFlat (S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hPos hG1Len).1
                    (outBits, snap₂') hInS
                cases outBits with
                | nil =>
                    exact False.elim (hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len ([], snap₂') hres)
                | cons b rest =>
                    cases b with
                    | true =>
                        have hHStep : HPaused g1q (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) snap₂' :=
                          hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len (true :: rest, snap₂') hres
                        rcases hMatch with ⟨_, _, hInvP⟩
                        have hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1
                            n_1 kindOf1 g1KindOK qG_max g1q c f ptr len outR outLen qP qG wP
                            rem₁_0 (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) post₁ :=
                          ⟨hKindB, remDecN_step hKindB hDecR1 hQGLt hG1K, fun ans₁ hSh => by
                            obtain ⟨hF1, hF2, hT1, hIco, hHN, hCN⟩ :=
                              hNext ans₁ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q ans₁).2 hSh)
                            simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
                            exact ⟨hF1, hF2, hT1, hIco, hHN, hCN⟩⟩
                        exact hPauseOK g1q rest snap₂' c f ptr len outR outLen
                          ((advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c.pc))
                          qP qG wP (tR2 - tU) (qP2 - qP') (wP2 - wP') _
                          (by omega) (by omega) (by omega) (by omega) (by omega) hInvP hHStep hPausedR1 o ho'
                    | false =>
                        have hHStep : HPre qF1' (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) snap₂' :=
                          hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPre hHPre hPos hG1Len (false :: rest, snap₂') hres
                        rcases hMatch with ⟨hRLen, hPairEnc, hInvNext⟩
                        have hShort1 := shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRLen hPairEnc
                        obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
                          hNext _ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q _).2 hShort1)
                        simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
                        simp only [hF1, hF2, and_self, hT1, ↓reduceIte] at ho'
                        exact ih _ _ _ qF1' (tR2 - tU) (qP2 - qP') (wP2 - wP') _ _ snap₂'
                          hHN hCN (remDecN_step hKindB hDecR1 hQGLt hG1K) (by omega) hInvNext hHStep o ho'
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        have hNoQ : ∀ ptr len outR outLen, p₁[c.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        rw [flatCliStage1R1Run_nonquery hp hNQ, simulateQ_bind, simulateQ_bind] at ho
        obtain ⟨st, hst, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
        have hInS : st ∈ supportAnsAt (spec := MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
            (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c) := by
          rw [← supportAnsAt_ramStepWithin_nonquery_eq (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + G₁) _ _ hNoQ]
          exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
        have hHN := hH.2.2.2.2.2 st hInS
        cases st with
        | fault => exact False.elim hHN
        | next c' =>
            simp only [hp] at hHN
            have hHN' : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
                post₁ f qP qG wP c' := by
              cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => exact hHN
            exact ih qP qG wP qF1 tR2 qP2 wP2 rem₁ c' snap₂ hHN' (hC.2 (.next c') hInS) hDecR1 hqP2 hInvPre hHPre o ho'
        | halt out c' =>
            exact hHaltOK out c' qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂ hHN.2.2.2.2 hDecR1 hqP2 hInvPre hHPre o ho'

private theorem flatCliStage1FinRun_support_inv
    {fuelA_r tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    {b₁ : Bool} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hqP1 : qP1 ≤ Q_P1_tot) (hIR1 : InvR1 fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hqP2 : qP2 ≤ Q_P2_tot) (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 snap₂) (hHPre : HPre qF1 rem₁ snap₂)
    {o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r}
    (ho : o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂)))) :
    FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o := by
  obtain ⟨⟨c₀, hLoad, hRun⟩, hCan⟩ := S.hR1Fin fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  unfold flatCliStage1FinRun at ho; rw [hLoad] at ho
  refine flatCliStage1R1Run_support_inv MP hPtLe hP hSpqr S hPreNoAb R₁.finishP R₁.tFin
    tR1 qP1 qG1 wP1 qG_fin g1KindFin rem₁ _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hR1FinKindBound fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _ _ ?_ ?_
    R₁.tFin 0 0 0 qF1 tR2 qP2 wP2 rem₁ c₀ snap₂ hRun (hCan c₀ hLoad) (RemDecN.zero rem₁)
    hqP2 hIP hHPre o ho
  · intro g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1 qP_u qG_u wP_u tR2' qP2' wP2' rem₁'
      hCT hqPu hqGu hwPu hqP2' hInvP hHP hPR1 o' ho'
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
    exact ⟨rem₁', tR1 - c.time, qP1 - qP_u, qG1 - (qG_u + 1), wP1 - wP_u, tR2', qP2', wP2',
      ⟨by omega, hqP2', hInvP, tR1, qP1, qG1, wP1, qP_u, qG_u, wP_u, rem₁,
        hCT, rfl, by omega, hqP1, by omega, by omega, hPR1⟩, hHP⟩
  · intro out c' _ _ _ qF1' rem₁' tR2' qP2' wP2' snap₂' _ _ hqP2' hIP' _ o' ho'
    simp only [simulateQ_bind] at ho'
    rcases (mem_support_bind_iff _ _ _).1 ho' with ⟨⟨chBits, snap₂''⟩, hres, ho''⟩
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
    have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
    obtain ⟨tU, qP', _, wP', _, _, hqP', _, _, hDone⟩ :=
      support_evalRAMPhase_of_haltsFlat
        (S.hR2CD qF1' rem₁' tR2' qP2' wP2' snap₂' (decodeOrDefault false out) hIP').1
        (chBits, snap₂'') hInS
    exact ⟨tR2' - tU, qP2' - qP', wP2' - wP', by omega, hDone⟩

end Stage1

/-- Stage-1 `stageOneAsProbComp` correspondence requiring only `initP` / `handlePreP` honest no-abort. -/
theorem flatCli_honest_stage1_probComp_eq_pre
    (hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.initP R₂.tInit
            (RAMSnapshot.empty R₂.r) []))),
      HPre qFuel₁ counts1 p.2)
    (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
      InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
      0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game gq) snap (BitCodec.encode gq)))),
        match p.1 with
        | [] => False
        | true :: _ => HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2
        | false :: _ => HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2) :
    Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) <$>
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)) =
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (R₂.eval1Kernel w RAMMacros.none ws₂
        (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
          (R₁.evalKernel w RAMMacros.none ws₁
            (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
        () qFuel₁)) := by
  exact stageOneAsProbComp_map_eq_of_eqOnAnsAt MP hPtLe hP hSpqr
    (dfltCtx, .done false (RAMSnapshot.empty R₂.r)) _ _ _
    (flatCliStage1Raw_zero_inr S)
    (flatCli_honest_stage1_eq_pre MP hPtLe hP hSpqr S (HPaused := HPaused)
      (fun fuel rem tRem qPRem wPRem snap gq h1 h2 h3 h4 p hp => by
        have h := hPreNoAb fuel rem tRem qPRem wPRem snap gq h1 h2 h3 h4 p hp
        rcases p with ⟨⟨⟩ | ⟨⟨⟩, _⟩, _⟩ <;> exact h)
      hInitH)

set_option maxHeartbeats 800000 in
/-- Every context `o` in the honest Stage-1 support satisfies `FlatCliStage2ValidH` (and is never
`.aborted`), requiring only `initP` / `handlePreP` honest no-abort. -/
theorem flatCli_honest_stage1_support_inv_pre
    (hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.initP R₂.tInit
            (RAMSnapshot.empty R₂.r) []))),
      HPre qFuel₁ counts1 p.2)
    (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
      InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
      0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game gq) snap (BitCodec.encode gq)))),
        match p.1 with
        | [] => False
        | true :: _ => HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2
        | false :: _ => HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (ho : o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)))) :
    FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPreNoAb' : ∀ fuel rem tRem qPRem wPRem snap gq,
      InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
      0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game gq) snap (BitCodec.encode gq)))),
        List.casesOn p.1 False (fun b _ => Bool.casesOn b
          (HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)
          (HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)) :=
    fun fuel rem tRem qPRem wPRem snap gq h1 h2 h3 h4 p hp => by
      have h := hPreNoAb fuel rem tRem qPRem wPRem snap gq h1 h2 h3 h4 p hp
      rcases p with ⟨⟨⟩ | ⟨⟨⟩, _⟩, _⟩ <;> exact h
  have hLoop : ∀ (fuelA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 : ℕ)
      (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ)
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      qP1 ≤ Q_P1_tot → InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      ∀ o' ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage1AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
            fuelA c_A qFA snap₁ qF1 snap₂))),
        FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o' := by
    intro fuelA
    induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
    | succ f ih =>
        intro qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂
          hHA hCA hKA hqP1 hIR1 hqP2 hIP hHPre o' ho'
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
        by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
        · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
          obtain ⟨hPre, hFit, g0q, hDec, hEncLen, hNextA⟩ := adv_query_step_next hw0 hp hHA hCA S.hLawG0
          obtain ⟨hPos0, hKindNext⟩ := ramKindBudgetAt_step_query hKA hp hPre hFit hDec
          unfold flatCliStage1AdvLoop at ho'; simp only [hp, hPre, hFit, hDec, ↓reduceIte] at ho'
          cases qFA with
          | zero => exact flatCliStage1FinRun_support_inv MP hPtLe hP hSpqr S hPreNoAb' hqP1 hIR1 hqP2 hIP hHPre ho'
          | succ qFA' =>
              obtain ⟨⟨c_R1_0, hLoad1, hHR1⟩, hCan1⟩ :=
                S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen
              rw [hLoad1] at ho'
              refine flatCliStage1R1Run_support_inv MP hPtLe hP hSpqr S hPreNoAb' R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) tR1 qP1 qG1 wP1 (qG_step g0q)
                (g1KindStep g0q) rem₁ _
                (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
                (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen)
                _ _ ?_ ?_ (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF1 tR2 qP2 wP2 rem₁
                c_R1_0 snap₂ hHR1 (hCan1 c_R1_0 hLoad1) (RemDecN.zero rem₁) hqP2 hIP hHPre o' ho'
              · intro g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1 qP_u qG_u wP_u
                  tR2' qP2' wP2' rem₁' hCT hqPu hqGu hwPu hqP2' hInvP hHP hPR1 o'' ho''
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
                have hAdvOK : FlatModelPausedAdvOK G₀ w T_A Q_A Sp_A n_A ans_A p_A kindOf0
                    g0q c_A f ptr len outR outLen (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) :=
                  fun ans hSh => by
                    obtain ⟨hF1, hF2, hTA', hIco, hHN, hCN⟩ := hNextA ans hSh
                    exact ⟨hF1, hF2, hTA', hIco, hHN, hCN, hKindNext ans hSh hF1 hF2 hTA'⟩
                exact ⟨Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1), rem₁',
                  tR1 - c.time, qP1 - qP_u, qG1 - (qG_u + 1), wP1 - wP_u, tR2', qP2', wP2',
                  ⟨by omega, hqP2', hInvP, hAdvOK, tR1, qP1, qG1, wP1, qP_u, qG_u, wP_u, rem₁,
                    hCT, rfl, by omega, hqP1, by omega, by omega, hPR1⟩, hHP⟩
              · intro outR1 c_R1' qP_u qG_u wP_u qF1' rem₁' tR2' qP2' wP2' snap₂' hPost1 hDec' hqP2' hIP' hHPre' o'' ho''
                obtain ⟨_, hqP_u, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPost1
                have hShort0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen hPairEnc
                obtain ⟨hF1, hF2, hTA', _, hHANext, hCANext⟩ := hNextA _ hShort0
                simp only [hF1, hF2, and_self, hTA', ↓reduceIte] at ho''
                exact ih qFA' (tR1 - c_R1'.time) (qP1 - qP_u) (qG1 - qG_u) (wP1 - wP_u)
                  qF1' tR2' qP2' wP2' _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩ snap₂'
                  hHANext hCANext (hKindNext _ hShort0 hF1 hF2 hTA') (by omega)
                  (hIR1Next rem₁' hDec') hqP2' hIP' hHPre' o'' ho''
        · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
            fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
          have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
            fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
          rw [flatCliStage1AdvLoop_nonquery hp hNQ, simulateQ_bind, simulateQ_bind] at ho'
          obtain ⟨st, hst, ho''⟩ := (mem_support_bind_iff _ _ _).1 ho'
          have hInG : st ∈ supportAnsAt (spec := G₀) ans_A
              (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) := by
            rw [← supportAnsAt_ramStepWithin_nonquery_eq (MPrimGA ℓ Pt + SessGA ℓ) G₀ _ _ hNoQ]
            exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
          have hHN := hHA.2.2.2.2.2 st hInG
          cases st with
          | fault => exact False.elim hHN
          | next c_A' =>
              exact ih qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂
                hHN (hCA.2 (.next c_A') hInG) (ramKindBudgetAt_step_nonquery hKA hNoQ hInG)
                hqP1 hIR1 hqP2 hIP hHPre o' ho''
          | halt _ _ =>
              exact flatCliStage1FinRun_support_inv MP hPtLe hP hSpqr S hPreNoAb' hqP1 hIR1 hqP2 hIP hHPre ho''
  unfold flatCliStage1Raw at ho; simp only [simulateQ_bind] at ho
  rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨_, snap₂_0⟩, hres, ho'⟩
  have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
  obtain ⟨tU2, qP2, _, wP2, _, _, hqP2, _, hInv0⟩ := support_evalRAMPhase_of_haltsFlat S.hR2Init.1 (_, snap₂_0) hInS
  obtain ⟨c_R1_0, hLoad1, hHR1⟩ := S.hR1Init.1
  rw [hLoad1] at ho'
  refine flatCliStage1R1Run_support_inv MP hPtLe hP hSpqr S hPreNoAb' R₁.initP R₁.tInit
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot qG_init g1KindInit counts1 _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    S.hR1InitKindBound _ _ ?_ ?_ R₁.tInit 0 0 0 qFuel₁ (T_R2_tot - tU2) (Q_P2_tot - qP2)
    (W_P2_tot - wP2) counts1 c_R1_0 snap₂_0 hHR1 (S.hR1Init.2 c_R1_0 hLoad1) (RemDecN.zero counts1)
    (by omega) hInv0 (hInitH (_, snap₂_0) hres) o ho'
  · intro g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1 qP_u qG_u wP_u tR2' qP2' wP2' rem₁'
      hCT hqPu hqGu hwPu hqP2' hInvP hHP hPR1 o'' ho''
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
    exact ⟨rem₁', T_R1_tot - c.time, Q_P1_tot - qP_u, Q_G1_tot - (qG_u + 1), W_P1_tot - wP_u,
      tR2', qP2', wP2', ⟨hCT, by omega, by omega, by omega, hqP2', rfl, hInvP,
        qP_u, qG_u, wP_u, by omega, by omega, by omega, hPR1⟩, hHP⟩
  · intro _ c_R1' qP_u qG_u wP_u qF1' rem₁' tR2' qP2' wP2' snap₂' hPost0 hDec' hqP2' hIP' hHPre' o'' ho''
    obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts; rw [hLA] at ho''
    exact hLoop T_A qFuelA (T_R1_tot - c_R1'.time) (Q_P1_tot - qP_u) (Q_G1_tot - qG_u)
      (W_P1_tot - wP_u) qF1' tR2' qP2' wP2' counts0 rem₁' c_A0 ⟨c_R1'.data, c_R1'.touched⟩ snap₂'
      hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) (by omega) (hPost0.2.2.2.2.2 rem₁' hDec')
      hqP2' hIP' hHPre' o'' ho''

/-! ### Stage-2 Honest-Semantics Bridge -/

section Stage2

variable {HPost : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
  (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
  (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂ ansSess ansPred
    InvPre InvPaused InvPost HPre HPaused HPost)

include ansPred hPredShort hNoAb

private theorem flatCliStage2R1Run_honest_eq
    (p₁ : RAMProgram R₁.r) (T₁ qG_max : ℕ) (g1KindOK : Fin K₁ → Prop) (rem₁_0 : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP → qG ≤ qG_max)
    (hKindB : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool)
    (hHaltEq : ∀ out c' qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' → HPost qF2' rem₁' snap₂' →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (onHalt out c' qF2' snap₂'))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
          let (b₂, snap₂'') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁) (tail (out, ⟨c'.data, c'.touched⟩))) qF2' snap₂'
          let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.finishP R₂.tFin snap₂'' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
          pure (ws₂.cOut.decodeOut outF))) :
    ∀ (fuelR1 qP qG wP qF2 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (c : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuelR1 qP qG wP c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c →
      RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ → HPost qF2 rem₁ snap₂ →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuelR1 c qF2 snap₂))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
          let (b₂, snap₂') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁)
              (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail))
            qF2 snap₂
          let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.finishP R₂.tFin snap₂' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
          pure (ws₂.cOut.decodeOut outF)) := by
  have hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
    mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hNE := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  intro fuelR1
  induction fuelR1 with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF2 tR2 qP2 wP2 rem₁ c snap₂ hH hC hDecR1 hInvPost hHPost
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hNext⟩ := r1_query_step_next hp hH hC
        have hBufInfo := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
        rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simMPrimAdv_inr_bind]
        cases q with
        | inl pq =>
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false := by
              rw [hBufInfo]; rfl
            unfold flatCliStage2R1Run
            simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind,
              simMPrimAdv_liftM_inl, simMPrimAdv_inl_eq_liftComp, runRAMHandleLoop_liftComp_bind,
              simulateQ_simMPrimAdv_liftComp_unif, bind_assoc]
            unfold eqOnAnsPred; simp only [simulateQ_bind, simulateQ_restrictAnsPred_liftComp_unif]
            refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
            have haS : a ∈ support ((primImpl MP.P +
                sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
              rwa [support_liftComp] at ha
            obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
              hNext a ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ pq a).2 (hMp pq a haS))
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte] at hHN
            simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
            have hIH := ih _ _ _ qF2 tR2 qP2 wP2 rem₁ _ snap₂ hHN hCN hDecR1 hInvPost hHPost
            unfold eqOnAnsPred at hIH
            simpa only [simulateQ_bind, bind_assoc] using hIH
        | inr g1q =>
            obtain ⟨hG1K, hG1Len, _, hBsEq⟩ := hBufInfo
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some true := by
              rw [hBsEq]; rfl
            have hSimG1 : simMPrimAdv ℓ Pt MP G₁ (.inr (.inr g1q)) =
                liftM (OracleSpec.query (spec := unifSpec + G₁) (.inr g1q)) := rfl
            rw [hSimG1]
            cases qF2 with
            | zero =>
                unfold flatCliStage2R1Run flatCliStage2R2Fin; rw [runRAMHandleLoop_query_zero]
                simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire2.hAOutDef,
                  S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec, List.cons_append, List.nil_append]
                rfl
            | succ qF2' =>
                obtain ⟨a₀, ha₀⟩ := S.hShortNEG1 g1q
                obtain ⟨_, _, _, _, hHN₀, _⟩ :=
                  hNext a₀ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q a₀).2 ha₀)
                have hB0 : (some true == some false) = false := rfl
                simp only [hHead, hB0, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN₀
                obtain ⟨_, _, _, _, qGH, _, _, hQGLe, hPostH⟩ := ramRunHaltsFlat_exists_halt hNE hHN₀
                have hQGLt : qG < qG_max := by have := hPostB _ _ _ _ _ _ hPostH; omega
                have hPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKindB hDecR1 hQGLt hG1K
                unfold flatCliStage2R1Run; rw [runRAMHandleLoop_query_succ]
                simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hGameEnc, bind_assoc, simulateQ_bind]
                unfold eqOnAnsPred; simp only [simulateQ_bind]
                refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, snap₂'⟩ hres => ?_
                obtain ⟨hNEResp, hHPostNext⟩ := hNoAb.hPostNoAbort qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPost hHPost hPos hG1Len _ hres
                have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres
                obtain ⟨_, _, _, _, _, _, _, hMatch⟩ :=
                  support_evalRAMPhase_of_haltsFlat (S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hInvPost hPos hG1Len).1
                    (respBits, snap₂') hInS
                cases respBits with
                | nil => exact absurd rfl hNEResp
                | cons b0 tl =>
                    rcases hMatch with hNil | ⟨hRLen, hPairEnc, hInvNext⟩
                    · cases hNil
                    · have hShort1 := shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRLen hPairEnc
                      obtain ⟨hF1, hF2, hT1, _, hHN, hCN⟩ :=
                        hNext _ ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) _ _ g1q _).2 hShort1)
                      simp only [hHead, hB0, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
                      simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
                      have hIH := ih _ _ _ qF2' _ _ _ _ _ snap₂' hHN hCN
                        (remDecN_step hKindB hDecR1 hQGLt hG1K) hInvNext hHPostNext
                      unfold eqOnAnsPred at hIH
                      simpa only [simulateQ_bind, bind_assoc] using hIH
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        rw [flatCliStage2R1Run_nonquery hp hNQ, r1PhaseContOfCfg_at_nonquery]
        exact ramStepWithin_nonquery_bind_congr (MPrimGA ℓ Pt + G₁) (MPrimGA ℓ Pt + SessGA ℓ)
          (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1)
          (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
          (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
              let (b₂, snap₂') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G₁) (Y >>= tail)) qF2 snap₂
              let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.finishP R₂.tFin snap₂' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
              pure (ws₂.cOut.decodeOut outF)))
          _ _ hp hNQ (hH.2.2.2.2.2 .fault)
          (fun n k₂ k₁ hk => by
            simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query]
            exact bind_congr fun v => by simpa only [simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
          (fun c' hInS => by
            have hHN := hH.2.2.2.2.2 (.next c') hInS; simp only [hp] at hHN
            have hHN' : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
                post₁ f qP qG wP c' := by
              cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => exact hHN
            exact ih qP qG wP qF2 tR2 qP2 wP2 rem₁ c' snap₂ hHN' (hC.2 (.next c') hInS) hDecR1 hInvPost hHPost)
          (fun out c' hInS => by
            simp only [pure_bind]
            exact hHaltEq out c' qP qG wP qF2 rem₁ tR2 qP2 wP2 snap₂
              (hH.2.2.2.2.2 (.halt out c') hInS).2.2.2.2 hDecR1 hInvPost hHPost)

private theorem flatCliStage2FinRun_honest_eq
    {fuelA_r tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    {b₁ : Bool} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hIR1 : InvR1 fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hIP : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) (hHPost : HPost qF2 rem₁ snap₂) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂
          (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip b₁ snap₁ qF2 snap₂))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
        let (b₂, snap₂') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP G₁) do
            let (outFin, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none
              R₁.finishP R₁.tFin snap₁ (ws₁.cAOut.encode b₁)
            pure (ws₁.cOut.decodeOut outFin))
          qF2 snap₂
        let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.finishP R₂.tFin snap₂' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
        pure (ws₂.cOut.decodeOut outF)) := by
  obtain ⟨⟨c₀, hLoad, hRun⟩, hCan⟩ := S.hR1Fin fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  unfold flatCliStage2FinRun; rw [hLoad, S.hWire1.hAOutEnc b₁]
  have hEval : evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.finishP R₁.tFin snap₁ [b₁] =
      r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w R₁.tFin R₁.finishP R₁.tFin c₀ := by
    unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad]; rfl
  rw [hEval]
  refine flatCliStage2R1Run_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb R₁.finishP R₁.tFin qG_fin g1KindFin
    rem₁ _ (fun _ _ _ _ _ _ h => h.2.2.2.1)
    (S.hR1FinKindBound fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _
    (fun p => pure (ws₁.cOut.decodeOut p.1))
    (fun out c' _ _ _ qF2' _ _ _ _ snap₂' _ _ _ _ => by
      unfold flatCliStage2R2Fin eqOnAnsPred
      simp only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
        S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
        List.cons_append, List.nil_append])
    R₁.tFin 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀ snap₂ hRun (hCan c₀ hLoad) (RemDecN.zero rem₁) hIP hHPost

set_option maxHeartbeats 800000 in
private theorem flatCliStage2AdvLoop_honest_eq :
    ∀ (fuelA qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 : ℕ)
      (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ)
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ → HPost qF2 rem₁ snap₂ →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
            fuelA c_A qFA snap₁ qF2 snap₂))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
          let (b₂, snap₂') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁)
              (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
                (advContOfCfg (G := G₀) w T_A p_A dOut fuelA c_A) qFA snap₁))
            qF2 snap₂
          let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.finishP R₂.tFin snap₂' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
          pure (ws₂.cOut.decodeOut outF)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  intro fuelA
  induction fuelA with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂ hHA hCA hKA hIR1 hIP hHPost
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, g0q, hDec, hEncLen, hNextA⟩ := adv_query_step_next hw0 hp hHA hCA S.hLawG0
        obtain ⟨hPos0, hKindNext⟩ := ramKindBudgetAt_step_query hKA hp hPre hFit hDec
        rw [advContOfCfg_at_query hp hPre hFit hDec]
        cases qFA with
        | zero =>
            unfold flatCliStage2AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_zero]
            simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire1.hAOutDef]
            exact flatCliStage2FinRun_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb hIR1 hIP hHPost
        | succ qFA' =>
            obtain ⟨⟨c_R1_0, hLoad1, hHR1⟩, hCan1⟩ :=
              S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen
            unfold flatCliStage2AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_succ]
            simp only [hp, hPre, hFit, hDec, hLoad1, ↓reduceIte, S.hWire1.hGameEnc, bind_assoc]
            have hEval : evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) snap₁ (BitCodec.encode g0q) =
                r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₁.handleP
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c_R1_0 := by
              unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad1]; rfl
            rw [hEval]
            refine flatCliStage2R1Run_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) (qG_step g0q) (g1KindStep g0q)
              rem₁ _ (fun _ _ _ _ _ _ h => h.2.2.2.1)
              (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hEncLen) _
              (fun p => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
                (advQueryCont w T_A p_A dOut f c_A ptr len outR outLen g0q (ws₁.game.decR g0q p.1))
                qFA' p.2)
              (fun outR1 c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂' hPost1 hDec' hIP' hHPost' => by
                obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPost1
                have hShort0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen hPairEnc
                obtain ⟨hF1, hF2, hTA', _, hHANext, hCANext⟩ := hNextA _ hShort0
                dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hTA', ↓reduceIte]
                exact ih qFA' _ _ _ _ qF2' tR2' qP2' wP2' _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩
                  snap₂' hHANext hCANext (hKindNext _ hShort0 hF1 hF2 hTA') (hIR1Next rem₁' hDec') hIP' hHPost')
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF2 tR2 qP2 wP2 rem₁
              c_R1_0 snap₂ hHR1 (hCan1 c_R1_0 hLoad1) (RemDecN.zero rem₁) hIP hHPost
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        rw [flatCliStage2AdvLoop_nonquery hp hNQ, advContOfCfg_at_nonquery]
        exact ramStepWithin_nonquery_bind_congr G₀ (MPrimGA ℓ Pt + SessGA ℓ)
          (ans₁ := ans_A)
          (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
          (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
              let (b₂, snap₂') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G₁) (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ Y qFA snap₁))
                qF2 snap₂
              let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.finishP R₂.tFin snap₂' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
              pure (ws₂.cOut.decodeOut outF)))
          _ _ hp hNQ (hHA.2.2.2.2.2 .fault)
          (fun n k₂ k₁ hk => by
            unfold r1TailFromLoop
            simp only [bind_assoc, runRAMHandleLoop_rand, simulateQ_bind, simulateQ_spec_query]
            exact bind_congr fun v => by
              simpa only [r1TailFromLoop, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
          (fun c_A' hInG => ih qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂
            (hHA.2.2.2.2.2 (.next c_A') hInG) (hCA.2 (.next c_A') hInG)
            (ramKindBudgetAt_step_nonquery hKA hNoQ hInG) hIR1 hIP hHPost)
          (fun outBits _ hInG => by
            obtain ⟨y, _, hDecY⟩ := (hHA.2.2.2.2.2 (.halt outBits _) hInG).2.2.2.2
            have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
            dsimp only; rw [hDecY, hDecEq]; unfold r1TailFromLoop
            simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
            exact flatCliStage2FinRun_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb hIR1 hIP hHPost)

/-- Shared `R₂.resumeP` → `flatCliStage2R1Run` honest-semantics bridge for all 3 paused Stage-2 branches. -/
private theorem flatCliStage2_pausedRes_honest_eq
    {p₁ : RAMProgram R₁.r} {T₁ qP_u qG_u wP_u qG_max tR2 qP2 wP2 fuelR1 : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁ rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP → qG ≤ qG_max)
    (hInvP : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂) (hHP : HPaused g1q rem₁ snap₂)
    (hPR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (k : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (hCons : ∀ b0 tl sn, k (b0 :: tl, sn) =
      let ans₁ := ws₂.game.decR g1q (b0 :: tl)
      let bits1 := BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
      let ws1 := packBits w bits1
      let c_R1' : RAMCfg R₁.r :=
        { pc := c_R1.pc + 1
          data := ⟨Function.update c_R1.data.regs outLen1 bits1.length,
                   writeWords c_R1.data.mem (c_R1.data.regs outR1) ws1⟩
          time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws1.length
          queries := c_R1.queries + 1
          touched := c_R1.touched ∪
            Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
            Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws1.length) }
      if Fits w bits1.length ∧ Fits w (c_R1.data.regs outR1 + ws1.length) then
        if c_R1'.time ≤ T₁ then
          flatCliStage2R1Run w p₁ T₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
            ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ sn
        else pure false
      else pure false)
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool)
    (hHaltEq : ∀ out c' qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' → HPost qF2' rem₁' snap₂' →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (onHalt out c' qF2' snap₂'))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
          let (b₂, snap₂'') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G₁) (tail (out, ⟨c'.data, c'.touched⟩))) qF2' snap₂'
          let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.finishP R₂.tFin snap₂'' (ws₂.cAOut.encode b₂ ++ ws₂.cIn₂.encode flip)
          pure (ws₂.cOut.decodeOut outF))) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip] >>= k))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) do
        let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
          w RAMMacros.none R₂.resumeP R₂.tRes snap₂ (ws₂.cIn₂.encode flip)
        let (b, snap₂'') ← runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.handlePostP (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game ws₂.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP G₁)
            (r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c_R1 ptr1 len1 outR1 outLen1 g1q
              (ws₂.game.decR g1q respBits) >>= tail))
          qFuel₂ snap₂'
        let (outBits, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.finishP R₂.tFin snap₂'' (ws₂.cAOut.encode b ++ ws₂.cIn₂.encode flip)
        pure (ws₂.cOut.decodeOut outBits)) := by
  obtain ⟨hKindB, hDecR1, hStepR1⟩ := hPR1
  unfold eqOnAnsPred; simp only [S.hWire2.hIn2Enc, simulateQ_bind]
  refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, snap₂'⟩ hres => ?_
  obtain ⟨hNE, hHPost0⟩ := hNoAb.hResNoAbort g1q rem₁ tR2 qP2 wP2 snap₂ hInvP hHP _ hres
  have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres
  obtain ⟨_, _, _, _, _, _, _, hMatch⟩ :=
    support_evalRAMPhase_of_haltsFlat (S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hInvP).1 (respBits, snap₂') hInS
  cases respBits with
  | nil => exact absurd rfl hNE
  | cons b0 tl =>
      rcases hMatch with hNil | ⟨hRLen, hPairEnc, hInvPost⟩
      · cases hNil
      · rw [hCons]
        obtain ⟨hF1, hF2, hT1, _, hHR1, hCR1⟩ :=
          hStepR1 _ (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRLen hPairEnc)
        dsimp only [r1PhaseQueryCont]
        simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
        have hL := flatCliStage2R1Run_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb p₁ T₁
          qG_max g1KindOK rem₁_0 _ hPostB hKindB onHalt tail hHaltEq
          fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' hHR1 hCR1 hDecR1 hInvPost hHPost0
        unfold eqOnAnsPred at hL
        simpa only [simulateQ_bind, bind_assoc, S.hWire2.hIn2Enc] using hL

private theorem flatCli_honest_stage2_raw_eq_pred
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (hValid : FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
          T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂
          InvR1 InvPaused InvDone o))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R₂.eval2Kernel w RAMMacros.none ws₂
          (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)) := by
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted => exact False.elim hValid
  | done b₂ snap₂ =>
      dsimp only [FlatCliStage2ValidH] at hValid
      unfold flatCliStage2Raw flatCliStage2R2Fin MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]
      simp only [hValid, ↓reduceIte, S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
        List.cons_append, List.nil_append]; rfl
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      dsimp only [FlatCliStage2ValidH] at hValid
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hHP⟩ := hValid
      have hEx0 : ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
            Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 := ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
      rcases hV with ⟨_, _, _, _, _, _, hInvP, qP_u, qG_u, wP_u, _, _, _, hPR1⟩
      obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, hLA, ↓reduceIte]
      refine flatCliStage2_pausedRes_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => h.2.2.2.1) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        (fun _ c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hPost0 hDec' hIP' hHPost' => ?_)
      rw [← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
      exact flatCliStage2AdvLoop_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb T_A qFuelA _ _ _ _ qF2'
        tR2' qP2' wP2' counts0 rem₁' c_A0 ⟨c_R1'.data, c_R1'.touched⟩ snap₂''
        hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA) (hPost0.2.2.2.2.2 rem₁' hDec') hIP' hHPost'
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 k0 =>
      dsimp only [FlatCliStage2ValidH] at hValid
      obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hHP⟩ := hValid
      have hEx0 : ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
            R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 :=
        ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
      rcases hV with ⟨_, _, hInvP, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        _, _, _, _, _, _, hPR1⟩
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, ↓reduceIte]
      refine flatCliStage2_pausedRes_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => h.2.2.2.1) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        (fun outR1 c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hPost1 hDec' hIP' hHPost' => ?_)
      obtain ⟨_, _, _, _, _, hOutLen, hPairEnc0, hIR1Next⟩ := hPost1
      obtain ⟨hFA1, hFA2, hTA', _, hHANext, hCANext, hKANext⟩ :=
        hAdvOK _ (shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen hPairEnc0)
      dsimp only [advQueryCont]; simp only [hFA1, hFA2, and_self, hTA', ↓reduceIte]
      exact flatCliStage2AdvLoop_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb fuelA qFuelA_rem
        _ _ _ _ qF2' tR2' qP2' wP2' rem₀ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩ snap₂''
        hHANext hCANext hKANext (hIR1Next rem₁' hDec') hIP' hHPost'
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      dsimp only [FlatCliStage2ValidH] at hValid
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hHP⟩ := hValid
      have hEx0 : ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 := ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
      rcases hV with ⟨_, _, hInvP, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        _, _, _, _, _, _, hPR1⟩
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, ↓reduceIte]
      refine flatCliStage2_pausedRes_honest_eq MP hPtLe hP hSpqr S ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => h.2.2.2.1) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        (fun outFin _ _ _ _ _ _ _ _ _ snap₂'' _ _ _ _ => ?_)
      unfold flatCliStage2R2Fin eqOnAnsPred
      simp only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
        S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
        List.cons_append, List.nil_append]

/-- Predicate-guarded Stage-2 honest-semantics correspondence including `capInrChal Q_G2_tot` and
`liftMPrimToHybS0`: matches `simulateQ (simPrimAdv (hybImpl MP) (SessGA ℓ)) (flatCliStage2Comp o)`
to `simulateQ (simMPrimAdv MP (SessGA ℓ)) (R₂.eval2Kernel ...)` under `eqOnAnsPred ansPred`. -/
theorem flatCli_honest_stage2_comp_eq_pred
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (hValid : FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused o)
    (hSessQB : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R₂.eval2Kernel w RAMMacros.none ws₂
            (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)))
      (fun q => q.isRight = true) Q_G2_tot) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
          T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂
          InvR1 InvPaused InvDone o))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (R₂.eval2Kernel w RAMMacros.none ws₂
          (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)) :=
  eqOnAnsPred_cap_lift_of_raw MP
    (flatCli_honest_stage2_raw_eq_pred MP hPtLe hP hSpqr S ansPred hPredShort hNoAb o hValid) hSessQB

end Stage2

end FlatCliSem2

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem2
