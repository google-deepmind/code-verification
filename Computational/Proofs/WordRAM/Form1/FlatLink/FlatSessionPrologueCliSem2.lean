/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, FlatCliMid, FlatCliSpec, FlatCliDoneValid, FlatCliPausedInitValid, FlatCliPausedHandleValid, FlatCliPausedFinValid appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import flatCliStage1Raw, flatCliStage1Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliStage2Raw, flatCliStage2Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred, flatMPrimPred, flatSessPred, flatPrefPredSum, flatPrefPredCoin appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybImpl, hybS0CapBudget, hybLiftMP_adv, hybLiftMP_coin appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Query-Bound & Honest-Semantics Bridges (`FlatSessionPrologueCliSem2`)

Consolidates query bounds and honest-answer correspondence via shared `r1Run_ind`, `advLoop_ind`,
`flatCliStage1Raw_qb`, and unified Stage-1 (`flatCli_honest_stage1_both`) + Stage-2 engines.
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
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (
  advContOfCfg_at_nonquery advContOfCfg_at_query adv_query_step_next
  isQueryBoundP_bind_zero_left pc_isSome_of_noFault
  r1_query_step_next ramKindBudgetAt_step_nonquery ramKindBudgetAt_step_query
  runRAMHandleLoop_liftComp_bind runRAMHandleLoop_query_succ runRAMHandleLoop_query_zero
  runRAMHandleLoop_rand runRAMStage1Loop_liftComp_bind runRAMStage1Loop_query_succ
  runRAMStage1Loop_query_zero runRAMStage1Loop_rand shortAnsNonemptyAt_sum
  simMPrimAdv_inl_bind simMPrimAdv_inl_eq_liftComp simMPrimAdv_inr_bind simMPrimAdv_liftM_inl
  simulateQ_restrictAnsAt_liftComp_unif simulateQ_restrictAnsPred_liftComp_unif
  simulateQ_simMPrimAdv_liftComp_unif supportAnsAt_ramStepWithin_nonquery_eq
  support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (clsPredTwoSum)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybImpl hybLiftMP_adv
  hybLiftMP_coin hybS0CapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_counters_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelPausedAdvOK
  RAMKindBudgetAt advContOfCfg advQueryCont flatR2QBufOK zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred
  advContOfCfg_eq_evalOracleRAM eqOnAnsPred_cap_lift_of_raw flatLiftStage1_noChal_adv
  flatLiftStage1_noChain_adv flatLiftStage1_noChain_coin flatMPrimPred flatPrefPredCoin
  flatPrefPredSum flatSessPred isQueryBoundP_flatLiftStage1ToOut_bind_adv
  isQueryBoundP_flatLiftStage1ToOut_bind_coin isQueryBoundP_mprim_bind_evalRAMPhase_of_flat
  isQueryBoundP_ramStepWithin_nonquery_transfer isQueryBoundP_sess_zero_evalRAMPhase_of_flat
  mem_supportAnsAt_of_mem_support_simMPrimAdv mem_supportAnsAt_of_mem_support_simMPrimAdv_pred
  ramRunHaltsFlat_exists_halt ramStepWithin_nonquery_bind_congr
  stageOneAsProbComp_map_eq_of_eqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliDoneValid FlatCliMid FlatCliPausedFinValid FlatCliPausedHandleValid
  FlatCliPausedInitValid FlatCliPausedR1OK FlatCliSpec RemDecN flatR1QBufOK
  r1PhaseContOfCfg r1PhaseQueryCont r1TailFromLoop remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliStage1AdvLoop flatCliStage1Comp flatCliStage1FinRun flatCliStage1R1Run flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliStage2AdvLoop
  flatCliStage2Comp flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin flatCliStage2Raw)

/-! ## §1. Stage-1 Zero Challenge/Chain Bounds, Validity Predicate & Step Helpers -/

section Stage1ZeroAndHelpers

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A qFuelA qFuel₁ : ℕ}

theorem flatCliProl_noChal_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool) (dfltCtx : PrefixCtx) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatCliStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 :=
  flatLiftStage1_noChal_adv _ _

theorem flatCliProl_noChain_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool) (dfltCtx : PrefixCtx) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatCliStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfSum w ℓ Pt W_leaf t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_adv _ _

theorem flatCliProl_noChain_coin (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool) (dfltCtx : PrefixCtx) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatCliStage1Comp (hybLiftMP_coin (Pt := Pt) w ℓ) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfId w ℓ Pt t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_coin _ _

/-- Honest-path Stage-2 validity predicate on `o : FlatCliCtx` carrying `HPaused` in paused branches. -/
@[expose] def FlatCliStage2ValidH {K₀ K₁ : ℕ}
    (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop) (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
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
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPaused g1q rem₁ snap₂
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
          R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
          g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPaused g1q rem₁ snap₂
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
          qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPaused g1q rem₁ snap₂
  | .aborted => False

private abbrev cliQNextCfg {r : ℕ} (w : ℕ) (c : RAMCfg r)
    (ptr len outR outLen : Fin r) (bits : List Bool) : RAMCfg r :=
  let ws := packBits w bits
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
    time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length, queries := c.queries + 1
    touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }

private theorem r1PhaseContOfCfg_at_query {r₁ T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁}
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
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
          if c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T₁ then
            r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel (cliQNextCfg w c ptr len outR outLen bits)
          else pure ([], RAMSnapshot.empty r₁)
        else pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₁ by omega,
    ↓reduceIte, hFit, hDec, bind_assoc]
  refine bind_congr fun ans => ?_; dsimp only [cliQNextCfg]
  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
    · simp only [h1.1, h1.2, and_self, h2, ↓reduceIte, pure_bind, Finset.union_assoc]; rfl
    · simp only [h1.1, h1.2, and_self, h2, ↓reduceIte, pure_bind]
  · simp only [h1, ↓reduceIte, pure_bind]

private theorem r1PhaseContOfCfg_at_nonquery {r₁ T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁} :
    r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ (fuel + 1) c =
      (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel c'
        | .halt out c' => pure (out, ⟨c'.data, c'.touched⟩)
        | .fault => pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin
  rw [bind_assoc]; refine bind_congr fun st => ?_
  cases st with | next _ => rfl | halt _ _ => simp only [pure_bind] | fault => rfl

private theorem evalRAMPhase_eq_r1Cont {r₁ T₁ : ℕ} {p₁ : RAMProgram r₁} {sn : RAMSnapshot r₁}
    {inp : List Bool} {c₀ : RAMCfg r₁} (hLoad : ramLoad w sn inp = some c₀) :
    evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T₁ sn inp =
      r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ T₁ c₀ := by
  unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad]; rfl

private theorem flatCliStage1R1Run_nonquery {r₁ T₁ fuel qF1 : ℕ} {β : Type}
    {p₁ : RAMProgram r₁} {R₂ : TwoStageRAMTransducer} {fPre : G₁.Domain → ℕ}
    {decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q} {onPause onFZ onAbort onHalt}
    {c : RAMCfg r₁} {snap₂ : RAMSnapshot R₂.r} {instr : RAMInstr r₁}
    (hp : p₁[c.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1R1Run (Pt := Pt) (ℓ := ℓ) (β := β) w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort
      onHalt (fuel + 1) c qF1 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort onHalt fuel c' qF1 snap₂
        | .halt out c' => onHalt out c' qF1 snap₂ | .fault => onAbort) := by
  conv_lhs => unfold flatCliStage1R1Run; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage2R1Run_nonquery {r₁ T₁ fuel qF2 : ℕ}
    {p₁ : RAMProgram r₁} {R₂ : TwoStageRAMTransducer} {fPost : G₁.Domain → ℕ}
    {decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q} {flip : Bool} {onHalt}
    {c : RAMCfg r₁} {snap₂ : RAMSnapshot R₂.r} {instr : RAMInstr r₁}
    (hp : p₁[c.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2R1Run (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost decR2 flip onHalt (fuel + 1) c qF2 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c' qF2 snap₂
        | .halt out c' => onHalt out c' qF2 snap₂ | .fault => pure false) := by
  conv_lhs => unfold flatCliStage2R1Run; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage1AdvLoop_nonquery {fuelA qFA qF1 : ℕ}
    {p_A : RAMProgram r_A} {R₁ : OracleRAMTransducer} {fStep1 : G₀.Domain → ℕ}
    {decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q} {R₂ : TwoStageRAMTransducer}
    {fPre2 : G₁.Domain → ℕ} {decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q}
    {dfltCtx : PrefixCtx} {c_A : RAMCfg r_A} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
      (fuelA + 1) c_A qFA snap₁ qF1 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
            fuelA c_A' qFA snap₁ qF1 snap₂
        | .halt out _ => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx (decodeOrDefault false out) snap₁ qF1 snap₂
        | .fault => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qF1 snap₂) := by
  conv_lhs => unfold flatCliStage1AdvLoop; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

private theorem flatCliStage2AdvLoop_nonquery {fuelA qFA qF2 : ℕ}
    {p_A : RAMProgram r_A} {R₁ : OracleRAMTransducer} {fStep1 : G₀.Domain → ℕ}
    {decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q} {R₂ : TwoStageRAMTransducer}
    {fPost : G₁.Domain → ℕ} {decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q}
    {flip : Bool} {c_A : RAMCfg r_A} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip
      (fuelA + 1) c_A qFA snap₁ qF2 snap₂ =
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A >>= fun st =>
        match st with
        | .next c_A' => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip
            fuelA c_A' qFA snap₁ qF2 snap₂
        | .halt out _ => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip (decodeOrDefault false out) snap₁ qF2 snap₂
        | .fault => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip false snap₁ qF2 snap₂) := by
  conv_lhs => unfold flatCliStage2AdvLoop; rw [hp]
  cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => rfl

end Stage1ZeroAndHelpers

/-! ## §2. Shared `FlatCliSpec` Traversal Engines, Query Bounds & Honest-Semantics Bridges -/

section FlatCliSemAll

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
    n_sess nAns_sess : ℕ}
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
  (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin)

include S

local notation "specMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "specMG" => MPrimGA ℓ Pt + G₁
local notation "budMS" => ansBudgetSum (mprimAnsBudget ℓ) ansSess
local notation "budMG" => ansBudgetSum (mprimAnsBudget ℓ) ansG1
local notation "resMS" => simulateQ (restrictAnsAt (spec := specMS) budMS)
local notation "fPre2" => stepFuel w R₂.tPre R₂.tPreK ws₂.game
local notation "fPost2" => stepFuel w R₂.tPost R₂.tPostK ws₂.game
local notation "fStep1" => stepFuel w R₁.tStep R₁.tStepK ws₁.game

/-- Shared induction engine for all Stage-1 and Stage-2 `R₁` phase traversals. -/
private theorem r1Run_ind
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (P : ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMCfg R₁.r → Prop)
    (hInl : ∀ f qP qG wP rem₁ c ptr len outR outLen pq rem,
      p₁[c.pc]? = some (.query ptr len outR outLen) →
      c.time + 1 + wordsFor w (c.data.regs len) ≤ T₁ →
      Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) →
      BitCodec.decode (α := (specMG).Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (.inl pq, rem) →
      qP < qP1_0 →
      (∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
        let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (specMG).Range q')
        let ws := packBits w bits
        Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T₁ ∧
        P f (qP + 1) qG (wP + wordsFor w (c.data.regs len) + ws.length) rem₁
          (cliQNextCfg w c ptr len outR outLen bits)) →
      P (f + 1) qP qG wP rem₁ c)
    (hInr : ∀ f qP qG wP rem₁ c ptr len outR outLen g1q rem,
      p₁[c.pc]? = some (.query ptr len outR outLen) →
      c.time + 1 + wordsFor w (c.data.regs len) ≤ T₁ →
      Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) →
      BitCodec.decode (α := (specMG).Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (.inr g1q, rem) →
      g1KindOK (kindOf1 g1q) → (BitCodec.encode g1q).length ≤ n_1 →
      c.time ≤ tR1_0 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → wP ≤ wP1_0 → qG < qG_max →
      0 < rem₁ (kindOf1 g1q) →
      RemDecN g1KindOK (qG + 1) rem₁_0 (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c f ptr len outR outLen qP qG wP rem₁_0
        (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) post₁ →
      (∀ a, ShortAnsAt G₁ ansG1 g1q a →
        let bits := BitCodec.encode (⟨.inr g1q, a⟩ : Σ q', (specMG).Range q')
        let ws := packBits w bits
        Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T₁ ∧
        P f qP (qG + 1) wP (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1))
          (cliQNextCfg w c ptr len outR outLen bits)) →
      P (f + 1) qP qG wP rem₁ c)
    (hNonQ : ∀ f qP qG wP rem₁ c instr,
      p₁[c.pc]? = some instr →
      (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
      RAMStep.fault ∉ supportAnsAt (spec := specMG) budMG
        (ramStepWithin (spec := specMG) w RAMMacros.none T₁ p₁ c) →
      (∀ c', RAMStep.next c' ∈ supportAnsAt (spec := specMG) budMG
        (ramStepWithin (spec := specMG) w RAMMacros.none T₁ p₁ c) → P f qP qG wP rem₁ c') →
      (∀ out c', RAMStep.halt out c' ∈ supportAnsAt (spec := specMG) budMG
        (ramStepWithin (spec := specMG) w RAMMacros.none T₁ p₁ c) →
        post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP ∧ RemDecN g1KindOK qG rem₁_0 rem₁) →
      P (f + 1) qP qG wP rem₁ c) :
    ∀ fuel qP qG wP rem₁ c,
      ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG (fun s => ∀ x ∈ s, x < bankSz w) post₁ fuel qP qG wP c →
      ramCanonQueriesWhere specMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ budMG fuel c →
      RemDecN g1KindOK qG rem₁_0 rem₁ → P fuel qP qG wP rem₁ c := by
  have hNE := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP rem₁ c hH hC hDecN
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault specMG (hH.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hNext⟩ := r1_query_step_next hp hH hC
        have hBuf := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
        cases q with
        | inl pq =>
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false := by
              rw [hBuf]; rfl
            obtain ⟨a0, ha0⟩ := S.hShortNEMPrim pq
            obtain ⟨_, _, _, _, hH0, _⟩ := hNext a0 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ha0)
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hH0
            obtain ⟨_, _, _, qP_e, _, _, hqPLe, _, hPE⟩ := ramRunHaltsFlat_exists_halt hNE hH0
            have hQPLt : qP < qP1_0 := by have := (hPostB _ _ _ _ _ _ hPE).2.1; omega
            refine hInl f qP qG wP rem₁ c ptr len outR outLen pq rem hp hPre hFit hDec hQPLt fun a hSh => ?_
            obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ := hNext a ((shortAnsAt_sum_inl_iff _ _ _ _).2 hSh)
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hHN
            rw [show wP + (c.time + 1 + wordsFor w (c.data.regs len) +
                (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (specMG).Range q'))).length - c.time - 1) =
                wP + wordsFor w (c.data.regs len) +
                (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (specMG).Range q'))).length by omega] at hHN
            exact ⟨hF1, hF2, hT', ih _ _ _ _ _ hHN hCN hDecN⟩
        | inr g1q =>
            obtain ⟨hK1, hG1Len, _, hBs⟩ := hBuf
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some true := by
              rw [hBs]; rfl
            have hB : (some true == some false) = false := rfl
            obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
            obtain ⟨_, _, _, _, hH0, _⟩ := hNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
            simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hH0
            obtain ⟨htLe, hqPLe, hqGLe, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE
              (fun _ _ _ _ _ _ h => let hb := hPostB _ _ _ _ _ _ h; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2⟩) hH0
            obtain ⟨_, _, hqGMaxLe, _⟩ := ramRunHaltsFlat_counters_le hNE
              (fun _ _ _ _ _ _ h => let hb := hPostB _ _ _ _ _ _ h; ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩) hH0
            dsimp only at htLe
            have hQGLt : qG < qG_max := by omega
            have hPos := remDecN_pos hKB hDecN hQGLt hK1
            have hDecNext := remDecN_step hKB hDecN hQGLt hK1
            have hPausedOK : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK
                qG_max g1q c f ptr len outR outLen qP qG wP rem₁_0
                (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) post₁ :=
              ⟨hKB, hDecNext, fun a hSh => by
                obtain ⟨hF1, hF2, hT', hIco, hHN, hCN⟩ := hNext a ((shortAnsAt_sum_inr_iff _ _ _ _).2 hSh)
                simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
                exact ⟨hF1, hF2, hT', hIco, hHN, hCN⟩⟩
            refine hInr f qP qG wP rem₁ c ptr len outR outLen g1q rem hp hPre hFit hDec hK1 hG1Len
              (by omega) hqPLe hqGLe hwPLe hQGLt hPos hDecNext hPausedOK fun a hSh => ?_
            obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ := hNext a ((shortAnsAt_sum_inr_iff _ _ _ _).2 hSh)
            simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hHN
            exact ⟨hF1, hF2, hT', ih _ _ _ _ _ hHN hCN hDecNext⟩
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        refine hNonQ f qP qG wP rem₁ c instr hp hNQ (hH.2.2.2.2.2 .fault)
          (fun c' hInS => by
            have hHN := hH.2.2.2.2.2 (.next c') hInS; simp only [hp] at hHN
            have hHN' : ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG
                (fun s => ∀ x ∈ s, x < bankSz w) post₁ f qP qG wP c' := by
              cases instr with | query _ _ _ _ => exact absurd rfl (hNQ _ _ _ _) | _ => exact hHN
            exact ih qP qG wP rem₁ c' hHN' (hC.2 (.next c') hInS) hDecN)
          (fun out c' hInS => ⟨(hH.2.2.2.2.2 (.halt out c') hInS).2.2.2.2, hDecN⟩)

/-- Shared induction engine for all Stage-1 and Stage-2 adversary-loop traversals. -/
private theorem advLoop_ind
    (P : ℕ → (Fin K₀ → ℕ) → RAMCfg r_A → Prop)
    (hQuery : ∀ fA rem₀ c_A ptr0 len0 outR0 outLen0 g0q,
      p_A[c_A.pc]? = some (.query ptr0 len0 outR0 outLen0) →
      c_A.time + 1 + wordsFor w (c_A.data.regs len0) ≤ T_A →
      Fits w (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)) →
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr0) (c_A.data.regs len0)) = some (g0q, []) →
      (BitCodec.encode g0q).length ≤ n_A → 0 < rem₀ (kindOf0 g0q) →
      FlatModelPausedAdvOK G₀ w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        g0q c_A fA ptr0 len0 outR0 outLen0 (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) →
      (∀ ans₀, ShortAnsAt G₀ ans_A g0q ans₀ →
        let bits := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
        let ws := packBits w bits
        Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + ws.length) ∧
        c_A.time + 1 + wordsFor w (c_A.data.regs len0) + ws.length ≤ T_A ∧
        P fA (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1))
          (cliQNextCfg w c_A ptr0 len0 outR0 outLen0 bits)) →
      P (fA + 1) rem₀ c_A)
    (hNonQ : ∀ fA rem₀ c_A instr,
      p_A[c_A.pc]? = some instr →
      (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
      RAMStep.fault ∉ supportAnsAt (spec := G₀) ans_A
        (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) →
      (∀ c_A', RAMStep.next c_A' ∈ supportAnsAt (spec := G₀) ans_A
        (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) → P fA rem₀ c_A') →
      (∀ out c_A', RAMStep.halt out c_A' ∈ supportAnsAt (spec := G₀) ans_A
        (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) →
        ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) →
      P (fA + 1) rem₀ c_A) :
    ∀ fuelA rem₀ c_A,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A → P fuelA rem₀ c_A := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  intro fuelA; induction fuelA with
  | zero => intro _ _ hH; exact False.elim hH
  | succ fA ih =>
      intro rem₀ c_A hHA hCA hKA
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr0, len0, outR0, outLen0, rfl⟩
        obtain ⟨hPre0, hFit0, g0q, hDec0, hLen0, hStep0⟩ := adv_query_step_next hw0 hp hHA hCA S.hLawG0
        obtain ⟨hPos0, hKindNext0⟩ := ramKindBudgetAt_step_query hKA hp hPre0 hFit0 hDec0
        refine hQuery fA rem₀ c_A ptr0 len0 outR0 outLen0 g0q hp hPre0 hFit0 hDec0 hLen0 hPos0
          (fun ans₀ hSh0 => let ⟨hF1, hF2, hTA', hIco0, hHA', hCA'⟩ := hStep0 ans₀ hSh0
            ⟨hF1, hF2, hTA', hIco0, hHA', hCA', hKindNext0 ans₀ hSh0 hF1 hF2 hTA'⟩)
          (fun ans₀ hSh0 => let ⟨hF1, hF2, hTA', _, hHA', hCA'⟩ := hStep0 ans₀ hSh0
            ⟨hF1, hF2, hTA', ih _ _ hHA' hCA' (hKindNext0 ans₀ hSh0 hF1 hF2 hTA')⟩)
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun ptr len outR outLen h => hQ ⟨ptr, len, outR, outLen, h⟩
        have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        refine hNonQ fA rem₀ c_A instr hp hNQ (hHA.2.2.2.2.2 .fault)
          (fun c_A' hInG => ih rem₀ c_A' (hHA.2.2.2.2.2 (.next c_A') hInG)
            (hCA.2 (.next c_A') hInG) (ramKindBudgetAt_step_nonquery hKA hNoQ hInG))
          (fun out c_A' hInG => (hHA.2.2.2.2.2 (.halt out c_A') hInG).2.2.2.2)

/-! ### Unified Stage-1 & Stage-2 Query Bounds -/

private abbrev cliQBPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (isM : Bool) :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  match isM with | true => flatMPrimPred | false => flatSessPred

private local instance instDecCliQBPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (isM : Bool) :
    DecidablePred (cliQBPred (Pt := Pt) (ℓ := ℓ) isM) :=
  match isM with
  | true => inferInstanceAs (DecidablePred flatMPrimPred)
  | false => inferInstanceAs (DecidablePred flatSessPred)

private theorem isQueryBoundP_r2_bind_of_flat (isM : Bool) {γ : Type}
    {p₂ : RAMProgram R₂.r} {T₂ qP1_rem qP2 : ℕ} {sn₂ : RAMSnapshot R₂.r} {inp : List Bool}
    {post₂ : List Bool → RAMSnapshot R₂.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hHP : RAMPhaseHaltsFlat specMS w p₂ T₂ T₂ (bankSz w) budMS (fun s => ∀ x ∈ s, x < bankSz w) post₂ sn₂ inp)
    (hC : MainSecurity.RAMPhaseCanonQueriesWhere specMS w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) p₂ T₂ budMS sn₂ inp)
    (k : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) γ)
    (hk : ∀ out sn tU qP' qG' wP', post₂ out sn tU qP' qG' wP' →
      (isM = true → qP' ≤ qP2) ∧
      IsQueryBoundP (resMS (k (out, sn)))
        (cliQBPred isM) (if isM then qP1_rem + (qP2 - qP') else 0)) :
    IsQueryBoundP (resMS (evalRAMPhase (spec := specMS) w RAMMacros.none p₂ T₂ sn₂ inp >>= k))
      (cliQBPred isM) (if isM then qP1_rem + qP2 else 0) := by
  rw [simulateQ_bind]
  cases isM with
  | false =>
      simp only [cliQBPred, Bool.false_eq_true, ↓reduceIte]
      refine isQueryBoundP_bind_zero_left
        (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess hHP hC)
        fun ⟨out, sn⟩ hRes => ?_
      obtain ⟨tU, qP', qG', wP', hP⟩ := support_evalRAMPhase_of_haltsFlat hHP (out, sn) hRes
      simpa only [cliQBPred, Bool.false_eq_true, ↓reduceIte] using (hk out sn tU qP' qG' wP' hP).2
  | true =>
      simp only [cliQBPred, ↓reduceIte]
      refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
        S.hShortNESess hHP hC _ fun out sn tU qP' qG' wP' hP => ?_
      obtain ⟨hqLe, hK⟩ := hk out sn tU qP' qG' wP' hP
      simp only [cliQBPred, ↓reduceIte] at hK; have hq := hqLe rfl
      exact ⟨by omega, by rwa [show qP1_rem + qP2 - qP' = qP1_rem + (qP2 - qP') by omega]⟩

private theorem flatCliStage1R1Run_qb (isM : Bool) {β γ : Type}
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ → OracleComp (unifSpec + specMS) β)
    (onFZ : RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) β)
    (onAbort : OracleComp (unifSpec + specMS) β)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) β)
    (K : β → OracleComp (unifSpec + specMS) γ)
    (hOnPause : ∀ g1q ch sn2 c f ptr len outR outLen k qP qG wP rem₁' tR2 qP2 wP2,
      c.time ≤ tR1_0 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → wP ≤ wP1_0 → qP2 ≤ Q_P2_tot →
      InvPaused g1q rem₁' tR2 qP2 wP2 sn2 →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c f ptr len outR outLen qP qG wP rem₁_0 rem₁' post₁ →
      IsQueryBoundP (resMS (onPause g1q ch sn2 c f ptr len outR outLen k >>= K))
        (cliQBPred isM) (if isM then (qP1_0 - qP) + qP2 else 0))
    (hOnFZ : ∀ qP rem₁ tR2 qP2 wP2 sn2, InvPre 0 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (resMS (onFZ sn2 >>= K))
        (cliQBPred isM) (if isM then (qP1_0 - qP) + qP2 else 0))
    (hOnAbort : ∀ B, IsQueryBoundP (resMS (onAbort >>= K)) (cliQBPred isM) B)
    (hOnHalt : ∀ out c' tU qP qG wP qF1 rem₁ tR2 qP2 wP2 sn2,
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (resMS (onHalt out c' qF1 sn2 >>= K))
        (cliQBPred isM) (if isM then (qP1_0 - qP) + qP2 else 0))
    {fuel qP qG wP qF1 tR2 qP2 wP2 : ℕ} {rem₁ : Fin K₁ → ℕ} {c_R1 : RAMCfg R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hqP2Le : qP2 ≤ Q_P2_tot)
    (hH : ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG (fun s => ∀ x ∈ s, x < bankSz w) post₁ fuel qP qG wP c_R1)
    (hC : ramCanonQueriesWhere specMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ budMG fuel c_R1)
    (hDecN : RemDecN g1KindOK qG rem₁_0 rem₁) (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (resMS (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPre2
        ws₂.game.decR onPause onFZ onAbort onHalt fuel c_R1 qF1 snap₂ >>= K))
      (cliQBPred isM) (if isM then (qP1_0 - qP) + qP2 else 0) := by
  refine r1Run_ind S hPostB hKB
    (fun fuel qP _ _ rem₁ c => ∀ qF1 tR2 qP2 wP2 snap₂, qP2 ≤ Q_P2_tot →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (resMS (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPre2
          ws₂.game.decR onPause onFZ onAbort onHalt fuel c qF1 snap₂ >>= K))
        (cliQBPred isM) (if isM then (qP1_0 - qP) + qP2 else 0))
    ?_ ?_ ?_ fuel qP qG wP rem₁ c_R1 hH hC hDecN qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
  · intro f qP qG wP rem₁ c ptr len outR outLen pq rem hp hPre hFit hDec hQPLt hStep
      qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
    unfold flatCliStage1R1Run
    simp only [hp, hPre, hFit, hDec, ↓reduceIte, bind_assoc, simulateQ_bind, simulateQ_spec_query,
      restrictAnsAt, map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
    cases isM with
    | false =>
        refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun a => ?_⟩
        obtain ⟨hF1, hF2, hT', hIH⟩ := hStep a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2)
        simp only [Bool.false_eq_true, ↓reduceIte, hF1, hF2, and_self,
          FlatSessionPrologueCore.relocQNextCfg, hT']
        simpa only [simulateQ_bind, cliQNextCfg, Bool.false_eq_true, ↓reduceIte] using
          hIH qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
    | true =>
        refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by simp; omega), fun a => ?_⟩
        obtain ⟨hF1, hF2, hT', hIH⟩ := hStep a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2)
        simp only [↓reduceIte, hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT']
        rw [show (qP1_0 - qP) + qP2 - 1 = (qP1_0 - (qP + 1)) + qP2 by omega]
        simpa only [simulateQ_bind, cliQNextCfg, ↓reduceIte] using
          hIH qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
  · intro f qP qG wP rem₁ c ptr len outR outLen g1q rem hp hPre hFit hDec _ hG1Len
      hTLe hqPLe hqGLe hwPLe _ hPos _ hPausedOK hStep qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
    unfold flatCliStage1R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
    cases qF1 with
    | zero => exact hOnFZ qP rem₁ tR2 qP2 wP2 snap₂ hIP hqP2Le
    | succ qF1' =>
        obtain ⟨hHPre, hCPre⟩ := S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hPos hG1Len
        rw [bind_assoc]
        refine isQueryBoundP_r2_bind_of_flat S isM hHPre hCPre _ fun outBits snap₂' tU2 qP2' _ wP2' hP =>
          ⟨fun _ => hP.2.2.1, ?_⟩
        cases outBits with
        | nil => exact hOnAbort _
        | cons b0 tl =>
            cases b0 with
            | true =>
                exact hOnPause g1q tl snap₂' c f ptr len outR outLen _ qP qG wP _
                  (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') hTLe hqPLe hqGLe hwPLe (by omega)
                  hP.2.2.2.2.2.2 hPausedOK
            | false =>
                obtain ⟨hRLen, hPairEnc, hIPNext⟩ := hP.2.2.2.2
                obtain ⟨hF1, hF2, hT', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₁) hRLen hPairEnc)
                simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT', ↓reduceIte]
                exact hIH qF1' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') snap₂' (by omega) hIPNext
  · intro f qP qG wP rem₁ c instr hp hNQ hNF hNext hHalt qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
    rw [flatCliStage1R1Run_nonquery hp hNQ, bind_assoc]
    refine isQueryBoundP_ramStepWithin_nonquery_transfer specMG (ans₁ := budMG)
      (by intro u h; cases isM <;> simp [cliQBPred] at h) (by intro _ _ _ _; rw [hp]; simp [hNQ]) fun st hSt1 => ?_
    cases st with
    | fault => exact absurd hSt1 hNF
    | next c' => exact hNext c' hSt1 qF1 tR2 qP2 wP2 snap₂ hqP2Le hIP
    | halt out c' =>
        exact hOnHalt out c' c'.time qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂
          (hHalt out c' hSt1).1 (hHalt out c' hSt1).2 hIP hqP2Le

private theorem flatCliStage1Raw_qb (isM : Bool) {γ : Type}
    (K : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specMS) γ)
    (hAbort : ∀ B, IsQueryBoundP (resMS (K (zeroPrefixCtx, .aborted))) (cliQBPred isM) B)
    (hDone : ∀ ctx b₂ snap₂ tR2 qP2 wP2 qP1_rem, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 →
      IsQueryBoundP (resMS (K (ctx, .done b₂ snap₂)))
        (cliQBPred isM) (if isM then qP1_rem + qP2 else 0))
    (hPInit : ∀ ctx g1q sn2 c f ptr len outR outLen k rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot
        W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot InvR1 InvPaused
        g1q sn2 c f ptr len outR outLen rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 →
      IsQueryBoundP (resMS (K (ctx, .pausedInit g1q sn2 c f ptr len outR outLen k)))
        (cliQBPred isM) (if isM then qP1 + qP2 else 0))
    (hPHandle : ∀ ctx g1q sn2 c f ptr len outR outLen k g0q c_A fA qFA ptr0 len0 outR0 outLen0 k0
      rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q sn2 c f ptr len outR outLen g0q c_A fA qFA ptr0 len0 outR0 outLen0
        rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 →
      IsQueryBoundP (resMS (K (ctx, .pausedHandle g1q sn2 c f ptr len outR outLen k g0q c_A fA qFA ptr0 len0 outR0 outLen0 k0)))
        (cliQBPred isM) (if isM then qP1 + qP2 else 0))
    (hPFin : ∀ ctx g1q sn2 c f ptr len outR outLen k b₁ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q sn2 c f ptr len outR outLen
        rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 →
      IsQueryBoundP (resMS (K (ctx, .pausedFin g1q sn2 c f ptr len outR outLen k b₁)))
        (cliQBPred isM) (if isM then qP1 + qP2 else 0)) :
    IsQueryBoundP (resMS (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx >>= K))
      (cliQBPred isM) (if isM then Q_P1_tot + Q_P2_tot else 0) := by
  have hCD : ∀ qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1_rem, InvPre qF1 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (resMS ((evalRAMPhase (spec := specMS) w RAMMacros.none R₂.chDoneP R₂.tCD sn2 [b₂] >>=
          fun (chBits, snap₂'') => pure (decodeOrDefault dfltCtx chBits, .done b₂ snap₂'')) >>= K))
        (cliQBPred isM) (if isM then qP1_rem + qP2 else 0) :=
    fun qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1_rem hIP _ => by
      obtain ⟨hHCD, hCCD⟩ := S.hR2CD qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hIP; rw [bind_assoc]
      refine isQueryBoundP_r2_bind_of_flat S isM hHCD hCCD _ fun _ sn2'' tU2 qP2' _ wP2' hP =>
        ⟨fun _ => hP.2.2.1, ?_⟩
      simp only [pure_bind]
      exact hDone _ b₂ sn2'' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') qP1_rem ⟨by omega, hP.2.2.2.2.2⟩
  have hFin : ∀ fuelA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁,
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
      InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (resMS (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂ fPre2
          ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂ >>= K))
        (cliQBPred isM) (if isM then qP1 + qP2 else 0) :=
    fun fuelA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁ hqP1Le hqP2Le hIR1 hIP => by
      obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
      unfold flatCliStage1FinRun; rw [hLoad]
      simpa only [Nat.sub_zero] using flatCliStage1R1Run_qb S isM (tR1_0 := tR1) (qP1_0 := qP1)
        (qG1_0 := qG1) (wP1_0 := wP1) (qG_max := qG_fin)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _ _ _ _ K
        (fun g1q _ sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2' wP2' ht _ _ _ hqP2' hIPau hOK => by
          simp only [pure_bind]
          exact hPFin _ g1q sn2' c f ptr len outR outLen k b₁ rem₁' (tR1 - c.time) (qP1 - qP)
            (qG1 - (qG + 1)) (wP1 - wP) tR2' qP2' wP2'
            ⟨by omega, hqP2', hIPau, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁, ht, rfl, by omega, hqP1Le, by omega, by omega, hOK⟩)
        (fun qP rem₁' tR2' qP2' wP2' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2' wP2' sn2' false (qP1 - qP) hIP0 hq2)
        (fun B => by simp only [pure_bind]; exact hAbort B)
        (fun outFin _ _ qP _ _ qF1' rem₁' tR2' qP2' wP2' sn2' _ _ hIP' hq2 =>
          hCD qF1' rem₁' tR2' qP2' wP2' sn2' (decodeOrDefault false outFin) (qP1 - qP) hIP' hq2)
        hqP2Le hHFin (hCFin c₀ hLoad) (.zero rem₁) hIP
  have hS1Adv : ∀ fuelA rem₀ c_A,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      ∀ qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂,
        qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
        InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
        IsQueryBoundP (resMS (flatCliStage1AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPre2
            ws₂.game.decR dfltCtx fuelA c_A qFA snap₁ qF1 snap₂ >>= K))
          (cliQBPred isM) (if isM then qP1 + qP2 else 0) := by
    refine advLoop_ind S _ ?_ ?_
    · intro fA rem₀ c_A ptr0 len0 outR0 outLen0 g0q hp hPre0 hFit0 hDec0 hLen0 hPos0 hAdvOK hStep
        qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1Le hqP2Le hIR1 hIP
      unfold flatCliStage1AdvLoop; simp only [hp, hPre0, hFit0, hDec0, ↓reduceIte]
      cases qFA with
      | zero => exact hFin 0 tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ false hqP1Le hqP2Le hIR1 hIP
      | succ qFA' =>
          obtain ⟨⟨c_R1_0, hLoad1, hHH1⟩, hCH1⟩ := S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hLen0
          rw [hLoad1]
          simpa only [Nat.sub_zero] using flatCliStage1R1Run_qb S isM (tR1_0 := tR1) (qP1_0 := qP1)
            (qG1_0 := qG1) (wP1_0 := wP1) (qG_max := qG_step g0q)
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
            (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hPos0 hLen0) _ _ _ _ K
            (fun g1q _ sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2' wP2' ht _ _ _ hqP2' hIPau hOK => by
              simp only [pure_bind]
              exact hPHandle _ g1q sn2' c f ptr len outR outLen k g0q c_A fA qFA' ptr0 len0 outR0 outLen0 _
                _ rem₁' (tR1 - c.time) (qP1 - qP) (qG1 - (qG + 1)) (wP1 - wP) tR2' qP2' wP2'
                ⟨by omega, hqP2', hIPau, hAdvOK, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁, ht, rfl, by omega, hqP1Le, by omega, by omega, hOK⟩)
            (fun qP rem₁' tR2' qP2' wP2' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2' wP2' sn2' false (qP1 - qP) hIP0 hq2)
            (fun B => by simp only [pure_bind]; exact hAbort B)
            (fun _ c_R1' tU qP qG wP qF1' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' hq2 => by
              obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
              obtain ⟨hF1, hF2, hT0', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen0 hPair0)
              simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT0', ↓reduceIte]
              exact hIH qFA' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) qF1' tR2' qP2' wP2' rem₁'
                ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega) hq2 (hIR1Next rem₁' hDec1') hIP')
            hqP2Le hHH1 (hCH1 c_R1_0 hLoad1) (.zero rem₁) hIP
    · intro fA rem₀ c_A instr hp hNQ hNF hNext _ qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1Le hqP2Le hIR1 hIP
      rw [flatCliStage1AdvLoop_nonquery hp hNQ, bind_assoc]
      refine isQueryBoundP_ramStepWithin_nonquery_transfer G₀ (ans₁ := ans_A)
        (by intro u h; cases isM <;> simp [cliQBPred] at h) (by intro _ _ _ _; rw [hp]; simp [hNQ]) fun st hSt0 => ?_
      cases st with
      | fault => exact absurd hSt0 hNF
      | halt out _ => exact hFin qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ (decodeOrDefault false out) hqP1Le hqP2Le hIR1 hIP
      | next c_A' => exact hNext c_A' hSt0 qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1Le hqP2Le hIR1 hIP
  unfold flatCliStage1Raw; rw [bind_assoc]
  obtain ⟨hH2I, hC2I⟩ := S.hR2Init
  refine isQueryBoundP_r2_bind_of_flat S isM hH2I hC2I _ fun _ snap₂_0 tU2 qP2' _ wP2' hP => ⟨fun _ => hP.2.2.1, ?_⟩
  obtain ⟨⟨c_R1_0, hLoad1, hH1I⟩, hC1I⟩ := S.hR1Init; rw [hLoad1]
  simpa only [Nat.sub_zero] using flatCliStage1R1Run_qb S isM (tR1_0 := T_R1_tot) (qP1_0 := Q_P1_tot)
    (qG1_0 := Q_G1_tot) (wP1_0 := W_P1_tot) (qG_max := qG_init)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    S.hR1InitKindBound _ _ _ _ K
    (fun g1q _ sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2'' wP2'' ht _ _ _ hqP2'' hIPau hOK => by
      simp only [pure_bind]
      exact hPInit _ g1q sn2' c f ptr len outR outLen k rem₁' (T_R1_tot - c.time) (Q_P1_tot - qP)
        (Q_G1_tot - (qG + 1)) (W_P1_tot - wP) tR2' qP2'' wP2''
        ⟨ht, by omega, by omega, by omega, hqP2'', rfl, hIPau, qP, qG, wP, by omega, by omega, by omega, hOK⟩)
    (fun qP rem₁' tR2' qP2'' wP2'' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2'' wP2'' sn2' false (Q_P1_tot - qP) hIP0 hq2)
    (fun B => by simp only [pure_bind]; exact hAbort B)
    (fun _ c_R1' tU qP qG wP qF1' rem₁' tR2' qP2'' wP2'' sn2' hPost1 hDec1' hIP' hq2 => by
      obtain ⟨c_A0, hLoadA, hHA0⟩ := S.hAdvHalts; rw [hLoadA]
      exact hS1Adv T_A counts0 c_A0 hHA0 (S.hAdvCanon c_A0 hLoadA) (S.hAdvKind c_A0 hLoadA)
        qFuelA (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP)
        qF1' tR2' qP2'' wP2'' rem₁' ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega) hq2
        (hPost1.2.2.2.2.2 rem₁' hDec1') hIP')
    (by omega) hH1I (hC1I c_R1_0 hLoad1) (.zero counts1) hP.2.2.2.2

theorem flatCliStage1Raw_zero_inr :
    IsQueryBoundP (resMS (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      flatSessPred 0 := by
  have h := flatCliStage1Raw_qb S false pure
    (fun _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
  simpa only [bind_pure, cliQBPred, Bool.false_eq_true, ↓reduceIte] using h

private theorem flatCliStage2R2Fin_mprimQB {tR2 qP2 wP2 : ℕ} {snap₂ : RAMSnapshot R₂.r}
    (b₂ : Bool) (hIF : InvFin tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (resMS (flatCliStage2R2Fin (Pt := Pt) (ℓ := ℓ) w R₂ flip b₂ snap₂))
      flatMPrimPred qP2 := by
  obtain ⟨hH, hC⟩ := S.hR2Fin tR2 qP2 wP2 snap₂ b₂ hIF
  unfold flatCliStage2R2Fin; rw [simulateQ_bind]
  exact isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess hH hC _ fun _ _ _ qP _ _ hP => ⟨hP.2.1, by simp [simulateQ_pure]⟩

private theorem flatCliStage2R1Run_mprimQB
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (hOnHalt : ∀ out c' tU qP qG wP qF2 rem₁ tR2 qP2 wP2 sn2,
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 sn2 →
      IsQueryBoundP (resMS (onHalt out c' qF2 sn2)) flatMPrimPred ((qP1_0 - qP) + qP2))
    {fuel qP qG wP qF2 tR2 qP2 wP2 : ℕ} {rem₁ : Fin K₁ → ℕ} {c_R1 : RAMCfg R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hH : ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG (fun s => ∀ x ∈ s, x < bankSz w) post₁ fuel qP qG wP c_R1)
    (hC : ramCanonQueriesWhere specMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ budMG fuel c_R1)
    (hDecN : RemDecN g1KindOK qG rem₁_0 rem₁) (hIP : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (resMS (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost2
        ws₂.game.decR flip onHalt fuel c_R1 qF2 snap₂)) flatMPrimPred ((qP1_0 - qP) + qP2) := by
  refine r1Run_ind S hPostB hKB
    (fun fuel qP _ _ rem₁ c => ∀ qF2 tR2 qP2 wP2 snap₂, InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (resMS (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost2
          ws₂.game.decR flip onHalt fuel c qF2 snap₂)) flatMPrimPred ((qP1_0 - qP) + qP2))
    ?_ ?_ ?_ fuel qP qG wP rem₁ c_R1 hH hC hDecN qF2 tR2 qP2 wP2 snap₂ hIP
  · intro f qP qG wP rem₁ c ptr len outR outLen pq rem hp hPre hFit hDec hQPLt hStep qF2 tR2 qP2 wP2 snap₂ hIP
    unfold flatCliStage2R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind]
    change IsQueryBoundP ((resMS (OracleSpec.query (spec := unifSpec + specMS) (.inr (.inl pq)) :
        OracleComp (unifSpec + specMS) _)) >>= _) flatMPrimPred ((qP1_0 - qP) + qP2)
    simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by omega), fun a => ?_⟩
    obtain ⟨hF1, hF2, hT', hIH⟩ := hStep a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2)
    simp only [hF1, hF2, and_self, hT', ↓reduceIte, flatMPrimPred]
    rw [show (qP1_0 - qP) + qP2 - 1 = (qP1_0 - (qP + 1)) + qP2 by omega]
    exact hIH qF2 tR2 qP2 wP2 snap₂ hIP
  · intro f qP qG wP rem₁ c ptr len outR outLen g1q rem hp hPre hFit hDec _ hG1Len _ _ _ _ _ hPos _ _ hStep
      qF2 tR2 qP2 wP2 snap₂ hIP
    unfold flatCliStage2R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
    cases qF2 with
    | zero => exact isQueryBoundP_mono_nat (flatCliStage2R2Fin_mprimQB S false (S.hR2PostToFin _ _ _ _ _ _ hIP)) (by omega)
    | succ qF2' =>
        obtain ⟨hHPost, hCPost⟩ := S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hPos hG1Len
        rw [simulateQ_bind]
        refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
          S.hShortNESess hHPost hCPost _ fun respBits snap₂' tU2 qP2' _ wP2' hP => ⟨by omega, ?_⟩
        rw [show (qP1_0 - qP) + qP2 - qP2' = (qP1_0 - qP) + (qP2 - qP2') by omega]
        cases respBits with
        | nil => simp [simulateQ_pure]
        | cons b0 tl =>
            rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hIPNext⟩
            · cases hNil
            · obtain ⟨hF1, hF2, hT', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₁) hRLen hPairEnc)
              simp only [hF1, hF2, and_self, hT', ↓reduceIte]
              exact hIH qF2' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') snap₂' hIPNext
  · intro f qP qG wP rem₁ c instr hp hNQ hNF hNext hHalt qF2 tR2 qP2 wP2 snap₂ hIP
    rw [flatCliStage2R1Run_nonquery hp hNQ]
    refine isQueryBoundP_ramStepWithin_nonquery_transfer specMG (ans₁ := budMG)
      (by intro u h; simp at h) (by intro _ _ _ _; rw [hp]; simp [hNQ]) fun st hSt1 => ?_
    cases st with
    | fault => exact absurd hSt1 hNF
    | next c' => exact hNext c' hSt1 qF2 tR2 qP2 wP2 snap₂ hIP
    | halt out c' =>
        exact hOnHalt out c' c'.time qP qG wP qF2 rem₁ tR2 qP2 wP2 snap₂
          (hHalt out c' hSt1).1 (hHalt out c' hSt1).2 hIP

private theorem flatCliStage2_pausedRes_mprimQB
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1 qP1_0 qG1_0 wP1_0 qP_u qG_u wP_u qG_max tR2 qP2 wP2 fuelR1 : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁ rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} (hqPEq : qP_u + qP1 = qP1_0)
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hIPaused : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂)
    (hPR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (k : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (hNil : ∀ sn, k ([], sn) = pure false)
    (hCons : ∀ b0 tl sn, k (b0 :: tl, sn) =
      let bits1 := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ : Σ q', (specMG).Range q')
      let ws1 := packBits w bits1
      if Fits w bits1.length ∧ Fits w (c_R1.data.regs outR1 + ws1.length) then
        if c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws1.length ≤ T₁ then
          flatCliStage2R1Run w p₁ T₁ R₂ fPost2 ws₂.game.decR flip onHalt fuelR1
            (cliQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits1) qFuel₂ sn
        else pure false
      else pure false)
    (hOnHalt : ∀ out c' tU qP qG wP qF2' rem₁' tR2' qP2' wP2' sn2',
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' sn2' →
      IsQueryBoundP (resMS (onHalt out c' qF2' sn2')) flatMPrimPred ((qP1_0 - qP) + qP2')) :
    IsQueryBoundP (resMS (evalRAMPhase (spec := specMS) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip] >>= k))
      flatMPrimPred (qP1 + qP2) := by
  obtain ⟨hKB, hDecInit, hOK⟩ := hPR1
  obtain ⟨hHRes, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused
  rw [simulateQ_bind]
  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
    S.hShortNEMPrim S.hShortNESess hHRes hCRes _ fun respBits snap₂' tU2 qP2' _ wP2' hP => ⟨by omega, ?_⟩
  cases respBits with
  | nil => rw [hNil]; simp [simulateQ_pure]
  | cons b0 tl =>
      rcases hP.2.2.2 with hNil' | ⟨hRLen, hPairEnc, hIPost⟩
      · cases hNil'
      · rw [hCons]
        obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ :=
          hOK _ (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRLen hPairEnc)
        dsimp only [FlatSessionPrologueCore.relocQNextCfg] at hT'
        simp only [hF1, hF2, and_self, hT', ↓reduceIte]
        rw [show qP1 + qP2 - qP2' = (qP1_0 - qP_u) + (qP2 - qP2') by omega]
        exact flatCliStage2R1Run_mprimQB S (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0)
          (wP1_0 := wP1_0) (qG_max := qG_max) hPostB hKB onHalt hOnHalt hHR1 hCR1 hDecInit hIPost

private theorem flatCliStage12_mprimQB :
    IsQueryBoundP (resMS (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx >>=
        flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
          qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
          Q_P2_tot qFuel₂ InvR1 InvPaused InvDone))
      flatMPrimPred (Q_P1_tot + Q_P2_tot) := by
  have hS2Fin : ∀ fuelA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁,
      InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (resMS (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost2 ws₂.game.decR flip b₁ snap₁ qF2 snap₂))
        flatMPrimPred (qP1 + qP2) :=
    fun fuelA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁ hIR1 hIP => by
      obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
      unfold flatCliStage2FinRun; rw [hLoad]
      simpa using flatCliStage2R1Run_mprimQB S (tR1_0 := tR1) (qP1_0 := qP1) (qG1_0 := qG1)
        (wP1_0 := wP1) (qG_max := qG_fin)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _
        (fun outFin _ _ _ _ _ _ _ _ _ _ sn2' _ _ hIP' =>
          isQueryBoundP_mono_nat
            (flatCliStage2R2Fin_mprimQB S (decodeOrDefault false outFin) (S.hR2PostToFin _ _ _ _ _ _ hIP')) (by omega))
        hHFin (hCFin c₀ hLoad) (.zero rem₁) hIP
  have hS2Adv : ∀ fuelA rem₀ c_A,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      ∀ qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂,
        InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
        IsQueryBoundP (resMS (flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost2
            ws₂.game.decR flip fuelA c_A qFA snap₁ qF2 snap₂)) flatMPrimPred (qP1 + qP2) := by
    refine advLoop_ind S _ ?_ ?_
    · intro fA rem₀ c_A ptr0 len0 outR0 outLen0 g0q hp hPre0 hFit0 hDec0 hLen0 hPos0 _ hStep
        qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP
      unfold flatCliStage2AdvLoop; simp only [hp, hPre0, hFit0, hDec0, ↓reduceIte]
      cases qFA with
      | zero => exact hS2Fin 0 tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ false hIR1 hIP
      | succ qFA' =>
          obtain ⟨⟨c_R1_0, hLoad1, hHH1⟩, hCH1⟩ := S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos0 hLen0
          rw [hLoad1, ← Nat.sub_zero qP1]
          exact flatCliStage2R1Run_mprimQB S (tR1_0 := tR1) (qP1_0 := qP1) (qG1_0 := qG1)
            (wP1_0 := wP1) (qG_max := qG_step g0q)
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
            (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hPos0 hLen0) _
            (fun _ c_R1' tU qP qG wP qF2' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' => by
              obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
              obtain ⟨hF1, hF2, hT0', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen0 hPair0)
              simp only [hF1, hF2, and_self, hT0', ↓reduceIte]
              exact hIH qFA' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) qF2' tR2' qP2' wP2' rem₁'
                ⟨c_R1'.data, c_R1'.touched⟩ sn2' (hIR1Next rem₁' hDec1') hIP')
            hHH1 (hCH1 c_R1_0 hLoad1) (.zero rem₁) hIP
    · intro fA rem₀ c_A instr hp hNQ hNF hNext _ qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP
      rw [flatCliStage2AdvLoop_nonquery hp hNQ]
      refine isQueryBoundP_ramStepWithin_nonquery_transfer G₀ (ans₁ := ans_A)
        (by intro u h; simp at h) (by intro _ _ _ _; rw [hp]; simp [hNQ]) fun st hSt0 => ?_
      cases st with
      | fault => exact absurd hSt0 hNF
      | halt out _ => exact hS2Fin qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ (decodeOrDefault false out) hIR1 hIP
      | next c_A' => exact hNext c_A' hSt0 qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP
  refine flatCliStage1Raw_qb S true _ (fun _ => by simp [flatCliStage2Raw, simulateQ_pure])
    (fun _ b₂ sn2 _ _ _ _ hV => by
      unfold flatCliStage2Raw
      have hEx : ∃ t q wp, FlatCliDoneValid Q_P2_tot InvDone sn2 t q wp := ⟨_, _, _, hV⟩
      simp only [hEx, ↓reduceIte]
      exact isQueryBoundP_mono_nat (flatCliStage2R2Fin_mprimQB S b₂ (S.hR2DoneToFin _ _ _ _ hV.2)) (by omega))
    (fun _ g1q sn2 c f ptr len outR outLen _ _ _ _ _ _ _ _ _ hV => by
      unfold flatCliStage2Raw
      have hEx : ∃ a b c' d e f' g h, FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot
          Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot InvR1 InvPaused
          g1q sn2 c f ptr len outR outLen a b c' d e f' g h := ⟨_, _, _, _, _, _, _, _, hV⟩
      simp only [hEx, ↓reduceIte]
      obtain ⟨_, _, _, _, _, _, hIPau, _, _, _, hqPEq, _, _, hOK⟩ := hV
      exact flatCliStage2_pausedRes_mprimQB S hqPEq
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        hIPau hOK _ _ (fun _ => rfl) (fun _ _ _ => rfl)
        fun _ c_R1_end tU qP' qG' wP' qF2' rem₁'' tR2'' qP2'' wP2'' sn2'' hPost1 hDec1' hIP' => by
          obtain ⟨c_A0, hLoadA, hHA0⟩ := S.hAdvHalts; rw [hLoadA]
          exact hS2Adv T_A counts0 c_A0 hHA0 (S.hAdvCanon c_A0 hLoadA) (S.hAdvKind c_A0 hLoadA)
            qFuelA (T_R1_tot - tU) (Q_P1_tot - qP') (Q_G1_tot - qG') (W_P1_tot - wP')
            qF2' tR2'' qP2'' wP2'' rem₁'' ⟨c_R1_end.data, c_R1_end.touched⟩ sn2''
            (hPost1.2.2.2.2.2 rem₁'' hDec1') hIP')
    (fun _ g1q sn2 c f ptr len outR outLen _ g0q c_A fA qFA ptr0 len0 outR0 outLen0 _
      _ _ _ _ _ _ _ _ _ hV => by
      unfold flatCliStage2Raw
      have hEx : ∃ a b c' d e f' g h i, FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A
          ans_A p_A kindOf0 R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
          g1q sn2 c f ptr len outR outLen g0q c_A fA qFA ptr0 len0 outR0 outLen0 a b c' d e f' g h i :=
        ⟨_, _, _, _, _, _, _, _, _, hV⟩
      simp only [hEx, ↓reduceIte]
      obtain ⟨_, _, hIPau, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, _, _, _, _, _, _, hqPEq, _, _, _, hOK⟩ := hV
      exact flatCliStage2_pausedRes_mprimQB S hqPEq
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        hIPau hOK _ _ (fun _ => rfl) (fun _ _ _ => rfl)
        fun _ c_R1_end tU qP' qG' wP' qF2' rem₁'' tR2'' qP2'' wP2'' sn2'' hPost1 hDec1' hIP' => by
          obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
          obtain ⟨hFA1, hFA2, hTA', _, hHA', hCA', hKA'⟩ :=
            hAdvOK _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen0 hPair0)
          simp only [hFA1, hFA2, and_self, hTA', ↓reduceIte]
          exact hS2Adv fA _ _ hHA' hCA' hKA' qFA (tR1_0 - tU) (qP1_0 - qP') (qG1_0 - qG') (wP1_0 - wP')
            qF2' tR2'' qP2'' wP2'' rem₁'' ⟨c_R1_end.data, c_R1_end.touched⟩ sn2''
            (hIR1Next rem₁'' hDec1') hIP')
    (fun _ g1q sn2 c f ptr len outR outLen _ _ _ _ _ _ _ _ _ _ hV => by
      unfold flatCliStage2Raw
      have hEx : ∃ a b c' d e f' g h, FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1
          kindOf1 qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q sn2 c f ptr len outR outLen a b c' d e f' g h :=
        ⟨_, _, _, _, _, _, _, _, hV⟩
      simp only [hEx, ↓reduceIte]
      obtain ⟨_, _, hIPau, _, _, _, _, _, _, _, _, _, _, hqPEq, _, _, _, hOK⟩ := hV
      exact flatCliStage2_pausedRes_mprimQB S hqPEq
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        hIPau hOK _ _ (fun _ => rfl) (fun _ _ _ => rfl)
        fun outFin _ _ _ _ _ _ _ _ _ _ sn2'' _ _ hIP' =>
          isQueryBoundP_mono_nat
            (flatCliStage2R2Fin_mprimQB S (decodeOrDefault false outFin) (S.hR2PostToFin _ _ _ _ _ _ hIP')) (by omega))

theorem flatCliProl_prefixQueries_le_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {γ : Type}
    (K : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (resMS (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
          qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
          Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal)) (K o))
        (flatPrefPredSum w ℓ Pt W_leaf) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal))
      (flatCliStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx >>= K))
      (flatPrefPredSum w ℓ Pt W_leaf) (Q_P1_tot + Q_P2_tot) :=
  isQueryBoundP_flatLiftStage1ToOut_bind_adv W_leaf _ _ _ K
    (flatCliStage1Raw_zero_inr S) (flatCliStage12_mprimQB S) hK

theorem flatCliProl_prefixQueries_le_coin {γ : Type}
    (K : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + HybS0 w ℓ Pt) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (resMS (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
          qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
          Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)) (K o))
        (flatPrefPredCoin w ℓ Pt) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
      (flatCliStage1Comp (hybLiftMP_coin (Pt := Pt) w ℓ) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx >>= K))
      (flatPrefPredCoin w ℓ Pt) (Q_P1_tot + Q_P2_tot) :=
  isQueryBoundP_flatLiftStage1ToOut_bind_coin _ _ _ K
    (flatCliStage1Raw_zero_inr S) (flatCliStage12_mprimQB S) hK

/-! ### Honest-Semantics Bridges (Unified Stage-1 Eq+Support & Stage-2) -/

section Honest

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {HPre : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  {HPaused : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  (MP : ModelPrimBundle ℓ Pt)
  (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)

include MP hPtLe hP hSpqr

local notation "simSess" => simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
local notation "simG1" => simulateQ (simMPrimAdv ℓ Pt MP G₁)
local notation "resSess" => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
local notation "toMid" => Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁)
local notation "validH" => FlatCliStage2ValidH (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A
  kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
  qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot InvR1 InvPaused InvDone HPaused

/-- Unified Stage-1 `R₁`-phase honest correspondence AND support invariant proved in one traversal. -/
private theorem flatCliStage1R1Run_honest_both
    (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
      InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
      0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ support (resSess (simSess (evalRAMPhase (spec := specMS) w RAMMacros.none R₂.handlePreP
          (fPre2 gq) snap (BitCodec.encode gq)))),
        match p.1 with
        | [] => False
        | true :: _ => HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2
        | false :: _ => HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2)
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKindB : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + specMS) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + specMS) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + specMG) Bool)
    (hPauseEq : ∀ g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1,
      toMid <$> simSess (onPause g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1) =
        pure (decodeOrDefault dfltCtx chBits, .paused g1q snap₂' fun ans₁ =>
          simG1 (r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c ptr1 len1 outR1 outLen1 g1q ans₁ >>= tail)))
    (hPauseOK : ∀ g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1
      qP_u qG_u wP_u tR2' qP2' wP2' rem₁',
      c.time ≤ tR1_0 → qP_u ≤ qP1_0 → qG_u + 1 ≤ qG1_0 → wP_u ≤ wP1_0 → qP2' ≤ Q_P2_tot →
      InvPaused g1q rem₁' tR2' qP2' wP2' snap₂' → HPaused g1q rem₁' snap₂' →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁' post₁ →
      ∀ o ∈ support (resSess (simSess (onPause g1q chBits snap₂' c fuelR1 ptr1 len1 outR1 outLen1 k1))),
        validH o)
    (hHaltBoth : ∀ out c' qP qG wP qF1' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      qP2' ≤ Q_P2_tot → InvPre qF1' rem₁' tR2' qP2' wP2' snap₂' → HPre qF1' rem₁' snap₂' →
      eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess (onHalt out c' qF1' snap₂'))
        (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
          R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut (simG1 (tail (out, ⟨c'.data, c'.touched⟩))) qF1' snap₂')) ∧
      ∀ o ∈ support (resSess (simSess (onHalt out c' qF1' snap₂'))), validH o)
    {fuelR1 qP qG wP qF1 tR2 qP2 wP2 : ℕ} {rem₁ : Fin K₁ → ℕ} {c : RAMCfg R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hH : ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG (fun s => ∀ x ∈ s, x < bankSz w) post₁ fuelR1 qP qG wP c)
    (hC : ramCanonQueriesWhere specMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ budMG fuelR1 c)
    (hDecR1 : RemDecN g1KindOK qG rem₁_0 rem₁) (hqP2 : qP2 ≤ Q_P2_tot)
    (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 snap₂) (hHPre : HPre qF1 rem₁ snap₂) :
    let run := flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPre2 ws₂.game.decR onPause
      (fun snap₂' => do
        let (chBits, snap₂'') ← evalRAMPhase (spec := specMS) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
        pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
      (pure (zeroPrefixCtx, .aborted)) onHalt fuelR1 c qF1 snap₂
    eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess run)
      (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
        R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
        (simG1 (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail)) qF1 snap₂)) ∧
    ∀ o ∈ support (resSess (simSess run)), validH o := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  refine r1Run_ind S hPostB hKindB
    (fun fuelR1 _ _ _ rem₁ c => ∀ qF1 tR2 qP2 wP2 snap₂, qP2 ≤ Q_P2_tot →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      let run := flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPre2 ws₂.game.decR onPause
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := specMS) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted)) onHalt fuelR1 c qF1 snap₂
      eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess run)
        (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
          R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
          (simG1 (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail)) qF1 snap₂)) ∧
      ∀ o ∈ support (resSess (simSess run)), validH o)
    ?_ ?_ ?_ fuelR1 qP qG wP rem₁ c hH hC hDecR1 qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHPre
  · intro f qP qG wP rem₁ c ptr len outR outLen pq rem hp hPre hFit hDec _ hStep
      qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP
    refine ⟨?_, fun o ho => ?_⟩
    · rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simulateQ_bind, simulateQ_spec_query]
      unfold flatCliStage1R1Run
      simp only [hp, hPre, hFit, hDec, ↓reduceIte, map_eq_bind_pure_comp, simulateQ_bind,
        simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp, runRAMStage1Loop_liftComp_bind,
        simulateQ_simMPrimAdv_liftComp_unif, bind_assoc]
      unfold eqOnAnsAt; simp only [simulateQ_bind, simulateQ_restrictAnsAt_liftComp_unif]
      refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
      have haS : a ∈ support ((primImpl MP.P +
          sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
        rwa [support_liftComp] at ha
      obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep a (hMp pq a haS)
      simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT1, ↓reduceIte]
      have hL := (hIH qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP).1
      unfold eqOnAnsAt at hL; simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hL
    · unfold flatCliStage1R1Run at ho
      simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind, simulateQ_spec_query,
        simMPrimAdv_inl_eq_liftComp, simulateQ_restrictAnsAt_liftComp_unif] at ho
      rcases (mem_support_bind_iff _ _ _).1 ho with ⟨a, ha, ho'⟩
      have haS : a ∈ support ((primImpl MP.P +
          sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
        rwa [support_liftComp] at ha
      obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep a (hMp pq a haS)
      simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT1, ↓reduceIte] at ho'
      exact (hIH qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP).2 o ho'
  · intro f qP qG wP rem₁ c ptr len outR outLen g1q rem hp hPre hFit hDec _ hG1Len
      hTLe hqPLe hqGLe hwPLe _ hPos _ hPausedOK hStep qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP
    cases qF1 with
    | zero =>
        refine ⟨?_, fun o ho => ?_⟩
        · rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simulateQ_bind, simulateQ_spec_query]
          change eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess (flatCliStage1R1Run _ _ _ _ _ _ _ _ _ _ _ _ _ _))
            (simSess (runRAMStage1Loop _ _ _ _ _ _ _ _ _ ((OracleSpec.query (spec := unifSpec + G₁) (.inr g1q) :
              OracleComp (unifSpec + G₁) _) >>= fun ans₁ => simG1 (r1PhaseQueryCont _ _ _ _ _ _ _ _ _ _ ans₁ >>= tail)) 0 snap₂))
          unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_zero]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hAOutDef, S.hWire2.hAOutEnc,
            S.hWire2.hChDec, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; rfl
        · unfold flatCliStage1R1Run at ho
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind] at ho
          rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨chBits, snap₂''⟩, hres, ho'⟩
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
          have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
          obtain ⟨tU, qP', _, wP', _, _, hqP', _, _, hDone⟩ :=
            support_evalRAMPhase_of_haltsFlat (S.hR2CD 0 rem₁ tR2 qP2 wP2 snap₂ false hIP).1 (chBits, snap₂'') hInS
          exact ⟨tR2 - tU, qP2 - qP', wP2 - wP', by omega, hDone⟩
    | succ qF1' =>
        refine ⟨?_, fun o ho => ?_⟩
        · rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simulateQ_bind, simulateQ_spec_query]
          change eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess (flatCliStage1R1Run _ _ _ _ _ _ _ _ _ _ _ _ _ _))
            (simSess (runRAMStage1Loop _ _ _ _ _ _ _ _ _ ((OracleSpec.query (spec := unifSpec + G₁) (.inr g1q) :
              OracleComp (unifSpec + G₁) _) >>= fun ans₁ => simG1 (r1PhaseQueryCont _ _ _ _ _ _ _ _ _ _ ans₁ >>= tail))
              (qF1' + 1) snap₂))
          unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_succ]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hGameEnc, map_eq_bind_pure_comp,
            simulateQ_bind, bind_assoc]
          unfold eqOnAnsAt; simp only [simulateQ_bind]
          refine oracleComp_bind_congr_support _ _ _ fun ⟨outBits, snap₂'⟩ hres => ?_
          have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
          obtain ⟨tU, qP', _, wP', _, _, hqP', _, hMatch⟩ :=
            support_evalRAMPhase_of_haltsFlat (S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hPos hG1Len).1
              (outBits, snap₂') hInS
          have hNA := hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hHP hPos hG1Len (outBits, snap₂') hres
          cases outBits with
          | nil => exact False.elim hNA
          | cons b rest =>
              cases b with
              | true =>
                  have hP := hPauseEq g1q rest snap₂' c f ptr len outR outLen
                    ((advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c.pc))
                  dsimp only; rw [← simulateQ_bind, ← map_eq_bind_pure_comp, hP,
                    simulateQ_pure, simulateQ_pure, simulateQ_pure, S.hWire2.hChDec]
                  simp only [simulateQ_bind]; rfl
              | false =>
                  rcases hMatch with ⟨hRLen, hPairEnc, hInvNext⟩
                  obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₁) hRLen hPairEnc)
                  simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT1, ↓reduceIte]
                  have hL := (hIH qF1' (tR2 - tU) (qP2 - qP') (wP2 - wP') snap₂' (by omega) hInvNext hNA).1
                  unfold eqOnAnsAt at hL
                  simpa only [r1PhaseQueryCont, hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT1,
                    ↓reduceIte, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hL
        · unfold flatCliStage1R1Run at ho
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind] at ho
          rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨outBits, snap₂'⟩, hres, ho'⟩
          have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
          obtain ⟨tU, qP', _, wP', _, _, hqP', _, hMatch⟩ :=
            support_evalRAMPhase_of_haltsFlat (S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hPos hG1Len).1
              (outBits, snap₂') hInS
          have hNA := hPreNoAb qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hHP hPos hG1Len (outBits, snap₂') hres
          cases outBits with
          | nil => exact False.elim hNA
          | cons b rest =>
              cases b with
              | true =>
                  exact hPauseOK g1q rest snap₂' c f ptr len outR outLen
                    ((advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c.pc))
                    qP qG wP (tR2 - tU) (qP2 - qP') (wP2 - wP') _
                    hTLe hqPLe hqGLe hwPLe (by omega) hMatch.2.2 hNA hPausedOK o ho'
              | false =>
                  rcases hMatch with ⟨hRLen, hPairEnc, hInvNext⟩
                  obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₁) hRLen hPairEnc)
                  simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hT1, ↓reduceIte] at ho'
                  exact (hIH qF1' (tR2 - tU) (qP2 - qP') (wP2 - wP') snap₂' (by omega) hInvNext hNA).2 o ho'
  · intro f qP qG wP rem₁ c instr hp hNQ hNF hNext hHalt qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP
    refine ⟨?_, fun o ho => ?_⟩
    · rw [flatCliStage1R1Run_nonquery hp hNQ, r1PhaseContOfCfg_at_nonquery]
      exact ramStepWithin_nonquery_bind_congr specMG specMS (ans₁ := budMG)
        (fun X => resSess (toMid <$> simSess X))
        (fun Y => resSess (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none
          R₂.handlePreP fPre2 R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut (simG1 (Y >>= tail)) qF1 snap₂)))
        _ _ hp hNQ hNF
        (fun n k₂ k₁ hk => by
          simp only [bind_assoc, simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
          simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
          exact bind_congr fun v => by simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hk v)
        (fun c' hInS => (hNext c' hInS qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP).1)
        (fun out c' hInS => by
          simp only [pure_bind]
          exact (hHaltBoth out c' qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂
            (hHalt out c' hInS).1 (hHalt out c' hInS).2 hqP2 hIP hHP).1)
    · have hNoQ : ∀ ptr len outR outLen, p₁[c.pc]? ≠ some (.query ptr len outR outLen) :=
        fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
      rw [flatCliStage1R1Run_nonquery hp hNQ, simulateQ_bind, simulateQ_bind] at ho
      obtain ⟨st, hst, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
      have hInS : st ∈ supportAnsAt (spec := specMG) budMG
          (ramStepWithin (spec := specMG) w RAMMacros.none T₁ p₁ c) := by
        rw [← supportAnsAt_ramStepWithin_nonquery_eq specMS specMG _ _ hNoQ]
        exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
      cases st with
      | fault => exact absurd hInS hNF
      | next c' => exact (hNext c' hInS qF1 tR2 qP2 wP2 snap₂ hqP2 hIP hHP).2 o ho'
      | halt out c' => exact (hHaltBoth out c' qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂
          (hHalt out c' hInS).1 (hHalt out c' hInS).2 hqP2 hIP hHP).2 o ho'

/-- Unified Stage-1 honest correspondence AND support invariant (`probComp_eq` ∧ `support_inv`). -/
theorem flatCli_honest_stage1_both
    (hInitH : ∀ p ∈ support (resSess (simSess
        (evalRAMPhase (spec := specMS) w RAMMacros.none R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []))),
      HPre qFuel₁ counts1 p.2)
    (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq,
      InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
      0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ support (resSess (simSess (evalRAMPhase (spec := specMS) w RAMMacros.none R₂.handlePreP
          (fPre2 gq) snap (BitCodec.encode gq)))),
        match p.1 with
        | [] => False
        | true :: _ => HPaused gq (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2
        | false :: _ => HPre fuel (Function.update rem (kindOf1 gq) (rem (kindOf1 gq) - 1)) p.2) :
    (toMid <$> stageOneAsProbComp (simSess (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)) =
      stageOneAsProbComp (simSess (R₂.eval1Kernel w RAMMacros.none ws₂
        (fun _ => simG1 (R₁.evalKernel w RAMMacros.none ws₁
          (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
        () qFuel₁))) ∧
    (∀ o ∈ support (resSess (simSess (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))),
      validH o) := by
  have hFin : ∀ fuelA_r tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ b₁ snap₁ snap₂,
      qP1 ≤ Q_P1_tot → InvR1 fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
      let run := flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂ fPre2
        ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂
      eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess run)
        (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
          R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
          (simG1 do
            let (outFin, _) ← evalRAMPhase (spec := specMG) w RAMMacros.none R₁.finishP R₁.tFin snap₁ (ws₁.cAOut.encode b₁)
            pure (ws₁.cOut.decodeOut outFin)) qF1 snap₂)) ∧
      ∀ o ∈ support (resSess (simSess run)), validH o :=
    fun fuelA_r tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ b₁ snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP => by
      obtain ⟨⟨c₀, hLoad, hRun⟩, hCan⟩ := S.hR1Fin fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
      dsimp only; unfold flatCliStage1FinRun; rw [hLoad, S.hWire1.hAOutEnc b₁, evalRAMPhase_eq_r1Cont hLoad]
      exact flatCliStage1R1Run_honest_both S MP hPtLe hP hSpqr hPreNoAb
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _ _ (fun p => pure (ws₁.cOut.decodeOut p.1))
        (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
        (fun _ _ _ _ _ _ _ _ _ _ qP_u qG_u wP_u tR2' qP2' wP2' rem₁' hCT _ _ _ hqP2' hInvP hHPau hPR1 o'' ho'' => by
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
          exact ⟨rem₁', tR1 - _, qP1 - qP_u, qG1 - (qG_u + 1), wP1 - wP_u, tR2', qP2', wP2',
            ⟨by omega, hqP2', hInvP, tR1, qP1, qG1, wP1, qP_u, qG_u, wP_u, rem₁, hCT, rfl, by omega, hqP1, by omega, by omega, hPR1⟩, hHPau⟩)
        (fun out _ _ _ _ qF1' rem₁' tR2' qP2' wP2' snap₂' _ _ _ hIP' _ =>
          ⟨by unfold eqOnAnsAt; simp only [simulateQ_pure, runRAMStage1Loop, OracleComp.construct_pure,
                S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hChDec, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc, pure_bind]; rfl,
           fun o'' ho'' => by
            simp only [simulateQ_bind] at ho''
            rcases (mem_support_bind_iff _ _ _).1 ho'' with ⟨⟨chBits, snap₂''⟩, hres, ho'''⟩
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'''; subst ho'''
            have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
            obtain ⟨tU, qP', _, wP', _, _, hqP', _, _, hDone⟩ :=
              support_evalRAMPhase_of_haltsFlat (S.hR2CD qF1' rem₁' tR2' qP2' wP2' snap₂' (decodeOrDefault false out) hIP').1
                (chBits, snap₂'') hInS
            exact ⟨tR2' - tU, qP2' - qP', wP2' - wP', by omega, hDone⟩⟩)
        hRun (hCan c₀ hLoad) (.zero rem₁) hqP2 hIP hHP
  have hAdv : ∀ fuelA rem₀ c_A,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      ∀ qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂,
        qP1 ≤ Q_P1_tot → InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
        qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → HPre qF1 rem₁ snap₂ →
        let run := flatCliStage1AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁ fStep1 ws₁.game.decR
          R₂ fPre2 ws₂.game.decR dfltCtx fuelA c_A qFA snap₁ qF1 snap₂
        eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess run)
          (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
            R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
            (simG1 (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
              (advContOfCfg (G := G₀) w T_A p_A dOut fuelA c_A) qFA snap₁)) qF1 snap₂)) ∧
        ∀ o ∈ support (resSess (simSess run)), validH o := by
    refine advLoop_ind S _ ?_ ?_
    · intro fA rem₀ c_A ptr len outR outLen g0q hp hPre hFit hDec hLen hPos hAdvOK hStep
        qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP
      dsimp only; rw [advContOfCfg_at_query hp hPre hFit hDec]
      cases qFA with
      | zero =>
          unfold flatCliStage1AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_zero]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire1.hAOutDef]
          exact hFin 0 tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ false snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP
      | succ qFA' =>
          obtain ⟨⟨c_R1_0, hLoad1, hHR1⟩, hCan1⟩ := S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos hLen
          unfold flatCliStage1AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_succ]
          simp only [hp, hPre, hFit, hDec, hLoad1, ↓reduceIte, S.hWire1.hGameEnc, bind_assoc]
          rw [evalRAMPhase_eq_r1Cont hLoad1]
          exact flatCliStage1R1Run_honest_both S MP hPtLe hP hSpqr hPreNoAb
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
            (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hPos hLen) _ _
            (fun p => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
              (advQueryCont w T_A p_A dOut fA c_A ptr len outR outLen g0q (ws₁.game.decR g0q p.1)) qFA' p.2)
            (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
            (fun _ _ _ _ _ _ _ _ _ _ qP_u qG_u wP_u tR2' qP2' wP2' rem₁' hCT _ _ _ hqP2' hInvP hHPau hPR1 o'' ho'' => by
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
              exact ⟨_, rem₁', tR1 - _, qP1 - qP_u, qG1 - (qG_u + 1), wP1 - wP_u, tR2', qP2', wP2',
                ⟨by omega, hqP2', hInvP, hAdvOK, tR1, qP1, qG1, wP1, qP_u, qG_u, wP_u, rem₁, hCT, rfl, by omega, hqP1, by omega, by omega, hPR1⟩, hHPau⟩)
            (fun _ c_R1' qP_u qG_u wP_u qF1' rem₁' tR2' qP2' wP2' snap₂' hPost1 hDec' hqP2' hIP' hHP' => by
              obtain ⟨_, hqP_u, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPost1
              obtain ⟨hF1, hF2, hTA', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen hPairEnc)
              dsimp only [advQueryCont]
              simp only [hF1, hF2, and_self, FlatSessionPrologueCore.relocQNextCfg, hTA', ↓reduceIte]
              exact hIH qFA' (tR1 - c_R1'.time) (qP1 - qP_u) (qG1 - qG_u) (wP1 - wP_u)
                qF1' tR2' qP2' wP2' rem₁' ⟨c_R1'.data, c_R1'.touched⟩ snap₂' (by omega)
                (hIR1Next rem₁' hDec') hqP2' hIP' hHP')
            hHR1 (hCan1 c_R1_0 hLoad1) (.zero rem₁) hqP2 hIP hHP
    · intro fA rem₀ c_A instr hp hNQ hNF hNext hHalt qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP
      dsimp only; refine ⟨?_, fun o' ho' => ?_⟩
      · rw [flatCliStage1AdvLoop_nonquery hp hNQ, advContOfCfg_at_nonquery]
        exact ramStepWithin_nonquery_bind_congr G₀ specMS (ans₁ := ans_A)
          (fun X => resSess (toMid <$> simSess X))
          (fun Y => resSess (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none
            R₂.handlePreP fPre2 R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
            (simG1 (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ Y qFA snap₁)) qF1 snap₂)))
          _ _ hp hNQ hNF
          (fun n k₂ k₁ hk => by
            unfold r1TailFromLoop
            simp only [bind_assoc, runRAMHandleLoop_rand, simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
            simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
            exact bind_congr fun v => by
              simpa only [r1TailFromLoop, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
          (fun c_A' hInG => (hNext c_A' hInG qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP).1)
          (fun outBits c_A' hInG => by
            obtain ⟨y, _, hDecY⟩ := hHalt outBits c_A' hInG
            have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
            dsimp only; rw [hDecY, hDecEq]; unfold r1TailFromLoop
            simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
            exact (hFin qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ y snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP).1)
      · have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        rw [flatCliStage1AdvLoop_nonquery hp hNQ, simulateQ_bind, simulateQ_bind] at ho'
        obtain ⟨st, hst, ho''⟩ := (mem_support_bind_iff _ _ _).1 ho'
        have hInG : st ∈ supportAnsAt (spec := G₀) ans_A (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) := by
          rw [← supportAnsAt_ramStepWithin_nonquery_eq specMS G₀ _ _ hNoQ]
          exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
        cases st with
        | fault => exact absurd hInG hNF
        | next c_A' => exact (hNext c_A' hInG qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₁ snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP).2 o' ho''
        | halt out _ => exact (hFin qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ (decodeOrDefault false out) snap₁ snap₂ hqP1 hIR1 hqP2 hIP hHP).2 o' ho''
  obtain ⟨c_R1_0, hLoad1, hHR1⟩ := S.hR1Init.1
  obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
  have hInitStep : ∀ p ∈ support (resSess (simSess (evalRAMPhase (spec := specMS) w RAMMacros.none
      R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []))),
      let snap₂_0 := p.2
      let run := flatCliStage1R1Run w R₁.initP R₁.tInit R₂ fPre2 ws₂.game.decR
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits, .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := specMS) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted))
        (fun _ c_R1' qFuel₁' snap₂' =>
          flatCliStage1AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPre2
            ws₂.game.decR dfltCtx T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
        R₁.tInit c_R1_0 qFuel₁ snap₂_0
      eqOnAnsAt (spec := SessGA ℓ) ansSess (toMid <$> simSess run)
        (simSess (runRAMStage1Loop (W_chal₁ := specMS) w RAMMacros.none R₂.handlePreP fPre2
          R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut
          (simG1 (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w R₁.tInit R₁.initP R₁.tInit c_R1_0 >>=
            fun q => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
              (evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) qFuelA q.2)) qFuel₁ snap₂_0)) ∧
      ∀ o ∈ support (resSess (simSess run)), validH o := fun ⟨_, snap₂_0⟩ hres => by
    have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres
    obtain ⟨tU2, qP2, _, wP2, _, _, hqP2, _, hInv0⟩ := support_evalRAMPhase_of_haltsFlat S.hR2Init.1 (_, snap₂_0) hInS
    exact flatCliStage1R1Run_honest_both S MP hPtLe hP hSpqr hPreNoAb
      (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) S.hR1InitKindBound _ _ _
      (fun _ _ _ _ _ _ _ _ _ _ => by simp [FlatCliMid.toRAMMid, simulateQ_pure])
      (fun _ _ _ _ _ _ _ _ _ _ qP_u qG_u wP_u tR2' qP2' wP2' rem₁' hCT _ _ _ hqP2' hInvP hHPau hPR1 o'' ho'' => by
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho''; subst ho''
        exact ⟨rem₁', T_R1_tot - _, Q_P1_tot - qP_u, Q_G1_tot - (qG_u + 1), W_P1_tot - wP_u, tR2', qP2', wP2',
          ⟨hCT, by omega, by omega, by omega, hqP2', rfl, hInvP, qP_u, qG_u, wP_u, by omega, by omega, by omega, hPR1⟩, hHPau⟩)
      (fun _ c_R1' qP_u qG_u wP_u qF1' rem₁' tR2' qP2' wP2' snap₂' hPost0 hDec' hqP2' hIP' hHPre' => by
        rw [← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
        exact hAdv T_A counts0 c_A0 hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA)
          qFuelA (T_R1_tot - c_R1'.time) (Q_P1_tot - qP_u) (Q_G1_tot - qG_u) (W_P1_tot - wP_u)
          qF1' tR2' qP2' wP2' rem₁' ⟨c_R1'.data, c_R1'.touched⟩ snap₂' (by omega)
          (hPost0.2.2.2.2.2 rem₁' hDec') hqP2' hIP' hHPre')
      hHR1 (S.hR1Init.2 c_R1_0 hLoad1) (.zero counts1) (by omega) hInv0 (hInitH (_, snap₂_0) hres)
  refine ⟨?_, fun o ho => ?_⟩
  · refine stageOneAsProbComp_map_eq_of_eqOnAnsAt MP hPtLe hP hSpqr
      (dfltCtx, .done false (RAMSnapshot.empty R₂.r)) _ _ _ (flatCliStage1Raw_zero_inr S) ?_
    unfold flatCliStage1Raw MainSecurity.TwoStageRAMTransducer.eval1Kernel eqOnAnsAt
    simp only [S.hWire2.hIn1Enc, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
    refine oracleComp_bind_congr_support _ _ _ fun ⟨_, snap₂_0⟩ hres => ?_
    rw [hLoad1]; simp only [hLA]
    unfold MainSecurity.OracleRAMTransducer.evalKernel; simp only [S.hWire1.hInEnc]
    rw [evalRAMPhase_eq_r1Cont hLoad1]
    have hIH := (hInitStep (_, snap₂_0) hres).1
    unfold eqOnAnsAt r1TailFromLoop at hIH
    simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hIH
  · unfold flatCliStage1Raw at ho; simp only [simulateQ_bind] at ho
    rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨_, snap₂_0⟩, hres, ho'⟩
    rw [hLoad1] at ho'; simp only [hLA] at ho'
    exact (hInitStep (_, snap₂_0) hres).2 o ho'

/-! ### Stage-2 Honest-Semantics Bridge -/

section Stage2

variable {HPost : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
  (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
  (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂ ansSess ansPred
    InvPre InvPaused InvPost HPre HPaused HPost)

include ansPred hPredShort hNoAb

local notation "r2PostExec" => fun comp qF sn =>
  simSess (runRAMHandleLoop (W_chal := specMS) w RAMMacros.none
      R₂.handlePostP fPost2 ws₂.game ws₂.cAOut comp qF sn >>= fun p =>
    evalRAMPhase (spec := specMS) w RAMMacros.none
      R₂.finishP R₂.tFin (Prod.snd p) (ws₂.cAOut.encode (Prod.fst p) ++ ws₂.cIn₂.encode flip) >>= fun q =>
    pure (ws₂.cOut.decodeOut (Prod.fst q)))

private theorem flatCliStage2R1Run_honest_eq
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hKindB : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + specMG) Bool)
    (hHaltEq : ∀ out c' qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' → HPost qF2' rem₁' snap₂' →
      eqOnAnsPred (spec := SessGA ℓ) ansPred (simSess (onHalt out c' qF2' snap₂'))
        (r2PostExec (simG1 (tail (out, ⟨c'.data, c'.touched⟩))) qF2' snap₂'))
    {fuelR1 qP qG wP qF2 tR2 qP2 wP2 : ℕ} {rem₁ : Fin K₁ → ℕ} {c : RAMCfg R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (hH : ramRunHaltsFlat specMG w p₁ T₁ T₁ (bankSz w) budMG (fun s => ∀ x ∈ s, x < bankSz w) post₁ fuelR1 qP qG wP c)
    (hC : ramCanonQueriesWhere specMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ budMG fuelR1 c)
    (hDecR1 : RemDecN g1KindOK qG rem₁_0 rem₁)
    (hIP : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) (hHPost : HPost qF2 rem₁ snap₂) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simSess (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost2 ws₂.game.decR flip onHalt fuelR1 c qF2 snap₂))
      (r2PostExec (simG1 (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail)) qF2 snap₂) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  refine r1Run_ind S hPostB hKindB
    (fun fuelR1 _ _ _ rem₁ c => ∀ qF2 tR2 qP2 wP2 snap₂, InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      HPost qF2 rem₁ snap₂ →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simSess (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost2 ws₂.game.decR flip onHalt fuelR1 c qF2 snap₂))
        (r2PostExec (simG1 (r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c >>= tail)) qF2 snap₂))
    ?_ ?_ ?_ fuelR1 qP qG wP rem₁ c hH hC hDecR1 qF2 tR2 qP2 wP2 snap₂ hIP hHPost
  · intro f qP qG wP rem₁ c ptr len outR outLen pq rem hp hPre hFit hDec _ hStep qF2 tR2 qP2 wP2 snap₂ hIP hHP
    rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simMPrimAdv_inr_bind]
    unfold flatCliStage2R1Run
    simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind, simMPrimAdv_liftM_inl,
      simMPrimAdv_inl_eq_liftComp, runRAMHandleLoop_liftComp_bind,
      simulateQ_simMPrimAdv_liftComp_unif, bind_assoc]
    unfold eqOnAnsPred; simp only [simulateQ_bind, simulateQ_restrictAnsPred_liftComp_unif]
    refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
    have haS : a ∈ support ((primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq) := by
      rwa [support_liftComp] at ha
    obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep a (hMp pq a haS)
    simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
    have hL := hIH qF2 tR2 qP2 wP2 snap₂ hIP hHP
    unfold eqOnAnsPred at hL; simpa only [simulateQ_bind, bind_assoc] using hL
  · intro f qP qG wP rem₁ c ptr len outR outLen g1q rem hp hPre hFit hDec _ hG1Len _ _ _ _ _ hPos _ _ hStep
      qF2 tR2 qP2 wP2 snap₂ hIP hHP
    rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simMPrimAdv_inr_bind]
    have hSimG1 : simMPrimAdv ℓ Pt MP G₁ (.inr (.inr g1q)) =
        liftM (OracleSpec.query (spec := unifSpec + G₁) (.inr g1q)) := rfl
    rw [hSimG1]
    cases qF2 with
    | zero =>
        dsimp only; unfold flatCliStage2R1Run flatCliStage2R2Fin; rw [runRAMHandleLoop_query_zero]
        simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire2.hAOutDef,
          S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec, List.cons_append, List.nil_append]; rfl
    | succ qF2' =>
        dsimp only; unfold flatCliStage2R1Run; rw [runRAMHandleLoop_query_succ]
        simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hGameEnc, bind_assoc, simulateQ_bind]
        unfold eqOnAnsPred; simp only [simulateQ_bind]
        refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, snap₂'⟩ hres => ?_
        obtain ⟨hNEResp, hHPostNext⟩ := hNoAb.hPostNoAbort qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hHP hPos hG1Len _ hres
        have hInS := mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres
        obtain ⟨_, _, _, _, _, _, _, hMatch⟩ :=
          support_evalRAMPhase_of_haltsFlat (S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hPos hG1Len).1
            (respBits, snap₂') hInS
        cases respBits with
        | nil => exact absurd rfl hNEResp
        | cons b0 tl =>
            rcases hMatch with hNil | ⟨hRLen, hPairEnc, hInvNext⟩
            · cases hNil
            · obtain ⟨hF1, hF2, hT1, hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₁) hRLen hPairEnc)
              simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
              have hL := hIH qF2' _ _ _ snap₂' hInvNext hHPostNext
              unfold eqOnAnsPred at hL; simpa only [simulateQ_bind, bind_assoc] using hL
  · intro f qP qG wP rem₁ c instr hp hNQ hNF hNext hHalt qF2 tR2 qP2 wP2 snap₂ hIP hHP
    rw [flatCliStage2R1Run_nonquery hp hNQ, r1PhaseContOfCfg_at_nonquery]
    exact ramStepWithin_nonquery_bind_congr specMG specMS (ans₁ := budMG)
      (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (simSess X))
      (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (r2PostExec (simG1 (Y >>= tail)) qF2 snap₂))
      _ _ hp hNQ hNF
      (fun n k₂ k₁ hk => by
        simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query]
        exact bind_congr fun v => by simpa only [simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
      (fun c' hInS => hNext c' hInS qF2 tR2 qP2 wP2 snap₂ hIP hHP)
      (fun out c' hInS => by
        simp only [pure_bind]
        exact hHaltEq out c' qP qG wP qF2 rem₁ tR2 qP2 wP2 snap₂
          (hHalt out c' hInS).1 (hHalt out c' hInS).2 hIP hHP)

private theorem flatCliStage2_pausedRes_honest_eq
    {p₁ : RAMProgram R₁.r} {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qP_u qG_u wP_u qG_max tR2 qP2 wP2 fuelR1 : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁ rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r}
    (hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hInvP : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂) (hHP : HPaused g1q rem₁ snap₂)
    (hPR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (k : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + specMS) Bool)
    (hCons : ∀ b0 tl sn, k (b0 :: tl, sn) =
      let bits1 := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ : Σ q', (specMG).Range q')
      let ws1 := packBits w bits1
      if Fits w bits1.length ∧ Fits w (c_R1.data.regs outR1 + ws1.length) then
        if c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws1.length ≤ T₁ then
          flatCliStage2R1Run w p₁ T₁ R₂ fPost2 ws₂.game.decR flip onHalt fuelR1
            (cliQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits1) qFuel₂ sn
        else pure false
      else pure false)
    (tail : List Bool × RAMSnapshot R₁.r → OracleComp (unifSpec + specMG) Bool)
    (hHaltEq : ∀ out c' qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂',
      post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' → HPost qF2' rem₁' snap₂' →
      eqOnAnsPred (spec := SessGA ℓ) ansPred (simSess (onHalt out c' qF2' snap₂'))
        (r2PostExec (simG1 (tail (out, ⟨c'.data, c'.touched⟩))) qF2' snap₂')) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simSess (evalRAMPhase (spec := specMS) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip] >>= k))
      (simSess do
        let (respBits, snap₂') ← evalRAMPhase (spec := specMS) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ (ws₂.cIn₂.encode flip)
        let (b, snap₂'') ← runRAMHandleLoop (W_chal := specMS) w RAMMacros.none R₂.handlePostP fPost2 ws₂.game ws₂.cAOut
          (simG1 (r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c_R1 ptr1 len1 outR1 outLen1 g1q
            (ws₂.game.decR g1q respBits) >>= tail)) qFuel₂ snap₂'
        let (outBits, _) ← evalRAMPhase (spec := specMS) w RAMMacros.none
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
        have hT1e := hT1; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at hT1e
        dsimp only [r1PhaseQueryCont]; simp only [hF1, hF2, and_self, hT1, hT1e, ↓reduceIte]
        have hL := flatCliStage2R1Run_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
          hPostB hKindB onHalt tail hHaltEq hHR1 hCR1 hDecR1 hInvPost hHPost0
        unfold eqOnAnsPred at hL
        simpa only [simulateQ_bind, bind_assoc, S.hWire2.hIn2Enc, cliQNextCfg,
          FlatSessionPrologueCore.relocQNextCfg] using hL

theorem flatCli_honest_stage2_comp_eq_pred
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (hValid : validH o)
    (hSessQB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
        (simSess (R₂.eval2Kernel w RAMMacros.none ws₂
          (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)))
      (fun q => q.isRight = true) Q_G2_tot) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
          T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
          qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂
          InvR1 InvPaused InvDone o))
      (simSess (R₂.eval2Kernel w RAMMacros.none ws₂
        (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)) := by
  refine eqOnAnsPred_cap_lift_of_raw MP ?_ hSessQB
  have hFin : ∀ fuelA_r tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ b₁ snap₁ snap₂,
      InvR1 fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      HPost qF2 rem₁ snap₂ →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simSess (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost2 ws₂.game.decR flip b₁ snap₁ qF2 snap₂))
        (r2PostExec (simG1 do
          let (outFin, _) ← evalRAMPhase (spec := specMG) w RAMMacros.none R₁.finishP R₁.tFin snap₁ (ws₁.cAOut.encode b₁)
          pure (ws₁.cOut.decodeOut outFin)) qF2 snap₂) :=
    fun fuelA_r tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ b₁ snap₁ snap₂ hIR1 hIP hHP => by
      obtain ⟨⟨c₀, hLoad, hRun⟩, hCan⟩ := S.hR1Fin fuelA_r rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
      unfold flatCliStage2FinRun; rw [hLoad, S.hWire1.hAOutEnc b₁, evalRAMPhase_eq_r1Cont hLoad]
      exact flatCliStage2R1Run_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _ (fun p => pure (ws₁.cOut.decodeOut p.1))
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
          unfold flatCliStage2R2Fin eqOnAnsPred
          simp only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
            S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
            List.cons_append, List.nil_append])
        hRun (hCan c₀ hLoad) (.zero rem₁) hIP hHP
  have hAdv : ∀ fuelA rem₀ c_A,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      ∀ qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂,
        InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
        HPost qF2 rem₁ snap₂ →
        eqOnAnsPred (spec := SessGA ℓ) ansPred
          (simSess (flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁ fStep1 ws₁.game.decR
            R₂ fPost2 ws₂.game.decR flip fuelA c_A qFA snap₁ qF2 snap₂))
          (r2PostExec (simG1 (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
            (advContOfCfg (G := G₀) w T_A p_A dOut fuelA c_A) qFA snap₁)) qF2 snap₂) := by
    refine advLoop_ind S _ ?_ ?_
    · intro fA rem₀ c_A ptr len outR outLen g0q hp hPre hFit hDec hLen hPos _ hStep
        qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP hHP
      rw [advContOfCfg_at_query hp hPre hFit hDec]
      cases qFA with
      | zero =>
          unfold flatCliStage2AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_zero]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire1.hAOutDef]
          exact hFin 0 tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ false snap₁ snap₂ hIR1 hIP hHP
      | succ qFA' =>
          obtain ⟨⟨c_R1_0, hLoad1, hHR1⟩, hCan1⟩ := S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hPos hLen
          unfold flatCliStage2AdvLoop r1TailFromLoop; rw [runRAMHandleLoop_query_succ]
          simp only [hp, hPre, hFit, hDec, hLoad1, ↓reduceIte, S.hWire1.hGameEnc, bind_assoc]
          rw [evalRAMPhase_eq_r1Cont hLoad1]
          exact flatCliStage2R1Run_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
            (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hPos hLen) _
            (fun p => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
              (advQueryCont w T_A p_A dOut fA c_A ptr len outR outLen g0q (ws₁.game.decR g0q p.1)) qFA' p.2)
            (fun _ c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂' hPost1 hDec' hIP' hHP' => by
              obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPost1
              obtain ⟨hF1, hF2, hTA', hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen hPairEnc)
              dsimp only [advQueryCont]; simp only [hF1, hF2, and_self, hTA', ↓reduceIte]
              exact hIH qFA' _ _ _ _ qF2' tR2' qP2' wP2' rem₁' ⟨c_R1'.data, c_R1'.touched⟩ snap₂'
                (hIR1Next rem₁' hDec') hIP' hHP')
            hHR1 (hCan1 c_R1_0 hLoad1) (.zero rem₁) hIP hHP
    · intro fA rem₀ c_A instr hp hNQ hNF hNext hHalt qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP hHP
      rw [flatCliStage2AdvLoop_nonquery hp hNQ, advContOfCfg_at_nonquery]
      exact ramStepWithin_nonquery_bind_congr G₀ specMS (ans₁ := ans_A)
        (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (simSess X))
        (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (r2PostExec (simG1 (r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ Y qFA snap₁)) qF2 snap₂))
        _ _ hp hNQ hNF
        (fun n k₂ k₁ hk => by
          unfold r1TailFromLoop
          simp only [bind_assoc, runRAMHandleLoop_rand, simulateQ_bind, simulateQ_spec_query]
          exact bind_congr fun v => by simpa only [r1TailFromLoop, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
        (fun c_A' hInG => hNext c_A' hInG qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₁ snap₁ snap₂ hIR1 hIP hHP)
        (fun outBits c_A' hInG => by
          obtain ⟨y, _, hDecY⟩ := hHalt outBits c_A' hInG
          have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
          dsimp only; rw [hDecY, hDecEq]; unfold r1TailFromLoop
          simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
          exact hFin qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ y snap₁ snap₂ hIR1 hIP hHP)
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
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 := ⟨_, _, _, _, _, _, _, _, hV⟩
      rcases hV with ⟨_, _, _, _, _, _, hInvP, _, _, _, _, _, _, hPR1⟩
      obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, hLA, ↓reduceIte]
      exact flatCliStage2_pausedRes_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        fun _ c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hPost0 hDec' hIP' hHPost' => by
          rw [← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
          exact hAdv T_A counts0 c_A0 hHA0 (S.hAdvCanon c_A0 hLA) (S.hAdvKind c_A0 hLA)
            qFuelA _ _ _ _ qF2' tR2' qP2' wP2' rem₁' ⟨c_R1'.data, c_R1'.touched⟩ snap₂''
            (hPost0.2.2.2.2.2 rem₁' hDec') hIP' hHPost'
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 k0 =>
      dsimp only [FlatCliStage2ValidH] at hValid
      obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hHP⟩ := hValid
      have hEx0 : ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
            R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 :=
        ⟨_, _, _, _, _, _, _, _, _, hV⟩
      rcases hV with ⟨_, _, hInvP, hAdvOK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPR1⟩
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, ↓reduceIte]
      exact flatCliStage2_pausedRes_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        fun _ c_R1' _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hPost1 hDec' hIP' hHPost' => by
          obtain ⟨_, _, _, _, _, hOutLen, hPairEnc0, hIR1Next⟩ := hPost1
          obtain ⟨hFA1, hFA2, hTA', _, hHANext, hCANext, hKANext⟩ :=
            hAdvOK _ (shortAnsAt_of_pair_encode_append (G := G₀) hOutLen hPairEnc0)
          dsimp only [advQueryCont]; simp only [hFA1, hFA2, and_self, hTA', ↓reduceIte]
          exact hAdv fuelA rem₀ _ hHANext hCANext hKANext qFuelA_rem _ _ _ _ qF2' tR2' qP2' wP2'
            rem₁' ⟨c_R1'.data, c_R1'.touched⟩ snap₂'' (hIR1Next rem₁' hDec') hIP' hHPost'
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      dsimp only [FlatCliStage2ValidH] at hValid
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, hHP⟩ := hValid
      have hEx0 : ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 := ⟨_, _, _, _, _, _, _, _, hV⟩
      rcases hV with ⟨_, _, hInvP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPR1⟩
      unfold flatCliStage2Raw MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]; simp only [hEx0, ↓reduceIte]
      exact flatCliStage2_pausedRes_honest_eq S MP hPtLe hP hSpqr ansPred hPredShort hNoAb
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hInvP hHP hPR1 _ _ (fun _ _ _ => rfl) _
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
          unfold flatCliStage2R2Fin eqOnAnsPred
          simp only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
            S.hWire1.hOutDec, S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
            List.cons_append, List.nil_append]

end Stage2

end Honest

end FlatCliSemAll

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem2
