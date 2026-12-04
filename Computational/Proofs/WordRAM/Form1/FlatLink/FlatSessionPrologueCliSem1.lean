/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, FlatCliSpec appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import flatCliStage1Raw, flatCliStage1Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliStage2Raw appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import flatMPrimPred, flatSessPred, flatPrefPredSum, flatPrefPredCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybLiftMP_adv, hybLiftMP_coin appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim -- proof-setup: allow-public-import hybChainOfSum, hybChainOfId appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose

/-!
# Flat Bank-`0..3` CLI 2-Stage Query-Bound Bridges (`FlatSessionPrologueCliSem1`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides all Stage-1 and combined Stage-1 + Stage-2 query bounds connecting the 2-stage CLI flat
prologue (`A → R₁ → R₂`) into `FlatSessBaseEnv`:
1. `flatCliProl_noChal_adv`, `flatCliProl_noChain_adv`, `flatCliProl_noChain_coin`:
   Stage-1 prologue emits `0` challenge and `0` chain (`SessPrim`) queries.
2. `flatCliStage1Raw_zero_inr`:
   Raw Stage-1 CLI computation emits `0` `SessGA` queries under `restrictAnsAt`.
3. `flatCliProl_prefixQueries_le_adv`, `flatCliProl_prefixQueries_le_coin`:
   End-to-end prefix query bound `Q_P1_tot + Q_P2_tot` for `flatCliStage1Comp >>= K`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere
  ramRunHaltsAt ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (adv_query_step_next
  isQueryBoundP_bind_zero_left isQueryBoundP_ramStepWithin_nonquery pc_isSome_of_noFault
  r1_query_step_next ramKindBudgetAt_step_nonquery ramKindBudgetAt_step_query
  shortAnsNonemptyAt_sum supportAnsAt_ramStepWithin_nonquery_eq support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (clsPredTwoSum)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybLiftMP_adv
  hybLiftMP_coin hybS0CapBudget)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (ramRunHaltsFlat
  ramRunHaltsFlat_counters_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (
  flatLiftStage1_noChal_adv flatLiftStage1_noChain_adv flatLiftStage1_noChain_coin
  flatMPrimPred flatPrefPredCoin flatPrefPredSum flatSessPred
  isQueryBoundP_flatLiftStage1ToOut_bind_adv isQueryBoundP_flatLiftStage1ToOut_bind_coin
  isQueryBoundP_mprim_bind_evalRAMPhase_of_flat isQueryBoundP_ramStepWithin_nonquery_transfer
  isQueryBoundP_sess_zero_evalRAMPhase_of_flat ramRunHaltsFlat_exists_halt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliDoneValid FlatCliMid FlatCliPausedFinValid FlatCliPausedHandleValid
  FlatCliPausedInitValid FlatCliPausedR1OK FlatCliSpec RemDecN flatR1QBufOK remDecN_pos
  remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliStage1AdvLoop flatCliStage1Comp flatCliStage1FinRun flatCliStage1R1Run flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliStage2AdvLoop
  flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin flatCliStage2Raw)

/-! ## §1. Stage-1 Zero Challenge / Chain Bounds -/

section Stage1ZeroSimple

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt] {ℓ r_A w T_A qFuelA qFuel₁ : ℕ}

/-- Stage-1 `flatCliPrologue_adv` makes `0` challenge (`W_leaf`) queries. -/
theorem flatCliProl_noChal_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatCliStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 :=
  flatLiftStage1_noChal_adv _ _

/-- Stage-1 `flatCliPrologue_adv` makes `0` chain (`SessPrim`) queries. -/
theorem flatCliProl_noChain_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatCliStage1Comp (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfSum w ℓ Pt W_leaf t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_adv _ _

/-- Stage-1 `flatCliPrologue_coin` makes `0` chain (`SessPrim`) queries. -/
theorem flatCliProl_noChain_coin
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatCliStage1Comp (hybLiftMP_coin (Pt := Pt) w ℓ) w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      (fun q => liftPred (fun t => (hybChainOfId w ℓ Pt t).isSome) q = true) 0 :=
  flatLiftStage1_noChain_coin _ _

end Stage1ZeroSimple

/-! ## §2. Shared `FlatCliSpec` Context for `SessGA = 0` & Combined `MPrimGA` Bounds -/

section FlatCliSem1Spec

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

private theorem flatCliStage1R1Run_zero_inr
    {β : Type} {p₁ : RAMProgram R₁.r} {T_r1 qG_max : ℕ} {g1KindOK : Fin K₁ → Prop}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostG : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP → qG ≤ qG_max)
    (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (hOnPause : ∀ g1q ch sn2 c f p l o ol k,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onPause g1q ch sn2 c f p l o ol k)) flatSessPred 0)
    (hOnFZ : ∀ rem₁ tR2 qP2 wP2 sn2, InvPre 0 rem₁ tR2 qP2 wP2 sn2 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onFuelZero sn2)) flatSessPred 0)
    (hOnAbort : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) onAbort) flatSessPred 0)
    (hOnHalt : ∀ out c' tU qP qG wP qF1 rem₁ tR2 qP2 wP2 sn2,
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 sn2 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onHalt out c' qF1 sn2)) flatSessPred 0) :
    ∀ fuel qP qG wP qF1 tR2 qP2 wP2 rem₁ c_R1 snap₂,
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuel qP qG wP c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c_R1 →
      RemDecN g1KindOK qG rem₁_0 rem₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
          onPause onFuelZero onAbort onHalt fuel c_R1 qF1 snap₂))
        flatSessPred 0 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF1 tR2 qP2 wP2 rem₁ c_R1 snap₂ hH hC hDecN hIP
      have hNE1 := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      unfold flatCliStage1R1Run; rw [hp]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hStepNext⟩ := r1_query_step_next hp hH hC
          have hDecRes := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
          simp only [hPre, hFit, hDec, ↓reduceIte]
          cases q with
          | inl pq =>
              have hBs : unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) =
                  false :: BitCodec.encode pq := hDecRes
              rw [simulateQ_bind, simulateQ_spec_query]
              simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
              refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun a => ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                hStepNext a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2))
              simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte] at hHN
              simp only [hF1, hF2, and_self, hT', ↓reduceIte]
              exact ih (qP + 1) qG _ qF1 tR2 qP2 wP2 rem₁ _ snap₂ hHN hCN hDecN hIP
          | inr g1q =>
              obtain ⟨hK1, hG1Len, _, hBs⟩ := hDecRes
              have hHeadT : (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)).head? = some true := by
                rw [hBs]; rfl
              cases qF1 with
              | zero => exact hOnFZ rem₁ tR2 qP2 wP2 snap₂ hIP
              | succ qF1' =>
                  obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                  obtain ⟨_, _, _, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
                  simp only [hHeadT, show (some true == some false) = false from rfl,
                    Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hH0
                  obtain ⟨_, _, _, _, qG_end, _, _, hqGLe, hPostEnd⟩ := ramRunHaltsFlat_exists_halt hNE1 hH0
                  have hQGLt : qG < qG_max := by have := hPostG _ _ _ _ _ _ hPostEnd; omega
                  have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKB hDecN hQGLt hK1
                  obtain ⟨hHPre, hCPre⟩ := S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                  rw [simulateQ_bind]
                  refine isQueryBoundP_bind_zero_left
                    (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess hHPre hCPre)
                    fun ⟨outBits, snap₂'⟩ hRes => ?_
                  obtain ⟨tU2, qP2', _, wP2', _, _, _, _, hOut⟩ :=
                    support_evalRAMPhase_of_haltsFlat hHPre (outBits, snap₂') hRes
                  cases outBits with
                  | nil => exact hOnAbort
                  | cons b0 tl =>
                      cases b0 with
                      | true => exact hOnPause g1q tl snap₂' c_R1 f ptr len outR outLen _
                      | false =>
                          obtain ⟨hRespLen, hPairEnc, hIPNext⟩ := hOut
                          obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                            hStepNext _ ((shortAnsAt_sum_inr_iff _ _ _ _).2
                              (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRespLen hPairEnc))
                          simp only [hHeadT, show (some true == some false) = false from rfl,
                            Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                          simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                          exact ih qP (qG + 1) wP qF1' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
                            _ _ snap₂' hHN hCN (remDecN_step hKB hDecN hQGLt hK1) hIPNext
      | _ =>
          refine isQueryBoundP_ramStepWithin_nonquery_transfer (MPrimGA ℓ Pt + G₁)
            (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1) (by intro u h; simp at h)
            (by intro _ _ _ _; rw [hp]; simp) fun st hSt1 => ?_
          have hNext := hH.2.2.2.2.2 st hSt1
          cases st with
          | fault => exact False.elim hNext
          | halt out c' => exact hOnHalt out c' c'.time qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂ hNext.2.2.2.2 hDecN hIP
          | next c' => exact ih qP qG wP qF1 tR2 qP2 wP2 rem₁ c' snap₂ (by simpa [hp] using hNext) (hC.2 (.next c') hSt1) hDecN hIP

private theorem flatCli_chDone_zero_inr {qF1 tR2 qP2 wP2 : ℕ} {rem₁ : Fin K₁ → ℕ}
    {sn2 : RAMSnapshot R₂.r} (b : Bool) (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 sn2) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (do let (chBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
            w RAMMacros.none R₂.chDoneP R₂.tCD sn2 [b]
          pure (decodeOrDefault dfltCtx chBits, (FlatCliMid.done b snap₂' : FlatCliMid G₀ G₁ r_A R₁.r R₂.r))))
      flatSessPred 0 := by
  obtain ⟨hCD, hCCD⟩ := S.hR2CD qF1 rem₁ tR2 qP2 wP2 sn2 b hIP
  rw [simulateQ_bind]
  exact isQueryBoundP_bind_zero_left
    (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess hCD hCCD)
    fun _ _ => by simp [simulateQ_pure]

private theorem flatCliStage1FinRun_zero_inr
    {fuelA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 : ℕ}
    {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (b₁ : Bool) (hIR1 : InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hIP : InvPre qF1 rem₁ tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂))
      flatSessPred 0 := by
  obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  unfold flatCliStage1FinRun; rw [hLoad]
  refine flatCliStage1R1Run_zero_inr S (fun _ _ _ _ _ _ h => h.2.2.2.1)
    rem₁ (S.hR1FinKindBound fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _ _ _ _
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ hIP0 => flatCli_chDone_zero_inr S false hIP0)
    (by simp [simulateQ_pure])
    (fun outFin _ _ _ _ _ _ _ _ _ _ _ _ _ hIP' => flatCli_chDone_zero_inr S (decodeOrDefault false outFin) hIP')
    R₁.tFin 0 0 0 qF1 tR2 qP2 wP2 rem₁ c₀ snap₂ hHFin (hCFin c₀ hLoad) (.zero rem₁) hIP

/-- Stage-1 raw computation `flatCliStage1Raw` makes `0` `SessGA` queries under `restrictAnsAt`. -/
theorem flatCliStage1Raw_zero_inr :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
      flatSessPred 0 := by
  have hAdvLoop : ∀ fuelA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
          fuelA c_A qFA snap₁ qF1 snap₂)) flatSessPred 0 := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHA; exact False.elim hHA
    | succ fA ihA =>
        intro qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂ hHA hCA hKA hIR1 hIP
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
        unfold flatCliStage1AdvLoop; rw [hp]
        cases instr with
        | query ptr0 len0 outR0 outLen0 =>
            obtain ⟨hPre0, hFit0, g0q, hDec0, hLen0, hStep0⟩ :=
              adv_query_step_next (by have := G_geom.hw_lo; omega) hp hHA hCA S.hLawG0
            obtain ⟨hRem0Pos, hKindNext0⟩ := ramKindBudgetAt_step_query hKA hp hPre0 hFit0 hDec0
            simp only [hPre0, hFit0, hDec0, ↓reduceIte]
            cases qFA with
            | zero => exact flatCliStage1FinRun_zero_inr S false hIR1 hIP
            | succ qFA' =>
                obtain ⟨⟨c_R1_0, hLoad1, hHH1⟩, hCH1⟩ :=
                  S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0
                rw [hLoad1]
                refine flatCliStage1R1Run_zero_inr S (fun _ _ _ _ _ _ h => h.2.2.2.1)
                  rem₁ (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0)
                  _ _ _ _ (fun _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
                  (fun _ _ _ _ _ hIP0 => flatCli_chDone_zero_inr S false hIP0)
                  (by simp [simulateQ_pure])
                  (fun outR1 c_R1' tU qP qG wP qF1' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' => by
                    obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
                    have hSh0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen0 hPair0
                    obtain ⟨hF1, hF2, hT0', _, hHA', hCA'⟩ := hStep0 _ hSh0
                    simp only [hF1, hF2, and_self, hT0', ↓reduceIte]
                    exact ihA qFA' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) qF1' tR2' qP2' wP2'
                      _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩ sn2' hHA' hCA'
                      (hKindNext0 _ hSh0 hF1 hF2 hT0') (hIR1Next rem₁' hDec1') hIP')
                  _ 0 0 0 qF1 tR2 qP2 wP2 rem₁ c_R1_0 snap₂ hHH1 (hCH1 c_R1_0 hLoad1) (.zero rem₁) hIP
        | _ =>
            refine isQueryBoundP_ramStepWithin_nonquery_transfer G₀
              (ans₁ := ans_A) (by intro u h; simp at h)
              (by intro _ _ _ _; rw [hp]; simp) fun st hSt0 => ?_
            have hNext := hHA.2.2.2.2.2 st hSt0
            cases st with
            | fault => exact False.elim hNext
            | halt out _ => exact flatCliStage1FinRun_zero_inr S (decodeOrDefault false out) hIR1 hIP
            | next c_A' =>
                exact ihA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂ hNext
                  (hCA.2 (.next c_A') hSt0)
                  (ramKindBudgetAt_step_nonquery hKA (by intro _ _ _ _; rw [hp]; simp) hSt0) hIR1 hIP
  unfold flatCliStage1Raw; rw [simulateQ_bind]
  obtain ⟨hH2I, hC2I⟩ := S.hR2Init
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_sess_zero_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess hH2I hC2I) fun res0 hRes0 => ?_
  obtain ⟨tU2, qP2', _, wP2', _, _, _, _, hIP0⟩ := support_evalRAMPhase_of_haltsFlat hH2I res0 hRes0
  obtain ⟨⟨c_R1_0, hLoad1, hH1I⟩, hC1I⟩ := S.hR1Init
  rw [hLoad1]
  refine flatCliStage1R1Run_zero_inr S (fun _ _ _ _ _ _ h => h.2.2.2.1)
    counts1 S.hR1InitKindBound _ _ _ _ (fun _ _ _ _ _ _ _ _ _ _ => by simp [simulateQ_pure])
    (fun _ _ _ _ _ hIP' => flatCli_chDone_zero_inr S false hIP')
    (by simp [simulateQ_pure])
    (fun _ c_R1' tU qP qG wP qF1' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' => by
      obtain ⟨c_A0, hLoadA, hHA0⟩ := S.hAdvHalts; rw [hLoadA]
      exact hAdvLoop T_A qFuelA (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP)
        qF1' tR2' qP2' wP2' counts0 rem₁' c_A0 ⟨c_R1'.data, c_R1'.touched⟩ sn2'
        hHA0 (S.hAdvCanon c_A0 hLoadA) (S.hAdvKind c_A0 hLoadA) (hPost1.2.2.2.2.2 rem₁' hDec1') hIP')
    R₁.tInit 0 0 0 qFuel₁ (T_R2_tot - tU2) (Q_P2_tot - qP2') (W_P2_tot - wP2') counts1 c_R1_0 res0.2
    hH1I (hC1I c_R1_0 hLoad1) (.zero counts1) hIP0

private theorem flatCliStage2R2Fin_mprimQB
    {tR2 qP2 wP2 : ℕ} {snap₂ : RAMSnapshot R₂.r} (b₂ : Bool) (hIF : InvFin tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2R2Fin (Pt := Pt) (ℓ := ℓ) w R₂ flip b₂ snap₂)) flatMPrimPred qP2 := by
  obtain ⟨hH, hC⟩ := S.hR2Fin tR2 qP2 wP2 snap₂ b₂ hIF
  unfold flatCliStage2R2Fin; rw [simulateQ_bind]
  exact isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess hH hC _ fun _ _ _ qP _ _ hP => ⟨hP.2.1, by simp [simulateQ_pure]⟩

private theorem flatCliStage2R1Run_mprimQB
    {p₁ : RAMProgram R₁.r} {T_r1 qP1_0 qG_max : ℕ} {g1KindOK : Fin K₁ → Prop}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP → qP ≤ qP1_0 ∧ qG ≤ qG_max)
    (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (hOnHalt : ∀ out c' tU qP qG wP qF2 rem₁ tR2 qP2 wP2 sn2,
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 sn2 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onHalt out c' qF2 sn2))
        flatMPrimPred ((qP1_0 - qP) + qP2)) :
    ∀ fuel qP qG wP qF2 tR2 qP2 wP2 rem₁ c_R1 snap₂,
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuel qP qG wP c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c_R1 →
      RemDecN g1KindOK qG rem₁_0 rem₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
          (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuel c_R1 qF2 snap₂))
        flatMPrimPred ((qP1_0 - qP) + qP2) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF2 tR2 qP2 wP2 rem₁ c_R1 snap₂ hH hC hDecN hIP
      have hNE1 := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      unfold flatCliStage2R1Run; rw [hp]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hStepNext⟩ := r1_query_step_next hp hH hC
          have hDecRes := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
          simp only [hPre, hFit, hDec, ↓reduceIte]
          cases q with
          | inl pq =>
              have hBs : unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) =
                  false :: BitCodec.encode pq := hDecRes
              obtain ⟨a0, ha0⟩ := S.hShortNEMPrim pq
              obtain ⟨_, _, _, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ha0)
              simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte] at hH0
              obtain ⟨_, _, _, qP_end, _, _, hqPLe, _, hPostEnd⟩ := ramRunHaltsFlat_exists_halt hNE1 hH0
              have hQPLt : qP < qP1_0 := by have := (hPostB _ _ _ _ _ _ hPostEnd).1; omega
              rw [simulateQ_bind]
              change IsQueryBoundP ((simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq)) :
                  OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) _)) >>= _)
                flatMPrimPred ((qP1_0 - qP) + qP2)
              simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                Function.comp_apply, pure_bind]
              refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by omega), fun a => ?_⟩
              obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                hStepNext a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2))
              simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte] at hHN
              simp only [hF1, hF2, and_self, hT', ↓reduceIte, flatMPrimPred]
              rw [show (qP1_0 - qP) + qP2 - 1 = (qP1_0 - (qP + 1)) + qP2 by omega]
              exact ih (qP + 1) qG _ qF2 tR2 qP2 wP2 rem₁ _ snap₂ hHN hCN hDecN hIP
          | inr g1q =>
              obtain ⟨hK1, hG1Len, _, hBs⟩ := hDecRes
              have hHeadT : (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)).head? = some true := by
                rw [hBs]; rfl
              cases qF2 with
              | zero =>
                  exact isQueryBoundP_mono_nat
                    (flatCliStage2R2Fin_mprimQB S false (S.hR2PostToFin _ _ _ _ _ _ hIP)) (by omega)
              | succ qF2' =>
                  obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                  obtain ⟨_, _, _, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
                  simp only [hHeadT, show (some true == some false) = false from rfl,
                    Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hH0
                  obtain ⟨_, _, _, _, qG_end, _, _, hqGLe, hPostEnd⟩ := ramRunHaltsFlat_exists_halt hNE1 hH0
                  have hQGLt : qG < qG_max := by have := (hPostB _ _ _ _ _ _ hPostEnd).2; omega
                  have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKB hDecN hQGLt hK1
                  obtain ⟨hHPost, hCPost⟩ := S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                  rw [simulateQ_bind]
                  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
                    S.hShortNEMPrim S.hShortNESess hHPost hCPost _ fun respBits snap₂' tU2 qP2' _ wP2' hP => ?_
                  refine ⟨by omega, ?_⟩
                  rw [show (qP1_0 - qP) + qP2 - qP2' = (qP1_0 - qP) + (qP2 - qP2') by omega]
                  cases respBits with
                  | nil => simp [simulateQ_pure]
                  | cons b0 tl =>
                      rcases hP.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
                      · cases hNil
                      · obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                          hStepNext _ ((shortAnsAt_sum_inr_iff _ _ _ _).2
                            (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRespLen hPairEnc))
                        simp only [hHeadT, show (some true == some false) = false from rfl,
                          Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                        simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                        exact ih qP (qG + 1) wP qF2' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
                          _ _ snap₂' hHN hCN (remDecN_step hKB hDecN hQGLt hK1) hIPNext
      | _ =>
          refine isQueryBoundP_ramStepWithin_nonquery_transfer (MPrimGA ℓ Pt + G₁)
            (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1) (by intro u h; simp at h)
            (by intro _ _ _ _; rw [hp]; simp) fun st hSt1 => ?_
          have hNext := hH.2.2.2.2.2 st hSt1
          cases st with
          | fault => exact False.elim hNext
          | halt out c' => exact hOnHalt out c' c'.time qP qG wP qF2 rem₁ tR2 qP2 wP2 snap₂ hNext.2.2.2.2 hDecN hIP
          | next c' => exact ih qP qG wP qF2 tR2 qP2 wP2 rem₁ c' snap₂ (by simpa [hp] using hNext) (hC.2 (.next c') hSt1) hDecN hIP

private theorem flatCliStage2FinRun_mprimQB
    {fuelA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 : ℕ}
    {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ} {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
    (b₁ : Bool) (hIR1 : InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hIP : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
        ws₂.game.decR flip b₁ snap₁ qF2 snap₂)) flatMPrimPred (qP1 + qP2) := by
  obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  unfold flatCliStage2FinRun; rw [hLoad]
  simpa using flatCliStage2R1Run_mprimQB S (qP1_0 := qP1) (qG_max := qG_fin)
    (fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.2.1⟩)
    rem₁ (S.hR1FinKindBound fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _
    (fun outFin _ _ qP _ _ _ _ _ qP2' _ sn2' _ _ hIP' =>
      isQueryBoundP_mono_nat
        (flatCliStage2R2Fin_mprimQB S (decodeOrDefault false outFin) (S.hR2PostToFin _ _ _ _ _ _ hIP'))
        (by omega))
    R₁.tFin 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀ snap₂ hHFin (hCFin c₀ hLoad) (.zero rem₁) hIP

private theorem flatCliStage2AdvLoop_mprimQB :
    ∀ fuelA qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂,
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
          fuelA c_A qFA snap₁ qF2 snap₂)) flatMPrimPred (qP1 + qP2) := by
  intro fuelA; induction fuelA with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHA; exact False.elim hHA
  | succ fA ihA =>
      intro qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂ hHA hCA hKA hIR1 hIP
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
      unfold flatCliStage2AdvLoop; rw [hp]
      cases instr with
      | query ptr0 len0 outR0 outLen0 =>
          obtain ⟨hPre0, hFit0, g0q, hDec0, hLen0, hStep0⟩ :=
            adv_query_step_next (by have := G_geom.hw_lo; omega) hp hHA hCA S.hLawG0
          obtain ⟨hRem0Pos, hKindNext0⟩ := ramKindBudgetAt_step_query hKA hp hPre0 hFit0 hDec0
          simp only [hPre0, hFit0, hDec0, ↓reduceIte]
          cases qFA with
          | zero => exact flatCliStage2FinRun_mprimQB S false hIR1 hIP
          | succ qFA' =>
              obtain ⟨⟨c_R1_0, hLoad1, hHH1⟩, hCH1⟩ :=
                S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0
              rw [hLoad1, ← Nat.sub_zero qP1]
              refine flatCliStage2R1Run_mprimQB S (qP1_0 := qP1) (qG_max := qG_step g0q)
                (fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.2.1⟩)
                rem₁ (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0) _
                (fun outR1 c_R1' tU qP qG wP qF2' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' => by
                  obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
                  have hSh0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen0 hPair0
                  obtain ⟨hF1, hF2, hT0', _, hHA', hCA'⟩ := hStep0 _ hSh0
                  simp only [hF1, hF2, and_self, hT0', ↓reduceIte]
                  exact ihA qFA' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) qF2' tR2' qP2' wP2'
                    _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩ sn2' hHA' hCA'
                    (hKindNext0 _ hSh0 hF1 hF2 hT0') (hIR1Next rem₁' hDec1') hIP')
                _ 0 0 0 qF2 tR2 qP2 wP2 rem₁ c_R1_0 snap₂ hHH1 (hCH1 c_R1_0 hLoad1) (.zero rem₁) hIP
      | _ =>
          refine isQueryBoundP_ramStepWithin_nonquery_transfer G₀
            (ans₁ := ans_A) (by intro u h; simp at h)
            (by intro _ _ _ _; rw [hp]; simp) fun st hSt0 => ?_
          have hNext := hHA.2.2.2.2.2 st hSt0
          cases st with
          | fault => exact False.elim hNext
          | halt out _ => exact flatCliStage2FinRun_mprimQB S (decodeOrDefault false out) hIR1 hIP
          | next c_A' =>
              exact ihA qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂ hNext
                (hCA.2 (.next c_A') hSt0)
                (ramKindBudgetAt_step_nonquery hKA (by intro _ _ _ _; rw [hp]; simp) hSt0) hIR1 hIP

private theorem flatCliStage2Raw_mprimQB_done
    {tR2 qP2 wP2 : ℕ} (ctx : PrefixCtx) (b₂ : Bool) (snap₂ : RAMSnapshot R₂.r)
    (hV : FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone (ctx, .done b₂ snap₂))) flatMPrimPred qP2 := by
  unfold flatCliStage2Raw
  have hEx : ∃ tR2' qP2' wP2', FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2' qP2' wP2' := ⟨tR2, qP2, wP2, hV⟩
  simp only [hEx, ↓reduceIte]
  exact flatCliStage2R2Fin_mprimQB S b₂ (S.hR2DoneToFin _ _ _ _ hV.2)

/-- Shared `R₂.resumeP` → `flatCliStage2R1Run` query-bound bridge for all 3 paused Stage-2 branches. -/
private theorem flatCliStage2_pausedRes_mprimQB
    {p₁ : RAMProgram R₁.r} {T_r1 qP1 qP1_0 qP_u qG_u wP_u qG_max tR2 qP2 wP2 fuelR1 : ℕ}
    {g1KindOK : Fin K₁ → Prop} {rem₁ rem₁_0 : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r}
    (hqPEq : qP_u + qP1 = qP1_0)
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP → qP ≤ qP1_0 ∧ qG ≤ qG_max)
    (hIPaused : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂)
    (hPR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (k : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (hNil : ∀ sn, k ([], sn) = pure false)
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
        if c_R1'.time ≤ T_r1 then
          flatCliStage2R1Run w p₁ T_r1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
            ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ sn
        else pure false
      else pure false)
    (hOnHalt : ∀ out c' tU qP qG wP qF2' rem₁' tR2' qP2' wP2' sn2',
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' sn2' →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onHalt out c' qF2' sn2'))
        flatMPrimPred ((qP1_0 - qP) + qP2')) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip] >>= k))
      flatMPrimPred (qP1 + qP2) := by
  obtain ⟨hKB, hDecInit, hOK⟩ := hPR1
  obtain ⟨hHRes, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused
  rw [simulateQ_bind]
  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
    S.hShortNEMPrim S.hShortNESess hHRes hCRes _ fun respBits snap₂' tU2 qP2' _ wP2' hP => ?_
  refine ⟨by omega, ?_⟩
  cases respBits with
  | nil => rw [hNil]; simp [simulateQ_pure]
  | cons b0 tl =>
      rcases hP.2.2.2 with hNil' | ⟨hRespLen, hPairEnc, hIPost⟩
      · cases hNil'
      · rw [hCons]
        obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ :=
          hOK _ (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRespLen hPairEnc)
        simp only [hF1, hF2, and_self, hT', ↓reduceIte]
        rw [show qP1 + qP2 - qP2' = (qP1_0 - qP_u) + (qP2 - qP2') by omega]
        exact flatCliStage2R1Run_mprimQB S (qP1_0 := qP1_0) (qG_max := qG_max) hPostB rem₁_0 hKB
          onHalt hOnHalt fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
          rem₁ _ snap₂' hHR1 hCR1 hDecInit hIPost

private theorem flatCliStage2Raw_mprimQB_pausedInit
    {rem₁ : Fin K₁ → ℕ} {tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ}
    (ctx : PrefixCtx) (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
    (hV : FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
      Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
      InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
      rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
        (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1))) flatMPrimPred (qP1 + qP2) := by
  unfold flatCliStage2Raw
  have hEx : ∃ rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2',
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
        Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2' := ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
  simp only [hEx, ↓reduceIte]
  obtain ⟨_, _, _, _, _, _, hIPaused, qP_u, qG_u, wP_u, hqPEq, _, _, hPR1⟩ := hV
  refine flatCliStage2_pausedRes_mprimQB S hqPEq (fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.2.1⟩)
    hIPaused hPR1 _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    fun _ c_R1_end tU qP qG wP qF2' rem₁' tR2' qP2'' wP2'' sn2'' hPost1 hDec1' hIP' => ?_
  obtain ⟨c_A0, hLoadA, hHA0⟩ := S.hAdvHalts; rw [hLoadA]
  exact flatCliStage2AdvLoop_mprimQB S T_A qFuelA (T_R1_tot - tU) (Q_P1_tot - qP)
    (Q_G1_tot - qG) (W_P1_tot - wP) qF2' tR2' qP2'' wP2'' counts0 rem₁' c_A0
    ⟨c_R1_end.data, c_R1_end.touched⟩ sn2'' hHA0 (S.hAdvCanon c_A0 hLoadA)
    (S.hAdvKind c_A0 hLoadA) (hPost1.2.2.2.2.2 rem₁' hDec1') hIP'

private theorem flatCliStage2Raw_mprimQB_pausedHandle
    {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ} {tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ}
    (ctx : PrefixCtx) (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
    (g0q : G₀.Domain) (c_A : RAMCfg r_A) (fuelA qFuelA_rem : ℕ)
    (ptr0 len0 outR0 outLen0 : Fin r_A) (k0 : ℕ)
    (hV : FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
      R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
      g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
        (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
          g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0))) flatMPrimPred (qP1 + qP2) := by
  unfold flatCliStage2Raw
  have hEx : ∃ rem₀' rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2',
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 rem₀' rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2' :=
    ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
  simp only [hEx, ↓reduceIte]
  obtain ⟨_, _, hIPaused, hPA0, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
    _, _, hqPEq, _, _, _, hPR1⟩ := hV
  refine flatCliStage2_pausedRes_mprimQB S hqPEq (fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.2.1⟩)
    hIPaused hPR1 _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    fun outR1 c_R1_end tU qP qG wP qF2' rem₁' tR2' qP2'' wP2'' sn2'' hPost1 hDec1' hIP' => ?_
  obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
  obtain ⟨hFA1, hFA2, hTA', _, hHA', hCA', hKA'⟩ :=
    hPA0 _ (shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen0 hPair0)
  simp only [hFA1, hFA2, and_self, hTA', ↓reduceIte]
  exact flatCliStage2AdvLoop_mprimQB S fuelA qFuelA_rem (tR1_0 - tU) (qP1_0 - qP)
    (qG1_0 - qG) (wP1_0 - wP) qF2' tR2' qP2'' wP2'' rem₀ rem₁' _
    ⟨c_R1_end.data, c_R1_end.touched⟩ sn2'' hHA' hCA' hKA' (hIR1Next rem₁' hDec1') hIP'

private theorem flatCliStage2Raw_mprimQB_pausedFin
    {rem₁ : Fin K₁ → ℕ} {tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ}
    (ctx : PrefixCtx) (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ) (b₁ : Bool)
    (hV : FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
      qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
      rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
        (ctx, .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁))) flatMPrimPred (qP1 + qP2) := by
  unfold flatCliStage2Raw
  have hEx : ∃ rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2',
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' tR1' qP1' qG1' wP1' tR2' qP2' wP2' := ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV⟩
  simp only [hEx, ↓reduceIte]
  obtain ⟨_, _, hIPaused, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
    _, _, hqPEq, _, _, _, hPR1⟩ := hV
  refine flatCliStage2_pausedRes_mprimQB S hqPEq (fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2.2.1⟩)
    hIPaused hPR1 _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    fun outFin _ _ qP _ _ _ _ _ qP2'' _ sn2'' _ _ hIP' => ?_
  exact isQueryBoundP_mono_nat
    (flatCliStage2R2Fin_mprimQB S (decodeOrDefault false outFin) (S.hR2PostToFin _ _ _ _ _ _ hIP'))
    (by omega)

private theorem flatCliStage1R1Run_mprimQB
    {β γ : Type} {p₁ : RAMProgram R₁.r} {T_r1 tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ}
    {g1KindOK : Fin K₁ → Prop}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (K : β → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) γ)
    (hOnPause : ∀ g1q ch sn2 c f ptr len outR outLen k qP qG wP rem₁' tR2 qP2 wP2,
      c.time ≤ tR1_0 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → wP ≤ wP1_0 → qP2 ≤ Q_P2_tot →
      InvPaused g1q rem₁' tR2 qP2 wP2 sn2 →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c f ptr len outR outLen qP qG wP rem₁_0 rem₁' post₁ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onPause g1q ch sn2 c f ptr len outR outLen k >>= K))
        flatMPrimPred ((qP1_0 - qP) + qP2))
    (hOnFZ : ∀ qP rem₁ tR2 qP2 wP2 sn2, InvPre 0 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onFuelZero sn2 >>= K))
        flatMPrimPred ((qP1_0 - qP) + qP2))
    (hOnAbort : ∀ B, IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onAbort >>= K)) flatMPrimPred B)
    (hOnHalt : ∀ out c' tU qP qG wP qF1 rem₁ tR2 qP2 wP2 sn2,
      post₁ out ⟨c'.data, c'.touched⟩ tU qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (onHalt out c' qF1 sn2 >>= K))
        flatMPrimPred ((qP1_0 - qP) + qP2)) :
    ∀ fuel qP qG wP qF1 tR2 qP2 wP2 rem₁ c_R1 snap₂, qP2 ≤ Q_P2_tot →
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuel qP qG wP c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c_R1 →
      RemDecN g1KindOK qG rem₁_0 rem₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
          onPause onFuelZero onAbort onHalt fuel c_R1 qF1 snap₂ >>= K))
        flatMPrimPred ((qP1_0 - qP) + qP2) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF1 tR2 qP2 wP2 rem₁ c_R1 snap₂ hqP2Le hH hC hDecN hIP
      have hNE1 := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault (MPrimGA ℓ Pt + G₁) (hH.2.2.2.2.2 .fault)
      unfold flatCliStage1R1Run; rw [hp]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hStepNext⟩ := r1_query_step_next hp hH hC
          have hDecRes := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
          simp only [hPre, hFit, hDec, ↓reduceIte]
          cases q with
          | inl pq =>
              have hBs : unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) =
                  false :: BitCodec.encode pq := hDecRes
              obtain ⟨a0, ha0⟩ := S.hShortNEMPrim pq
              obtain ⟨_, _, _, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ha0)
              simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte] at hH0
              obtain ⟨_, _, _, qP_end, _, _, hqPLe, _, hPostEnd⟩ := ramRunHaltsFlat_exists_halt hNE1 hH0
              have hQPLt : qP < qP1_0 := by have := (hPostB _ _ _ _ _ _ hPostEnd).2.1; omega
              rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]
              simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
              refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by omega), fun a => ?_⟩
              obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                hStepNext a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2))
              simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte] at hHN
              simp only [hF1, hF2, and_self, hT', ↓reduceIte, flatMPrimPred]
              rw [show (qP1_0 - qP) + qP2 - 1 = (qP1_0 - (qP + 1)) + qP2 by omega]
              exact ih (qP + 1) qG _ qF1 tR2 qP2 wP2 rem₁ _ snap₂ hqP2Le hHN hCN hDecN hIP
          | inr g1q =>
              obtain ⟨hK1, hG1Len, _, hBs⟩ := hDecRes
              have hHeadT : (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)).head? = some true := by
                rw [hBs]; rfl
              cases qF1 with
              | zero => exact hOnFZ qP rem₁ tR2 qP2 wP2 snap₂ hIP hqP2Le
              | succ qF1' =>
                  obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                  obtain ⟨_, _, _, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
                  simp only [hHeadT, show (some true == some false) = false from rfl,
                    Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hH0
                  obtain ⟨_, _, _, qP_end, qG_end, _, hqPLe, hqGLe, hPostEnd⟩ := ramRunHaltsFlat_exists_halt hNE1 hH0
                  have hEndB := hPostB _ _ _ _ _ _ hPostEnd
                  have hQGLt : qG < qG_max := by omega
                  have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKB hDecN hQGLt hK1
                  have hDecNext := remDecN_step hKB hDecN hQGLt hK1
                  obtain ⟨hTimeLe0, _, _, hWP_le0⟩ := ramRunHaltsFlat_counters_le hNE1
                    (fun o sn tU qP' qG' wP' h => let hB := hPostB o sn tU qP' qG' wP' h;
                      ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.2⟩) hH
                  obtain ⟨hHPre, hCPre⟩ := S.hR2Pre qF1' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                  rw [bind_assoc, simulateQ_bind]
                  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
                    S.hShortNEMPrim S.hShortNESess hHPre hCPre _ fun outBits snap₂' tU2 qP2' _ wP2' hP => ?_
                  refine ⟨by omega, ?_⟩
                  rw [show (qP1_0 - qP) + qP2 - qP2' = (qP1_0 - qP) + (qP2 - qP2') by omega]
                  cases outBits with
                  | nil => exact hOnAbort _
                  | cons b0 tl =>
                      cases b0 with
                      | true =>
                          obtain ⟨_, _, hIPaused⟩ := hP.2.2.2.2
                          have hPausedOK : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 p₁ ansG1 n_1
                              kindOf1 g1KindOK qG_max g1q c_R1 f ptr len outR outLen qP qG wP rem₁_0
                              (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) post₁ :=
                            ⟨hKB, hDecNext, fun ans₁ hSh1 => by
                              obtain ⟨hF1, hF2, hT', hIco, hHN, hCN⟩ :=
                                hStepNext ans₁ ((shortAnsAt_sum_inr_iff _ _ _ _).2 hSh1)
                              simp only [hHeadT, show (some true == some false) = false from rfl,
                                Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                              exact ⟨hF1, hF2, hT', hIco, hHN, hCN⟩⟩
                          exact hOnPause g1q tl snap₂' c_R1 f ptr len outR outLen _ qP qG wP _
                            (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') hTimeLe0 (by omega) (by omega)
                            hWP_le0 (by omega) hIPaused hPausedOK
                      | false =>
                          obtain ⟨hRespLen, hPairEnc, hIPNext⟩ := hP.2.2.2.2
                          obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ :=
                            hStepNext _ ((shortAnsAt_sum_inr_iff _ _ _ _).2
                              (shortAnsAt_of_pair_encode_append (G := G₁) (ansG := ansG1) hRespLen hPairEnc))
                          simp only [hHeadT, show (some true == some false) = false from rfl,
                            Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                          simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                          exact ih qP (qG + 1) wP qF1' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
                            _ _ snap₂' (by omega) hHN hCN hDecNext hIPNext
      | _ =>
          rw [bind_assoc]
          refine isQueryBoundP_ramStepWithin_nonquery_transfer (MPrimGA ℓ Pt + G₁)
            (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1) (by intro u h; simp at h)
            (by intro _ _ _ _; rw [hp]; simp) fun st hSt1 => ?_
          have hNext := hH.2.2.2.2.2 st hSt1
          cases st with
          | fault => exact False.elim hNext
          | halt out c' => exact hOnHalt out c' c'.time qP qG wP qF1 rem₁ tR2 qP2 wP2 snap₂ hNext.2.2.2.2 hDecN hIP hqP2Le
          | next c' => exact ih qP qG wP qF1 tR2 qP2 wP2 rem₁ c' snap₂ hqP2Le (by simpa [hp] using hNext) (hC.2 (.next c') hSt1) hDecN hIP

private theorem flatCliStage12_mprimQB :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx >>=
        flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
          qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
          qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
          Q_P2_tot qFuel₂ InvR1 InvPaused InvDone))
      flatMPrimPred (Q_P1_tot + Q_P2_tot) := by
  let K2 := flatCliStage2Raw (G₀ := G₀) (G₁ := G₁) (T₁ := T₁) (T₂ := T₂) (Pt := Pt) (ℓ := ℓ)
    w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
    Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
  have hAbort : ∀ B, IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (pure (zeroPrefixCtx, .aborted) >>= K2)) flatMPrimPred B :=
    fun _ => by simp [K2, flatCliStage2Raw, simulateQ_pure]
  have hCD : ∀ qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1_rem, InvPre qF1 rem₁ tR2 qP2 wP2 sn2 → qP2 ≤ Q_P2_tot →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        ((do let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R₂.chDoneP R₂.tCD sn2 [b₂]
             pure (decodeOrDefault dfltCtx chBits, .done b₂ snap₂'')) >>= K2))
        flatMPrimPred (qP1_rem + qP2) := by
    intro qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1_rem hIP hqP2Le
    obtain ⟨hHCD, hCCD⟩ := S.hR2CD qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hIP
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
      S.hShortNESess hHCD hCCD _ fun chBits sn2'' tU2 qP2' _ wP2' hP => ⟨by omega, ?_⟩
    simp only [pure_bind]
    exact isQueryBoundP_mono_nat
      (flatCliStage2Raw_mprimQB_done S (decodeOrDefault dfltCtx chBits) b₂ sn2'' ⟨by omega, hP.2.2.2.2.2⟩) (by omega)
  have hFin : ∀ fuelA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁,
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
      InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qF1 snap₂ >>= K2))
        flatMPrimPred (qP1 + qP2) := by
    intro fuelA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ b₁ hqP1Le hqP2Le hIR1 hIP
    obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
    unfold flatCliStage1FinRun; rw [hLoad, ← Nat.sub_zero qP1]
    refine flatCliStage1R1Run_mprimQB S (tR1_0 := tR1) (qP1_0 := qP1) (qG1_0 := qG1)
      (wP1_0 := wP1) (qG_max := qG_fin)
      (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      rem₁ (S.hR1FinKindBound fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1) _ _ _ _ K2
      (fun g1q ch sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2' wP2' ht hqP hqG hwP hqP2' hIPau hOK => by
        simp only [pure_bind]
        exact flatCliStage2Raw_mprimQB_pausedFin S (tR1 := tR1 - c.time) (qP1 := qP1 - qP)
          (qG1 := qG1 - (qG + 1)) (wP1 := wP1 - wP) (decodeOrDefault dfltCtx ch) g1q sn2' c f ptr len
          outR outLen k b₁ ⟨by omega, hqP2', hIPau, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁, ht, rfl, by omega,
            hqP1Le, by omega, by omega, hOK⟩)
      (fun qP rem₁' tR2' qP2' wP2' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2' wP2' sn2' false (qP1 - qP) hIP0 hq2)
      hAbort
      (fun outFin _ _ qP _ _ qF1' rem₁' tR2' qP2' wP2' sn2' _ _ hIP' hq2 =>
        hCD qF1' rem₁' tR2' qP2' wP2' sn2' (decodeOrDefault false outFin) (qP1 - qP) hIP' hq2)
      R₁.tFin 0 0 0 qF1 tR2 qP2 wP2 rem₁ c₀ snap₂ hqP2Le hHFin (hCFin c₀ hLoad) (.zero rem₁) hIP
  have hAdvLoop : ∀ fuelA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂,
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
          fuelA c_A qFA snap₁ qF1 snap₂ >>= K2)) flatMPrimPred (qP1 + qP2) := by
    intro fuelA; induction fuelA with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHA; exact False.elim hHA
    | succ fA ihA =>
        intro qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A snap₁ snap₂ hqP1Le hqP2Le hHA hCA hKA hIR1 hIP
        obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G₀ (hHA.2.2.2.2.2 .fault)
        unfold flatCliStage1AdvLoop; rw [hp]
        cases instr with
        | query ptr0 len0 outR0 outLen0 =>
            obtain ⟨hPre0, hFit0, g0q, hDec0, hLen0, hStep0⟩ :=
              adv_query_step_next (by have := G_geom.hw_lo; omega) hp hHA hCA S.hLawG0
            obtain ⟨hRem0Pos, hKindNext0⟩ := ramKindBudgetAt_step_query hKA hp hPre0 hFit0 hDec0
            simp only [hPre0, hFit0, hDec0, ↓reduceIte]
            cases qFA with
            | zero => exact hFin 0 tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ false hqP1Le hqP2Le hIR1 hIP
            | succ qFA' =>
                obtain ⟨⟨c_R1_0, hLoad1, hHH1⟩, hCH1⟩ :=
                  S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0
                rw [hLoad1, ← Nat.sub_zero qP1]
                refine flatCliStage1R1Run_mprimQB S (tR1_0 := tR1) (qP1_0 := qP1)
                  (qG1_0 := qG1) (wP1_0 := wP1) (qG_max := qG_step g0q)
                  (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
                  rem₁ (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRem0Pos hLen0)
                  _ _ _ _ K2
                  (fun g1q ch sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2' wP2' ht hqP hqG hwP hqP2' hIPau hOK => by
                    simp only [pure_bind]
                    have hPA0 : FlatSessionPrologueModel.FlatModelPausedAdvOK G₀ w T_A Q_A Sp_A
                        n_A ans_A p_A kindOf0 g0q c_A fA ptr0 len0 outR0 outLen0
                        (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) := fun ans₀ hSh0 => by
                      obtain ⟨hFA1, hFA2, hTA', hIco0, hHA', hCA'⟩ := hStep0 ans₀ hSh0
                      exact ⟨hFA1, hFA2, hTA', hIco0, hHA', hCA', hKindNext0 ans₀ hSh0 hFA1 hFA2 hTA'⟩
                    exact flatCliStage2Raw_mprimQB_pausedHandle S (tR1 := tR1 - c.time) (qP1 := qP1 - qP)
                      (qG1 := qG1 - (qG + 1)) (wP1 := wP1 - wP) (decodeOrDefault dfltCtx ch) g1q sn2'
                      c f ptr len outR outLen k g0q c_A fA qFA' ptr0 len0 outR0 outLen0 _
                      ⟨by omega, hqP2', hIPau, hPA0, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁,
                        ht, rfl, by omega, hqP1Le, by omega, by omega, hOK⟩)
                  (fun qP rem₁' tR2' qP2' wP2' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2' wP2' sn2' false (qP1 - qP) hIP0 hq2)
                  hAbort
                  (fun outR1 c_R1' tU qP qG wP qF1' rem₁' tR2' qP2' wP2' sn2' hPost1 hDec1' hIP' hq2 => by
                    obtain ⟨_, _, _, _, _, hOutLen0, hPair0, hIR1Next⟩ := hPost1
                    have hSh0 := shortAnsAt_of_pair_encode_append (G := G₀) (ansG := ans_A) hOutLen0 hPair0
                    obtain ⟨hF1, hF2, hT0', _, hHA', hCA'⟩ := hStep0 _ hSh0
                    simp only [hF1, hF2, and_self, hT0', ↓reduceIte]
                    exact ihA qFA' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) qF1' tR2' qP2' wP2'
                      _ rem₁' _ ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega) hq2 hHA' hCA'
                      (hKindNext0 _ hSh0 hF1 hF2 hT0') (hIR1Next rem₁' hDec1') hIP')
                  _ 0 0 0 qF1 tR2 qP2 wP2 rem₁ c_R1_0 snap₂ hqP2Le hHH1 (hCH1 c_R1_0 hLoad1) (.zero rem₁) hIP
        | _ =>
            rw [bind_assoc]
            refine isQueryBoundP_ramStepWithin_nonquery_transfer G₀
              (ans₁ := ans_A) (by intro u h; simp at h)
              (by intro _ _ _ _; rw [hp]; simp) fun st hSt0 => ?_
            have hNext := hHA.2.2.2.2.2 st hSt0
            cases st with
            | fault => exact False.elim hNext
            | halt out _ => exact hFin qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ snap₁ snap₂ (decodeOrDefault false out) hqP1Le hqP2Le hIR1 hIP
            | next c_A' =>
                exact ihA qFA tR1 qP1 qG1 wP1 qF1 tR2 qP2 wP2 rem₀ rem₁ c_A' snap₁ snap₂ hqP1Le hqP2Le hNext
                  (hCA.2 (.next c_A') hSt0)
                  (ramKindBudgetAt_step_nonquery hKA (by intro _ _ _ _; rw [hp]; simp) hSt0) hIR1 hIP
  unfold flatCliStage1Raw; rw [bind_assoc, simulateQ_bind]
  obtain ⟨hH2I, hC2I⟩ := S.hR2Init
  refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess S.hShortNEMPrim
    S.hShortNESess hH2I hC2I _ fun _ snap₂_0 tU2 qP2' _ wP2' hP => ⟨by omega, ?_⟩
  obtain ⟨⟨c_R1_0, hLoad1, hH1I⟩, hC1I⟩ := S.hR1Init
  rw [hLoad1, show Q_P1_tot + Q_P2_tot - qP2' = (Q_P1_tot - 0) + (Q_P2_tot - qP2') by omega]
  refine flatCliStage1R1Run_mprimQB S (tR1_0 := T_R1_tot) (qP1_0 := Q_P1_tot) (qG1_0 := Q_G1_tot)
    (wP1_0 := W_P1_tot) (qG_max := qG_init)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    counts1 S.hR1InitKindBound _ _ _ _ K2
    (fun g1q ch sn2' c f ptr len outR outLen k qP qG wP rem₁' tR2' qP2'' wP2'' ht hqP hqG hwP hqP2'' hIPau hOK => by
      simp only [pure_bind]
      exact flatCliStage2Raw_mprimQB_pausedInit S (tR1 := T_R1_tot - c.time) (qP1 := Q_P1_tot - qP)
        (qG1 := Q_G1_tot - (qG + 1)) (wP1 := W_P1_tot - wP) (decodeOrDefault dfltCtx ch) g1q sn2'
        c f ptr len outR outLen k ⟨ht, by omega, by omega, by omega, hqP2'', rfl, hIPau, qP, qG, wP,
          by omega, by omega, by omega, hOK⟩)
    (fun qP rem₁' tR2' qP2'' wP2'' sn2' hIP0 hq2 => hCD 0 rem₁' tR2' qP2'' wP2'' sn2' false (Q_P1_tot - qP) hIP0 hq2)
    hAbort
    (fun _ c_R1' tU qP qG wP qF1' rem₁' tR2' qP2'' wP2'' sn2' hPost1 hDec1' hIP' hq2 => by
      obtain ⟨c_A0, hLoadA, hHA0⟩ := S.hAdvHalts; rw [hLoadA]
      exact hAdvLoop T_A qFuelA (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP)
        qF1' tR2' qP2'' wP2'' counts0 rem₁' c_A0 ⟨c_R1'.data, c_R1'.touched⟩ sn2'
        (by omega) hq2 hHA0 (S.hAdvCanon c_A0 hLoadA) (S.hAdvKind c_A0 hLoadA)
        (hPost1.2.2.2.2.2 rem₁' hDec1') hIP')
    R₁.tInit 0 0 0 qFuel₁ (T_R2_tot - tU2) (Q_P2_tot - qP2') (W_P2_tot - wP2') counts1 c_R1_0 snap₂_0
    (by omega) hH1I (hC1I c_R1_0 hLoad1) (.zero counts1) hP.2.2.2.2

/-- End-to-end challenger prefix query bound (`Q_P1_tot + Q_P2_tot`) for `flatCliStage1Comp >>= K`. -/
theorem flatCliProl_prefixQueries_le_adv {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {γ : Type}
    (K : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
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

/-- End-to-end PRG coin prefix query bound (`Q_P1_tot + Q_P2_tot`) for `flatCliStage1Comp >>= K`. -/
theorem flatCliProl_prefixQueries_le_coin {γ : Type}
    (K : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + HybS0 w ℓ Pt) γ)
    (hK : ∀ o q_sub,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
        (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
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

end FlatCliSem1Spec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSem1
