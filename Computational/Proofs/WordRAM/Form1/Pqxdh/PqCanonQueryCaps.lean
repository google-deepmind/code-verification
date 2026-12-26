/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH

/-!
# `Res1ForAbstract.queryCaps` & `Res2ForAbstract.queryCaps` Closers for Hoisted PQXDH (`PqCanonQueryCaps`)

Untrusted proof module (`std3` axioms only). Discharges the answer-bounded `restrictAnsAt pqPrimAnsBudget`
challenger query-cap obligations (`Res1ForAbstract.queryCaps` and `Res2ForAbstract.queryCaps` of
`UnboundedAssembly`) from `KernelSim1` / `KernelSim2` / `KernelSim2Q` for the pure-`primSpec`
canonical hoisted macro-free PQXDH reductions (`KeyInd.shcr`, `Auth.ck`, `Auth.shcr`, `Auth.cpa`):

1. **Wire-level 1-stage & combined 2-stage `.isRight` query bounds (§1):**
   * `wireEval_isRight_queryBound`, `wireRedR_isRight_queryBound`, and combined Stage-1 + Stage-2
     `wireEval_bind_isRight_queryBound` bounding `wireRedR` and `wireEval1 >>= wireEval2` by
     `R.totalQueries w ws qFuel` for any `oa` with `IsQueryBoundP oa (fun q => q.isRight = true) qFuel`.
2. **Exact tree-equality (`=`) query-conditioned 2-stage `implA` coupling transport (§2):**
   * `bind_run'_eq_of_coup_implA_q` (`AnswerMeasure`-free counterpart of
     `KernelSimCompile.bind_run'_evalDistEq_of_coup_implA_q`).
3. **Native `restrictAnsAt pqPrimAnsBudget` → `keyIndNativePrimAns` / `nativeAnsA` bridges (§3):**
   * `keyIndNativePrimAns_of_shortAnsAt` (**unconditional** across all `AuthPTag`s at `keyIndAnsCap = 2 ^ 17`)
     and `authNativePrimAns_of_shortAnsAt` (under `AuthPrimEncShort`, `(BitCodec.encode (g.enc x)).length ≤ 168928`
     so `pqPrimAnsBudget (g.enc x) ≤ 600000 = authAnsCap`).
4. **Closed `queryCaps` theorems for `KeyInd.shcr`, `Auth.ck`, `Auth.shcr`, and `Auth.cpa` (§4):**
   * `ki_shcr_queryCaps_of_kernelSim2` (unconditional `Q = True` closer for `KeyInd.shcr`),
     `au_ck_queryCaps_of_kernelSim1_q`, `au_shcr_queryCaps_of_kernelSim2Q`, and
     `au_cpa_queryCaps_of_kernelSim2Q`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ShortAnsAt restrictAnsAt specAnsAt)
open _root_.ReductionDsl (Sig Ops Ty Env Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid PB pqAtomicSig pqAtomicOps pqKeyIndCodec pqPrimIface iterM findML
  anyML mapML consumeFirstML foldML iterM_queryBound findML_queryBound anyML_queryBound
  mapML_queryBound consumeFirstML_queryBound foldML_queryBound take_mul_le)
open _root_.SignalPqxdh (Setup QueryBudget Bytes PrimQuery PrimBaseSpec primSpec keyIndSpec authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts keyIndKindCounts primQueryBudget
  primIfacePrimQueryWeight authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire keyIndGame shcrWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
  (aeadCpa1KeyKindProgH_q_prim prfCk1KeyKindProgH_q_prim)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA unguard unguard_compose)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireChDone wireEval1 wireEval2 wireRun1
  wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl
  wireRunFuel_inr_succ wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  run_eq_of_implA_q simulateQ_ansGuard_run_qinv)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (simOpt)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR reSampR2
  totalQueries_reSampR totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval1Kernel_transport
  eval2Kernel_transport simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget pqPrimAnsBudget primChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 pqBaseSampFn
  pqPrimToAuthR2_totalQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTag canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q answersInSInvQ_of_imp
  wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampIn2
  totalQueries_clampIn1 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap keyIndAnsCap)

/-! ## 1. Wire-level 1-stage & combined 2-stage `.isRight` query bounds -/

section WireQueryBounds

theorem isQueryBoundP_query_zero {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) (hq : ¬ P q) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 0 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl hq, fun _ => by simp⟩

theorem isQueryBoundP_query_one {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 1 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩

private theorem simulateQ_wireCoins_isRight_zero {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {α : Type} (p : ProbComp α) :
    (simulateQ (wireCoins I) p).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, wireCoins]
    exact (isQueryBoundP_bind
      (isQueryBoundP_query_zero (unifSpec + wireSpec I) (fun q => q.isRight = true) (.inl u)
        (by simp))
      (fun v _ => ih v)).mono (by omega)

theorem wireEval_isRight_queryBound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, 1 ≤ w g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    (wireEval c ρ).IsQueryBoundP (fun q => q.isRight = true) (c.queries w ws) := by
  induction c with
  | ret _ => simp [wireEval]
  | bind c k ihc ihk => exact isQueryBoundP_bind (ihc ρ) (fun x _ => ihk (.cons x ρ))
  | ite b c d ihc ihd =>
    simp only [wireEval, Comp.queries]
    split
    · exact (ihc ρ).mono (le_max_left _ _)
    · exact (ihd ρ).mono (le_max_right _ _)
  | caseOpt e n s ihn ihs =>
    simp only [wireEval, Comp.queries]
    split
    · exact (ihn ρ).mono (le_max_left _ _)
    · exact (ihs _).mono (le_max_right _ _)
  | caseSum e l r ihl ihr =>
    simp only [wireEval, Comp.queries]
    split
    · exact (ihl _).mono (le_max_left _ _)
    · exact (ihr _).mono (le_max_right _ _)
  | sample s e =>
    exact (simulateQ_wireCoins_isRight_zero I _).mono (Nat.zero_le _)
  | query g e =>
    simp only [wireEval, Comp.queries]
    exact (isQueryBoundP_query_one (unifSpec + wireSpec I) (fun q => q.isRight = true)
      (.inr ⟨g, e.eval ρ⟩)).mono (hw g)
  | iter n e body ih =>
    exact iterM_queryBound (fun a => wireEval body (.cons a ρ)) _ (fun a => ih (.cons a ρ)) n _
  | findM K l p ih =>
    exact (findML_queryBound (fun x => wireEval p (.cons x ρ)) (fun x => ih (.cons x ρ))
      ((l.eval ρ).take K)).mono (take_mul_le _ K _)
  | anyM K l p ih =>
    exact (anyML_queryBound (fun x => wireEval p (.cons x ρ)) (fun x => ih (.cons x ρ))
      ((l.eval ρ).take K)).mono (take_mul_le _ K _)
  | mapM K l f ih =>
    exact (mapML_queryBound (fun x => wireEval f (.cons x ρ)) (fun x => ih (.cons x ρ))
      ((l.eval ρ).take K)).mono (take_mul_le _ K _)
  | consumeFirstM K l p mk ih =>
    exact (consumeFirstML_queryBound (fun x => wireEval p (.cons x ρ))
      (fun x => mk.eval (.cons x ρ)) (fun x => ih (.cons x ρ))
      ((l.eval ρ).take K)).mono (take_mul_le _ K _)
  | foldM K l z f ih =>
    exact (foldML_queryBound (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun x acc => ih (.cons x (.cons acc ρ))) (z.eval ρ)
      ((l.eval ρ).take K)).mono (take_mul_le _ K _)

private theorem wireRunFuel_of_adv_isRight_queryBound {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, 1 ≤ w g)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ {qrem : ℕ}, oa.IsQueryBoundP (fun q => q.isRight = true) qrem →
      ∀ (f : ℕ) (s : σ.denote),
        (wireRunFuel (C := C) h dflt oa f s).IsQueryBoundP
          (fun q => q.isRight = true) (qrem * h.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ f s
    rw [wireRunFuel_pure h dflt a f s]
    simp
  | query_bind q mx ih =>
    intro qrem hq f s
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases q with u | t
    · simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hq
      rw [wireRunFuel_inl h dflt u mx f s]
      exact (isQueryBoundP_bind
        (isQueryBoundP_query_zero (unifSpec + wireSpec I) (fun q => q.isRight = true) (.inl u)
          (by simp))
        (fun v _ => ih v (hq v) f s)).mono (by omega)
    · simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hq
      rcases f with _ | f
      · rw [wireRunFuel_inr_zero h dflt t mx s]; simp
      · rcases qrem with _ | qrem
        · omega
        · simp only [Nat.add_sub_cancel] at hq
          rw [wireRunFuel_inr_succ h dflt t mx f s, bind_map_left]
          exact IsQueryBoundP.mono
            (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw h _)
              (fun p _ => ih (C.rdec t p.1) (hq.2 (C.rdec t p.1)) f p.2))
            (by rw [Nat.add_one_mul]; omega)

private theorem wireRun1_bind_eval2_isRight_queryBound {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, 1 ≤ w g)
    (dflt : aOut.denote) (y : rIn2.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {qrem : ℕ}, oa.IsQueryBoundP (fun q => q.isRight = true) qrem →
      ∀ (f₁ f₂ : ℕ) (s : R.σ.denote),
        (wireRun1 R dflt oa f₁ s >>= fun m =>
          wireChDone R m >>= fun pm => wireEval2 R pm.2 y f₂ dflt).IsQueryBoundP
          (fun q => q.isRight = true)
          (qrem * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
            max (R.chDone.queries w ws) (R.resume.queries w ws) +
            R.finish.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro qrem _ f₁ f₂ s
    rw [wireRun1_pure R dflt b f₁ s, pure_bind]
    simp only [wireChDone, bind_assoc, pure_bind, wireEval2]
    exact (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw R.chDone _)
      fun _ _ => wireEval_isRight_queryBound w ws hw R.finish _).mono
      (by have := le_max_left (R.chDone.queries w ws) (R.resume.queries w ws); omega)
  | query_bind q mx ih =>
    intro qrem hq f₁ f₂ s
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases q with u | t
    · simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hq
      rw [wireRun1_inl R dflt u mx f₁ s, bind_assoc]
      exact (isQueryBoundP_bind
        (isQueryBoundP_query_zero (unifSpec + wireSpec I) (fun q => q.isRight = true) (.inl u)
          (by simp))
        (fun v _ => ih v (hq v) f₁ f₂ s)).mono (by omega)
    · simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hq
      rcases f₁ with _ | f₁
      · rw [wireRun1_inr_zero R dflt t mx s, pure_bind]
        simp only [wireChDone, bind_assoc, pure_bind, wireEval2]
        exact (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw R.chDone _)
          fun _ _ => wireEval_isRight_queryBound w ws hw R.finish _).mono
          (by have := le_max_left (R.chDone.queries w ws) (R.resume.queries w ws); omega)
      · rcases qrem with _ | qrem
        · omega
        · simp only [Nat.add_sub_cancel] at hq
          rw [wireRun1_inr_succ R dflt t mx f₁ s, bind_assoc]
          have hPreLe := le_max_left (R.handlePre.queries w ws) (R.handlePost.queries w ws)
          have hPostLe := le_max_right (R.handlePre.queries w ws) (R.handlePost.queries w ws)
          have hResLe := le_max_right (R.chDone.queries w ws) (R.resume.queries w ws)
          refine IsQueryBoundP.mono
            (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw R.handlePre _)
              (m := qrem * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
                max (R.chDone.queries w ws) (R.resume.queries w ws) +
                R.finish.queries w ws)
              fun res _ => ?_)
            (by rw [Nat.add_one_mul]; omega)
          rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
          · exact ih (C.rdec t v) (hq.2 (C.rdec t v)) f₁ f₂ s'
          · simp only [pure_bind, wireChDone, wireEval2, map_eq_bind_pure_comp, bind_assoc]
            refine (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw R.resume _)
              fun vs _ => isQueryBoundP_bind
                (wireRunFuel_of_adv_isRight_queryBound R.handlePost w ws hw dflt
                  (mx (C.rdec t vs.1)) (hq.2 (C.rdec t vs.1)) f₂ vs.2)
                fun qf _ => wireEval_isRight_queryBound w ws hw R.finish _).mono ?_
            have hMul : qrem * R.handlePost.queries w ws ≤
                qrem * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) :=
              Nat.mul_le_mul_left qrem hPostLe
            omega

theorem wireEval_bind_isRight_queryBound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, 1 ≤ w g)
    {qFuel : ℕ} (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a, (A a).IsQueryBoundP (fun q => q.isRight = true) qFuel)
    (x₁ : rIn.denote) (x₂ : rIn2.denote) (dflt : aOut.denote) :
    (do
      let (_, m) ← wireEval1 R A x₁ qFuel dflt
      wireEval2 R m x₂ qFuel dflt).IsQueryBoundP
      (fun q => q.isRight = true) (R.totalQueries w ws qFuel) := by
  unfold wireEval1 TwoStageCostedReduction.totalQueries
  simp only [bind_assoc]
  exact (isQueryBoundP_bind (wireEval_isRight_queryBound w ws hw R.init (.cons x₁ .nil))
    fun p _ => wireRun1_bind_eval2_isRight_queryBound R w ws hw dflt x₂ (A p.1) (hA p.1)
      qFuel qFuel p.2).mono (by omega)

end WireQueryBounds

/-! ## 2. Exact (`=`) query-conditioned 2-stage `implA` coupling transport -/

theorem bind_run'_eq_of_coup_implA_q {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {ι' : Type} {spec' : OracleSpec ι'}
    {σ : Type} (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv)
    {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hQY : GuardedQueriesWithin I A Q (fun _ => 0) 0 Y)
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a = g b) :
    ((simulateQ impl X).run' s >>= f) = ((simulateQ impl Y).run' s >>= g) := by
  have hAQ := answersInSInvQ_of_imp hA (fun _ => 0)
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1
    rwa [OptionT.run_map] at h2
  have hQK : WireQueriesWithin I Q (fun _ => 0) K 0 := by
    have hY0 : WireQueriesWithin I Q (fun _ => 0) (Option.map Prod.snd <$> K) 0 := by
      rw [hproj Prod.snd Y hJ2]; exact hQY
    exact (wireQueriesWithin_map_iff (Option.map Prod.snd) K 0).mp hY0
  have hQX : GuardedQueriesWithin I A Q (fun _ => 0) 0 X := by
    unfold GuardedQueriesWithin
    rw [← hproj Prod.fst X hJ1]
    exact (wireQueriesWithin_map_iff (Option.map Prod.fst) K 0).mpr hQK
  let Z := (simulateQ impl K).run s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 Z0 →
      (fun z : Option (α × β) × σ => (z.1.map pr, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s := by
    intro δ pr Z0 hpr hQZ
    have h := congrArg (fun z => (simulateQ impl z).run s) (hproj pr Z0 hpr)
    simp only [simulateQ_map, StateT.run_map] at h
    rw [h, simulateQ_ansGuard_run_qinv impl Q (fun _ => 0) A (fun _ => Inv) hAQ Z0 hQZ s hs]
  have hZX := hZ Prod.fst X hJ1 hQX
  have hZY := hZ Prod.snd Y hJ2 hQY
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ)
      (D : OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := by
    intro δ Z0 h D
    rw [StateT.run'_eq, bind_map_left, bind_map_left]
    rfl
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  rw [hrw X f D, hrw Y g D, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rcases hzo : z.1 with _ | ⟨a, b⟩
  · exfalso
    have hm : (z.1.map Prod.fst, z.2) ∈
        support ((fun z : Option (α × β) × σ => (z.1.map Prod.fst, z.2)) <$> Z) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hz
    rw [hZX, support_map] at hm
    obtain ⟨p, -, hp⟩ := hm
    rw [hzo] at hp
    simp at hp
  · have hzK : z.1 ∈ support K := by
      have hz' : z.1 ∈ support ((simulateQ impl K).run' s) := by
        rw [StateT.run'_eq, support_map]
        exact Set.mem_image_of_mem _ hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') impl K s hz'
    rw [hzo] at hzK
    exact hfg a b (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

/-! ## 3. Native `restrictAnsAt pqPrimAnsBudget` → `keyIndNativePrimAns` / `nativeAnsA` bridges -/

section RestrictPrimBridges

private theorem primAnsEnc_le_of_shortAnsAt {q : PrimQuery} {a : primSpec.Range q}
    (ha : ShortAnsAt primSpec pqPrimAnsBudget q a) :
    (pqAuthPrimAnsBridge.ansEnc q a).length ≤ pqPrimAnsBudget q := by
  unfold ShortAnsAt at ha
  rw [pqAuthPrimAnsBridge.sigma_split q a, List.length_append] at ha
  omega

/-- Unconditional `pqPrimAnsBudget = 2 ^ 17` on all 11 handshake `PTag`s (`.inl t`). -/
theorem pqPrimAnsBudget_inl (t : _root_.ReductionDsl.PTag)
    (x : (pqAuthPrimIface.dom (.inl t)).denote) :
    pqPrimAnsBudget (AuthPTag.enc (.inl t) x) = 2 ^ 17 := by
  cases t with
  | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; rfl
  | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; rfl
  | _ => rfl

/-- **Unconditional `keyIndNativePrimAns keyIndAnsCap`** on every `ShortAnsAt primSpec pqPrimAnsBudget`
answer across all 19 `AuthPTag`s (`pqPrimAnsBudget = 2 ^ 17 = keyIndAnsCap` on `.inl t`, and
`keyIndNativePrimAns` is `True` on `.inr _`). -/
theorem keyIndNativePrimAns_of_shortAnsAt (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (a : primSpec.Range (g.enc x)) (ha : ShortAnsAt primSpec pqPrimAnsBudget (g.enc x) a) :
    keyIndNativePrimAns keyIndAnsCap g x (g.dec x a) := by
  rcases g with t | _
  · change (layEnc sEnc (pqAuthPrimAnsBridge.codLay (.inl t))
      (pqAuthPrimAnsBridge.ansBack (.inl t) x a)).length ≤ keyIndAnsCap
    rw [pqAuthPrimAnsBridge.layEnc_ansBack (.inl t) x a]
    have h1 := primAnsEnc_le_of_shortAnsAt ha
    change (pqAuthPrimAnsBridge.ansEnc (AuthPTag.enc (.inl t) x) a).length ≤ keyIndAnsCap
    rwa [pqPrimAnsBudget_inl t x] at h1
  · trivial

abbrev liftStateless {ι ι' : Type} {S₁ : OracleSpec ι} {S₂ : OracleSpec ι'}
    (impl : QueryImpl S₁ (OracleComp S₂)) : QueryImpl S₁ (StateT Unit (OracleComp S₂)) :=
  QueryImpl.mk fun q => StateT.lift (impl q)

theorem simulateQ_run_liftStateless {ι ι' : Type} {S₁ : OracleSpec ι} {S₂ : OracleSpec ι'}
    (impl : QueryImpl S₁ (OracleComp S₂)) {α : Type} (oa : OracleComp S₁ α) :
    (simulateQ (liftStateless impl) oa).run () = (fun x => (x, ())) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
    rw [run_simulateQ_stateT_query_bind]
    have hL : (liftStateless impl q).run () = (fun a => (a, ())) <$> impl q := by
      simp [StateT.run_lift, map_eq_bind_pure_comp]
    rw [hL, bind_map_left]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
    exact bind_congr fun u => ih u

theorem simulateQ_run'_liftStateless {ι ι' : Type} {S₁ : OracleSpec ι} {S₂ : OracleSpec ι'}
    (impl : QueryImpl S₁ (OracleComp S₂)) {α : Type} (oa : OracleComp S₁ α) :
    (simulateQ (liftStateless impl) oa).run' () = simulateQ impl oa := by
  rw [StateT.run'_eq, simulateQ_run_liftStateless]
  simp [Functor.map_map]

theorem liftStateless_comp {ι₁ ι₂ ι₃ : Type} {S₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₂} {S₃ : OracleSpec ι₃}
    (f : QueryImpl S₂ (OracleComp S₃)) (g : QueryImpl S₁ (OracleComp S₂)) :
    liftStateless f ∘ₛ g = liftStateless (f ∘ₛ g) := by
  apply QueryImpl.ext; intro q
  apply StateT.ext; intro u
  cases u
  show (simulateQ (liftStateless f) (g q)).run () =
    (StateT.lift (simulateQ f (g q))).run ()
  rw [simulateQ_run_liftStateless]
  simp [map_eq_bind_pure_comp]

/-- Answer-restricting query implementation mapping `PrimBaseSpec + X` into
`unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget`. -/
@[expose] def restrictAssoc {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)] :
    QueryImpl (PrimBaseSpec + X)
      (OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)) where
  toFun
  | .inl (.inl u) =>
      (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inl u) :
        OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (unifSpec.Range u))
  | .inl (.inr pq) =>
      Subtype.val <$>
        (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inr (.inl pq)) :
          OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            { a : primSpec.Range pq //
              ShortAnsAt (primSpec + X) pqChalAnsBudget (.inl pq) a })
  | .inr xq =>
      Subtype.val <$>
        (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inr (.inr xq)) :
          OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            { a : X.Range xq //
              ShortAnsAt (primSpec + X) pqChalAnsBudget (.inr xq) a })

/-- Pullback of a `(primSpec + X)` query predicate to `PrimBaseSpec + X` (`false` on coins). -/
@[expose] def assocPred {ιX : Type} {X : OracleSpec ιX}
    (p : (primSpec + X).Domain → Bool) : (PrimBaseSpec + X).Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr pq) => p (.inl pq)
  | .inr xq => p (.inr xq)

theorem restrictAnsAt_eq_restrictAssoc_comp {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)] :
    restrictAnsAt (spec := primSpec + X) pqChalAnsBudget =
      restrictAssoc ∘ₛ (unifAssocBridge primSpec X).toQueryImpl := by
  apply QueryImpl.ext; intro q
  rcases q with u | (pq | xq)
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) :
        OracleComp (PrimBaseSpec + X) (unifSpec.Range u))
    rw [simulateQ_spec_query]; rfl
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inl (.inr pq))) :
        OracleComp (PrimBaseSpec + X) (primSpec.Range pq))
    rw [simulateQ_spec_query]; rfl
  · change _ = simulateQ restrictAssoc
      (liftM ((PrimBaseSpec + X).query (.inr xq)) :
        OracleComp (PrimBaseSpec + X) (X.Range xq))
    rw [simulateQ_spec_query]; rfl

theorem isQueryBoundP_simulateQ_restrictAssoc {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    (p : (primSpec + X).Domain → Bool) {α : Type}
    (Z : OracleComp (PrimBaseSpec + X) α) {M : ℕ}
    (hZ : Z.IsQueryBoundP (fun t => assocPred p t = true) M) :
    (simulateQ restrictAssoc Z).IsQueryBoundP
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true) M := by
  induction Z using OracleComp.inductionOn generalizing M with
  | pure _ => simp
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hZ
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rcases t with (u | pq) | xq
    · simp only [assocPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hZ
      exact (isQueryBoundP_bind (m := M)
        (isQueryBoundP_query_zero (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
          (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
          (.inl u) (by simp [liftChalPred]))
        (fun v _ => ih v (hZ v))).mono (by omega)
    · dsimp only [restrictAssoc]; simp only [monadLift_self, id_eq]; rw [bind_map_left]
      cases hp : p (.inl pq)
      · simp only [assocPred, hp, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hZ
        exact (isQueryBoundP_bind (m := M)
          (isQueryBoundP_query_zero (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
            (.inr (.inl pq)) (by simp [liftChalPred, hp]))
          (fun v _ => ih v.1 (hZ v.1))).mono (by omega)
      · simp only [assocPred, hp, not_true_eq_false, false_or, ↓reduceIte] at hZ
        rcases M with _ | M
        · omega
        · simp only [Nat.add_sub_cancel] at hZ
          exact (isQueryBoundP_bind (m := M)
            (isQueryBoundP_query_one (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
              (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
              (.inr (.inl pq)))
            (fun v _ => ih v.1 (hZ.2 v.1))).mono (by omega)
    · dsimp only [restrictAssoc]; simp only [monadLift_self, id_eq]; rw [bind_map_left]
      cases hx : p (.inr xq)
      · simp only [assocPred, hx, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hZ
        exact (isQueryBoundP_bind (m := M)
          (isQueryBoundP_query_zero (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
            (.inr (.inr xq)) (by simp [liftChalPred, hx]))
          (fun v _ => ih v.1 (hZ v.1))).mono (by omega)
      · simp only [assocPred, hx, not_true_eq_false, false_or, ↓reduceIte] at hZ
        rcases M with _ | M
        · omega
        · simp only [Nat.add_sub_cancel] at hZ
          exact (isQueryBoundP_bind (m := M)
            (isQueryBoundP_query_one (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
              (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) p q = true)
              (.inr (.inr xq)))
            (fun v _ => ih v.1 (hZ.2 v.1))).mono (by omega)

private theorem answersInSInv_restrictPrim {J : Iface pqAtomicSig PrimBaseSpec}
    [BitCodec (wireSpec J).Domain]
    [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) primSpec) (Ans : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hAns : ∀ g x a, Q g x → ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨g, x⟩) a →
      Ans g x (e.ansBack ⟨g, x⟩ a)) :
    AnswersInSInv (liftStateless (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) ∘ₛ e.impl)
      (fun g x y => Q g x → Ans g x y) (fun _ => True) := by
  refine ⟨fun u _ _ p _ => trivial, fun g x _ _ p hp => ⟨fun hQ => ?_, trivial⟩⟩
  rw [liftStateless_comp] at hp
  have h1 : (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inr ⟨g, x⟩) =
      (fun v : { a : primSpec.Range (e.toQ ⟨g, x⟩) //
        ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨g, x⟩) a } =>
          e.ansBack ⟨g, x⟩ v.1) <$>
        (query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget)
          (.inr (e.toQ ⟨g, x⟩)) :
          OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
            { a : primSpec.Range (e.toQ ⟨g, x⟩) //
              ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨g, x⟩) a }) := by
    change simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (e.ansBack ⟨g, x⟩ <$>
        (liftM ((unifSpec + primSpec).query (Sum.inr (e.toQ ⟨g, x⟩))) :
          OracleComp (unifSpec + primSpec) (primSpec.Range (e.toQ ⟨g, x⟩)))) = _
    rw [simulateQ_map, simulateQ_spec_query]
    simp [restrictAnsAt, Functor.map_map]
  change p ∈ support ((StateT.lift
    ((restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inr ⟨g, x⟩))).run ()) at hp
  rw [h1] at hp
  have hL : ∀ {α : Type} (m : OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) α),
      (StateT.lift m).run () = (fun y => (y, ())) <$> m := by
    intro α m; simp [StateT.run_lift, map_eq_bind_pure_comp]
  rw [hL, support_map, Set.mem_image] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  rw [support_map, Set.mem_image] at hy
  obtain ⟨⟨a, ha⟩, -, rfl⟩ := hy
  exact hAns g x a hQ ha

theorem isQueryBoundP_simulateQ_restrictPrim {J : Iface pqAtomicSig PrimBaseSpec}
    [BitCodec (wireSpec J).Domain]
    [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) primSpec) {α : Type}
    (Z : OracleComp (unifSpec + wireSpec J) α) {M : ℕ}
    (hZ : Z.IsQueryBoundP (fun q => q.isRight = true) M) :
    (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) Z).IsQueryBoundP
      (fun q => q.isRight = true) M := by
  induction Z using OracleComp.inductionOn generalizing M with
  | pure _ => simp
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hZ
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rcases q with u | ⟨g, x⟩
    · simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hZ
      have h0 : (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inl u) =
          (query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget) (.inl u) :
            OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) (unifSpec.Range u)) := by
        change simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (liftM ((unifSpec + primSpec).query (Sum.inl u)) :
            OracleComp (unifSpec + primSpec) (unifSpec.Range u)) = _
        rw [simulateQ_spec_query]
        rfl
      change (((restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inl u)) >>=
        fun v => simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (mx v))
          |>.IsQueryBoundP _ _
      rw [h0]
      exact (isQueryBoundP_bind
        (isQueryBoundP_query_zero (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
          (fun q => q.isRight = true) (.inl u) (by simp))
        (fun v _ => ih v (hZ v))).mono (by omega)
    · simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hZ
      rcases M with _ | M
      · omega
      · simp only [Nat.add_sub_cancel] at hZ
        have h1 : (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inr ⟨g, x⟩) =
            (fun v : { a : primSpec.Range (e.toQ ⟨g, x⟩) //
              ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨g, x⟩) a } =>
                e.ansBack ⟨g, x⟩ v.1) <$>
              (query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget)
                (.inr (e.toQ ⟨g, x⟩)) :
                OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
                  { a : primSpec.Range (e.toQ ⟨g, x⟩) //
                    ShortAnsAt primSpec pqPrimAnsBudget (e.toQ ⟨g, x⟩) a }) := by
          change simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
            (e.ansBack ⟨g, x⟩ <$>
              (liftM ((unifSpec + primSpec).query (Sum.inr (e.toQ ⟨g, x⟩))) :
                OracleComp (unifSpec + primSpec) (primSpec.Range (e.toQ ⟨g, x⟩)))) = _
          rw [simulateQ_map, simulateQ_spec_query]
          simp [restrictAnsAt, Functor.map_map]
        change (((restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (.inr ⟨g, x⟩)) >>=
          fun v => simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl) (mx v))
            |>.IsQueryBoundP _ _
        rw [h1, bind_map_left]
        exact (isQueryBoundP_bind
          (isQueryBoundP_query_one (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
            (fun q => q.isRight = true) (.inr (e.toQ ⟨g, x⟩)))
          (fun v _ => ih (e.ansBack ⟨g, x⟩ v.1) (hZ.2 _))).mono (by omega)

/-- Generic 2-stage `Res2ForAbstract.queryCaps` (`q_prim`) from `KernelSim2Q`. -/
theorem res2_prim_queryCaps_of_kernelSim2Q {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    (B_ws : WireSec primSpec PrimBaseSpec pqAuthPrimIface) (f : SampFn pqAuthPrimIface)
    (Ans : AnsPred pqAuthPrimIface) (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    {YOK : rIn2.denote → Prop}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec rIn.denote ch.denote rIn2.denote
      Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel q_prim : ℕ)
    (hTot : (reSampR2 f Rd).totalQueries (I := reSampI pqAuthPrimIface f)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight qFuel ≤ q_prim)
    (hAns : ∀ g x a, Q g x → ShortAnsAt primSpec pqPrimAnsBudget (B_ws.toQ g x) a →
      Ans g x (B_ws.ansBack g x a))
    (oa : OracleComp (unifSpec + G) Bool) (hqOa : oa.IsQueryBoundP (fun q => q.isRight = true) qFuel)
    (x₁ : rIn.denote) (x₂ : rIn2.denote) (hx₂ : YOK x₂)
    (hSim : KernelSim2Q B_ws f Ans Q Rd YOK wire R w qFuel oa x₁) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      q_prim :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI pqAuthPrimIface f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec) pqPrimAnsBudget
    have hComp := liftStateless_comp impl₀ e.impl
    have hInv := answersInSInv_restrictPrim e Ans Q hAns
    obtain ⟨RelMid, hC, hQW₁, hStage2⟩ := hSim
    have hLHS : simulateQ impl₀
        (do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
          R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel) =
        ((simulateQ (liftStateless impl₀ ∘ₛ e.impl)
          (R.eval1Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
            (fun _ => oa) x₁ qFuel)).run' () >>= fun p =>
          (simulateQ (liftStateless impl₀ ∘ₛ e.impl)
            (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
              p.2 x₂ qFuel)).run' ()) := by
      rw [simulateQ_bind, eval1Kernel_transport e R w RAMMacros.none wire (wireBridgeT J)
        (wireBridgeT J), QueryImpl.simulateQ_compose, hComp, simulateQ_run'_liftStateless]
      refine bind_congr fun p => ?_
      rcases p with ⟨_, mid⟩
      dsimp only
      rw [eval2Kernel_transport e R w RAMMacros.none wire (wireBridgeT J) (wireBridgeT J),
        ← QueryImpl.simulateQ_compose, simulateQ_run'_liftStateless]
    rw [hLHS]
    have hEq := bind_run'_eq_of_coup_implA_q (I := J) Ans Q (liftStateless impl₀ ∘ₛ e.impl)
      (fun _ => True) hInv hC hQW₁ () trivial
      (fun p => (simulateQ (liftStateless impl₀ ∘ₛ e.impl)
        (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
          p.2 x₂ qFuel)).run' ())
      (fun q => (simulateQ (liftStateless impl₀ ∘ₛ e.impl)
        (wireEval2 (reSampR2 f Rd) q.2 x₂ qFuel wire.cAOut.defaultVal)).run' ())
      (fun p q hRel => by
        obtain ⟨hQW₂, hK₂⟩ := hStage2 p.2 q.2 hRel.2 x₂ hx₂
        have h2 := congrArg (Prod.fst <$> ·) (run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0
          (liftStateless impl₀ ∘ₛ e.impl) (fun _ _ => True)
          (answersInSInvQ_of_imp hInv (fun _ => 0)) wire.cOut.defaultVal hK₂ hQW₂ () trivial)
        simpa only [StateT.run'_eq] using h2)
    rw [hEq, hComp, simulateQ_run'_liftStateless]
    have hRHS : (simulateQ (impl₀ ∘ₛ e.impl)
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal) >>= fun q =>
        (simulateQ (liftStateless (impl₀ ∘ₛ e.impl))
          (wireEval2 (reSampR2 f Rd) q.2 x₂ qFuel wire.cAOut.defaultVal)).run' ()) =
        simulateQ (impl₀ ∘ₛ e.impl) (do
          let (_, m) ← wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal
          wireEval2 (reSampR2 f Rd) m x₂ qFuel wire.cAOut.defaultVal) := by
      rw [simulateQ_bind]
      refine bind_congr fun q => ?_
      rcases q with ⟨_, m⟩
      dsimp only
      rw [simulateQ_run'_liftStateless]
    rw [hRHS]
    exact (isQueryBoundP_simulateQ_restrictPrim e _
      (wireEval_bind_isRight_queryBound (reSampR2 f Rd) authPrimIfacePrimQueryWeight
        samplerZeroQueryWeight (fun _ => le_rfl) (fun _ => oa) (fun _ => hqOa) x₁ x₂
        wire.cAOut.defaultVal)).mono hTot

end RestrictPrimBridges

/-! ## 4. Concrete `queryCaps` closers for `KeyInd.shcr`, `Auth.ck`, `Auth.shcr`, and `Auth.cpa` -/

section ConcretePqxdhQueryCaps

theorem wireQueriesWithin_true {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    WireQueriesWithin I (fun _ _ => True) (fun _ => 0) oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQueriesWithin]
  | query_bind t mx ih =>
    simp only [WireQueriesWithin, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v
    · exact ⟨Nat.zero_le 0, trivial, fun y => ih y⟩

theorem kernelSim2Q_true_of_kernelSim2 {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    (B_ws : WireSec primSpec PrimBaseSpec pqAuthPrimIface) (f : SampFn pqAuthPrimIface)
    (Ans : AnsPred pqAuthPrimIface)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    {YOK : rIn2.denote → Prop}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec rIn.denote ch.denote rIn2.denote
      Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x₁ : rIn.denote)
    (hSim : KernelSim2 B_ws f Ans Rd YOK wire R w qFuel oa x₁) :
    KernelSim2Q B_ws f Ans (fun _ _ => True) Rd YOK wire R w qFuel oa x₁ :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    obtain ⟨RelMid, hC, h2⟩ := hSim
    exact ⟨RelMid, hC, wireQueriesWithin_true (reSampI pqAuthPrimIface f) _,
      fun mid m hm y hy => ⟨wireQueriesWithin_true (reSampI pqAuthPrimIface f) _, h2 mid m hm y hy⟩⟩

private theorem ki_shcr_queryCaps_of_kernelSim2_gen (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w)
    (Rd0 : TwoStageCostedReduction pqAtomicOps pqPrimIface (keyIndSpec S) (pqKeyIndCodec S)
      (.prod (PB 1568) (PB 3168)) .unit .bool (PB 1568)
      (.prod (PB 32) (PB 1568)) (PB 1568))
    (hQ0 : Rd0.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    (R : TwoStageRAMTransducer)
    (hSim : ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
          (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ nIO)
          (shcrWire (keyIndGame S)) R w b.q_total oa x₁) :
    ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
            (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
        (fun q => q.isRight = true)
        (primQueryBudget S b) := by
  intro x₁ x₂ hx₁ hx₂ oa hAGB
  let fp := pqBaseSampFn w hw
  have h1 := totalQueries_reSampR2 (f := fp) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total
  have h2 := CanonComp.canonAuthPrimR2_totalQueries tightWidths
    (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight) (fun _ => rfl)
    (pqPrimToAuthR2 Rd0) b.q_total
  have h3 := pqPrimToAuthR2_totalQueries Rd0 b.q_total
  have hTot : (reSampR2 fp (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))).totalQueries
      (I := reSampI pqAuthPrimIface fp)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
    Nat.le_trans (Nat.le_of_eq (h1.trans (h2.trans h3))) hQ0
  exact res2_prim_queryCaps_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths) fp
    (keyIndNativePrimAns keyIndAnsCap) (fun _ _ => True)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0)) (shcrWire (keyIndGame S)) R w
    b.q_total (primQueryBudget S b) hTot
    (fun g x a _ ha => keyIndNativePrimAns_of_shortAnsAt g x a ha)
    oa hAGB.1 x₁ x₂ hx₂
    (kernelSim2Q_true_of_kernelSim2 (pqAuthPrimWireSecW tightWidths) fp
      (keyIndNativePrimAns keyIndAnsCap) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
      (YOK := fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ nIO)
      (shcrWire (keyIndGame S)) R w b.q_total oa x₁ (hSim x₁ x₂ hx₁ hx₂ oa hAGB))

/-- **Unconditional `Res2ForAbstract.queryCaps` closer for `KeyInd.shcr`**
(`clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)`, shared across L1, L3, and Main CLI) from
`KernelSim2` at `keyIndNativePrimAns keyIndAnsCap`. -/
theorem ki_shcr_queryCaps_of_kernelSim2 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w) (R : TwoStageRAMTransducer)
    (hSim : ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths
            (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ nIO)
          (shcrWire (keyIndGame S)) R w b.q_total oa x₁) :
    ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
            (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
        (fun q => q.isRight = true)
        (primQueryBudget S b) :=
  ki_shcr_queryCaps_of_kernelSim2_gen S b hw (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))
    ((totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b)) R hSim

end ConcretePqxdhQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
