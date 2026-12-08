/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) `finish` 32B Output Bound & `queryCaps` (`AuthGdhSimMidCaps`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps

open OracleComp OracleSpec
open _root_.MainSecurity (OracleRAMTransducer RAMMacros ShortAnsAt restrictAnsAt specAnsAt)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface PB Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes PrimBaseSpec QueryBudget Setup authSpec
  primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (FirstMsgPTag authCodec pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireRedR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonAuthSigDdhC canonAuthSigDdhQuery canonAuthSigDdhR canonAuthSigDdhR_eval mapQueryComp
  pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampIn1
  clampIn1_eval_eq_clamped redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK gdhChalPreds
  isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q
  wirePred)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (a1g2KindProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (a1g2KindProgH_ddhBounded
  a1g2KindProgH_sigBounded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (assocSigDdhPred
  isQueryBoundP_eval_reSampR_sigDdh_iff isQueryBoundP_of_wireBridge_sigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery
  canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (truncQ canonKiTruncQuery)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT widenPBE widenSigDom mapQueryComp
  mapQueryRed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdhR)

/-! ### Unconditional `|v| ≤ 32` on `(localCanonAuTGdhR S b w hw).finish` -/

section FinishSafe32

private def varIdx32 : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx32 v + 1

private def isNonTracked32 : Ty pqAtomicSig → Bool
  | .base (.pbytes k) => (k : ℕ) != 32
  | .opt t | .list t => isNonTracked32 t
  | _ => true

private def Safe32Val : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes k), v => (k : ℕ) = 32 → List.length v ≤ 32
  | .opt _, Option.none => True
  | .opt t, Option.some x => Safe32Val t x
  | .list t, xs => ∀ x ∈ xs, Safe32Val t x
  | _, _ => True

private theorem safe32Val_of_nonTracked :
    ∀ (t : Ty pqAtomicSig), isNonTracked32 t = true → ∀ (v : t.denote), Safe32Val t v
  | .base b, h, _ => by
      cases b with
      | pbytes k => intro hk; simp [isNonTracked32, hk] at h
      | _ => trivial
  | .opt _, _, Option.none => trivial
  | .opt t, h, Option.some x => safe32Val_of_nonTracked t h x
  | .list t, h, _ => fun x _ => safe32Val_of_nonTracked t h x
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .prod _ _, _, _ | .sum _ _, _, _ | .tbl _, _, _ =>
      trivial

private def EnvSafe32 {Γ : List (Ty pqAtomicSig)} (ctx : List Bool) (ρ : Env Γ) : Prop :=
  ∀ (t : Ty pqAtomicSig) (x : Var Γ t), ctx.getD (varIdx32 x) false = true → Safe32Val t (ρ.get x)

private theorem envSafe32_nil {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) : EnvSafe32 [] ρ := by
  intro _ _ h; simp at h

private theorem envSafe32_cons {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    {ctx : List Bool} {ρ : Env Γ} (h : EnvSafe32 ctx ρ) (b : Bool) (y : u.denote)
    (hy : b = true → Safe32Val u y) :
    EnvSafe32 (b :: ctx) (Env.cons y ρ) := by
  intro t x hx
  cases x with
  | zero => exact hy hx
  | succ x => exact h t x hx

private def opSafe32B : AtomicPureOp → Bool
  | .pbytesTakeK _ k => (k : ℕ) == 32
  | .pbytesLit k bs => if (k : ℕ) == 32 then decide (bs.length ≤ 32) else true
  | o => isNonTracked32 (pqAtomicOps.cod o)

private theorem opSafe32B_sound (o : AtomicPureOp) (v : (pqAtomicOps.dom o).denote)
    (h : opSafe32B o = true) : Safe32Val (pqAtomicOps.cod o) (pqAtomicOps.eval o v) := by
  cases o with
  | pbytesTakeK m k =>
      have hk : (k : ℕ) = 32 := of_decide_eq_true h
      intro _
      show List.length (List.take (k : ℕ) v) ≤ 32
      rw [hk]; exact List.length_take_le 32 v
  | pbytesLit k bs =>
      intro hk
      simp only [opSafe32B, hk, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact h
  | _ => exact safe32Val_of_nonTracked _ h _

private def exprSafe32B : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List Bool → Expr pqAtomicOps Γ t → Bool
  | _, t, ctx, .var x => isNonTracked32 t || ctx.getD (varIdx32 x) false
  | _, _, _, .op o _ => opSafe32B o
  | _, _, _, .none | _, _, _, .nil => true
  | _, _, ctx, .some a => exprSafe32B ctx a
  | _, _, ctx, .cons a b => exprSafe32B ctx a && exprSafe32B ctx b
  | _, _, ctx, .mapB _ _ f => exprSafe32B (false :: ctx) f
  | _, _, ctx, .ite _ a b => exprSafe32B ctx a && exprSafe32B ctx b
  | _, _, ctx, .letE a b => exprSafe32B (exprSafe32B ctx a :: ctx) b
  | _, _, ctx, .caseOpt e n s => exprSafe32B ctx n && exprSafe32B (exprSafe32B ctx e :: ctx) s
  | _, _, ctx, .caseSum _ l r => exprSafe32B (false :: ctx) l && exprSafe32B (false :: ctx) r
  | _, t, _, _ => isNonTracked32 t

private theorem exprSafe32B_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ (ctx : List Bool) (ρ : Env Γ),
      EnvSafe32 ctx ρ → exprSafe32B ctx e = true → Safe32Val t (e.eval ρ) := by
  induction e with
  | var x =>
      intro ctx ρ hρ h
      simp only [exprSafe32B, Bool.or_eq_true] at h
      rcases h with hnt | hv
      · exact safe32Val_of_nonTracked _ hnt _
      · exact hρ _ x hv
  | op o a _ => intro _ ρ _ h; exact opSafe32B_sound o (a.eval ρ) h
  | none => intro _ _ _ _; trivial
  | nil => intro _ _ _ _ _ hx; nomatch hx
  | some a iha => intro ctx ρ hρ h; exact iha ctx ρ hρ h
  | cons a b iha ihb =>
      intro ctx ρ hρ h x hx
      simp only [exprSafe32B, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact iha ctx ρ hρ h.1
      · exact ihb ctx ρ hρ h.2 x hmem
  | mapB K l f _ ihf =>
      intro ctx ρ hρ h y hy
      dsimp only [Expr.eval] at hy
      rw [List.mem_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact ihf (false :: ctx) (.cons x ρ) (envSafe32_cons hρ false x (fun hf => by cases hf)) h
  | ite c a b _ iha ihb =>
      intro ctx ρ hρ h
      simp only [exprSafe32B, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; split
      · exact iha ctx ρ hρ h.1
      · exact ihb ctx ρ hρ h.2
  | letE a b iha ihb =>
      intro ctx ρ hρ h
      exact ihb _ _ (envSafe32_cons hρ _ _ (iha ctx ρ hρ)) h
  | caseOpt e n s ihe ihn ihs =>
      intro ctx ρ hρ h
      simp only [exprSafe32B, Bool.and_eq_true] at h
      dsimp only [Expr.eval]
      rcases hm : e.eval ρ with _ | z
      · exact ihn ctx ρ hρ h.1
      · exact ihs _ (.cons z ρ)
          (envSafe32_cons hρ _ z (fun he => by
            have hs := ihe ctx ρ hρ he
            rw [hm] at hs; exact hs)) h.2
  | caseSum e l r _ ihl ihr =>
      intro ctx ρ hρ h
      simp only [exprSafe32B, Bool.and_eq_true] at h
      dsimp only [Expr.eval]; split
      · exact ihl _ _ (envSafe32_cons hρ false _ (fun hf => by cases hf)) h.1
      · exact ihr _ _ (envSafe32_cons hρ false _ (fun hf => by cases hf)) h.2
  | _ => intro _ _ _ h; exact safe32Val_of_nonTracked _ h _

private def compSafe32B {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List Bool → Comp pqAtomicOps I Γ t → Bool
  | _, _, ctx, .ret e => exprSafe32B ctx e
  | _, _, ctx, .bind c k => compSafe32B (compSafe32B ctx c :: ctx) k
  | _, _, ctx, .ite _ c d => compSafe32B ctx c && compSafe32B ctx d
  | _, _, ctx, .caseOpt e n s => compSafe32B ctx n && compSafe32B (exprSafe32B ctx e :: ctx) s
  | _, _, ctx, .caseSum _ l r => compSafe32B (false :: ctx) l && compSafe32B (false :: ctx) r
  | _, _, ctx, .findM _ l _ => exprSafe32B ctx l
  | _, _, ctx, .foldM _ _ z f => exprSafe32B ctx z && compSafe32B (false :: true :: ctx) f
  | _, t, _, _ => isNonTracked32 t

private theorem compSafe32B_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ctx : List Bool)
      (c : Comp pqAtomicOps I Γ t),
      compSafe32B ctx (reSampC f c) = compSafe32B ctx c := by
  intro Γ t ctx c
  induction c generalizing ctx with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 =>
      simp only [reSampC, compSafe32B, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, compSafe32B, ih1, ih2]
  | findM _ _ _ _ => rfl
  | foldM _ _ _ _ ih =>
      simp only [reSampC, compSafe32B, ih]
  | iter _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ => rfl

private theorem gsupp_findML_mem {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) {z : α},
      some z ∈ gsupp I A (_root_.ReductionDsl.findML p xs) → z ∈ xs
  | [], _, h => by cases mem_gsupp_pure h
  | x :: xs, z, h => by
      obtain ⟨b, -, hb⟩ := mem_gsupp_bind h
      cases b with
      | true => cases mem_gsupp_pure hb; exact List.mem_cons_self
      | false => exact List.mem_cons_of_mem x (gsupp_findML_mem p xs hb)

private theorem compSafe32B_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ (ctx : List Bool) (ρ : Env Γ),
      EnvSafe32 ctx ρ → compSafe32B ctx c = true →
      ∀ v ∈ gsupp I A (wireEval c ρ), Safe32Val t v := by
  induction c with
  | ret e =>
      intro ctx ρ hρ hc v hv
      cases mem_gsupp_pure hv
      exact exprSafe32B_sound e ctx ρ hρ hc
  | bind c k ihc ihk =>
      intro ctx ρ hρ hc v hv
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact ihk _ (.cons x ρ)
        (envSafe32_cons hρ _ x (fun hcb => ihc ctx ρ hρ hcb x hx)) hc v hv'
  | ite b c d ihc ihd =>
      intro ctx ρ hρ hc v hv
      simp only [compSafe32B, Bool.and_eq_true] at hc
      dsimp only [wireEval] at hv; split at hv
      · exact ihc ctx ρ hρ hc.1 v hv
      · exact ihd ctx ρ hρ hc.2 v hv
  | caseOpt e n s ihn ihs =>
      intro ctx ρ hρ hc v hv
      simp only [compSafe32B, Bool.and_eq_true] at hc
      dsimp only [wireEval] at hv
      rcases hm : e.eval ρ with _ | z
      · rw [hm] at hv; exact ihn ctx ρ hρ hc.1 v hv
      · rw [hm] at hv
        exact ihs _ (.cons z ρ)
          (envSafe32_cons hρ _ z (fun he => by
            have hs := exprSafe32B_sound e ctx ρ hρ he
            rw [hm] at hs; exact hs)) hc.2 v hv
  | caseSum e l r ihl ihr =>
      intro ctx ρ hρ hc v hv
      simp only [compSafe32B, Bool.and_eq_true] at hc
      dsimp only [wireEval] at hv
      rcases hm : e.eval ρ with x | y
      · rw [hm] at hv
        exact ihl _ (.cons x ρ) (envSafe32_cons hρ false x (fun hf => by cases hf)) hc.1 v hv
      · rw [hm] at hv
        exact ihr _ (.cons y ρ) (envSafe32_cons hρ false y (fun hf => by cases hf)) hc.2 v hv
  | findM K l p _ =>
      intro ctx ρ hρ hc v hv
      cases v with
      | none => trivial
      | some z =>
          exact exprSafe32B_sound l ctx ρ hρ hc z
            (List.mem_of_mem_take (gsupp_findML_mem _ _ hv))
  | @foldM _ a u K l z f ihf =>
      intro ctx ρ hρ hc v hv
      simp only [compSafe32B, Bool.and_eq_true] at hc
      have hz0 := exprSafe32B_sound z ctx ρ hρ hc.1
      dsimp only [wireEval] at hv
      suffices hfold : ∀ (xs : List a.denote) (acc : u.denote), Safe32Val u acc →
          ∀ o ∈ gsupp I A
            (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) acc xs),
            Safe32Val u o from
        hfold ((l.eval ρ).take K) (z.eval ρ) hz0 v hv
      intro xs
      induction xs with
      | nil =>
          intro acc hacc o ho
          cases mem_gsupp_pure ho; exact hacc
      | cons x xs ihx =>
          intro acc hacc o ho
          obtain ⟨acc', hacc', ho'⟩ := mem_gsupp_bind ho
          have hs_acc' := ihf (false :: true :: ctx) (.cons x (.cons acc ρ))
            (envSafe32_cons (envSafe32_cons hρ true acc (fun _ => hacc)) false x
              (fun hf => by cases hf)) hc.2 acc' hacc'
          exact ihx acc' hs_acc' o ho'
  | _ => intro _ _ _ hc v _; exact safe32Val_of_nonTracked _ hc v

private theorem a1g2KindFinish_safe32B (S : Setup) (b : QueryBudget) :
    compSafe32B [] (canonAuTruncC tightWidths (clampIn1 (a1g2KindProgH S b)).finish) = true := by
  as_aux_lemma => kernel_rfl

attribute [local irreducible] compSafe32B

/-- **Unconditional `|v| ≤ 32` on `(localCanonAuTGdhR S b w hw).finish`**: holds for EVERY answer
predicate `A`, EVERY state `s`, and EVERY bit `bv`. -/
theorem localCanonAuTGdh_finish_len_le_32 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)))
    (s : (localCanonAuTGdhR S b w hw).σ.denote) (bv : Bool) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) A
      (wireEval (localCanonAuTGdhR S b w hw).finish (.cons s (.cons bv .nil))),
      v.length ≤ 32 := by
  have hB : compSafe32B (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      [] (localCanonAuTGdhR S b w hw).finish = true :=
    (compSafe32B_reSampC (I := pqAuthSigAndDdhIface)
      (pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface)
      [] (canonAuTruncC tightWidths (clampIn1 (a1g2KindProgH S b)).finish)).trans
      (a1g2KindFinish_safe32B S b)
  intro v hv
  exact compSafe32B_sound (A := A) (localCanonAuTGdhR S b w hw).finish
    [] (.cons s (.cons bv .nil)) (envSafe32_nil _) hB v hv rfl

end FinishSafe32

/-! ### 1-to-1 Truncated-Answer Oracle Emulation for `canonKiTruncR` `queryCaps` -/

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle

/-- Pure answer truncation on `PrimBaseSpec + sigAndDdhSpec` matching `canonKiTruncQuery`. -/
@[expose] def truncChalAns :
    (q : (PrimBaseSpec + sigAndDdhSpec).Domain) →
      (PrimBaseSpec + sigAndDdhSpec).Range q → (PrimBaseSpec + sigAndDdhSpec).Range q
  | .inl (.inl _), v => v
  | .inl (.inr q), v =>
      match q, v with
      | .x25519 _ _, y | .x25519Base _, y | .pow8 _, y | .sigPkGen _, y => y.take 32
      | .isCanonical _, y | .sigVerify _ _ _, y => y
      | .sigSign _ _ _, y => y.take 64
      | .kemKeyGen _, y => (y.1.take 1568, y.2.take 3168)
      | .kemEncaps _ _, none => none
      | .kemEncaps _ _, some p => some (p.1.take 32, p.2.take 1568)
      | .kemDecaps _ _, none => none
      | .kemDecaps _ _, some s => some (s.take 32)
      | .hkdfDerive96 _, ⟨rk, ckA, ckB⟩ => ⟨rk.take 32, ckA.take 32, ckB.take 32⟩
      | .rootCreateChain _ _, y | .chainKdfSeed _, y | .chainKdfNext _, y
      | .spqrInitSend _ _, y | .spqrInitRecv _ _, y | .deriveMsgKeys _ _, y
      | .aeadEnc _ _ _, y | .aeadDec _ _ _, y => y
  | .inr (.inl (.sign _)), v => v.take 64
  | .inr (.inr _), v => v

@[expose] def truncChalImpl :
    QueryImpl (PrimBaseSpec + sigAndDdhSpec) (OracleComp (PrimBaseSpec + sigAndDdhSpec))
  | .inl (.inr (.isCanonical x)) =>
      let ok := decide (x.length = 32)
      (fun y => ok && y) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inl (.inr (.isCanonical (if ok then x else []))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)
  | .inr (.inr (X, Y, Z)) =>
      let ok := decide (X.length = 32) && decide (Y.length = 32)
      (fun y => ok && y) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inr (.inr (if ok then (X, Y, Z) else ([], [], Z))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)
  | q => truncChalAns q <$> (liftM ((PrimBaseSpec + sigAndDdhSpec).query q) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _)

private theorem simulateQ_liftM_query_eq {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) (q : spec₁.Domain) :
    simulateQ impl (liftM (spec₁.query q) : OracleComp spec₁ (spec₁.Range q)) = impl q := by
  simp

theorem isQueryBoundP_simulateQ_truncChalImpl
    (p : (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpCan : ∀ x, p (.inl (.inr (.isCanonical x))) = p (.inl (.inr (.isCanonical []))))
    (hpDdh : ∀ X Y Z, p (.inr (.inr (X, Y, Z))) = p (.inr (.inr ([], [], Z))))
    {α : Type} (oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) {m : ℕ}
    (h : IsQueryBoundP oa (fun q => p q = true) m) :
    IsQueryBoundP (simulateQ truncChalImpl oa) (fun q => p q = true) m := by
  have hStep : ∀ (q q' : (PrimBaseSpec + sigAndDdhSpec).Domain)
      (fn : (PrimBaseSpec + sigAndDdhSpec).Range q' → (PrimBaseSpec + sigAndDdhSpec).Range q)
      (mx : (PrimBaseSpec + sigAndDdhSpec).Range q → OracleComp (PrimBaseSpec + sigAndDdhSpec) α)
      {m : ℕ},
      p q' = p q →
      (∀ u, IsQueryBoundP (mx u) (fun r => p r = true) m →
        IsQueryBoundP (simulateQ truncChalImpl (mx u)) (fun r => p r = true) m) →
      (∀ u, IsQueryBoundP (mx u) (fun r => p r = true) (m - 1) →
        IsQueryBoundP (simulateQ truncChalImpl (mx u)) (fun r => p r = true) (m - 1)) →
      IsQueryBoundP (liftM ((PrimBaseSpec + sigAndDdhSpec).query q) >>= mx)
        (fun r => p r = true) m →
      IsQueryBoundP
        ((fn <$> (liftM ((PrimBaseSpec + sigAndDdhSpec).query q') :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>=
          fun u => simulateQ truncChalImpl (mx u))
        (fun r => p r = true) m := by
    intro q q' fn mx m hpq ih0 ih1 h0
    rw [bind_map_left]
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h0 ⊢
    rw [hpq]
    by_cases hp : p q = true
    · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h0 ⊢
      exact ⟨h0.1, fun raw => ih1 (fn raw) (h0.2 (fn raw))⟩
    · have hpf : p q = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h0 ⊢
      exact fun raw => ih0 (fn raw) (h0 (fn raw))
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [simulateQ_query_bind]
      rcases q with (u | pq) | (sq | ⟨X, Y, Z⟩)
      · exact hStep (.inl (.inl u)) (.inl (.inl u)) (truncChalAns (.inl (.inl u))) mx rfl
          (fun u0 => ih u0) (fun u0 => ih u0) h
      · cases pq with
        | isCanonical x =>
            exact hStep (.inl (.inr (.isCanonical x)))
              (.inl (.inr (.isCanonical (if decide (x.length = 32) then x else []))))
              (fun y => decide (x.length = 32) && y) mx
              (by split_ifs <;> [rfl; exact (hpCan x).symm])
              (fun u0 => ih u0) (fun u0 => ih u0) h
        | _ =>
            exact hStep _ _ _ mx rfl (fun u0 => ih u0) (fun u0 => ih u0) h
      · exact hStep (.inr (.inl sq)) (.inr (.inl sq)) (truncChalAns (.inr (.inl sq))) mx rfl
          (fun u0 => ih u0) (fun u0 => ih u0) h
      · exact hStep (.inr (.inr (X, Y, Z)))
          (.inr (.inr (if decide (X.length = 32) && decide (Y.length = 32)
            then (X, Y, Z) else ([], [], Z))))
          (fun y => (decide (X.length = 32) && decide (Y.length = 32)) && y) mx
          (by split_ifs <;> [rfl; exact (hpDdh X Y Z).symm])
          (fun u0 => ih u0) (fun u0 => ih u0) h

private theorem simulateQ_truncChalImpl_fm {W : CanonWidths} {Γ : List (Ty pqAtomicSig)}
    (fm : FirstMsgPTag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inr fm)))) (ρ : Env Γ) :
    simulateQ truncChalImpl ((canonAuthSigDdhQuery W (.inl (.inr fm)) e).eval ρ) =
      (canonAuthSigDdhQuery W (.inl (.inr fm)) e).eval ρ := by
  have hIdQ : ∀ (fm' : FirstMsgPTag) {Δ}
      (e' : Expr pqAtomicOps Δ (pqAuthSigAndDdhIface.dom (.inl (.inr fm')))) (ρ' : Env Δ),
      simulateQ truncChalImpl
          ((Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e').eval ρ') =
        (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e').eval ρ' := by
    intro fm' Δ e' ρ'
    change simulateQ truncChalImpl
        (fm'.dec (e'.eval ρ') <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inr (fm'.enc (e'.eval ρ'))))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) =
      fm'.dec (e'.eval ρ') <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inr (fm'.enc (e'.eval ρ'))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    rw [simulateQ_map, simulateQ_liftM_query_eq]
    have himpl : truncChalImpl (.inl (.inr (fm'.enc (e'.eval ρ')))) =
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inr (fm'.enc (e'.eval ρ'))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _) := by
      cases fm' <;> (dsimp only [FirstMsgPTag.enc, truncChalImpl, truncChalAns]; exact id_map _)
    rw [himpl]
  have hBindRet : ∀ (fm' : FirstMsgPTag) {t}
      (e₁ : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inr fm'))))
      (e₂ : Expr pqAtomicOps (pqAuthSigAndDdhIface.cod (.inl (.inr fm')) :: Γ) t),
      simulateQ truncChalImpl
          ((Comp.bind (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e₁) (.ret e₂)).eval ρ) =
        (Comp.bind (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e₁) (.ret e₂)).eval ρ := by
    intro fm' t e₁ e₂
    change simulateQ truncChalImpl
        ((Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e₁).eval ρ >>=
          fun x => pure (e₂.eval (.cons x ρ))) =
      (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr fm')) e₁).eval ρ >>=
        fun x => pure (e₂.eval (.cons x ρ))
    simp only [simulateQ_bind, simulateQ_pure, hIdQ]
  cases fm with
  | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      exact hIdQ _ _ ρ
  | spqrInitSend p c =>
      dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact hIdQ _ _ ρ
      · exact hBindRet _ _ _
  | spqrInitRecv p c =>
      dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; exact hIdQ _ _ ρ
      · exact hBindRet _ _ _
  | aeadEnc _ _ _ =>
      dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; exact hIdQ _ _ ρ
      · exact hBindRet _ _ _
  | aeadDec _ _ _ =>
      dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; exact hIdQ _ _ ρ
      · exact hBindRet _ _ _

private theorem canonKiTruncQuery_eval_eq_simulateQ_trunc (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    (canonAuTruncQuery W g e).eval ρ =
      simulateQ truncChalImpl ((canonAuthSigDdhQuery W g e).eval ρ) := by
  have hTruncLeaf : ∀ (pt : _root_.ReductionDsl.PTag) (hnc : pt ≠ .isCanonical) {Δ}
      (e' : Expr pqAtomicOps Δ (pqAuthSigAndDdhIface.dom (.inl (.inl pt)))) (ρ' : Env Δ),
      (truncQ (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inl pt)) e')).eval ρ' =
        simulateQ truncChalImpl
          ((Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inl pt)) e').eval ρ') := by
    intro pt hnc Δ e' ρ'
    change ((pt.dec (ℓ := 0) (Pt := Empty) (e'.eval ρ') <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ'))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>=
        fun x => pure ((truncE (pqAuthSigAndDdhIface.cod (.inl (.inl pt))) (.var .zero)).eval
          (.cons x ρ'))) =
      simulateQ truncChalImpl (pt.dec (ℓ := 0) (Pt := Empty) (e'.eval ρ') <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ'))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _))
    rw [simulateQ_map, simulateQ_liftM_query_eq, bind_map_left]
    have himpl : truncChalImpl (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))) =
        truncChalAns (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))) <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query
            (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ'))))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _) := by
      cases pt <;> first | exact absurd rfl hnc | rfl
    rw [himpl, _root_.Functor.map_map, map_eq_bind_pure_comp]
    congr 1; funext r; dsimp only [Function.comp]; congr 1
    rw [CanonKiTruncFitsW.truncE_eval_eq_truncVal]
    cases pt with
    | isCanonical => exact absurd rfl hnc
    | kemEncaps => cases r <;> rfl
    | kemDecaps => cases r <;> rfl
    | hkdfDerive96 _ => cases r; rfl
    | _ => rfl
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
        let x : Bytes := e.eval ρ
        let ok : Bool := decide (x.length = 32)
        change (((id : Bool → Bool) <$>
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query
              (.inl (.inr (.isCanonical (if ok then x else []))))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)) >>=
            fun y => pure (ok && y)) =
          simulateQ truncChalImpl ((id : Bool → Bool) <$>
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inr (.isCanonical x)))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool))
        rw [id_map, id_map, simulateQ_liftM_query_eq]
        dsimp only [truncChalImpl]
        rw [map_eq_bind_pure_comp]
        rfl
    | sigSign m =>
        exact hTruncLeaf (.sigSign W.sig) (fun h => nomatch h) (widenSigDom m W.sig e) ρ
    | sigVerify m =>
        exact hTruncLeaf (.sigVerify W.sig) (fun h => nomatch h) (widenSigDom m W.sig e) ρ
    | hkdfDerive96 m =>
        exact hTruncLeaf (.hkdfDerive96 W.hkdf) (fun h => nomatch h) (widenPBE m W.hkdf e) ρ
    | x25519 => exact hTruncLeaf .x25519 (fun h => nomatch h) e ρ
    | x25519Base => exact hTruncLeaf .x25519Base (fun h => nomatch h) e ρ
    | pow8 => exact hTruncLeaf .pow8 (fun h => nomatch h) e ρ
    | sigPkGen => exact hTruncLeaf .sigPkGen (fun h => nomatch h) e ρ
    | kemKeyGen => exact hTruncLeaf .kemKeyGen (fun h => nomatch h) e ρ
    | kemEncaps => exact hTruncLeaf .kemEncaps (fun h => nomatch h) e ρ
    | kemDecaps => exact hTruncLeaf .kemDecaps (fun h => nomatch h) e ρ
  · exact (simulateQ_truncChalImpl_fm fm e ρ).symm
  · dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery]
    change (((fun r => r) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>=
        fun x => pure ((truncE (PBT 64) (.var .zero)).eval (.cons x ρ))) =
      simulateQ truncChalImpl ((fun r => r) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) _))
    rw [simulateQ_map, simulateQ_liftM_query_eq, bind_map_left]
    dsimp only [truncChalImpl]
    rw [_root_.Functor.map_map, map_eq_bind_pure_comp]
    rfl
  · rcases hEq : (e.eval ρ : Bytes × Bytes × Bytes) with ⟨X, Y, Z⟩
    let ok : Bool := decide (X.length = 32) && decide (Y.length = 32)
    dsimp only [canonAuTruncQuery, canonAuthSigDdhQuery]
    change (((id : Bool → Bool) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query
          (.inr (.inr (if decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)
            then e.eval ρ else ([], [], (e.eval ρ).2.2))))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)) >>=
        fun y => pure ((decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)) && y)) =
      simulateQ truncChalImpl ((id : Bool → Bool) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inr (.inr (e.eval ρ)))) :
          OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool))
    rw [hEq, id_map, id_map, simulateQ_liftM_query_eq]
    dsimp only [truncChalImpl]
    rw [map_eq_bind_pure_comp]
    rfl

private theorem iterM_simulateQ_trunc {σ : Type}
    (f₁ f₂ : σ → OracleComp (PrimBaseSpec + sigAndDdhSpec) σ)
    (hf : ∀ a, f₁ a = simulateQ truncChalImpl (f₂ a)) :
    ∀ n a, _root_.ReductionDsl.iterM f₁ n a =
      simulateQ truncChalImpl (_root_.ReductionDsl.iterM f₂ n a)
  | 0, _ => by simp [_root_.ReductionDsl.iterM]
  | n + 1, a => by
      simp only [_root_.ReductionDsl.iterM, simulateQ_bind, hf a]
      congr 1; funext b; exact iterM_simulateQ_trunc f₁ f₂ hf n b

private theorem findML_simulateQ_trunc {α : Type}
    (f₁ f₂ : α → OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)
    (hf : ∀ x, f₁ x = simulateQ truncChalImpl (f₂ x)) :
    ∀ xs, _root_.ReductionDsl.findML f₁ xs =
      simulateQ truncChalImpl (_root_.ReductionDsl.findML f₂ xs)
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
      simp only [_root_.ReductionDsl.findML, simulateQ_bind, hf x]
      congr 1; funext b; cases b <;> [exact findML_simulateQ_trunc f₁ f₂ hf xs; simp]

private theorem anyML_simulateQ_trunc {α : Type}
    (f₁ f₂ : α → OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool)
    (hf : ∀ x, f₁ x = simulateQ truncChalImpl (f₂ x)) :
    ∀ xs, _root_.ReductionDsl.anyML f₁ xs =
      simulateQ truncChalImpl (_root_.ReductionDsl.anyML f₂ xs)
  | [] => by simp [_root_.ReductionDsl.anyML]
  | x :: xs => by
      simp only [_root_.ReductionDsl.anyML, simulateQ_bind, hf x]
      congr 1; funext b; cases b <;> [exact anyML_simulateQ_trunc f₁ f₂ hf xs; simp]

private theorem mapML_simulateQ_trunc {α β : Type}
    (f₁ f₂ : α → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hf : ∀ x, f₁ x = simulateQ truncChalImpl (f₂ x)) :
    ∀ xs, _root_.ReductionDsl.mapML f₁ xs =
      simulateQ truncChalImpl (_root_.ReductionDsl.mapML f₂ xs)
  | [] => by simp [_root_.ReductionDsl.mapML]
  | x :: xs => by
      simp only [_root_.ReductionDsl.mapML, simulateQ_bind, hf x]
      congr 1; funext y; rw [mapML_simulateQ_trunc f₁ f₂ hf xs]; simp

private theorem consumeFirstML_simulateQ_trunc {α : Type}
    (f₁ f₂ : α → OracleComp (PrimBaseSpec + sigAndDdhSpec) Bool) (m : α → α)
    (hf : ∀ x, f₁ x = simulateQ truncChalImpl (f₂ x)) :
    ∀ xs, _root_.ReductionDsl.consumeFirstML f₁ m xs =
      simulateQ truncChalImpl (_root_.ReductionDsl.consumeFirstML f₂ m xs)
  | [] => by simp [_root_.ReductionDsl.consumeFirstML]
  | x :: xs => by
      simp only [_root_.ReductionDsl.consumeFirstML, simulateQ_bind, hf x]
      congr 1; funext b; cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_pure,
            consumeFirstML_simulateQ_trunc f₁ f₂ m hf xs]
      | true => simp

private theorem foldML_simulateQ_trunc {α β : Type}
    (f₁ f₂ : α → β → OracleComp (PrimBaseSpec + sigAndDdhSpec) β)
    (hf : ∀ x acc, f₁ x acc = simulateQ truncChalImpl (f₂ x acc)) :
    ∀ acc xs, _root_.ReductionDsl.foldML f₁ acc xs =
      simulateQ truncChalImpl (_root_.ReductionDsl.foldML f₂ acc xs)
  | _, [] => by simp [_root_.ReductionDsl.foldML]
  | acc, x :: xs => by
      simp only [_root_.ReductionDsl.foldML, simulateQ_bind, hf x acc]
      congr 1; funext acc'; exact foldML_simulateQ_trunc f₁ f₂ hf acc' xs

private theorem canonKiTruncC_eval_eq_simulateQ_trunc (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ),
      (canonAuTruncC W c).eval ρ = simulateQ truncChalImpl ((canonAuthSigDdhC W c).eval ρ) := by
  have hU : ∀ {α} (m : ProbComp α),
      simulateQ truncChalImpl (pqAuthSigAndDdhIface.liftP m) =
        pqAuthSigAndDdhIface.liftP m := by
    intro α m
    induction m using OracleComp.inductionOn with
    | pure _ => simp [Iface.liftP]
    | query_bind u k ih =>
        have hs : pqAuthSigAndDdhIface.liftP (liftM (unifSpec.query u) >>= k) =
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
              fun v => pqAuthSigAndDdhIface.liftP (k v) := by
          dsimp only [Iface.liftP]
          rw [simulateQ_query_bind]; rfl
        rw [hs, simulateQ_bind, simulateQ_liftM_query_eq]
        dsimp only [truncChalImpl, truncChalAns]
        rw [bind_map_left]
        congr 1; funext v; exact ih v
  intro Γ t c
  induction c with
  | ret e =>
      intro ρ
      change pure (e.eval ρ) = simulateQ truncChalImpl (pure (e.eval ρ))
      simp
  | sample s e =>
      intro ρ
      exact (hU (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ))).symm
  | query g e =>
      intro ρ; exact canonKiTruncQuery_eval_eq_simulateQ_trunc W g e ρ
  | bind c k ihc ihk =>
      intro ρ
      change (canonAuTruncC W c).eval ρ >>= (fun x => (canonAuTruncC W k).eval (.cons x ρ)) =
        simulateQ truncChalImpl
          ((canonAuthSigDdhC W c).eval ρ >>= (fun x => (canonAuthSigDdhC W k).eval (.cons x ρ)))
      rw [simulateQ_bind, ihc ρ]
      congr 1; funext x; exact ihk (.cons x ρ)
  | ite b c d ihc ihd =>
      intro ρ
      simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]
      cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e n s ihn ihs =>
      intro ρ
      simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]
      cases e.eval ρ with | none => exact ihn ρ | some v => exact ihs (.cons v ρ)
  | caseSum e l r ihl ihr =>
      intro ρ
      simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]
      cases e.eval ρ with | inl a => exact ihl (.cons a ρ) | inr b => exact ihr (.cons b ρ)
  | iter n e b ih =>
      intro ρ
      exact iterM_simulateQ_trunc _ _ (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM K l p ih =>
      intro ρ
      exact findML_simulateQ_trunc _ _ (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l p ih =>
      intro ρ
      exact anyML_simulateQ_trunc _ _ (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l f ih =>
      intro ρ
      exact mapML_simulateQ_trunc _ _ (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l p mk ih =>
      intro ρ
      exact consumeFirstML_simulateQ_trunc _ _ (fun x => mk.eval (.cons x ρ))
        (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z f ih =>
      intro ρ
      exact foldML_simulateQ_trunc _ _ (fun x acc => ih (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take K)

theorem canonKiTruncR_eval_eq_simulateQ_trunc {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (canonAuTruncR W R).eval Adv x =
      simulateQ truncChalImpl ((canonAuthSigDdhR W R).eval Adv x) := by
  have hSimAdv : ∀ {α σ : Type}
      (h₁ h₂ : QueryImpl (unifSpec + G) (StateT σ (OracleComp (PrimBaseSpec + sigAndDdhSpec))))
      (hh : ∀ q s, (h₁ q).run s = simulateQ truncChalImpl ((h₂ q).run s))
      (m : OracleComp (unifSpec + G) α) (s : σ),
      (simulateQ h₁ m).run s = simulateQ truncChalImpl ((simulateQ h₂ m).run s) := by
    intro α σ h₁ h₂ hh m
    induction m using OracleComp.inductionOn with
    | pure _ => intro s; simp
    | query_bind q k ih =>
        intro s
        have hr1 : (simulateQ h₁ (liftM ((unifSpec + G).query q) >>= k)).run s =
            (h₁ q).run s >>= fun p => (simulateQ h₁ (k p.1)).run p.2 := by
          rw [simulateQ_query_bind, StateT.run_bind]; rfl
        have hr2 : (simulateQ h₂ (liftM ((unifSpec + G).query q) >>= k)).run s =
            (h₂ q).run s >>= fun p => (simulateQ h₂ (k p.1)).run p.2 := by
          rw [simulateQ_query_bind, StateT.run_bind]; rfl
        rw [hr1, hr2, simulateQ_bind, hh q s]
        congr 1; funext p; exact ih p.1 p.2
  dsimp only [CostedReduction.eval, CostedReduction.impl, canonAuTruncR, canonAuthSigDdhR,
    mapQueryRed]
  change (canonAuTruncC W R.init).eval (.cons x .nil) >>=
      (fun st0 => (simulateQ (_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuTruncC W R.handle))
        (Adv st0.1)).run st0.2 >>= fun res =>
          (canonAuTruncC W R.finish).eval (.cons res.2 (.cons res.1 .nil))) =
    simulateQ truncChalImpl
      ((canonAuthSigDdhC W R.init).eval (.cons x .nil) >>=
        (fun st0 => (simulateQ (_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuthSigDdhC W R.handle))
          (Adv st0.1)).run st0.2 >>= fun res =>
            (canonAuthSigDdhC W R.finish).eval (.cons res.2 (.cons res.1 .nil))))
  rw [simulateQ_bind, canonKiTruncC_eval_eq_simulateQ_trunc W R.init]
  congr 1; funext st0
  have hh : ∀ (q : (unifSpec + G).Domain) (s : R.σ.denote),
      ((_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuTruncC W R.handle) q).run s) =
        simulateQ truncChalImpl
          ((_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuthSigDdhC W R.handle) q).run s) := by
    intro q s
    rcases q with u | gq
    · have h1 : (_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuTruncC W R.handle) (.inl u)).run s =
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _) >>= fun v => pure (v, s) := by
        simp [_root_.ReductionDsl.handlerImpl, StateT.run_lift]
      have h2 : (_root_.ReductionDsl.handlerImpl (C := Cd) (canonAuthSigDdhC W R.handle) (.inl u)).run s =
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _) >>= fun v => pure (v, s) := by
        simp [_root_.ReductionDsl.handlerImpl, StateT.run_lift]
      rw [h1, h2, simulateQ_bind, simulateQ_liftM_query_eq]
      dsimp only [truncChalImpl, truncChalAns]
      rw [bind_map_left]
      rfl
    · simp only [_root_.ReductionDsl.handlerImpl, StateT.run_mk,
        simulateQ_bind, canonKiTruncC_eval_eq_simulateQ_trunc W R.handle]
      simp
  rw [simulateQ_bind, hSimAdv _ _ hh (Adv st0.1) st0.2]
  congr 1; funext res
  exact canonKiTruncC_eval_eq_simulateQ_trunc W R.finish _

section TruncQueryCaps

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

/-- Polymorphic `wireRedR` challenger-query bounds for any `Auth.gdh`-typed `CostedReduction` `PH`. -/
theorem au_tgdh_wireRedR_queryCaps_of (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (PH : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (hInR : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthSigDdhTagInRange tightWidths) PH)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hAdvOK : AuthAdvOK S b oa)
    (hDdh : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isDdhChalQuery q = true) (authGdhQueryBudget S b))
    (hSig : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv))
    (hPrim : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isPrimQuery q = true) (gdhPrimQueryBudget S b))
    (x : Bytes × Bytes) (j : Fin 3) :
    IsQueryBoundP
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 PH))) (fun _ => oa) x)
      (fun q => wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
        (gdhChalPreds j) q = true)
      (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) := by
  have hf : ∀ s z,
      support ((pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface) s z) =
        support (pqAuthSigAndDdhIface.smp.samp s z) :=
    fun s z => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s z)
  refine isQueryBoundP_of_wireBridge_sigDdh (pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface)
    (gdhChalPreds j) _ ?_
  rw [simulateQ_wireRedR]
  refine (isQueryBoundP_eval_reSampR_sigDdh_iff
    (pqBaseSampFn w hw : SampFn pqAuthSigAndDdhIface) hf
    (canonAuTruncR tightWidths (clampIn1 PH))
    (fun _ => oa) x _ (fun _ => by simp [assocSigDdhPred]) _).mpr ?_
  rw [canonKiTruncR_eval_eq_simulateQ_trunc]
  refine isQueryBoundP_simulateQ_truncChalImpl (assocSigDdhPred (gdhChalPreds j))
    (fun _ => by fin_cases j <;> rfl) (fun _ _ _ => by fin_cases j <;> rfl) _ ?_
  rw [canonAuthSigDdhR_eval tightWidths _ (redQueriesIn_clampIn1 _ _ hInR),
    clampIn1_eval_eq_clamped]
  let A : BoundedAdv (AuthAdversary S) b := ⟨⟨oa⟩, hAdvOK⟩
  let uv' := clampFixedVal (.prod (PB 32) (PB 32)) x
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · refine isQueryBoundP_mono_pred _ (fun q hq => ?_) (hDdh A uv'.1 uv'.2)
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · refine isQueryBoundP_mono_pred _ (fun q hq => ?_) (hSig A uv'.1 uv'.2)
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · refine isQueryBoundP_mono_pred _ (fun q hq => ?_) (hPrim A uv'.1 uv'.2)
    rcases q with (_ | _) | (_ | _) <;> exact hq
  · omega

/-- Unconditional `wireRedR` challenger-query bounds for `canonAuTGdhR` under `AuthAdvOK S b oa`. -/
theorem au_tgdh_wireRedR_queryCaps (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hAdvOK : AuthAdvOK S b oa)
    (x : Bytes × Bytes) (j : Fin 3) :
    IsQueryBoundP
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))) (fun _ => oa) x)
      (fun q => wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
        (gdhChalPreds j) q = true)
      (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) :=
  au_tgdh_wireRedR_queryCaps_of S b hw (a1g2KindProgH S b) (a1g2H_inRange S b) hAdvOK
    (a1g2KindProgH_ddhBounded S b) (a1g2KindProgH_sigBounded S b)
    (a1g2KindProgH_primBounded_gdhPrimQueryBudget S b) x j

/-- **Polymorphic-`PH` `queryCaps` closer** for any `Auth.gdh`-typed `CostedReduction` `PH`. -/
theorem au_tgdh_queryCaps_of_ans_of {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (PH : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (hInR : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthSigDdhTagInRange tightWidths) PH)
    (hDdh : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isDdhChalQuery q = true) (authGdhQueryBudget S b))
    (hSig : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv))
    (hPrim : ∀ (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes),
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => _root_.SignalPqxdh.isPrimQuery q = true) (gdhPrimQueryBudget S b))
    (Ans : AnsPred pqAuthSigAndDdhIface)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hAns : ∀ g x' (a : (primSpec + sigAndDdhSpec).Range
        ((pqAuthSigDdhWireSecW tightWidths).toQ g x')),
      Q g x' → ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
        ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a →
      Ans g x' ((pqAuthSigDdhWireSecW tightWidths).ansBack g x' a))
    {Rgdh : OracleRAMTransducer} {x : Bytes × Bytes}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) Ans
      (canonAuTruncR tightWidths (clampIn1 PH))
      (gdhWire (authGame S)) Rgdh w b.q_total oa x)
    (hDom : CanonDom1 (pqBaseSampFn w hw) Ans Q
      (canonAuTruncR tightWidths (clampIn1 PH)) oa x) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rgdh.evalKernel w RAMMacros.none (gdhWire (authGame S)) (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (gdhChalPreds j) q = true)
        (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) :=
  fun j =>
    isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q (pqAuthSigDdhWireSecW tightWidths)
      (pqBaseSampFn w hw) Ans Q pqChalAnsBudget (gdhChalPreds j)
      (canonAuTruncR tightWidths (clampIn1 PH)) (gdhWire (authGame S))
      Rgdh w b.q_total oa x hAns hSim hDom
      (au_tgdh_wireRedR_queryCaps_of S b hw PH hInR hAdvOK hDdh hSig hPrim x j)

/-- **Option-(b) polymorphic-`(Ans, Q)` `queryCaps` closer for `canonAuTGdhR` (`#5`, `PQ-AU-RES-gdh`):**
zero external `PqCanonAuthQueryCaps` dependency. -/
theorem au_tgdh_queryCaps_of_ans {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (Ans : AnsPred pqAuthSigAndDdhIface)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hAns : ∀ g x' (a : (primSpec + sigAndDdhSpec).Range
        ((pqAuthSigDdhWireSecW tightWidths).toQ g x')),
      Q g x' → ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
        ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a →
      Ans g x' ((pqAuthSigDdhWireSecW tightWidths).ansBack g x' a))
    {Rgdh : OracleRAMTransducer} {x : Bytes × Bytes}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdvOK : AuthAdvOK S b oa)
    (hSim : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) Ans
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
      (gdhWire (authGame S)) Rgdh w b.q_total oa x)
    (hDom : CanonDom1 (pqBaseSampFn w hw) Ans Q
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))) oa x) :
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (Rgdh.evalKernel w RAMMacros.none (gdhWire (authGame S)) (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (gdhChalPreds j) q = true)
        (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) :=
  au_tgdh_queryCaps_of_ans_of hw (a1g2KindProgH S b) (a1g2H_inRange S b)
    (a1g2KindProgH_ddhBounded S b) (a1g2KindProgH_sigBounded S b)
    (a1g2KindProgH_primBounded_gdhPrimQueryBudget S b) Ans Q hAns hAdvOK hSim hDom

end TruncQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps
