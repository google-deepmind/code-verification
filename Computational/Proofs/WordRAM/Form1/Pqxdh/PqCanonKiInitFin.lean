/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import

/-!
# Concrete `xInit` / `xFin` `CompXB` witnesses for the canonical `KeyInd` sig & gdh reductions
(`PqCanonKiInitFin`)

Untrusted, proofs only (`Computational/Proofs/`). The `sig` `init`/`finish` phases and the `gdh`
`init` phase issue **no** oracle queries and only use literal (unit-domain) operators, so their
exact extra time is bounded by a *static* site sum (`compSum`) that the kernel evaluates.
(By contrast, `gdh.finish` / `gdh1KeyKindFinishCH` issues `ddh` queries and loops over
`f.kOff`/`f.kOn`, so its `xFin ≤ 10^9 + 5·10^8·mOn·(mOn+1)` bound is handled separately once the
dynamic-bound layer lands.)

Because query-free computations are syntactically fixed by **every** query rewriter built with
`mapQueryComp` / `mapQueryRed` (`mapQueryComp_eq_self_of_noQB`), every `sig.init`, `sig.finish`,
and `gdh.init` phase is **literally equal** under `canonAuthSigDdhR` and `canonKiTruncR` (and any
other `mapQueryRed` normalizer). All bounds below therefore cover BOTH the un-truncated canonical
reductions (`canonKiSigR` / `canonKiGdhR`) AND the truncating `T`-reductions built with
`CanonKiTrunc.canonKiTruncR tightWidths` (definitionally equal to `CanonKiCompInst.canonKiTSigR` /
`CanonKiCompInst.canonKiTGdhR`).

1. **Generic query-free lemmas (`§1`):** `noQB`, `queriesIn_false_of_noQB`, `exactX_eq_of_noQ`,
   `exactX_le_compSum_noQ`, `mapQueryComp_eq_self_of_noQ`/`_noQB`, `noQB_reSampC`,
   `compOpsB_reSampC`, `noQB_pqSigDdhToAuthC`, `compSum` transport across `reSampC` and
   `pqSigDdhToAuthC`, and `canonKiTruncC_eq_canonAuthSigDdhC_of_noQB`.
2. **Literal-op static weights for `pqEMF` (`§2`):** `kiLitOpB`, `kiLitSz`, `kiCw`, `kiW`, `kiW0`,
   `kiW_hec`, `kiExactX_le_of_sampX`, `kiExactX_le`, `kiMapQuery_compXB_of_noQB`, and
   `kiMapQuery_exactX_le`.
3. **Finite-answer `CompXB` witnesses for `canonKiTruncR` (`§3`):** parallels `PqCanonKiFinite`
   across ALL three phases (`init`, `handle`, `finish`) of `canonKiTruncR` (`canonKiTrunc_queriesIn`,
   `canonKiTrunc_compXB_{init,handle,finish}`, `canonKiTSigR_compXB_{init,handle,finish}`,
   `canonKiTGdhR_compXB_{init,handle,finish}`).
4. **Static certificates for `sig.init`, `sig.finish`, `gdh.init` (`§4`):** `noQB`,
   `compOpsB kiLitOpB`, and tight `compSum kiW0` upper bounds (all `≪ 10^9`).
5. **Exported `CompXB` witnesses (`§5`):** generic `mapQueryRed` witnesses plus specialized
   `canonKiSigR`, `canonKiGdhR`, `canonKiTSigR`, and `canonKiTGdhR` witnesses against both
   `10^9` and the frozen `KeyInd` `xFin` budget `10^9 + 5·10^8·mOn·(mOn+1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin

open OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  pqAtomicOps pqAtomicSig AtomicPureOp pqSigAndDdhIface Var)
open _root_.SignalPqxdh (Bytes Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBCongrA (compXB_congrA)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX compXB_exactX SitesOK
  exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.CompXBExactV (exactX_le_compSumR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR
  queriesIn_reSampC)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge exprWork_le_opCharge)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers
  pqEMF_opTableOKSize pqLitK)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths
  mapQueryComp mapQueryRed canonAuthSigDdhC canonAuthSigDdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery canonKiTruncC
  canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag KiSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot mapQueryComp_queriesIn_of canonAuthSigDdhQuery_queriesIn_ki)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns RI gsuppFiniteAll_kiNRAns keyIndNativeSigDdhAns_iff_kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns
  canonKiSigR canonKiGdhR compOpsB_pqSigDdhToAuthC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (sig1KeyKindInitC sig1KeyKindBaseInit sig1KeyKindFinishC sig1KeyKindBaseFinish
   gdh1KeyKindInitC gdh1KeyKindBaseInit initParams1KeyKindC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1
  renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest SigInHonest)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename mapComp tlSigDdhKeyInd)

/-! ## 1. Generic: query-free computations -/

section Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Boolean "no query sites" check (mirrors `QueriesIn (fun _ => False)`). -/
@[expose] def noQB : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .bind c k => noQB c && noQB k
  | _, _, .ite _ c d => noQB c && noQB d
  | _, _, .caseOpt _ n s => noQB n && noQB s
  | _, _, .caseSum _ l r => noQB l && noQB r
  | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .iter _ _ body => noQB body
  | _, _, .findM _ _ p => noQB p
  | _, _, .anyM _ _ p => noQB p
  | _, _, .mapM _ _ f => noQB f
  | _, _, .consumeFirstM _ _ p _ => noQB p
  | _, _, .foldM _ _ _ f => noQB f

theorem queriesIn_false_of_noQB :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), noQB cm = true →
      QueriesIn (I := I) (fun _ => False) cm := by
  intro Γ t cm
  induction cm with
  | ret _ => intro _; trivial
  | sample _ _ => intro _; trivial
  | query _ _ => intro h; simp [noQB] at h
  | bind c k ihc ihk => intro h; simp only [noQB, Bool.and_eq_true] at h; exact ⟨ihc h.1, ihk h.2⟩
  | ite _ c d ihc ihd => intro h; simp only [noQB, Bool.and_eq_true] at h; exact ⟨ihc h.1, ihd h.2⟩
  | caseOpt _ n s ihn ihs =>
    intro h; simp only [noQB, Bool.and_eq_true] at h; exact ⟨ihn h.1, ihs h.2⟩
  | caseSum _ l r ihl ihr =>
    intro h; simp only [noQB, Bool.and_eq_true] at h; exact ⟨ihl h.1, ihr h.2⟩
  | iter _ _ _ ih => intro h; exact ih h
  | findM _ _ _ ih => intro h; exact ih h
  | anyM _ _ _ ih => intro h; exact ih h
  | mapM _ _ _ ih => intro h; exact ih h
  | consumeFirstM _ _ _ _ ih => intro h; exact ih h
  | foldM _ _ _ _ ih => intro h; exact ih h

/-- `exactX` of a query-free computation does not depend on `queryX`. -/
theorem exactX_eq_of_noQ (A : AnsPred I) (E : ExtCode O) (EC EC' : ExtCodeC O I)
    (hs : ∀ s x, EC'.sampX s x = EC.sampX s x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn (I := I) (fun _ => False) cm →
      ∀ ρ, exactX A E EC cm ρ = exactX A E EC' cm ρ := by
  intro Γ t cm
  induction cm with
  | ret _ => intro _ ρ; rfl
  | sample s e => intro _ ρ; simp only [exactX, hs]
  | query _ _ => intro h; exact h.elim
  | bind c k ihc ihk =>
    intro h ρ
    simp only [exactX, ihc h.1 ρ, fun x => ihk h.2 (Env.cons x ρ)]
  | ite _ c d ihc ihd =>
    intro h ρ; simp only [exactX, ihc h.1 ρ, ihd h.2 ρ]
  | caseOpt e n s ihn ihs =>
    intro h ρ; simp only [exactX, ihn h.1 ρ, fun v => ihs h.2 (Env.cons v ρ)]
  | caseSum e l r ihl ihr =>
    intro h ρ
    simp only [exactX, fun a => ihl h.1 (Env.cons a ρ), fun b => ihr h.2 (Env.cons b ρ)]
  | iter n e body ih =>
    intro h ρ; simp only [exactX, fun a => ih h (Env.cons a ρ)]
  | findM K l p ih => intro h ρ; simp only [exactX, fun x => ih h (Env.cons x ρ)]
  | anyM K l p ih => intro h ρ; simp only [exactX, fun x => ih h (Env.cons x ρ)]
  | mapM K l f ih => intro h ρ; simp only [exactX, fun x => ih h (Env.cons x ρ)]
  | consumeFirstM K l p mk ih => intro h ρ; simp only [exactX, fun x => ih h (Env.cons x ρ)]
  | foldM K l z f ih => intro h ρ; simp only [exactX, fun x a => ih h (Env.cons x (Env.cons a ρ))]

/-- **Static bound on a query-free computation**: as `exactX_le_compSumR`, without a query-extra
premise. -/
theorem exactX_le_compSum_noQ (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ w.s s)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hq : QueriesIn (I := I) (fun _ => False) cm)
    (ρ : Env Γ) (hS : SitesOK A R cm ρ) : exactX A E EC cm ρ ≤ compSum w cm := by
  rw [exactX_eq_of_noQ A E EC { EC with queryX := fun g _ => w.q g } (fun _ _ => rfl) cm hq ρ]
  exact exactX_le_compSumR A E { EC with queryX := fun g _ => w.q g } w R hec hsc
    (fun _ _ _ _ _ => le_rfl) cm ρ hS

/-- `reSampC` preserves `noQB`. -/
@[simp] theorem noQB_reSampC (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), noQB (reSampC f cm) = noQB cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, noQB, noQB_reSampC f c, noQB_reSampC f k]
  | _, _, .ite _ c d => by simp only [reSampC, noQB, noQB_reSampC f c, noQB_reSampC f d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, noQB, noQB_reSampC f n, noQB_reSampC f s]
  | _, _, .caseSum _ l r => by simp only [reSampC, noQB, noQB_reSampC f l, noQB_reSampC f r]
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _
  | _, _, .foldM _ _ _ body => noQB_reSampC f body

/-- `reSampC` preserves `compOpsB p`. -/
@[simp] theorem compOpsB_reSampC (f : SampFn I) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compOpsB p (reSampC f cm) = compOpsB p cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, compOpsB, compOpsB_reSampC f p c, compOpsB_reSampC f p k]
  | _, _, .ite _ c d => by simp only [reSampC, compOpsB, compOpsB_reSampC f p c, compOpsB_reSampC f p d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, compOpsB, compOpsB_reSampC f p n, compOpsB_reSampC f p s]
  | _, _, .caseSum _ l r => by simp only [reSampC, compOpsB, compOpsB_reSampC f p l, compOpsB_reSampC f p r]
  | _, _, .iter _ _ body => by simp only [reSampC, compOpsB, compOpsB_reSampC f p body]
  | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body => by
      simp only [reSampC, compOpsB, compOpsB_reSampC f p body]
  | _, _, .consumeFirstM _ _ body _ => by simp only [reSampC, compOpsB, compOpsB_reSampC f p body]
  | _, _, .foldM _ _ _ body => by simp only [reSampC, compOpsB, compOpsB_reSampC f p body]

/-- `compSum` is invariant under `reSampC f` whenever the site weights share the expression weight,
constant sampler weight, and query weight. -/
theorem compSum_reSampC_eq (f : SampFn I) (w₁ : SiteW O I) (w₂ : SiteW O (reSampI I f))
    (he : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), w₂.e e = w₁.e e)
    (hs : ∀ s, w₂.s s = w₁.s s) (hq : ∀ g, w₂.q g = w₁.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), compSum w₂ (reSampC f cm) = compSum w₁ cm
  | _, _, .ret e => he e
  | _, _, .sample s e => congrArg₂ (· + ·) (he e) (hs s)
  | _, _, .query g e => congrArg₂ (· + ·) (he e) (hq g)
  | _, _, .bind c k => by
      simp only [reSampC, compSum, compSum_reSampC_eq f w₁ w₂ he hs hq c,
        compSum_reSampC_eq f w₁ w₂ he hs hq k]
  | _, _, .ite b c d => by
      simp only [reSampC, compSum, he b, compSum_reSampC_eq f w₁ w₂ he hs hq c,
        compSum_reSampC_eq f w₁ w₂ he hs hq d]
  | _, _, .caseOpt e n s => by
      simp only [reSampC, compSum, he e, compSum_reSampC_eq f w₁ w₂ he hs hq n,
        compSum_reSampC_eq f w₁ w₂ he hs hq s]
  | _, _, .caseSum e l r => by
      simp only [reSampC, compSum, he e, compSum_reSampC_eq f w₁ w₂ he hs hq l,
        compSum_reSampC_eq f w₁ w₂ he hs hq r]
  | _, _, .iter n e body => by
      simp only [reSampC, compSum, he e, compSum_reSampC_eq f w₁ w₂ he hs hq body]
  | _, _, .findM K l body | _, _, .anyM K l body | _, _, .mapM K l body => by
      simp only [reSampC, compSum, he l, compSum_reSampC_eq f w₁ w₂ he hs hq body]
  | _, _, .consumeFirstM K l body mk => by
      simp only [reSampC, compSum, he l, he mk, compSum_reSampC_eq f w₁ w₂ he hs hq body]
  | _, _, .foldM K l z body => by
      simp only [reSampC, compSum, he l, he z, compSum_reSampC_eq f w₁ w₂ he hs hq body]

end Generic

section AtomicNoQ

/-- Every `mapQueryComp` normalizer fixes query-free computations **syntactically**. -/
theorem mapQueryComp_eq_self_of_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn (I := I) (fun _ => False) c → mapQueryComp @fQ c = c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query _ _, h => h.elim
  | _, _, .bind c k, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ c h.1,
        mapQueryComp_eq_self_of_noQ fQ k h.2]
  | _, _, .ite _ c d, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ c h.1,
        mapQueryComp_eq_self_of_noQ fQ d h.2]
  | _, _, .caseOpt _ n s, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ n h.1,
        mapQueryComp_eq_self_of_noQ fQ s h.2]
  | _, _, .caseSum _ l r, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ l h.1,
        mapQueryComp_eq_self_of_noQ fQ r h.2]
  | _, _, .iter _ _ body, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ body h]
  | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h | _, _, .mapM _ _ body, h
  | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h => by
      simp only [mapQueryComp, mapQueryComp_eq_self_of_noQ fQ body h]

/-- Boolean-checked version of `mapQueryComp_eq_self_of_noQ`. -/
theorem mapQueryComp_eq_self_of_noQB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (hq : noQB c = true) : mapQueryComp @fQ c = c :=
  mapQueryComp_eq_self_of_noQ fQ c (queriesIn_false_of_noQB c hq)

/-- `pqSigDdhToAuthC` preserves `noQB`. -/
@[simp] theorem noQB_pqSigDdhToAuthC {O : Ops pqAtomicSig} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t),
      noQB (pqSigDdhToAuthC c) = noQB c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl
  | _, _, .bind c k => by
      simp only [pqSigDdhToAuthC, noQB, noQB_pqSigDdhToAuthC c, noQB_pqSigDdhToAuthC k]
  | _, _, .ite _ c d => by
      simp only [pqSigDdhToAuthC, noQB, noQB_pqSigDdhToAuthC c, noQB_pqSigDdhToAuthC d]
  | _, _, .caseOpt _ n s => by
      simp only [pqSigDdhToAuthC, noQB, noQB_pqSigDdhToAuthC n, noQB_pqSigDdhToAuthC s]
  | _, _, .caseSum _ l r => by
      simp only [pqSigDdhToAuthC, noQB, noQB_pqSigDdhToAuthC l, noQB_pqSigDdhToAuthC r]
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _
  | _, _, .foldM _ _ _ body => noQB_pqSigDdhToAuthC body

/-- `compSum` is invariant under `pqSigDdhToAuthC` on query-free computations whenever the
expression and sampler weights match. -/
theorem compSum_pqSigDdhToAuthC_noQ {O : Ops pqAtomicSig}
    (w₁ : SiteW O pqSigAndDdhIface) (w₂ : SiteW O pqAuthSigAndDdhIface)
    (he : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr O Γ t), w₂.e e = w₁.e e)
    (hs : ∀ s, w₂.s s = w₁.s s) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t),
      QueriesIn (I := pqSigAndDdhIface) (fun _ => False) c →
        compSum w₂ (pqSigDdhToAuthC c) = compSum w₁ c
  | _, _, .ret e, _ => he e
  | _, _, .sample s e, _ => by simp only [pqSigDdhToAuthC, compSum, he e, hs s]
  | _, _, .query _ _, h => h.elim
  | _, _, .bind c k, h => by
      simp only [pqSigDdhToAuthC, compSum,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs c h.1,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs k h.2]
  | _, _, .ite b c d, h => by
      simp only [pqSigDdhToAuthC, compSum, he b,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs c h.1,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs d h.2]
  | _, _, .caseOpt e n s, h => by
      simp only [pqSigDdhToAuthC, compSum, he e,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs n h.1,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs s h.2]
  | _, _, .caseSum e l r, h => by
      simp only [pqSigDdhToAuthC, compSum, he e,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs l h.1,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs r h.2]
  | _, _, .iter n e body, h => by
      simp only [pqSigDdhToAuthC, compSum, he e, compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs body h]
  | _, _, .findM K l body, h | _, _, .anyM K l body, h | _, _, .mapM K l body, h => by
      simp only [pqSigDdhToAuthC, compSum, he l, compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs body h]
  | _, _, .consumeFirstM K l body mk, h => by
      simp only [pqSigDdhToAuthC, compSum, he l, he mk,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs body h]
  | _, _, .foldM K l z body, h => by
      simp only [pqSigDdhToAuthC, compSum, he l, he z,
        compSum_pqSigDdhToAuthC_noQ w₁ w₂ he hs body h]

/-- `reSampC f ∘ mapQueryComp fQ` collapses to `reSampC f` on any query-free `pqSigAndDdhIface`
computation. -/
theorem reSampC_mapQueryComp_eq_of_noQB (f : SampFn pqAuthSigAndDdhIface)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
      Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
        Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (hq : noQB c = true) :
    reSampC f (mapQueryComp @fQ (pqSigDdhToAuthC c)) = reSampC f (pqSigDdhToAuthC c) := by
  rw [mapQueryComp_eq_self_of_noQB fQ (pqSigDdhToAuthC c) (by rw [noQB_pqSigDdhToAuthC, hq])]

/-- On query-free computations, `canonKiTruncC W` and `canonAuthSigDdhC W'` coincide literally
(and both coincide with the identity). -/
theorem canonKiTruncC_eq_canonAuthSigDdhC_of_noQB (W W' : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hq : noQB c = true) :
    canonKiTruncC W c = canonAuthSigDdhC W' c := by
  dsimp only [canonKiTruncC, canonAuthSigDdhC]
  rw [mapQueryComp_eq_self_of_noQB _ c hq, mapQueryComp_eq_self_of_noQB _ c hq]

/-- Re-sampled `canonKiTruncC W` and `canonAuthSigDdhC W'` agree literally on query-free
`pqSigAndDdhIface` computations. -/
theorem reSampC_canonKiTruncC_eq_canonAuthSigDdhC_of_noQB (f : SampFn pqAuthSigAndDdhIface)
    (W W' : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (hq : noQB c = true) :
    reSampC f (canonKiTruncC W (pqSigDdhToAuthC c)) =
      reSampC f (canonAuthSigDdhC W' (pqSigDdhToAuthC c)) := by
  rw [canonKiTruncC_eq_canonAuthSigDdhC_of_noQB W W' (pqSigDdhToAuthC c)
    (by rw [noQB_pqSigDdhToAuthC, hq])]

end AtomicNoQ

/-! ## 2. Literal-op static weights for `pqEMF` -/

/-- Unit-domain literal operators (the only operators of the `KeyInd` `sig` `init`/`finish` and
`gdh` `init` phases). -/
@[expose] def kiLitOpB : AtomicPureOp → Bool
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ pqLitK)
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => true
  | _ => false

/-- I/O words of a literal operator (`0` off the literal ops). -/
@[expose] def kiLitSz : AtomicPureOp → Nat
  | .pbytesLit n v => pqAtomicOps.ioW (.pbytesLit n v) ()
  | .bytesLit n v => pqAtomicOps.ioW (.bytesLit n v) ()
  | .pu32Lit k => pqAtomicOps.ioW (.pu32Lit k) ()
  | .u8Lit k => pqAtomicOps.ioW (.u8Lit k) ()
  | .u32Lit k => pqAtomicOps.ioW (.u32Lit k) ()
  | .u64Lit k => pqAtomicOps.ioW (.u64Lit k) ()
  | .bv128Lit k => pqAtomicOps.ioW (.bv128Lit k) ()
  | .bv256Lit k => pqAtomicOps.ioW (.bv256Lit k) ()
  | .bv512Lit k => pqAtomicOps.ioW (.bv512Lit k) ()
  | _ => 0

theorem kiLitOpB_pqMFOpB (o : AtomicPureOp) (h : kiLitOpB o = true) : pqMFOpB o = true := by
  cases o <;> simp_all [kiLitOpB, pqMFOpB]

theorem pqSz_le_kiLitSz (w : Nat) (o : AtomicPureOp) (h : kiLitOpB o = true)
    (x : (pqAtomicOps.dom o).denote) : pqSz w o x ≤ kiLitSz o := by
  cases o <;> simp [kiLitOpB] at h <;> exact le_rfl

/-- Static per-op weight. -/
@[expose] def kiCw (o : AtomicPureOp) : Nat := 1377 * pqAtomicOps.cost o + 1377 * kiLitSz o

/-- Static site weights over `pqSigAndDdhIface` (independent of `w`). -/
@[expose] def kiW0 : SiteW pqAtomicOps pqSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

/-- Static site weights over `pqAuthSigAndDdhIface` (independent of `w`). -/
@[expose] def kiWAuth : SiteW pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

/-- Static site weights: literal ops at `kiCw`, samplers at `6`, no queries. -/
@[expose] def kiW (w : Nat) (hw : 0 < w) : SiteW pqAtomicOps (RI w hw) :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

theorem kiW_hec (w : Nat) (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (he : ExprOps (fun o => kiLitOpB o = true) e) :
    exprExtra (pqEMF w) e ρ ≤ (kiW w (by omega)).e e := by
  rw [exprExtra_eq_exprWork]
  refine exprWork_le_opCharge e ρ ?_
  refine Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => ?_) e ρ
    (exprCalls_of_exprOps e he ρ)
  have h1 := pqEMF_opTableOKSize w hw o (pqMFOpB_covers w hw o (kiLitOpB_pqMFOpB o ho)) x
  have h2 := pqSz_le_kiLitSz w o ho x
  simp only [kiCw]
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

/-- The per-tag-cap extended code `pqECNatAuthSigDdhG w hw m` always has `sampX s x ≤ 6`. -/
theorem pqECNatAuthSigDdhG_sampX_le (w : Nat) (hw : 0 < w) (m : Nat)
    (s : (RI w hw).smp.Samp) (x : ((RI w hw).smp.sDom s).denote) :
    (pqECNatAuthSigDdhG w hw m).sampX s x ≤ 6 :=
  (pqECNatReSampG_sampX (I := pqAuthSigAndDdhIface) w hw (pqBaseSampFn w hw) rfl
    (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthSigDdhQuerySer (w := w) hw)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auSigDdhCapG m) s x).le

/-- **Generic static bound** for a query-free, literal-only `RI w` computation at any `EC` with
`sampX ≤ 6`. -/
theorem kiExactX_le_of_sampX (w : Nat) (hw : 64 ≤ w) (cap : Nat)
    (EC : ExtCodeC pqAtomicOps (RI w (by omega))) (hEC : ∀ s x, EC.sampX s x ≤ 6)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (RI w (by omega)) Γ t)
    (hq : noQB cm = true) (hO : compOpsB kiLitOpB cm = true) (ρ : Env Γ) :
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) EC cm ρ ≤
      compSum (kiW w (by omega)) cm :=
  exactX_le_compSum_noQ _ _ _ _ (fun e _ => ExprOps (fun o => kiLitOpB o = true) e)
    (fun e ρ he => kiW_hec w hw e ρ he)
    (fun s _ _ _ _ => hEC s _)
    cm (queriesIn_false_of_noQB cm hq) ρ (sitesOK_of_compOps _ cm (compOps_of_compOpsB _ cm hO) ρ)

/-- `compSum (kiW w hw)` collapses across `reSampC ∘ mapQueryComp ∘ pqSigDdhToAuthC` to
`compSum kiW0` on any query-free `pqSigAndDdhIface` computation. -/
theorem compSum_kiW_mapQuery_eq (w : Nat) (hw : 0 < w)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
      Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
        Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (hq : noQB c = true) :
    compSum (kiW w hw) (reSampC (pqBaseSampFn w hw) (mapQueryComp @fQ (pqSigDdhToAuthC c))) =
      compSum kiW0 c := by
  rw [reSampC_mapQueryComp_eq_of_noQB _ fQ c hq]
  have h1 := compSum_reSampC_eq (pqBaseSampFn w hw) kiWAuth (kiW w hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (pqSigDdhToAuthC c)
  have h2 := compSum_pqSigDdhToAuthC_noQ kiW0 kiWAuth (fun _ => rfl) (fun _ => rfl) c
    (queriesIn_false_of_noQB c hq)
  exact h1.trans h2

/-- **Static upper bound on `exactX` over ANY `mapQueryComp` normalizer** on a query-free,
literal-only raw `pqSigAndDdhIface` computation. -/
theorem kiMapQuery_exactX_le (w : Nat) (hw : 64 ≤ w) (cap : Nat)
    (EC : ExtCodeC pqAtomicOps (RI w (by omega))) (hEC : ∀ s x, EC.sampX s x ≤ 6)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
      Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
        Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hq : noQB c = true) (hO : compOpsB kiLitOpB c = true) (ρ : Env Γ) :
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) EC
      (reSampC (pqBaseSampFn w (by omega)) (mapQueryComp @fQ (pqSigDdhToAuthC c))) ρ ≤
      compSum kiW0 c := by
  have hsum := compSum_kiW_mapQuery_eq w (by omega) fQ c hq
  have hnoq : noQB (reSampC (pqBaseSampFn w (by omega))
      (mapQueryComp @fQ (pqSigDdhToAuthC c))) = true := by
    rw [reSampC_mapQueryComp_eq_of_noQB _ fQ c hq, noQB_reSampC, noQB_pqSigDdhToAuthC, hq]
  have hop : compOpsB kiLitOpB (reSampC (pqBaseSampFn w (by omega))
      (mapQueryComp @fQ (pqSigDdhToAuthC c))) = true := by
    rw [reSampC_mapQueryComp_eq_of_noQB _ fQ c hq, compOpsB_reSampC,
      compOpsB_pqSigDdhToAuthC, hO]
  exact (kiExactX_le_of_sampX w hw cap EC hEC _ hnoq hop ρ).trans hsum.le

/-! ## 3. Finite-answer `CompXB` witnesses for `canonKiTruncR` (`T`-instances, all 3 phases) -/

section CanonKiTruncFinite

/-- Truncating a canonical non-root query still only queries canonical non-root tags
(`KiSigDdhTag W`). -/
theorem canonKiTruncQuery_queriesIn_ki (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : NonRootSigDdhTag g) :
    QueriesIn (KiSigDdhTag W) (canonKiTruncQuery W g e) := by
  have h := canonAuthSigDdhQuery_queriesIn_ki W g e hg
  rcases g with (t | t) | (m | u)
  · exact ⟨h, trivial⟩
  · exact hg.elim
  · exact ⟨h, trivial⟩
  · exact h

theorem canonKiTruncC_pqSigDdhToAuthC_queriesIn (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    QueriesIn (KiSigDdhTag W) (canonKiTruncC W (pqSigDdhToAuthC c)) :=
  mapQueryComp_queriesIn_of _ (fun g e hg => canonKiTruncQuery_queriesIn_ki W g e hg) _
    (pqSigDdhToAuthC_queriesIn_nonRoot c)

/-- A re-sampled `canonKiTruncC` `pqSigAndDdhIface` computation only queries `KiSigDdhTag W`. -/
theorem canonKiTrunc_queriesIn (f : SampFn pqAuthSigAndDdhIface) (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    QueriesIn (I := reSampI pqAuthSigAndDdhIface f) (KiSigDdhTag W)
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) :=
  (queriesIn_reSampC f _ _).mpr (canonKiTruncC_pqSigDdhToAuthC_queriesIn W c)

/-- **`exactX` at `kiNRAns cap` is a `CompXB` witness at `keyIndNativeSigDdhAns cap`** for any
`reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))` (parallel `T`-version of
`PqCanonKiFinite.canonKi_compXB`). -/
theorem canonKiTrunc_compXB (f : SampFn pqAuthSigAndDdhIface) (W : CanonWidths) (cap : Nat)
    (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface f))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    CompXB (I := reSampI pqAuthSigAndDdhIface f) (keyIndNativeSigDdhAns cap) E EC
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c)))
      (exactX (I := reSampI pqAuthSigAndDdhIface f) (kiNRAns cap) E EC
        (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c)))) :=
  compXB_congrA (I := reSampI pqAuthSigAndDdhIface f) (keyIndNativeSigDdhAns cap) (kiNRAns cap)
    E EC (keyIndNativeSigDdhAns_iff_kiNRAns W cap)
    (compXB_exactX _ E EC (gsuppFiniteAll_kiNRAns f cap) _) (canonKiTrunc_queriesIn f W c)

section Reductions

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}
  (f : SampFn pqAuthSigAndDdhIface) (W : CanonWidths) (cap : Nat)
  (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface f))
  (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)

/-- `init` instance of `canonKiTrunc_compXB` for
`reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))`. -/
theorem canonKiTrunc_compXB_init :
    CompXB (I := reSampI pqAuthSigAndDdhIface f) (keyIndNativeSigDdhAns cap) E EC
      (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).init
      (exactX (I := reSampI pqAuthSigAndDdhIface f) (kiNRAns cap) E EC
        (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).init) :=
  canonKiTrunc_compXB f W cap E EC R.init

/-- `handle` instance of `canonKiTrunc_compXB`. -/
theorem canonKiTrunc_compXB_handle :
    CompXB (I := reSampI pqAuthSigAndDdhIface f) (keyIndNativeSigDdhAns cap) E EC
      (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).handle
      (exactX (I := reSampI pqAuthSigAndDdhIface f) (kiNRAns cap) E EC
        (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).handle) :=
  canonKiTrunc_compXB f W cap E EC R.handle

/-- `finish` instance of `canonKiTrunc_compXB`. -/
theorem canonKiTrunc_compXB_finish :
    CompXB (I := reSampI pqAuthSigAndDdhIface f) (keyIndNativeSigDdhAns cap) E EC
      (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).finish
      (exactX (I := reSampI pqAuthSigAndDdhIface f) (kiNRAns cap) E EC
        (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))).finish) :=
  canonKiTrunc_compXB f W cap E EC R.finish

end Reductions

section ConcreteT

variable (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w) (cap : Nat)
  (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (RI w hw))

/-- Parallel `T`-instance (matches `CanonKiCompInst.canonKiTSigR` definitionally). -/
theorem canonKiTSigR_compXB_init :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.init
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.init) :=
  canonKiTrunc_compXB_init _ tightWidths cap E EC _

/-- Parallel `T`-instance (`sig.handle`, matches `CanonKiCompInst.canonKiTSigR` definitionally). -/
theorem canonKiTSigR_compXB_handle :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.handle
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.handle) :=
  canonKiTrunc_compXB_handle _ tightWidths cap E EC _

/-- Parallel `T`-instance (`sig.finish`, matches `CanonKiCompInst.canonKiTSigR` definitionally). -/
theorem canonKiTSigR_compXB_finish :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.finish
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.finish) :=
  canonKiTrunc_compXB_finish _ tightWidths cap E EC _

/-- Parallel `T`-instance (`gdh.init`, matches `CanonKiCompInst.canonKiTGdhR` definitionally). -/
theorem canonKiTGdhR_compXB_init :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.init
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.init) :=
  canonKiTrunc_compXB_init _ tightWidths cap E EC _

/-- Parallel `T`-instance (`gdh.handle`, matches `CanonKiCompInst.canonKiTGdhR` definitionally). -/
theorem canonKiTGdhR_compXB_handle :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.handle
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.handle) :=
  canonKiTrunc_compXB_handle _ tightWidths cap E EC _

/-- Parallel `T`-instance (`gdh.finish`, matches `CanonKiCompInst.canonKiTGdhR` definitionally). -/
theorem canonKiTGdhR_compXB_finish :
    let R := reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
    CompXB (I := RI w hw) (keyIndNativeSigDdhAns cap) E EC R.finish
      (exactX (I := RI w hw) (kiNRAns cap) E EC R.finish) :=
  canonKiTrunc_compXB_finish _ tightWidths cap E EC _

end ConcreteT

end CanonKiTruncFinite

/-! ## 4. Static certificates (`noQB`, `kiLitOpB`, `compSum kiW0`) for `sig.init`, `sig.finish`,
`gdh.init` -/

section RawCerts

/-- Exact static site sum `compSum kiW0` of `sig1KeyKindInitC`:
`2 * 6` (two samplers) `+ 815184` (`emptyFgShadowE`: `2 × (bytesLit 192 [] + 3 × pbytesLit 32 [])`). -/
@[expose] def kiSigInitSum : Nat := 815196

/-- Exact static site sum `compSum kiW0` of `sig1KeyKindFinishC`:
`pbytesLit 1569 [] + pbytesLit 64 [] = (1569 + 2 + 64 + 2) * 1377`. -/
@[expose] def kiSigFinishSum : Nat := 2254149

/-- Tight static site sum upper bound `compSum kiW0` of `gdh1KeyKindInitC`:
`48` (`initParams1KeyKindC` depth-2 `chooseArm2C`) `+ 6` (`sBool`) `+ 815184` (`emptyFgShadowE`). -/
@[expose] def kiGdhInitSum : Nat := 815238

/-- Frozen `KeyInd` `init`/`finish` base extra-time cap (`10^9`). -/
@[expose] def kiPhaseXCap : Nat := 1000000000

theorem kiSigFinishSum_le_cap : kiSigFinishSum ≤ kiPhaseXCap := by decide
theorem sig1KeyKindInitC_noQB (S : Setup) (b : QueryBudget) :
    noQB (sigKeyInd1KeyKindAtomicProgH S b).init = true := by
  show noQB (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> rfl

theorem sig1KeyKindInitC_kiLitOpB (S : Setup) (b : QueryBudget) :
    compOpsB kiLitOpB (sigKeyInd1KeyKindAtomicProgH S b).init = true := by
  show compOpsB kiLitOpB (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> rfl

private theorem kiCw_pbytesLit_nil (n : ℕ+) :
    kiCw (.pbytesLit n []) = 1377 * n.val + 2754 := by
  change 1377 * (n.val + ([] : List UInt8).length) +
    1377 * (1 + ((([] : List UInt8).length + 31) / 32 + 1)) = 1377 * n.val + 2754
  simp only [List.length_nil]
  omega

private theorem kiCw_bytesLit_nil (n : ℕ+) :
    kiCw (.bytesLit n []) = 1377 * n.val + 2754 := by
  change 1377 * (n.val + ([] : List UInt8).length) +
    1377 * (1 + ((([] : List UInt8).length + 31) / 32 + 1)) = 1377 * n.val + 2754
  simp only [List.length_nil]
  omega

private theorem opCharge_emptyFgShadowE {Γ : List (Ty pqAtomicSig)} :
    opCharge kiCw
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.emptyFgShadowE
        (Γ := Γ)) = 815184 := by
  simp only [
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.emptyFgShadowE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.dfltFgRoValE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
    opCharge, kiCw_bytesLit_nil, kiCw_pbytesLit_nil]
  decide

theorem sig1KeyKindInitC_compSum_eq (S : Setup) (b : QueryBudget) :
    compSum kiW0 (sigKeyInd1KeyKindAtomicProgH S b).init = kiSigInitSum := by
  show compSum kiW0 (sig1KeyKindInitC S b) = 815196
  simp only [sig1KeyKindInitC]
  change compSum kiW0 (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b)) +
    opCharge kiCw (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.emptyFgShadowE)) =
    815196
  simp only [opCharge, opCharge_emptyFgShadowE]
  have hbase : compSum kiW0 (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b)) = 12 := by
    simp only [sig1KeyKindBaseInit, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
    split <;> simp only [mapComp, compSum, kiW0, opCharge,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptySimE,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBool,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr] <;> rfl
  omega

theorem sig1KeyKindFinishC_noQB (S : Setup) (b : QueryBudget) :
    noQB (sigKeyInd1KeyKindAtomicProgH S b).finish = true := by
  rfl

theorem sig1KeyKindFinishC_kiLitOpB (S : Setup) (b : QueryBudget) :
    compOpsB kiLitOpB (sigKeyInd1KeyKindAtomicProgH S b).finish = true := by
  rfl

theorem sig1KeyKindFinishC_compSum_eq (S : Setup) (b : QueryBudget) :
    compSum kiW0 (sigKeyInd1KeyKindAtomicProgH S b).finish = kiSigFinishSum := by
  show compSum kiW0 sig1KeyKindFinishC = 2254149
  simp only [sig1KeyKindFinishC, sig1KeyKindBaseFinish,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt2,
    Computational.Proofs.SignalPqxdh.AtomicLift.compRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    mapComp, Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Forgery,
    Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.saInner,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
    compSum, kiW0, opCharge, kiCw_pbytesLit_nil]
  decide

section GdhInitCert

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT chooseArm2C bernoulliRatioGdhC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface)

private theorem gdhBern_noQB {Δ : List PT} (A B_w : Nat) :
    noQB (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B_w))) = true := by
  unfold bernoulliRatioGdhC
  split
  · rfl
  split
  · rfl
  split <;> rfl

private theorem gdhBern_kiLitOpB {Δ : List PT} (A B_w : Nat) :
    compOpsB kiLitOpB
      (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B_w))) = true := by
  unfold bernoulliRatioGdhC
  split
  · rfl
  split
  · rfl
  split <;> rfl

private theorem gdhBern_compSum_le {Δ : List PT} (A B_w : Nat) :
    compSum kiW0
      (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B_w))) ≤ 18 := by
  unfold bernoulliRatioGdhC
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_of_eq (rfl : _ = 18)
  · exact Nat.le_of_eq (rfl : _ = 18)

private theorem gdhChoose_noQB {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      noQB (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      noQB (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) :
    noQB (mapComp tlSigDdhKeyInd
      (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
  unfold chooseArm2C
  split
  · exact h2
  split
  · exact h1
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
  simp only [noQB, Bool.and_eq_true]
  exact ⟨gdhBern_noQB w1 w2, h1, h2⟩

private theorem gdhChoose_kiLitOpB {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compOpsB kiLitOpB (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compOpsB kiLitOpB (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) :
    compOpsB kiLitOpB (mapComp tlSigDdhKeyInd
      (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
  unfold chooseArm2C
  split
  · exact h2
  split
  · exact h1
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
  simp only [compOpsB, Bool.and_eq_true]
  exact ⟨gdhBern_kiLitOpB w1 w2, rfl, h1, h2⟩

private theorem gdhChoose_compSum_le {N : Nat} {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compSum kiW0 (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) ≤ N)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compSum kiW0 (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) ≤ N) :
    compSum kiW0 (mapComp tlSigDdhKeyInd
      (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) ≤ 18 + N := by
  unfold chooseArm2C
  split
  · exact (h2 (Δ' := Δ)).trans (Nat.le_add_left _ _)
  split
  · exact (h1 (Δ' := Δ)).trans (Nat.le_add_left _ _)
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
  have hb := gdhBern_compSum_le (Δ := Δ) w1 w2
  have hc1 := h1 (Δ' := .bool :: Δ)
  have hc2 := h2 (Δ' := .bool :: Δ)
  simp only [compSum]
  change compSum kiW0 _ + (0 + max (compSum kiW0 _) (compSum kiW0 _)) ≤ 18 + N
  omega

private theorem gdhParams_noQB (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : _root_.ReductionDsl.Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    noQB (mapComp tlSigDdhKeyInd
      (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
  unfold initParams1KeyKindC
  split
  · rfl
  refine gdhChoose_noQB _ _ _ _ ?_ ?_ <;> intros <;>
    refine gdhChoose_noQB _ _ _ _ ?_ ?_ <;> intros <;> (split <;> rfl)

private theorem gdhParams_kiLitOpB (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : _root_.ReductionDsl.Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    compOpsB kiLitOpB (mapComp tlSigDdhKeyInd
      (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
  unfold initParams1KeyKindC
  split
  · rfl
  refine gdhChoose_kiLitOpB _ _ _ _ ?_ ?_ <;> intros <;>
    refine gdhChoose_kiLitOpB _ _ _ _ ?_ ?_ <;> intros <;> (split <;> rfl)

private theorem compSum_gdh_sIndex {Γ : List PT} (n : Nat) :
    compSum kiW0 (mapComp tlSigDdhKeyInd (liftGdhComp
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim (Γ := Γ)
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex n)))) = 6 := rfl

private theorem compSum_gdh_sBool {Γ : List PT} :
    compSum kiW0 (mapComp tlSigDdhKeyInd (liftGdhComp
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim (Γ := Γ)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBool))) = 6 := rfl

private theorem gdhParams_compSum_le (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : _root_.ReductionDsl.Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    compSum kiW0 (mapComp tlSigDdhKeyInd
      (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) ≤ 48 := by
  unfold initParams1KeyKindC
  split
  · simp only [liftGdhComp, mapComp, compSum, kiW0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  refine (gdhChoose_compSum_le (N := 18 + 12) _ _ _ _ ?_ ?_).trans (by decide) <;> intros <;>
    refine gdhChoose_compSum_le (N := 12) _ _ _ _ ?_ ?_ <;> intros <;>
    split
  · simp only [liftGdhComp, mapComp, compSum, kiW0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
    simp only [compSum, compSum_gdh_sIndex]
    simp only [kiW0, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · simp only [liftGdhComp, mapComp, compSum, kiW0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
    simp only [compSum, compSum_gdh_sIndex]
    simp only [kiW0, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · simp only [liftGdhComp, mapComp, compSum, kiW0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
    simp only [compSum, compSum_gdh_sIndex]
    simp only [kiW0, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · simp only [liftGdhComp, mapComp, compSum, kiW0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega
  · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp, mapComp]
    simp only [compSum, compSum_gdh_sIndex]
    simp only [kiW0, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, opCharge]; omega

theorem gdh1KeyKindInitC_noQB (S : Setup) (b : QueryBudget) :
    noQB (fgKeyInd1KeyGapDhKindAtomicProgH S b).init = true := by
  show noQB (gdh1KeyKindInitC S b) = true
  unfold gdh1KeyKindInitC gdh1KeyKindBaseInit
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  simp only [noQB, Bool.and_eq_true, true_and, and_true]
  exact ⟨gdhParams_noQB S b _, rfl⟩

theorem gdh1KeyKindInitC_kiLitOpB (S : Setup) (b : QueryBudget) :
    compOpsB kiLitOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b).init = true := by
  show compOpsB kiLitOpB (gdh1KeyKindInitC S b) = true
  unfold gdh1KeyKindInitC gdh1KeyKindBaseInit
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  simp only [compOpsB, Bool.and_eq_true]
  exact ⟨⟨rfl, gdhParams_kiLitOpB S b _, rfl, rfl⟩, rfl⟩

theorem gdh1KeyKindInitC_compSum_le (S : Setup) (b : QueryBudget) :
    compSum kiW0 (fgKeyInd1KeyGapDhKindAtomicProgH S b).init ≤ kiGdhInitSum := by
  show compSum kiW0 (gdh1KeyKindInitC S b) ≤ 815238
  have hp := gdhParams_compSum_le S b (Γ₁ := [
    .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
    .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
    (Δ := [
      .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
      .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
    .zero
  unfold gdh1KeyKindInitC gdh1KeyKindBaseInit
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp]
  simp only [compSum, compSum_gdh_sBool]
  simp only [kiW0, opCharge, opCharge_emptyFgShadowE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptySimE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smMk,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr] at hp ⊢
  omega

end GdhInitCert

end RawCerts

/-! ## 5. Exported `CompXB` witnesses (`mapQueryRed`, `canonKiSigR`, `canonKiGdhR`, `canonKiTSigR`,
`canonKiTGdhR`) -/

section PhaseEquality

variable (S : Setup) (b : QueryBudget) (f : SampFn pqAuthSigAndDdhIface)

private theorem noQB_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : noQB (compRename ξ c) = noQB c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compRename, noQB, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, noQB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, noQB, ih]

private theorem noQB_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (h : noQB c = true) :
    noQB (clampPhase1 c) = true := by
  unfold clampPhase1
  split_ifs
  · simp only [noQB, Bool.true_and, noQB_compRename, h]
  · exact h

private theorem exprOpsB_exprRename (p : AtomicPureOp → Bool)
    {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB p (exprRename ξ e) =
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB p e := by
  induction e generalizing Δ <;>
    simp [exprRename, Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB, *]

private theorem compOpsB_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : AtomicPureOp → Bool) {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compOpsB p (compRename ξ c) = compOpsB p c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => simp only [compRename, compOpsB, exprOpsB_exprRename]
  | bind _ _ ih1 ih2 => simp only [compRename, compOpsB, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compOpsB, exprOpsB_exprRename, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compOpsB, exprOpsB_exprRename, ih]

private theorem opCharge_exprRename (cw : AtomicPureOp → Nat)
    {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    opCharge cw (exprRename ξ e) = opCharge cw e := by
  induction e generalizing Δ <;> simp [exprRename, opCharge, *]

private theorem compSum_kiW0_compRename {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    compSum kiW0 (compRename ξ c) = compSum kiW0 c := by
  induction c generalizing Δ <;>
    simp only [compRename, compSum, kiW0, opCharge_exprRename] at * <;>
    simp only [*]

private theorem exactX_bind_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ =
      exprExtra E e ρ + exactX A E EC k (.cons (e.eval ρ) ρ) := by
  show exprExtra E e ρ +
    sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) = _
  have hs : gsupp I A (pure (e.eval ρ)) = {e.eval ρ} := by
    ext x
    simp [gsupp]
  rw [hs, Set.image_singleton, csSup_singleton]

private theorem opX_pbytesTakeK_le (w : Nat) (k : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesTakeK k k) bs = 38 * bs.length + 66 := by
  change 38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66
  simp only [List.length_map]

/-- `canonKiTSigR.init = canonKiSigR.init` (truncating vs non-truncating normalizer agree literally). -/
theorem canonKiTSigR_init_eq_canonKiSigR (w : Nat) (hw : 0 < w) :
    (reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))).init =
      (canonKiSigR S b w hw).init :=
  reSampC_canonKiTruncC_eq_canonAuthSigDdhC_of_noQB _ tightWidths tightWidths _
    (noQB_clampPhase1 _ (sig1KeyKindInitC_noQB S b))

/-- `canonKiTGdhR.init = canonKiGdhR.init`. -/
theorem canonKiTGdhR_init_eq_canonKiGdhR (w : Nat) (hw : 0 < w) :
    (reSampR (pqBaseSampFn w hw)
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))).init =
      (canonKiGdhR S b w hw).init :=
  reSampC_canonKiTruncC_eq_canonAuthSigDdhC_of_noQB _ tightWidths tightWidths _
    (noQB_clampPhase1 _ (gdh1KeyKindInitC_noQB S b))

end PhaseEquality

section GenericMapQueryBounds

variable (S : Setup) (b : QueryBudget) (w : Nat) (hw : 64 ≤ w) (cap : Nat)
  (EC : ExtCodeC pqAtomicOps (RI w (by omega))) (hEC : ∀ s x, EC.sampX s x ≤ 6)
  (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
    Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))

include hw hEC

/-- Exact bound `≤ kiSigFinishSum = 2254149` on `sig.finish` for **any** `mapQueryRed` normalizer. -/
theorem kiSig_mapQuery_exactX_finish_le (ρ) :
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) EC
      (reSampR (pqBaseSampFn w (by omega))
        (mapQueryRed @fQ (pqSigDdhToAuthR (sigKeyInd1KeyKindAtomicProgH S b)))).finish ρ ≤
      kiSigFinishSum :=
  (kiMapQuery_exactX_le w hw cap EC hEC fQ _ (sig1KeyKindFinishC_noQB S b)
    (sig1KeyKindFinishC_kiLitOpB S b) ρ).trans (sig1KeyKindFinishC_compSum_eq S b).le

end GenericMapQueryBounds

section ConcreteBounds

variable (S : Setup) (b : QueryBudget) (w : Nat) (hw : 64 ≤ w) (cap : Nat)

include hw

/-- Tight `exactX` bound for `canonKiSigR.init` at `kiGdhEC` (`≤ 38 * |pk| + 66 + 815196`; under
`SigInHonest pk`, `≤ 816478 ≤ 10^9`). -/
theorem kiSig_exactX_init_le (pk : Bytes) :
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiSigR S b w (by omega)).init (.cons pk .nil) ≤
      (38 * pk.length + 66) + kiSigInitSum := by
  have hcore := kiMapQuery_exactX_le w hw cap (kiGdhEC w (by omega))
    (pqECNatAuthSigDdhG_sampX_le w (by omega) (2 ^ 15))
    (fun g e => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthSigDdhQuery
      tightWidths g e)
    (compRename renClamp1 (sigKeyInd1KeyKindAtomicProgH S b).init)
    (by rw [noQB_compRename]; exact sig1KeyKindInitC_noQB S b)
    (by rw [compOpsB_compRename]; exact sig1KeyKindInitC_kiLitOpB S b)
    (.cons (pk.take 32) (.cons pk .nil))
  rw [compSum_kiW0_compRename] at hcore
  have hs := hcore.trans (sig1KeyKindInitC_compSum_eq S b).le
  have hb := exactX_bind_ret (I := RI w (by omega)) (kiNRAns cap) (pqEMF w)
    (kiGdhEC w (by omega)) (clampFixedE (.base (.pbytes 32)) (.var .zero))
    (reSampC (pqBaseSampFn w (by omega))
      (mapQueryComp (fun g e => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthSigDdhQuery
        tightWidths g e)
        (pqSigDdhToAuthC (compRename renClamp1 (sigKeyInd1KeyKindAtomicProgH S b).init))))
    (.cons pk .nil)
  have he : exprExtra (pqEMF w) (clampFixedE (.base (.pbytes 32)) (.var .zero))
      (.cons pk .nil) = 38 * pk.length + 66 := by
    simp only [clampFixedE, exprExtra, Expr.eval, Env.get, Nat.zero_add]
    exact opX_pbytesTakeK_le w 32 pk
  exact hb.trans_le (he ▸ Nat.add_le_add_left hs _)

/-- Tight `exactX` bound for `canonKiGdhR.init` at `kiGdhEC`
(`≤ (38 * |U| + 66) + (38 * |V| + 66) + 815238`; under `GdhInHonest (U, V)`, `≤ 817802 ≤ 10^9`). -/
theorem kiGdh_exactX_init_le (U V : Bytes) :
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiGdhR S b w (by omega)).init (.cons (U, V) .nil) ≤
      (38 * U.length + 66) + (38 * V.length + 66) + kiGdhInitSum := by
  have hcore := kiMapQuery_exactX_le w hw cap (kiGdhEC w (by omega))
    (pqECNatAuthSigDdhG_sampX_le w (by omega) (2 ^ 15))
    (fun g e => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthSigDdhQuery
      tightWidths g e)
    (compRename renClamp1 (fgKeyInd1KeyGapDhKindAtomicProgH S b).init)
    (by rw [noQB_compRename]; exact gdh1KeyKindInitC_noQB S b)
    (by rw [compOpsB_compRename]; exact gdh1KeyKindInitC_kiLitOpB S b)
    (.cons (U.take 32, V.take 32) (.cons (U, V) .nil))
  rw [compSum_kiW0_compRename] at hcore
  have hs := hcore.trans (gdh1KeyKindInitC_compSum_le S b)
  have hb := exactX_bind_ret (I := RI w (by omega)) (kiNRAns cap) (pqEMF w)
    (kiGdhEC w (by omega))
    (clampFixedE (.prod (.base (.pbytes 32)) (.base (.pbytes 32))) (.var .zero))
    (reSampC (pqBaseSampFn w (by omega))
      (mapQueryComp (fun g e => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthSigDdhQuery
        tightWidths g e)
        (pqSigDdhToAuthC (compRename renClamp1 (fgKeyInd1KeyGapDhKindAtomicProgH S b).init))))
    (.cons (U, V) .nil)
  have he : exprExtra (pqEMF w)
      (clampFixedE (.prod (.base (.pbytes 32)) (.base (.pbytes 32))) (.var .zero))
      (.cons (U, V) .nil) = (38 * U.length + 66) + (38 * V.length + 66) := by
    simp only [clampFixedE, exprExtra, Expr.eval, Env.get, Nat.zero_add]
    exact congrArg₂ Nat.add (opX_pbytesTakeK_le w 32 U) (opX_pbytesTakeK_le w 32 V)
  exact hb.trans_le (he ▸ Nat.add_le_add_left hs _)

/-- Parallel `T`-instance: tight `exactX` bound for `canonKiTSigR.init`
(`≤ 38 * |pk| + 66 + 815196`). -/
theorem kiTSig_exactX_init_le (pk : Bytes) :
    let R := reSampR (pqBaseSampFn w (by omega))
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) (kiGdhEC w (by omega)) R.init
        (.cons pk .nil) ≤
      (38 * pk.length + 66) + kiSigInitSum := by
  intro R
  show exactX _ _ _ R.init (.cons pk .nil) ≤ _
  rw [canonKiTSigR_init_eq_canonKiSigR S b w (by omega)]
  exact kiSig_exactX_init_le S b w hw cap pk

/-- Parallel `T`-instance: tight `exactX` bound for `canonKiTSigR.finish` (`≤ 2254149`). -/
theorem kiTSig_exactX_finish_le (ρ) :
    let R := reSampR (pqBaseSampFn w (by omega))
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) (kiGdhEC w (by omega)) R.finish ρ ≤
      kiSigFinishSum :=
  kiSig_mapQuery_exactX_finish_le S b w hw cap (kiGdhEC w (by omega))
    (pqECNatAuthSigDdhG_sampX_le w (by omega) (2 ^ 15)) _ ρ

/-- Parallel `T`-instance: tight `exactX` bound for `canonKiTGdhR.init`
(`≤ (38 * |U| + 66) + (38 * |V| + 66) + 815238`). -/
theorem kiTGdh_exactX_init_le (U V : Bytes) :
    let R := reSampR (pqBaseSampFn w (by omega))
      (canonKiTruncR tightWidths
        (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
    exactX (I := RI w (by omega)) (kiNRAns cap) (pqEMF w) (kiGdhEC w (by omega)) R.init
        (.cons (U, V) .nil) ≤
      (38 * U.length + 66) + (38 * V.length + 66) + kiGdhInitSum := by
  intro R
  show exactX _ _ _ R.init (.cons (U, V) .nil) ≤ _
  rw [canonKiTGdhR_init_eq_canonKiGdhR S b w (by omega)]
  exact kiGdh_exactX_init_le S b w hw cap U V

end ConcreteBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
