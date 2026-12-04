/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# Finish-output length bounds (`hPG`) for canonical `KeyInd` `sig` and `gdh` (`PqCanonKiSigForgery`)

Untrusted, proofs only (`Computational/Proofs/`). Closes the `hPG` finish serializer-width
obligations for the `T`-arm reductions (`canonKiTSigNatRCG` / `canonKiTGdhNatRCG`):

1. **Guarded-support transport through `canonKiTruncC` & arbitrary `mapQueryComp` (`§1`):**
   - `kiDeclAns`: answer predicate recording `DeclLe (cod g) y` on every `KiTruncTag`
     (`PTag` and `sign`) and `True` elsewhere.
   - `gsupp_canonKiTruncReSamp_subset_declLe`: `gsupp` of
     `reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))` under **any** guard `A` lies inside
     `gsupp pqSigAndDdhIface (authPullA kiDeclAns) (wireEval c ρ)` (zero `CanonGuardInv` condition
     needed, because `truncE` enforces `DeclLe` syntactically via `CanonTruncE.declLe_truncE_eval`).
   - `gsupp_mapQueryReSamp_subset_top`: for **any** query normalizer `fQ` (covering both
     `canonAuthSigDdhC` and `canonKiTruncC`), `gsupp` under any guard `A` drops to `gsupp` under the
     vacuous guard `authPullA kiTopAns` (`fun _ _ _ => True`).
2. **`KeyInd` `sig` forgery-slot invariant & `finish` `hPG` (`§2`):**
   - `SigOutShort`: forgery-length predicate `|m| ≤ 1569 ∧ |σ| ≤ 64`.
   - `SigForgeryShort` / `SigStateForgeryShort`: `none`, or `some (m, σ)` satisfying `SigOutShort`
     on the forgery slot `sigForgeryOf s` of `sig1KeyActiveKindStTy`.
   - `canonKiTSigR_finish_hPG_of_forgeryShort`: `finish` is pure deterministic
     `(sigForgeryOf s).getD ([], [])`, so `SigStateForgeryShort s` discharges `hPG` (`SigOutShort v`)
     unconditionally for `canonKiTSigR`.
3. **`KeyInd` `gdh` `T`-arm `finish` output length (`§3`):**
   - `GdhOutShort o := o.length ≤ 32`.
   - On **`canonKiTGdhR`**, every possible `finish` output comes from `slice32` (`List.take 32`),
     `qX25519` (truncated to `≤ 32` bytes by `canonKiTruncR`!), or `litB 32 (replicate 32 0)` —
     so **`canonKiTGdhR_finish_hPG` is 100% UNCONDITIONAL** (no `Reach`, no guard hypothesis, no
     query hypothesis!).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigForgery

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface Var CostedReduction GameCodec
  pqAtomicOps pqAtomicSig pqSigAndDdhIface pqKeyIndCodec bundleT bundleV)
open _root_.SignalPqxdh (Setup QueryBudget Bytes KeyIndQuery PreKeyBundleInput TAG_EC_DJB
  TAG_KYBER_1024)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure mem_gsupp_bind
  gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths mapQueryComp
  mapQueryRed canonAuthSigDdhQuery canonAuthSigDdhC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe declLe_truncE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (truncQ canonKiTruncQuery
  canonKiTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA GsuppLeaf
  gsupp_pqSigDdhToAuthC_subset gsupp_mapQueryComp_subset_in)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonKiSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTSigR canonKiTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn1 clampPhase1 needsClamp renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach (pqBaseSampFn_support_subset)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy
  sig1KeyActiveInitPrinB saTP saInner)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyActiveKindStTy
  gdh1KeyActiveKindStateTy sig1KeyKindInitC sig1KeyKindBaseInit sig1KeyKindFinishC
  sig1KeyKindBaseFinish sigKindInitPrinLeg sigWrapGdh2NoFgLeg sigKindRoArm
  liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH sig1KeyKindHandleCH
   sig1KeyTargetGenSpkBH sigKindGenSpkLegH sigKindInitiateSessLegH sigKindAcceptOpkSessLegH
   sigKindAcceptNoOpkSessLegH extract1KeyActiveHC gdh1KeyKindFinishCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2
  ren2 wkRen1 dispatchKeyIndQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (gdhLift1Key liftGdhAtomic)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH
  extractMode0KCH)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename exprRename_eval
  embedTy embedCtx mapComp mapExpr tlSigDdhKeyInd)

@[expose, reducible] def kiReSampI (w : Nat) (hw : 0 < w) :=
  reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)

/-! ## 0. Helper `wireEval` / `gsupp` / shallow `mapComp` lemmas -/

section Helpers

private theorem gsupp_findML_mem {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (l : List α) (o : Option α), o ∈ gsupp I A (_root_.ReductionDsl.findML p l) →
      ∀ z, o = some z → z ∈ l
  | [], o, ho, z, hz => by
      simp only [_root_.ReductionDsl.findML] at ho
      cases mem_gsupp_pure ho; cases hz
  | x :: xs, o, ho, z, hz => by
      simp only [_root_.ReductionDsl.findML] at ho
      obtain ⟨bo, -, ho'⟩ := mem_gsupp_bind ho
      cases bo
      · exact List.mem_cons_of_mem x (gsupp_findML_mem p xs o ho' z hz)
      · cases mem_gsupp_pure ho'; cases hz; exact List.mem_cons_self

private theorem gsupp_foldML_inv {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} (P : β → Prop)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x acc, P acc → ∀ acc' ∈ gsupp I A (f x acc), P acc') :
    ∀ (l : List α) (b : β), P b → ∀ b' ∈ gsupp I A (_root_.ReductionDsl.foldML f b l), P b'
  | [], b, hb, b', hb' => by
      simp only [_root_.ReductionDsl.foldML] at hb'
      cases mem_gsupp_pure hb'; exact hb
  | x :: xs, b, hb, b', hb' => by
      simp only [_root_.ReductionDsl.foldML] at hb'
      obtain ⟨m, hm, hb''⟩ := mem_gsupp_bind hb'
      exact gsupp_foldML_inv P f hf xs m (hf x b hb m hm) b' hb''

theorem wireEval_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps I [A, B] R) (ρ : Env Γ) :
    wireEval (runAt2 aE bE c) ρ = wireEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  dsimp only [runAt2, wireEval]
  rw [pure_bind, pure_bind]
  have ha : (exprRename .succ aE).eval (.cons (bE.eval ρ) ρ) = aE.eval ρ :=
    exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  rw [ha]
  exact wireEval_rename c ren2 (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) ρ))
    (fun v => by
      cases v with
      | zero => rfl
      | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' => cases v'')

/-! Shallow `gsupp` destructors through `liftGdhAtomic gdhLift1Key`. -/

abbrev LPT := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT
abbrev pqOps := _root_.SignalPqxdh.LegacyCosted.pqxdhOps
abbrev gdhI := _root_.SignalPqxdh.LegacyCosted.pqGapDhIface

theorem mem_gsupp_gdh_ret {Γ : List LPT} {τ : LPT}
    {A : AnsPred pqSigAndDdhIface} {e : Expr pqOps Γ τ} {ρ : Env (embedCtx Γ)} {y : _}
    (h : y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key (.ret e)) ρ)) :
    y = (mapExpr e).eval ρ :=
  mem_gsupp_pure h

private theorem mem_gsupp_gdh_letV {Γ : List LPT} {τ₁ τ₂ : LPT}
    {A : AnsPred pqSigAndDdhIface} {e : Expr pqOps Γ τ₁}
    {k : _root_.ReductionDsl.Var (τ₁ :: Γ) τ₁ → Comp pqOps gdhI (τ₁ :: Γ) τ₂}
    {ρ : Env (embedCtx Γ)} {y : _}
    (h : y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k)) ρ)) :
    y ∈ gsupp pqSigAndDdhIface A
      (wireEval (liftGdhAtomic gdhLift1Key (k .zero)) (.cons ((mapExpr e).eval ρ) ρ)) := by
  obtain ⟨x, hx, hy⟩ := mem_gsupp_bind h
  rw [mem_gsupp_pure hx] at hy
  exact hy

private theorem mem_gsupp_gdh_bindV {Γ : List LPT} {τ₁ τ₂ : LPT}
    {A : AnsPred pqSigAndDdhIface} {c : Comp pqOps gdhI Γ τ₁}
    {k : _root_.ReductionDsl.Var (τ₁ :: Γ) τ₁ → Comp pqOps gdhI (τ₁ :: Γ) τ₂}
    {ρ : Env (embedCtx Γ)} {y : _}
    (h : y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k)) ρ)) :
    ∃ x ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c) ρ),
      y ∈ gsupp pqSigAndDdhIface A
        (wireEval (liftGdhAtomic gdhLift1Key (k .zero)) (.cons x ρ)) :=
  mem_gsupp_bind h

theorem mem_gsupp_gdh_ite {Γ : List LPT} {τ : LPT}
    {A : AnsPred pqSigAndDdhIface} {b : Expr pqOps Γ .bool} {c d : Comp pqOps gdhI Γ τ}
    {ρ : Env (embedCtx Γ)} {y : _}
    (h : y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key (.ite b c d)) ρ)) :
    y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c) ρ) ∨
      y ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key d) ρ) := by
  change y ∈ gsupp pqSigAndDdhIface A
    (if (mapExpr b).eval ρ = true then wireEval (liftGdhAtomic gdhLift1Key c) ρ
     else wireEval (liftGdhAtomic gdhLift1Key d) ρ) at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

end Helpers

/-! ## 1. `gsupp` transport through `canonKiTruncC` and arbitrary `mapQueryComp` -/

section GsuppTransport

/-- Weak answer guard enforcing `DeclLe (cod g) y` on every `KiTruncTag` (`PTag` and `sign`) and
vacuous (`True`) on `FirstMsgPTag` and `ddh`. -/
@[expose] def kiDeclAns : AnsPred pqAuthSigAndDdhIface
  | .inl (.inl t), _, y => DeclLe (pqAuthSigAndDdhIface.cod (.inl (.inl t))) y
  | .inl (.inr _), _, _ => True
  | .inr (.inl m), _, y => DeclLe (pqAuthSigAndDdhIface.cod (.inr (.inl m))) y
  | .inr (.inr _), _, _ => True

/-- Vacuous top answer guard on `pqAuthSigAndDdhIface`. -/
@[expose] def kiTopAns : AnsPred pqAuthSigAndDdhIface := fun _ _ _ => True

/-- Per-query `gsupp` leaf for **any** query transformer `cQ` into `kiTopAns` (works for **any**
guard `A`). -/
theorem anyQuery_gsupp_top (A : AnsPred pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (cQ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)) :
    GsuppLeaf kiTopAns A (.query g e) cQ := by
  intro ρ y _
  exact mem_gsupp_query kiTopAns g (e.eval ρ) y trivial

/-- Per-query `gsupp` leaf for **`canonKiTruncQuery`** into **`kiDeclAns`** (works for **any**
source guard `A` with **zero** `CanonGuardInv` condition!). -/
theorem canonKiTruncQuery_gsupp_declLe (W : CanonWidths) (A : AnsPred pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag) (hg : NonRootSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    GsuppLeaf kiDeclAns A (.query g e) (canonKiTruncQuery W g e) := by
  intro ρ y hy
  rcases g with (t | t) | (m | ⟨⟩)
  · dsimp only [canonKiTruncQuery, truncQ, wireEval] at hy
    obtain ⟨a, _, hy'⟩ := mem_gsupp_bind hy
    have hpy := mem_gsupp_pure hy'
    subst hpy
    exact mem_gsupp_query kiDeclAns (.inl (.inl t)) (e.eval ρ) _
      (declLe_truncE_eval (pqAuthSigAndDdhIface.cod (.inl (.inl t))) (.var .zero) (.cons a ρ))
  · exact hg.elim
  · dsimp only [canonKiTruncQuery, truncQ, wireEval] at hy
    obtain ⟨a, _, hy'⟩ := mem_gsupp_bind hy
    have hpy := mem_gsupp_pure hy'
    subst hpy
    exact mem_gsupp_query kiDeclAns (.inr (.inl m)) (e.eval ρ) _
      (declLe_truncE_eval (pqAuthSigAndDdhIface.cod (.inr (.inl m))) (.var .zero) (.cons a ρ))
  · exact mem_gsupp_query kiDeclAns (.inr (.inr ())) (e.eval ρ) y trivial

/-- Pulls `gsupp` of **`reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))`** under **ANY** guard `A`
down to the raw `pqSigAndDdhIface` computation `c` under `authPullA kiDeclAns`. -/
theorem gsupp_canonKiTruncReSamp_subset_declLe (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) (A : AnsPred pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f) A
        (wireEval (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) ρ) ⊆
      gsupp pqSigAndDdhIface (authPullA kiDeclAns) (wireEval c ρ) := by
  intro v hv
  have h1 := gsupp_reSampC_subset f hf A (canonKiTruncC W (pqSigDdhToAuthC c)) ρ hv
  have h2 := gsupp_mapQueryComp_subset_in _ NonRootSigDdhTag kiDeclAns A
    (fun g hg e => canonKiTruncQuery_gsupp_declLe W A g hg e)
    (pqSigDdhToAuthC c) (pqSigDdhToAuthC_queriesIn_nonRoot c) ρ h1
  exact gsupp_pqSigDdhToAuthC_subset kiDeclAns c ρ h2

/-- Pulls `gsupp` of **any** `reSampC f (mapQueryComp fQ (pqSigDdhToAuthC c))` under **ANY** guard
`A` down to `c` under the vacuous guard `authPullA kiTopAns` (`= fun _ _ _ => True`). -/
theorem gsupp_mapQueryReSamp_subset_top (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
      Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    (A : AnsPred pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f) A
        (wireEval (reSampC f (mapQueryComp fQ (pqSigDdhToAuthC c))) ρ) ⊆
      gsupp pqSigAndDdhIface (authPullA kiTopAns) (wireEval c ρ) := by
  intro v hv
  have h1 := gsupp_reSampC_subset f hf A (mapQueryComp fQ (pqSigDdhToAuthC c)) ρ hv
  have h2 := gsupp_mapQueryComp_subset_in fQ NonRootSigDdhTag kiTopAns A
    (fun g _ e => anyQuery_gsupp_top A g e (fQ g e))
    (pqSigDdhToAuthC c) (pqSigDdhToAuthC_queriesIn_nonRoot c) ρ h1
  exact gsupp_pqSigDdhToAuthC_subset kiTopAns c ρ h2

/-- Generic one-line transport of a raw `finish` postcondition through `reSampR f ∘ canonKiTruncR W ∘
pqSigDdhToAuthR` (`kiDeclAns`), without unfolding `R`. -/
theorem canonKiTruncRed_finish_gsupp_of {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) (A : AnsPred pqAuthSigAndDdhIface)
    (s : R.σ.denote) (bo : aOut.denote) (P : out.denote → Prop)
    (hraw : ∀ v ∈ gsupp pqSigAndDdhIface (authPullA kiDeclAns)
      (wireEval R.finish (.cons s (.cons bo .nil))), P v) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface f) A
      (wireEval (reSampR f (CanonKiTrunc.canonKiTruncR W (pqSigDdhToAuthR R))).finish
        (.cons s (.cons bo .nil))), P v :=
  fun _ hv => hraw _
    (gsupp_canonKiTruncReSamp_subset_declLe f hf W A R.finish (.cons s (.cons bo .nil)) hv)

end GsuppTransport

/-! ## 2. `KeyInd` `sig` forgery-slot invariant & `hPG` -/

section SigForgery

/-- Forgery slot `Option (Bytes × Bytes)` inside `embedTy sig1KeyActiveStTy`. -/
@[expose, reducible] def sigInnerForgeryOf (st : (embedTy sig1KeyActiveStTy).denote) :
    Option (Bytes × Bytes) :=
  st.2.2.2.2.2

/-- Forgery slot `Option (Bytes × Bytes)` inside `sig1KeyActiveKindStTy`. -/
@[expose, reducible] def sigForgeryOf (s : sig1KeyActiveKindStTy.denote) :
    Option (Bytes × Bytes) :=
  sigInnerForgeryOf s.1

/-- Forgery-length predicate of the `sig` finish output (`SO = pbPairSer 1569 64`). -/
@[expose] def SigOutShort (o : Bytes × Bytes) : Prop := o.1.length ≤ 1569 ∧ o.2.length ≤ 64

/-- An optional forgery pair is either `none` or satisfies `SigOutShort` (`|m| ≤ 1569, |σ| ≤ 64`). -/
@[expose] def SigForgeryShort : Option (Bytes × Bytes) → Prop
  | none => True
  | some p => SigOutShort p

/-- State-level forgery-slot width invariant for `sig1KeyActiveKindStTy`. -/
@[expose] def SigStateForgeryShort (s : sig1KeyActiveKindStTy.denote) : Prop :=
  SigForgeryShort (sigForgeryOf s)

/-! ### `finish` output equality & `hPG` (`SigOutShort`) -/

private theorem eval_mapExpr_caseOpt_var {Γ : List LPT} {α : LPT}
    (e : Expr pqOps Γ (.opt α)) (d : Expr pqOps Γ α) (b : Expr pqOps (α :: Γ) α)
    (ρ : Env (embedCtx Γ)) (hb : ∀ x, (mapExpr b).eval (.cons x ρ) = x) :
    (mapExpr (.caseOpt e d b)).eval ρ =
      ((mapExpr e).eval ρ).getD ((mapExpr d).eval ρ) := by
  dsimp only [mapExpr, Expr.eval]
  cases (mapExpr e).eval ρ with
  | none => rfl
  | some x => exact hb x

theorem wireEval_sig1KeyKindFinishC (s : sig1KeyActiveKindStTy.denote) (bo : Bool) :
    wireEval sig1KeyKindFinishC (.cons s (.cons bo .nil)) =
      pure ((sigForgeryOf s).getD ([], [])) := by
  dsimp only [sig1KeyKindFinishC]
  rw [wireEval_runAt2]
  have he : ((Expr.var Var.zero : Expr pqAtomicOps [sig1KeyActiveKindStTy, .bool]
      sig1KeyActiveKindStTy).fst.eval (.cons s (.cons bo .nil))) = s.1 := rfl
  have hb : ((Expr.var (.succ .zero) : Expr pqAtomicOps [sig1KeyActiveKindStTy, .bool]
      .bool).eval (.cons s (.cons bo .nil))) = bo := rfl
  rw [he, hb]
  dsimp only [sig1KeyKindBaseFinish, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
    mapComp, wireEval]
  rw [eval_mapExpr_caseOpt_var _ _ _ _ (fun _ => rfl)]
  rfl

theorem sig1KeyKindFinishC_hPG_of_forgeryShort (A : AnsPred pqSigAndDdhIface)
    (s : sig1KeyActiveKindStTy.denote) (bo : Bool) (hs : SigStateForgeryShort s)
    {v : Bytes × Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface A
      (wireEval sig1KeyKindFinishC (.cons s (.cons bo .nil)))) :
    SigOutShort v := by
  rw [wireEval_sig1KeyKindFinishC] at hv
  have hp := mem_gsupp_pure hv
  subst hp
  dsimp only [SigStateForgeryShort] at hs
  cases hfg : sigForgeryOf s with
  | none =>
      simp only [Option.getD_none, SigOutShort, List.length_nil]
      exact ⟨by decide, by decide⟩
  | some p =>
      rw [hfg] at hs
      exact hs

theorem kiSig_mapQuery_finish_hPG_of_forgeryShort
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag),
      Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    (A : AnsPred pqAuthSigAndDdhIface) (s : sig1KeyActiveKindStTy.denote) (bo : Bool)
    (hs : SigStateForgeryShort s) {v : Bytes × Bytes}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface f) A
      (wireEval (reSampC f (mapQueryComp fQ (pqSigDdhToAuthC sig1KeyKindFinishC)))
        (.cons s (.cons bo .nil)))) :
    SigOutShort v :=
  sig1KeyKindFinishC_hPG_of_forgeryShort (authPullA kiTopAns) s bo hs
    (gsupp_mapQueryReSamp_subset_top f hf fQ A sig1KeyKindFinishC (.cons s (.cons bo .nil)) hv)

/-- Discharges `canonKiTSigR`'s `dsFin` `hPG` from `SigStateForgeryShort`. -/
theorem canonKiTSigR_finish_hPG_of_forgeryShort (S : Setup) (b : QueryBudget)
    {w : Nat} (hw : 0 < w) (A : AnsPred pqAuthSigAndDdhIface)
    (s : sig1KeyActiveKindStTy.denote) (bo : Bool) (hs : SigStateForgeryShort s)
    {v : Bytes × Bytes}
    (hv : v ∈ gsupp (kiReSampI w hw) A (wireEval (canonKiTSigR S b w hw).finish (.cons s (.cons bo .nil)))) :
    SigOutShort v :=
  kiSig_mapQuery_finish_hPG_of_forgeryShort (pqBaseSampFn w hw) (pqBaseSampFn_support_subset w hw)
    (fun g e => canonKiTruncQuery tightWidths g e) A s bo hs hv

/-! ### Unconditional `B5` `SigStateForgeryShort` step theorems (`lenOk` + `takeKB`, zero bundle premise) -/

end SigForgery

/-! ## 3. Unconditional `gdh` `T`-arm `finish` output length (`|o| ≤ 32`) -/

section GdhFinish

/-- Output-width predicate of `gdh.finish` (`SO = pbSer w 32 []`). -/
@[expose] def GdhOutShort (o : Bytes) : Prop := o.length ≤ 32

private theorem slice32_mem_len_le {Γ : List LPT} (K off : Nat) (l : List Bytes)
    {z : Bytes} (ρ : Env (embedCtx Γ))
    (hz : z ∈ List.take K (List.map
      (fun sec => (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.slice32 off
        (Γ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Γ) (.var .zero))).eval
        (.cons sec ρ))
      l)) :
    z.length ≤ 32 := by
  have hm := List.mem_of_mem_take hz
  rw [List.mem_map] at hm
  obtain ⟨sec, -, rfl⟩ := hm
  exact List.length_take_le 32 (List.drop off sec)

private theorem logFindC_length_le_32 (K off : Nat) (A : AnsPred pqSigAndDdhIface)
    {Γ₁ Γ₂ Δ : List LPT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    (pa : _root_.ReductionDsl.Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy)
    (sm : _root_.ReductionDsl.Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (ρ : Env (embedCtx Δ)) {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface A
      (wireEval (liftGdhAtomic gdhLift1Key
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC K off pa sm)) ρ)) :
    v.length ≤ 32 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC] at hv
  obtain ⟨found, hfound, hret⟩ := mem_gsupp_gdh_bindV hv
  have hp := mem_gsupp_gdh_ret hret
  cases found with
  | none =>
      change v = List.replicate 32 0 at hp
      rw [hp, List.length_replicate]
  | some z =>
      have hvz : v = z := hp
      have hmem := gsupp_findML_mem _ _ (some z) hfound z rfl
      rw [hvz]
      exact slice32_mem_len_le K off _ ρ hmem

private theorem initDh1CandHC_length_le_32 (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Δ : List LPT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    (spkPows : _root_.ReductionDsl.Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : _root_.ReductionDsl.Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (s : _root_.ReductionDsl.Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy)
    (ρ : Env (embedCtx Δ)) {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface (authPullA kiDeclAns)
      (wireEval (liftGdhAtomic gdhLift1Key
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC S K spkPows advPows s)) ρ)) :
    v.length ≤ 32 := by
  have h := mem_gsupp_gdh_letV hv
  exact gsupp_query_inr_subset (authPullA kiDeclAns) (.inl .x25519) _ h

private theorem respDh1CandC_length_le_32 (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Δ : List LPT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    (spks : _root_.ReductionDsl.Var Γ₁
      (.list (.prod (.prod .nat .nat)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy)))
    (r : _root_.ReductionDsl.Var Γ₂
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy)
    (ρ : Env (embedCtx Δ)) {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface (authPullA kiDeclAns)
      (wireEval (liftGdhAtomic gdhLift1Key
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.respDh1CandC S K spks r)) ρ)) :
    v.length ≤ 32 :=
  gsupp_query_inr_subset (authPullA kiDeclAns) (.inl .x25519) _ hv

private theorem findMapStep_v1_shell {A : AnsPred pqSigAndDdhIface}
    {item : LPT} {Γ : List LPT}
    (cand : Comp pqOps gdhI (item :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ)
      (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ddh : Comp pqOps gdhI
      (_root_.SignalPqxdh.LegacyCosted.B 32 :: item ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) .bool)
    (it : (embedTy item).denote) (acc : Option Bytes) (ρ : Env (embedCtx Γ))
    (hAcc : ∀ z, acc = some z → z.length ≤ 32)
    (hCand : ∀ z ∈ gsupp pqSigAndDdhIface A
      (wireEval (liftGdhAtomic gdhLift1Key cand) (.cons it (.cons acc ρ))), z.length ≤ 32)
    {out : Option Bytes}
    (hout : out ∈ gsupp pqSigAndDdhIface A
      (wireEval (liftGdhAtomic gdhLift1Key
        (.caseOpt (.var (.succ .zero))
          (.bind cand (.bind ddh (.ret (.ite (.var .zero) (.some (.var (.succ .zero))) .none))))
          (.ret (.var (.succ (.succ .zero)))))) (.cons it (.cons acc ρ)))) :
    ∀ z, out = some z → z.length ≤ 32 := by
  cases acc with
  | none =>
      obtain ⟨z, hz, h1⟩ := mem_gsupp_bind hout
      obtain ⟨ok, -, h2⟩ := mem_gsupp_bind h1
      have hp := mem_gsupp_pure h2
      cases ok with
      | false => intro w hw; rw [hp] at hw; cases hw
      | true => intro w hw; rw [hp] at hw; cases hw; exact hCand z hz
  | some a =>
      have hp := mem_gsupp_pure hout
      change out = some a at hp
      intro w hw; rw [hp] at hw; exact hAcc w hw

private theorem extractMode0_shell {Γ : List LPT} {A : AnsPred pqSigAndDdhIface}
    {K1 K2 K3 : Nat} {spkTy advTy item1 spksTy item2 : LPT}
    (logE : Expr pqOps Γ (.list (_root_.SignalPqxdh.LegacyCosted.B 192)))
    (ddhPred : Comp pqOps gdhI (_root_.SignalPqxdh.LegacyCosted.B 32 :: Γ) .bool)
    (spkComp : Comp pqOps gdhI (.opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) spkTy)
    (advE : Expr pqOps (spkTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) advTy)
    (l1 : Expr pqOps (advTy :: spkTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) (.list item1))
    (step1 : Comp pqOps gdhI
      (item1 :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: advTy :: spkTy ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ)
      (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (spksE : Expr pqOps (.opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: advTy :: spkTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) spksTy)
    (l2 : Expr pqOps (spksTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: advTy :: spkTy ::
      .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ) (.list item2))
    (step2 : Comp pqOps gdhI
      (item2 :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: spksTy ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: advTy :: spkTy ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Γ)
      (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (ρ : Env (embedCtx Γ))
    (hs1 : ∀ (f1 : Option Bytes) (sp : (embedTy spkTy).denote) (av : (embedTy advTy).denote)
        (it : (embedTy item1).denote) (acc : Option Bytes),
      (∀ z, acc = some z → z.length ≤ 32) →
      ∀ o ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key step1)
        (.cons it (.cons acc (.cons av (.cons sp (.cons f1 ρ)))))),
        ∀ z, o = some z → z.length ≤ 32)
    (hs2 : ∀ (f1 : Option Bytes) (sp : (embedTy spkTy).denote) (av : (embedTy advTy).denote)
        (f2 : Option Bytes) (spks : (embedTy spksTy).denote) (it : (embedTy item2).denote)
        (acc : Option Bytes),
      (∀ z, acc = some z → z.length ≤ 32) →
      ∀ o ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key step2)
        (.cons it (.cons acc (.cons spks (.cons f2 (.cons av (.cons sp (.cons f1 ρ)))))))),
        ∀ z, o = some z → z.length ≤ 32)
    {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key
      (.bind (.findM K1 (.mapB K1 logE
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.slice32 32 (.var .zero))) ddhPred)
        (.caseOpt (.var .zero)
          (.bind spkComp
            (.bind (.ret advE)
              (.bind (.foldM K2 l1 .none step1)
                (.caseOpt (.var .zero)
                  (.bind (.ret spksE)
                    (.bind (.foldM K3 l2 .none step2)
                      (.ret (.caseOpt (.var .zero)
                        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB 32
                          (List.replicate 32 0))
                        (.var .zero)))))
                  (.ret (.var .zero))))))
          (.ret (.var .zero))))) ρ)) :
    v.length ≤ 32 := by
  obtain ⟨f1, hf1, hv1⟩ := mem_gsupp_bind hv
  cases f1 with
  | some z =>
      have hp := mem_gsupp_pure hv1
      have hmem := gsupp_findML_mem _ _ (some z) hf1 z rfl
      rw [hp]
      exact slice32_mem_len_le K1 32 _ ρ hmem
  | none =>
      obtain ⟨sp, -, hv2⟩ := mem_gsupp_bind hv1
      obtain ⟨av, -, hv3⟩ := mem_gsupp_bind hv2
      obtain ⟨f2, hf2, hv4⟩ := mem_gsupp_bind hv3
      have hf2Ok : ∀ z, f2 = some z → z.length ≤ 32 :=
        gsupp_foldML_inv (fun o : Option Bytes => ∀ z, o = some z → z.length ≤ 32) _
          (fun it acc hacc _ ho => hs1 none sp av it acc hacc _ ho)
          _ none (fun _ h => by cases h) f2 hf2
      cases f2 with
      | some z =>
          have hp := mem_gsupp_pure hv4
          rw [hp]; exact hf2Ok z rfl
      | none =>
          obtain ⟨spks, -, hv5⟩ := mem_gsupp_bind hv4
          obtain ⟨f3, hf3, hv6⟩ := mem_gsupp_bind hv5
          have hf3Ok : ∀ z, f3 = some z → z.length ≤ 32 :=
            gsupp_foldML_inv (fun o : Option Bytes => ∀ z, o = some z → z.length ≤ 32) _
              (fun it acc hacc _ ho => hs2 none sp av none spks it acc hacc _ ho)
              _ none (fun _ h => by cases h) f3 hf3
          have hp := mem_gsupp_pure hv6
          cases f3 with
          | none =>
              have hlit : v = List.replicate 32 0 := hp
              rw [hlit, List.length_replicate]
          | some w =>
              have hw : v = w := hp
              rw [hw]; exact hf3Ok w rfl

private theorem extractMode0KCH_length_le_32 (S : Setup) (f : _)
    {Γ₁ Γ₂ Δ : List LPT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    (pa : _root_.ReductionDsl.Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy)
    (sm : _root_.ReductionDsl.Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (ρ : Env (embedCtx Δ)) {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface (authPullA kiDeclAns)
      (wireEval (liftGdhAtomic gdhLift1Key (extractMode0KCH S f pa sm)) ρ)) :
    v.length ≤ 32 :=
  extractMode0_shell _ _ _ _ _ _ _ _ _ ρ
    (fun _ _ _ it acc hacc _ ho =>
      findMapStep_v1_shell _ _ it acc _ hacc
        (fun _ hz => initDh1CandHC_length_le_32 S f.kOn _ _ .zero _ hz) ho)
    (fun _ _ _ _ _ it acc hacc _ ho =>
      findMapStep_v1_shell _ _ it acc _ hacc
        (fun _ hz => respDh1CandC_length_le_32 S f.kOn _ .zero _ hz) ho)
    hv

private theorem gdhFinishKH_shell {A : AnsPred pqSigAndDdhIface}
    {Γ : List LPT} {P1 P2 : LPT}
    (e1 : Expr pqOps Γ P1) (e2 : Expr pqOps (P1 :: Γ) P2)
    (b0 b1 b2 : Expr pqOps (P2 :: P1 :: Γ) .bool)
    (c0 c1 c2 c3 : Comp pqOps gdhI (P2 :: P1 :: Γ) (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Γ))
    (h0 : ∀ ρ', ∀ v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c0) ρ'), v.length ≤ 32)
    (h1 : ∀ ρ', ∀ v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c1) ρ'), v.length ≤ 32)
    (h2 : ∀ ρ', ∀ v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c2) ρ'), v.length ≤ 32)
    (h3 : ∀ ρ', ∀ v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key c3) ρ'), v.length ≤ 32)
    {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface A (wireEval (liftGdhAtomic gdhLift1Key
      (.bind (.ret e1) (.bind (.ret e2) (.ite b0 c0 (.ite b1 c1 (.ite b2 c2 c3)))))) ρ)) :
    v.length ≤ 32 := by
  have hv1 := mem_gsupp_gdh_letV (k := fun _ =>
    .bind (.ret e2) (.ite b0 c0 (.ite b1 c1 (.ite b2 c2 c3)))) hv
  have hv2 := mem_gsupp_gdh_letV (k := fun _ =>
    .ite b0 c0 (.ite b1 c1 (.ite b2 c2 c3))) hv1
  rcases mem_gsupp_gdh_ite hv2 with hc | hv3
  · exact h0 _ v hc
  · rcases mem_gsupp_gdh_ite hv3 with hc | hv4
    · exact h1 _ v hc
    · rcases mem_gsupp_gdh_ite hv4 with hc | hc
      · exact h2 _ v hc
      · exact h3 _ v hc

/-- Raw `gdh.finish` output length `≤ 32` under `authPullA kiDeclAns`. -/
theorem gdh1KeyKindFinishCH_length_le_32 (S : Setup) (b : QueryBudget)
    (s : gdh1KeyActiveKindStateTy.denote) (bo : Bool) {v : Bytes}
    (hv : v ∈ gsupp pqSigAndDdhIface (authPullA kiDeclAns)
      (wireEval (gdh1KeyKindFinishCH S b) (.cons s (.cons bo .nil)))) :
    GdhOutShort v := by
  dsimp only [gdh1KeyKindFinishCH] at hv
  rw [wireEval_runAt2] at hv
  exact gdhFinishKH_shell _ _ _ _ _ _ _ _ _ _
    (fun _ _ h => extractMode0KCH_length_le_32 S _ _ _ _ h)
    (fun _ _ h => logFindC_length_le_32 _ 96 (authPullA kiDeclAns) _ _ _ h)
    (fun _ _ h => logFindC_length_le_32 _ 64 (authPullA kiDeclAns) _ _ _ h)
    (fun _ _ h => logFindC_length_le_32 _ 128 (authPullA kiDeclAns) _ _ _ h)
    hv

/-- **UNCONDITIONAL `hPG` (`|v| ≤ 32`) for `canonKiTGdhR.finish`:** holds for **every** answer guard
`A`, **every** state `s`, and **every** bit `bo` (zero `Reach`, `InvN`, or query-width premise!),
because `canonKiTruncR` truncates every `qX25519` answer via `truncE (PB 32)`. -/
theorem canonKiTGdhR_finish_hPG (S : Setup) (b : QueryBudget) {w : Nat} (hw : 0 < w)
    (A : AnsPred pqAuthSigAndDdhIface)
    (s : (canonKiTGdhR S b w hw).σ.denote) (bo : Bool) :
    ∀ v ∈ gsupp (kiReSampI w hw) A
      (wireEval (canonKiTGdhR S b w hw).finish (.cons s (.cons bo .nil))),
      GdhOutShort v :=
  canonKiTruncRed_finish_gsupp_of (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))
    (pqBaseSampFn w hw) (pqBaseSampFn_support_subset w hw) tightWidths A s bo GdhOutShort
    (fun _ hv => gdh1KeyKindFinishCH_length_le_32 S b s bo hv)

end GdhFinish

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigForgery
