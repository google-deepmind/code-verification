/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.KitLiftRe  -- proof-setup: allow-public-import kitLiftC / kitLiftE appear in exported theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, PureAuxAdapters, compilePureAuxComp and compilePureAuxRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit and sessCompFuelPoly appear in exported theorems

/-!
# Shared Session `SessOK` kits (`SessKitSOK`, KIT lane `SR-06` / `SR-10`)

**Not trusted.** Generic, reusable `SessOK` layer for lifted `atomicFig8Ops` reductions
(`kitLiftC c` = the `init` / `handle` / `finish` phase of
`reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))`). Consumers: `C7B` / `C7C` (`Fig8`
sims), `C8B` (`DFSimPkg`), `AR`, `SC3`.

* **§1 `SessOK.of_fitsPost`**: `dyn` for free on `sessDynKit` from `compFitsW` + post, via
  `Fig8AstOps.dynX_sessDynKit_le_poly` (bound `sessCompFuelPoly W_cap qSlope qBase cm.cost`).
* **§2 context-weakening transfers** through the lift: `SessOK.kitLiftC_wkTop2`,
  `SessOK.kitLiftC_wkTop3`, `SessOK.kitLiftC_callMacroAux` (all from
  `KitLiftRe.SessOK.kitLiftC_renameM`).
* **§3 `KitMacroCert`**: per-macro certificates (`opMacro` at source-`Expr` level, `sampMacro` /
  `queryMacro` as lifted `SessOK`) for any `PureAuxBundle` into `atomicFig8Ops`, plus the
  call-site transfers `KitMacroCert.samp_call` / `KitMacroCert.query_call`.
* **§4 `compilePureAuxRed` layer lemmas** `kitSOK_compilePureAuxRed_{init,handle,finish}`:
  generic in the bundle `M`, adapters `A` and source reduction `R`; reduce the lifted compiled
  phase to `SessOK` of the lifted adapter pieces and of the lifted compiled source phase.
* **§5 `KitSessTriple`**: the `init` / `handle` / `finish` `SessOK` triple (with `Reach` and an
  output predicate `OutP`) shaped exactly as the hypotheses of `DFSimPkg.of_sessOK` /
  `Fig8SimPkg.of_sessOK`; `kitSessTriple_guardRed` splits a `guardRed` into its real /
  `dummyRed` branches.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec fig8SmCodecDF)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux dummyRed guardRed
  guardRed_pos mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (dynX_sessDynKit_le_poly sessCompFuelPoly
  sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpB)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)

namespace Computational.Proofs.WordRAM.Session.SessKitSOK

/-! ## 0. Environment helpers -/

section EnvHelpers

variable {S : Sig}

/-- Top two entries of an environment. -/
@[expose] def envTake2 {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) : Env [a, b] :=
  .cons (envHd ρ) (.cons (envHd (envTl ρ)) .nil)

/-- Top three entries of an environment. -/
@[expose] def envTake3 {a b d : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: d :: Γ)) :
    Env [a, b, d] :=
  .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) .nil))

theorem env_cons_hd_tl {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    Env.cons (envHd ρ) (envTl ρ) = ρ := by
  cases ρ; rfl

theorem envFitsW_envTake2 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) (h : EnvFitsW w enc ρ) :
    EnvFitsW w enc (envTake2 ρ) := by
  rcases ρ with _ | ⟨x, _ | ⟨y, ρ⟩⟩
  exact ⟨h.1, h.2.1, trivial⟩

theorem envFitsW_envTake3 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b d : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: d :: Γ)) (h : EnvFitsW w enc ρ) :
    EnvFitsW w enc (envTake3 ρ) := by
  rcases ρ with _ | ⟨x, _ | ⟨y, _ | ⟨z, ρ⟩⟩⟩
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

end EnvHelpers

section BindStep

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `SessOK.bind` in "intermediate invariant" form: the continuation's precondition is a single
predicate `P₁` on the extended environment (`P₁ (y :: ρ)` is the post of `c`). -/
theorem SessOK.bindInv {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b : Ty S}
    {P : Env Γ → Prop} {P₁ : Env (a :: Γ) → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qb : Env Γ → b.denote → Prop} {B₁ B₂ : ℕ}
    (hc : SessOK w enc A W P c (fun ρ y => P₁ (.cons y ρ)) B₁)
    (hk : SessOK w enc A W P₁ k (fun ρ' y => Qb (envTl ρ') y) B₂) :
    SessOK w enc A W P (.bind c k) Qb (B₁ + B₂) :=
  SessOK.bind (Qb := Qb) hc
    (hk.conseq (fun ρ h => by
        obtain ⟨-, h2⟩ := h; beta_reduce at h2; rwa [env_cons_hd_tl] at h2)
      (fun _ _ _ h => h) le_rfl)

end BindStep

/-! ## 1. `dyn` for free on `sessDynKit` -/

section OfFitsPost

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

end OfFitsPost

/-! ## 2. Context-weakening transfers through `kitLiftC` -/

section WkTransfers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- `SessOK` through `Comp.wkTop2` (used by `compilePureAuxRed.init`). -/
theorem SessOK.kitLiftC_wkTop2 {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a, b] t}
    {P : Env [a, b] → Prop} {Q : Env [a, b] → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kitLiftC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (envTake2 ρ))
      (kitLiftC C K Dh encPt encT decT lam I hw0 (Comp.wkTop2 (Γ := Γ) c))
      (fun ρ y => Q (envTake2 ρ) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' =>
    ⟨envTake2 ρ', hp, envFitsW_envTake2 ρ' hρ', by
      rcases ρ' with _ | ⟨x, _ | ⟨y, ρ⟩⟩
      intro u v
      rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- `SessOK` through `Comp.wkTop3` (used by `compilePureAuxRed.handle` / `.finish`). -/
theorem SessOK.kitLiftC_wkTop3 {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b d t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a, b, d] t}
    {P : Env [a, b, d] → Prop} {Q : Env [a, b, d] → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kitLiftC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: d :: Γ) => P (envTake3 ρ))
      (kitLiftC C K Dh encPt encT decT lam I hw0 (Comp.wkTop3 (Γ := Γ) c))
      (fun ρ y => Q (envTake3 ρ) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' =>
    ⟨envTake3 ρ', hp, envFitsW_envTake3 ρ' hρ', by
      rcases ρ' with _ | ⟨x, _ | ⟨y, _ | ⟨z, ρ⟩⟩⟩
      intro u v
      rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- `SessOK` through `callMacroAux f auxT Γ₁` (macro call sites of `compilePureAuxComp`):
the macro sees `(arg, aux)` where `aux` is read from the tail of the mapped context. -/
theorem SessOK.kitLiftC_callMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ₁ : List (Ty S₁)) {a b : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kitLiftC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
        P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (kitLiftC C K Dh encPt encT decT lam I hw0 (callMacroAux f auxT Γ₁ c))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun u v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

end WkTransfers

/-! ## 3. Per-macro certificates for a `PureAuxBundle` into `atomicFig8Ops` -/

section MacroCert

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- **Per-macro certificate** for `M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops …)
I₁ (withAtomicSmp I) auxT`:
* `op`: each pure operator macro, at source-`Expr` level (`exprFitsW`, value post `OpPost`,
  `exprWork opW ≤ opB o`) on every `(x, aux)` satisfying `OpPre` (feeds `C7B`'s lifted
  `SessOK.L_ret` obligations);
* `samp` / `query`: each sampler / query macro as a lifted `SessOK` in context `[arg, aux]`. -/
structure KitMacroCert {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (K' : MlKem) (decT' : PublicKey → Option Pt) (hw0 : 0 < w)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K' Dh encPt encT decT' lam I)
      (sessReSampFn ℓ Pt W C K' Dh encPt encT decT' lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K' Dh encPt encT decT' lam)
      (reSampI (sessBaseIface ℓ Pt W C K' Dh encPt encT decT' lam I)
        (sessReSampFn ℓ Pt W C K' Dh encPt encT decT' lam I w hw0)))
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ)
    (OpPre : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop)
    (OpPost : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
      (mapTy M.fSort (O₁.cod o)).denote → Prop)
    (SPre : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop)
    (SPost : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
      (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop)
    (QPre : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop)
    (QPost : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop)
    (opB : O₁.Op → ℕ) (sB : I₁.smp.Samp → ℕ) (qB : I₁.Tag → ℕ) : Prop where
  op : ∀ o x a, OpPre o x a → ValFitsW w enc _ x → ValFitsW w enc auxT a →
    exprFitsW w enc (M.opMacro o) (.cons x (.cons a .nil)) ∧
    OpPost o x a ((M.opMacro o).eval (.cons x (.cons a .nil))) ∧
    exprWork opW (M.opMacro o) (.cons x (.cons a .nil)) ≤ opB o
  samp : ∀ s, SessOK w enc A Wd (fun ρ => SPre s (envHd ρ) (envHd (envTl ρ)))
    (kitLiftC C K' Dh encPt encT decT' lam I hw0 (M.sampMacro s))
    (fun ρ y => SPost s (envHd ρ) (envHd (envTl ρ)) y) (sB s)
  query : ∀ g, SessOK w enc A Wd (fun ρ => QPre g (envHd ρ) (envHd (envTl ρ)))
    (kitLiftC C K' Dh encPt encT decT' lam I hw0 (M.queryMacro g))
    (fun ρ y => QPost g (envHd ρ) (envHd (envTl ρ)) y) (qB g)

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT}
  {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ}
  {OpPre : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop}
  {OpPost : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
    (mapTy M.fSort (O₁.cod o)).denote → Prop}
  {SPre : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop}
  {SPost : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
    (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
  {QPre : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
  {QPost : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
    (mapTy M.fSort (I₁.cod g)).denote → Prop}
  {opB : O₁.Op → ℕ} {sB : I₁.smp.Samp → ℕ} {qB : I₁.Tag → ℕ}

/-- Sampler-macro call site `callMacroAux M.fSort auxT Γ₁ (M.sampMacro s)` of
`compilePureAuxComp M (.sample s e)`. -/
theorem KitMacroCert.samp_call
    (hM : KitMacroCert M K decT hw0 enc A Wd opW OpPre OpPost SPre SPost QPre QPost opB sB qB)
    (s : I₁.smp.Samp) (Γ₁ : List (Ty S₁)) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.smp.sDom s) :: mapCtx M.fSort auxT Γ₁) =>
        SPre s (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)))
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (callMacroAux M.fSort auxT Γ₁ (M.sampMacro s)))
      (fun ρ y => SPost s (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)) y) (sB s) :=
  SessOK.kitLiftC_callMacroAux M.fSort auxT Γ₁ (hM.samp s)

/-- Query-macro call site `callMacroAux M.fSort auxT Γ₁ (M.queryMacro g)` of
`compilePureAuxComp M (.query g e)`. -/
theorem KitMacroCert.query_call
    (hM : KitMacroCert M K decT hw0 enc A Wd opW OpPre OpPost SPre SPost QPre QPost opB sB qB)
    (g : I₁.Tag) (Γ₁ : List (Ty S₁)) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.dom g) :: mapCtx M.fSort auxT Γ₁) =>
        QPre g (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)))
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (callMacroAux M.fSort auxT Γ₁ (M.queryMacro g)))
      (fun ρ y => QPost g (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)) y) (qB g) :=
  SessOK.kitLiftC_callMacroAux M.fSort auxT Γ₁ (hM.query g)

end MacroCert

/-! ## 4. `compilePureAuxRed` layer lemmas -/

section CompilePureAuxRedLayer

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
  {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}

/-- **`handle` layer lemma** for `compilePureAuxRed M Ad R`: the lifted compiled `handle` is the
bind-chain `snd ⟶ adaptQ ⟶ fst ⟶ wkTop3 (compilePureAuxComp M R.handle) ⟶ adaptR-pair`;
`SessOK` of the whole from `SessOK` of the four lifted adapter pieces (with user-chosen
intermediate invariants `P₁ P₂ P₃`) and of the lifted compiled source `handle` (`hcore`). -/
theorem kitSOK_compilePureAuxRed_handle
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (Ad : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {Pin : Env [(compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {Qout : Env [(compilePureAuxRed M Ad R).σ, C₂.Q] →
      (Ty.prod C₂.R (compilePureAuxRed M Ad R).σ).denote → Prop}
    {P₁ : Env [auxT, (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {P₂ : Env [mapTy M.fSort C₁.Q, auxT, (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {P₃ : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT,
      (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {Pc : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT] → Prop}
    {Qc : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT] →
      (mapTy M.fSort (Ty.prod C₁.R R.σ)).denote → Prop}
    {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.snd (.var .zero)))
      (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 Ad.adaptQ)))
      (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.fst (.var (.succ (.succ .zero)))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M R.handle)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake3 ρ))
    (h₄ : SessOK w enc A Wd
      (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake3 (envTl ρ)) (envHd ρ))
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.pair (.letE (.fst (.var .zero)) (callAdaptR Ad.adaptR))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxRed M Ad R).handle)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) := by
  have hc4 := SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
    ((SessOK.kitLiftC_wkTop3 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄
  exact SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃ hc4))

/-- **`init` layer lemma** for `compilePureAuxRed M Ad R`
(`splitIn ⟶ snd ⟶ fst ⟶ wkTop2 (compilePureAuxComp M R.init) ⟶ adaptAIn-pair`). -/
theorem kitSOK_compilePureAuxRed_init
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (Ad : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {Pin : Env [rIn₂] → Prop}
    {Qout : Env [rIn₂] → (Ty.prod aIn₂ (compilePureAuxRed M Ad R).σ).denote → Prop}
    {P₁ : Env [Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {P₂ : Env [auxT, Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {P₃ : Env [mapTy M.fSort rIn₁, auxT, Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {Pc : Env [mapTy M.fSort rIn₁, auxT] → Prop}
    {Qc : Env [mapTy M.fSort rIn₁, auxT] → (mapTy M.fSort (Ty.prod aIn₁ R.σ)).denote → Prop}
    {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin (kitLiftE C K Dh encPt encT decT lam I hw0 Ad.splitIn)
      (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.snd (.var .zero)))
      (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.fst (.var (.succ .zero))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M R.init)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake2 ρ))
    (h₄ : SessOK w enc A Wd
      (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake2 (envTl ρ)) (envHd ρ))
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 Ad.adaptAIn))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxRed M Ad R).init)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) := by
  have hc4 := SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
    ((SessOK.kitLiftC_wkTop2 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄
  exact SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃ hc4))

/-- **`finish` layer lemma** for `compilePureAuxRed M Ad R`
(`snd ⟶ adaptAOut ⟶ fst ⟶ wkTop3 (compilePureAuxComp M R.finish) ⟶ adaptOut`). -/
theorem kitSOK_compilePureAuxRed_finish
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (Ad : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {Pin : Env [(compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {Qout : Env [(compilePureAuxRed M Ad R).σ, aOut₂] → out₂.denote → Prop}
    {P₁ : Env [auxT, (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {P₂ : Env [mapTy M.fSort aOut₁, auxT, (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {P₃ : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT,
      (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {Pc : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT] → Prop}
    {Qc : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT] →
      (mapTy M.fSort out₁).denote → Prop}
    {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.snd (.var .zero)))
      (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 Ad.adaptAOut)))
      (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.fst (.var (.succ (.succ .zero)))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M R.finish)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake3 ρ))
    (h₄ : SessOK w enc A Wd
      (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake3 (envTl ρ)) (envHd ρ))
      (kitLiftE C K Dh encPt encT decT lam I hw0 (.letE (.var .zero) (Expr.wkTop1 Ad.adaptOut)))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin
      (kitLiftC C K Dh encPt encT decT lam I hw0 (compilePureAuxRed M Ad R).finish)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) := by
  have hc4 := SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
    ((SessOK.kitLiftC_wkTop3 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄
  exact SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃ hc4))

end CompilePureAuxRedLayer

/-! ## 5. `KitSessTriple`: the `SessOK` triple consumed by `DFSimPkg.of_sessOK` /
`Fig8SimPkg.of_sessOK` -/

section Triple

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- **`SessOK` triple** for an `atomicFig8Ops` reduction `R₀` (game `G`, codec `Cd`), on the
canonical kit `sessDynKit hw64 hw192 RAMMacros.none hfin qc`, shaped exactly like the
`Reach` / `hReachVal` / `hInit` / `hHandle` / `hFin` arguments of `DFSimPkg.of_sessOK`
(`OutP t r` is the per-query output predicate, e.g.
`Fig8DFRMatch t r ∧ Fig8DFROutBound w n q r`). -/
structure KitSessTriple (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd
      .unit .unit .bool .bool)
    (Reach : ℕ → R₀.σ.denote → Prop) (Q_in : κ → Prop) (OutP : κ → Cd.R.denote → Prop)
    (qFuel xI xS xF : ℕ) : Prop where
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  init : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
    (fun _ => True)
    (kitLiftC C K Dh encPt encT decT lam I (by omega) R₀.init)
    (fun _ v => Reach qFuel v.2) xI
  handle : ∀ k < qFuel, ∀ t, Q_in t →
    SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = Cd.qenc t)
      (kitLiftC C K Dh encPt encT decT lam I (by omega) R₀.handle)
      (fun _ v => Reach k v.2 ∧ OutP t v.1) xS
  fin : ∀ k ≤ qFuel,
    SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun ρ => Reach k (envHd ρ))
      (kitLiftC C K Dh encPt encT decT lam I (by omega) R₀.finish)
      (fun _ _ => True) xF

/-- Monotonicity of the phase budgets. -/
theorem KitSessTriple.mono {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd
      .unit .unit .bool .bool}
    {Reach : ℕ → R₀.σ.denote → Prop} {Q_in : κ → Prop} {OutP OutP' : κ → Cd.R.denote → Prop}
    {qFuel xI xS xF xI' xS' xF' : ℕ}
    (T : KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in OutP qFuel xI xS xF)
    (hOut : ∀ t r, Q_in t → OutP t r → OutP' t r)
    (hI : xI ≤ xI') (hS : xS ≤ xS') (hF : xF ≤ xF') :
    KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in OutP' qFuel xI' xS' xF' where
  reachVal := T.reachVal
  init := T.init.conseq (fun _ h => h) (fun _ _ _ h => h) hI
  handle k hk t ht := (T.handle k hk t ht).conseq (fun _ h => h)
    (fun _ _ _ h => ⟨h.1, hOut t _ ht h.2⟩) hS
  fin k hk := (T.fin k hk).conseq (fun _ h => h) (fun _ _ _ h => h) hF

/-- **`guardRed` split** for `KitSessTriple`: a triple for `guardRed P realR d₁ d₂ d₃` from a
triple for `realR` under `P` and one for the `dummyRed d₁ d₂ d₃` fallback under `¬ P` (the
`Reach` invariant is existential since the state type depends on the branch). -/
theorem kitSessTriple_guardRed {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (P : Prop) [Decidable P]
    (realR : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd
      .unit .unit .bool .bool)
    (d₁ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .unit)
    (d₂ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] Cd.R)
    (d₃ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .bool)
    {Q_in : κ → Prop} {OutP : κ → Cd.R.denote → Prop} {qFuel xI xS xF : ℕ}
    (hpos : P → ∃ Reach, KitSessTriple hw64 hw192 hfin qc realR Reach Q_in OutP qFuel xI xS xF)
    (hneg : ¬ P → ∃ Reach, KitSessTriple hw64 hw192 hfin qc
      (dummyRed (I := withAtomicSmp I) (C := Cd) (rIn := .unit) (aOut := .bool)
        d₁ d₂ d₃) Reach Q_in OutP qFuel xI xS xF) :
    ∃ Reach, KitSessTriple hw64 hw192 hfin qc (guardRed P realR d₁ d₂ d₃) Reach Q_in
      OutP qFuel xI xS xF := by
  by_cases h : P
  · rw [guardRed_pos h realR d₁ d₂ d₃]
    exact hpos h
  · have e : guardRed P realR d₁ d₂ d₃ =
        dummyRed (I := withAtomicSmp I) (C := Cd) (rIn := .unit) (aOut := .bool) d₁ d₂ d₃ := by
      simp [guardRed, h]
    rw [e]
    exact hneg h

/-- Lifted `handle` of the standard fallback on `fig8SmCodec` (`Fig8` SM games). -/
theorem kitDummyHandle_fig8Sm (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (dummyRed (I := withAtomicSmp I) (C := fig8SmCodec ℓ Pt) (rIn := .unit) (aOut := .bool)
          .unit (.inl .none) (.bool false)).handle)
      (fun _ v => v.1 = .inl none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

/-- Lifted `handle` of the standard fallback on `fig8SmCodecDF` (`Fig8` SM-DF games). -/
theorem kitDummyHandle_fig8SmDF (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (dummyRed (I := withAtomicSmp I) (C := fig8SmCodecDF ℓ Pt) (rIn := .unit) (aOut := .bool)
          .unit (.inl .none) (.bool false)).handle)
      (fun _ v => v.1 = .inl none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

end Triple

end Computational.Proofs.WordRAM.Session.SessKitSOK
