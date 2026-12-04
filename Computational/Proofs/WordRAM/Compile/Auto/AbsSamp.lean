/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Comp.inlR`/`RestQ` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`Comp.inlR` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQueryRest
-- proof-setup: allow-public-import (`AbsVal`/`BaseAbs` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
-- proof-setup: allow-public-import (`IfAbsHooks` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
-- proof-setup: allow-public-import (`NoSamples` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
-- proof-setup: allow-public-import (`SampCode`/`SampCodeOK` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC
-- proof-setup: allow-public-import (`reSampC`/`reSampI`/`SampFn` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`SampCodeOKHT` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
-- proof-setup: allow-public-import (`UnifBaseRand` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.CodeSizeComp

/-!
# Abstract Sampling & Randomness Bounds (`Compile/Auto/AbsSamp`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature `S`,
operator table `O`, interface `I`, and base-sort abstract domain `B : BaseAbs S enc`.

Provides the first generic v2 analyzer capability:
1. **`SampAbsSpec I B` & `SampAbsSpec.Sound`** (§1): tracks abstract output bounds (`smpVal`),
   per-sample work caps (`smpWork`), per-sample coin/randomness draw caps (`smpCoins`), and
   optional preconditions (`smpCond`), together with one-line bridging into
   `IfAbsHooks.SmpSound` (`toIfAbsHooks`, `toSmpSound`) and empty-sampler specialization
   (`SampAbsSpec.ofEmpty`).
2. **Compositional Randomness/Coin Counter (`compCoins`)** (§2): structural upper bound on total
   randomness draws across all 13 `Comp` constructors (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`,
   `sample`, `query`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`), linked directly
   to `Comp.queries (fun _ => 0) wS`, plus exact invariance across `reSampC`, `compRename`, and
   `Comp.inlR`.
3. **Unified Sampler-Code Certificate (`SampCodeBundle`)** (§3): packages `SampCode`,
   `SampCodeOK` / `SampCodeOKHT`, `SampW` / `SampL` / `SampR` static code-size caps, and
   `SampAbsSpec.Sound` for `unifSampCode` / `unifSampCodeR` / `reSampI` sampler tables.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AbsSamp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI queries_reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (IfAbsHooks)

/-! ## §1. Abstract Sampler Domain (`SampAbsSpec`) & Bridge to `IfAbsHooks` -/

section SampSpec

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Abstract sampler specification: output abstract value, work bound, coin/randomness draw bound,
and optional input precondition per sampler tag `s : I.smp.Samp`. -/
structure SampAbsSpec (I : Iface S T) (B : BaseAbs S enc) where
  smpVal : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → AbsVal B (I.smp.sTy s)
  smpWork : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Nat
  smpCoins : (s : I.smp.Samp) → Nat := fun _ => 1
  smpCond : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Prop := fun _ _ => True

/-- Soundness of an abstract sampler specification at word width `w`, sampler work `smpW`, and
per-tag randomness weight `coinW`. -/
@[expose] def SampAbsSpec.Sound (w : Nat)
    (smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (coinW : I.smp.Samp → Nat) (sp : SampAbsSpec I B) : Prop :=
  (∀ s, coinW s ≤ sp.smpCoins s) ∧
  ∀ (s : I.smp.Samp) (a : AbsVal B (I.smp.sDom s)) (x : (I.smp.sDom s).denote),
    ValFitsW w enc (I.smp.sDom s) x →
    AbsVal.Sat B w (I.smp.sDom s) a x →
    sp.smpCond s a →
    (∀ y ∈ support (I.smp.samp s x), AbsVal.Sat B w (I.smp.sTy s) (sp.smpVal s a) y) ∧
    smpW s x ≤ sp.smpWork s a ∧
    AbsVal.Caps B w (I.smp.sTy s) (sp.smpVal s a)

/-- Vacuous sampler specification when `I.smp.Samp` is empty. -/
@[expose] def SampAbsSpec.ofEmpty (I : Iface S T) (B : BaseAbs S enc)
    [IsEmpty I.smp.Samp] : SampAbsSpec I B where
  smpVal s := isEmptyElim s
  smpWork s := isEmptyElim s
  smpCoins s := isEmptyElim s
  smpCond s := isEmptyElim s

theorem SampAbsSpec.sound_ofEmpty (w : Nat)
    (smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (coinW : I.smp.Samp → Nat) [IsEmpty I.smp.Samp] :
    (SampAbsSpec.ofEmpty I B).Sound w smpW coinW :=
  ⟨fun s => isEmptyElim s, fun s => isEmptyElim s⟩

/-- Combine a `SampAbsSpec` with query hooks into an `IfAbsHooks` for `Auto.Analyzer`. -/
@[expose] def SampAbsSpec.toIfAbsHooks (sp : SampAbsSpec I B)
    (ansVal : (g : I.Tag) → AbsVal B (I.dom g) → AbsVal B (I.cod g))
    (qWork : (g : I.Tag) → AbsVal B (I.dom g) → Nat)
    (qDomCond : (g : I.Tag) → AbsVal B (I.dom g) → Prop := fun _ _ => True) :
    IfAbsHooks I B where
  smpVal := sp.smpVal
  smpWork := sp.smpWork
  smpCond := sp.smpCond
  ansVal := ansVal
  qDomCond := qDomCond
  qWork := qWork

/-- Extract `IfAbsHooks.SmpSound` directly from `SampAbsSpec.Sound`. -/
theorem SampAbsSpec.toSmpSound {w : Nat}
    {smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat} {coinW : I.smp.Samp → Nat}
    {sp : SampAbsSpec I B}
    (ansVal : (g : I.Tag) → AbsVal B (I.dom g) → AbsVal B (I.cod g))
    (qWork : (g : I.Tag) → AbsVal B (I.dom g) → Nat)
    (qDomCond : (g : I.Tag) → AbsVal B (I.dom g) → Prop := fun _ _ => True)
    (h : sp.Sound w smpW coinW) :
    (sp.toIfAbsHooks ansVal qWork qDomCond).SmpSound w smpW := fun s a x hv hs hc => by
  obtain ⟨hsup, hw, _⟩ := h.2 s a x hv hs hc
  exact ⟨hsup, hw⟩

/-- Transport a `SampAbsSpec` across `reSampI I f` when `f s x` has the same abstract output
support bound as `sp.smpVal s a`. -/
@[expose] def SampAbsSpec.reSamp (sp : SampAbsSpec I B) (f : SampFn I) :
    SampAbsSpec (reSampI I f) B where
  smpVal := sp.smpVal
  smpWork := sp.smpWork
  smpCoins := sp.smpCoins
  smpCond := sp.smpCond

theorem SampAbsSpec.sound_reSamp {w : Nat} {f : SampFn I}
    {smpW : (s : (reSampI I f).smp.Samp) → ((reSampI I f).smp.sDom s).denote → Nat}
    {coinW : I.smp.Samp → Nat} {sp : SampAbsSpec I B}
    (hCoin : ∀ s, coinW s ≤ sp.smpCoins s)
    (hSup : ∀ (s : I.smp.Samp) (a : AbsVal B (I.smp.sDom s)) (x : (I.smp.sDom s).denote),
      ValFitsW w enc (I.smp.sDom s) x →
      AbsVal.Sat B w (I.smp.sDom s) a x →
      sp.smpCond s a →
      (∀ y ∈ support (f s x), AbsVal.Sat B w (I.smp.sTy s) (sp.smpVal s a) y) ∧
      smpW s x ≤ sp.smpWork s a ∧
      AbsVal.Caps B w (I.smp.sTy s) (sp.smpVal s a)) :
    (sp.reSamp f).Sound w smpW coinW :=
  ⟨hCoin, hSup⟩

/-- Pointwise soundness for constant-output samplers (e.g. fixed-width uniform bit/byte draws
where the abstract bound does not depend on the sampler argument `x`). -/
theorem SampAbsSpec.sound_const {w : Nat}
    {smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat} {coinW : I.smp.Samp → Nat}
    (valOf : (s : I.smp.Samp) → AbsVal B (I.smp.sTy s))
    (workOf : I.smp.Samp → Nat) (coinOf : I.smp.Samp → Nat)
    (hCoin : ∀ s, coinW s ≤ coinOf s)
    (hSup : ∀ s x y, y ∈ support (I.smp.samp s x) → AbsVal.Sat B w (I.smp.sTy s) (valOf s) y)
    (hWork : ∀ s x, smpW s x ≤ workOf s)
    (hCap : ∀ s, AbsVal.Caps B w (I.smp.sTy s) (valOf s)) :
    (⟨fun s _ => valOf s, fun s _ => workOf s, coinOf, fun _ _ => True⟩ :
      SampAbsSpec I B).Sound w smpW coinW :=
  ⟨hCoin, fun s _ x _ _ _ => ⟨fun y hy => hSup s x y hy, hWork s x, hCap s⟩⟩

end SampSpec

/-! ## §2. Compositional Randomness / Coin-Count Bounds Across All 13 `Comp` Constructors -/

section CoinBounds

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Worst-case randomness-draw bound on `c` weighted by `wS : I.smp.Samp → Nat`.
Definitionally equal to `c.queries (fun _ => 0) wS`, packaged with O(1) structural rules. -/
@[expose] def compCoins (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : Nat :=
  c.queries (fun _ => 0) wS

@[simp] theorem compCoins_ret (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : compCoins wS (.ret e : Comp O I Γ t) = 0 := rfl

@[simp] theorem compCoins_sample (wS : I.smp.Samp → Nat) {Γ : List (Ty S)}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    compCoins wS (.sample s e : Comp O I Γ (I.smp.sTy s)) = wS s := rfl

@[simp] theorem compCoins_query (wS : I.smp.Samp → Nat) {Γ : List (Ty S)}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) :
    compCoins wS (.query g e : Comp O I Γ (I.cod g)) = 0 := rfl

@[simp] theorem compCoins_bind (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a t : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) t) :
    compCoins wS (.bind c k) = compCoins wS c + compCoins wS k := rfl

@[simp] theorem compCoins_ite (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (b : Expr O Γ .bool) (c d : Comp O I Γ t) :
    compCoins wS (.ite b c d) = max (compCoins wS c) (compCoins wS d) := rfl

@[simp] theorem compCoins_caseOpt (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a t : Ty S}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ t) (s : Comp O I (a :: Γ) t) :
    compCoins wS (.caseOpt e n s) = max (compCoins wS n) (compCoins wS s) := rfl

@[simp] theorem compCoins_caseSum (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a b t : Ty S}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) :
    compCoins wS (.caseSum e l r) = max (compCoins wS l) (compCoins wS r) := rfl

@[simp] theorem compCoins_iter (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) :
    compCoins wS (.iter n e body) = n * compCoins wS body := rfl

@[simp] theorem compCoins_findM (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a : Ty S}
    (K : Nat) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool) :
    compCoins wS (.findM K l p) = K * compCoins wS p := rfl

@[simp] theorem compCoins_anyM (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a : Ty S}
    (K : Nat) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool) :
    compCoins wS (.anyM K l p) = K * compCoins wS p := rfl

@[simp] theorem compCoins_mapM (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a b : Ty S}
    (K : Nat) (l : Expr O Γ (.list a)) (f : Comp O I (a :: Γ) b) :
    compCoins wS (.mapM K l f) = K * compCoins wS f := rfl

@[simp] theorem compCoins_consumeFirstM (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a : Ty S}
    (K : Nat) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool) (mk : Expr O (a :: Γ) a) :
    compCoins wS (.consumeFirstM K l p mk) = K * compCoins wS p := rfl

@[simp] theorem compCoins_foldM (wS : I.smp.Samp → Nat) {Γ : List (Ty S)} {a u : Ty S}
    (K : Nat) (l : Expr O Γ (.list a)) (z : Expr O Γ u) (f : Comp O I (a :: u :: Γ) u) :
    compCoins wS (.foldM K l z f) = K * compCoins wS f := rfl

/-- Monotonicity of `compCoins` in the per-sampler coin weight `wS`. -/
theorem compCoins_mono {w₁ w₂ : I.smp.Samp → Nat} (h : ∀ s, w₁ s ≤ w₂ s) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compCoins w₁ c ≤ compCoins w₂ c
  | _, _, .ret _ | _, _, .query _ _ => Nat.le_refl 0
  | _, _, .sample s _ => h s
  | _, _, .bind c k => Nat.add_le_add (compCoins_mono h c) (compCoins_mono h k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      max_le_max (compCoins_mono h c) (compCoins_mono h d)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      Nat.mul_le_mul_left _ (compCoins_mono h b)

/-- `reSampC` preserves `compCoins` identically. -/
theorem compCoins_reSampC (wS : I.smp.Samp → Nat) (f : SampFn I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compCoins (I := reSampI I f) wS (reSampC f c) = compCoins wS c :=
  queries_reSampC (f := f) (fun _ => 0) wS c

/-- `Comp.inlR` preserves `compCoins` identically. -/
theorem compCoins_inlR (I₁ : Iface S T) (Rt : RestQ S T) (wS : I₁.smp.Samp → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₁ Γ t),
      compCoins (I := Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I₁ Rt)
        wS (Comp.inlR I₁ Rt c) = compCoins wS c
  | _, _, .ret _ | _, _, .query _ _ | _, _, .sample _ _ => rfl
  | _, _, .bind c k => by
      dsimp only [Comp.inlR, compCoins, Comp.queries]
      exact congrArg₂ (· + ·) (compCoins_inlR I₁ Rt wS c) (compCoins_inlR I₁ Rt wS k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [Comp.inlR, compCoins, Comp.queries]
      exact congrArg₂ max (compCoins_inlR I₁ Rt wS c) (compCoins_inlR I₁ Rt wS d)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [Comp.inlR, compCoins, Comp.queries]
      exact congrArg (_ * ·) (compCoins_inlR I₁ Rt wS b)

/-- Sample-free computations draw zero coins. -/
theorem compCoins_eq_zero_of_noSamples (wS : I.smp.Samp → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.NoSamples c →
      compCoins wS c = 0
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample _ _, h => nomatch h
  | _, _, .bind c k, h => by
      rw [compCoins_bind, compCoins_eq_zero_of_noSamples wS c h.1,
        compCoins_eq_zero_of_noSamples wS k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [compCoins_ite, compCoins_caseOpt, compCoins_caseSum,
        compCoins_eq_zero_of_noSamples wS c h.1, compCoins_eq_zero_of_noSamples wS d h.2,
        Nat.max_self]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      simp only [compCoins_iter, compCoins_findM, compCoins_anyM, compCoins_mapM,
        compCoins_consumeFirstM, compCoins_foldM, compCoins_eq_zero_of_noSamples wS b h,
        Nat.mul_zero]

end CoinBounds

/-! ## §3. Bundled Sampler-Code & Halt-Aware Touched Certificates (`SampCodeBundle`) -/

section SampCodeCert

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Bundled sampler compiler certificate combining runtime code (`sc`), halt-aware touched
correctness (`okHT`), static code-size/register bounds (`lCap`, `rCap`), and abstract value +
coin-count soundness (`absSpec`, `absSound`). -/
structure SampCodeBundle
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (B : BaseAbs S enc) (A : AnsPred I) (B_ok lCap rCap : Nat)
    (coinW : I.smp.Samp → Nat) where
  sc : SampCode I
  okHT : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B_ok sc
  lLe : ∀ s, sc.lS s ≤ lCap
  rLe : ∀ s, sc.rS s ≤ rCap
  spec : SampAbsSpec I B
  sound : spec.Sound w sc.XS coinW

/-- Extract plain `SampCodeOK` from a `SampCodeBundle`. -/
theorem SampCodeBundle.toSampCodeOK
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A : AnsPred I} {B_ok lCap rCap : Nat}
    {coinW : I.smp.Samp → Nat}
    (sb : SampCodeBundle (O := O) P w M enc B A B_ok lCap rCap coinW) :
    SampCodeOK (O := O) w M enc A B_ok sb.sc :=
  fun s => (sb.okHT s).toPrimOKC

/-- Extract `IfAbsHooks.SmpSound` for `Auto.Analyzer` directly from a `SampCodeBundle`. -/
theorem SampCodeBundle.toSmpSound
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A : AnsPred I} {B_ok lCap rCap : Nat}
    {coinW : I.smp.Samp → Nat}
    (sb : SampCodeBundle (O := O) P w M enc B A B_ok lCap rCap coinW)
    (ansVal : (g : I.Tag) → AbsVal B (I.dom g) → AbsVal B (I.cod g))
    (qWork : (g : I.Tag) → AbsVal B (I.dom g) → Nat)
    (qDomCond : (g : I.Tag) → AbsVal B (I.dom g) → Prop := fun _ _ => True) :
    (sb.spec.toIfAbsHooks ansVal qWork qDomCond).SmpSound w sb.sc.XS :=
  sb.spec.toSmpSound ansVal qWork qDomCond sb.sound

end SampCodeCert

end Computational.Proofs.WordRAM.Compile.Auto.AbsSamp
