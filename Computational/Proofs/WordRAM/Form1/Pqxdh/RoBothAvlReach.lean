/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`roAvlTy`, `roRootAvlTy`, `roBothAvlTy`, `syncRoBothC`, `ro*ShadowArmC` in statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
-- proof-setup: allow-public-import (`mapQueryComp` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
-- proof-setup: allow-public-import (`compQFit`, `run_simulateQ_ansGuard_inl` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`SampFn`, `reSampI`, `reSampC` in statements)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`EvalDistEq` `=ᵈ` in `gsupp_reSampC_eq_of_deq`)
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableBalance
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

/-!
# Shared `roBothAvlTy` Reachability, Constant-Blob Bounds, and `reSampC`/`mapQueryComp` Transport (`RoBothAvlReach`, `SR-07a`)

Untrusted, proofs only (`Computational/Proofs/`). Shared foundation for `Auth` clusters `C2`
(`sig`, `gdh`), `C3a` (`ck`, `mk`, `int`), and `C3b` (`shcr`, `cpa`):

1. **Universal `gsupp`, `compFitsW`, and `compQFit` transport across `reSampC` and `mapQueryComp`:**
   * `gsupp_reSampC_eq` / `gsupp_reSampC_eq_of_deq`, `compFitsW_reSampC_iff`, and
     `compQFit_reSampC_iff` transfer guarded wire support, word-fit obligations, and query-domain
     shortness across sampler re-implementation (`reSampI I f`) whenever `f` preserves sampler
     supports (automatic from `f s x =ᵈ I.smp.samp s x`).
   * `gsupp_mapQueryComp_subset`, `compFitsW_mapQueryComp`, and `compQFit_mapQueryComp` transfer
     the same predicates across query canonicalization (`CanonComp.mapQueryComp`), plus one-line
     discharge `compQFit_of_queriesNone` / `mapQueryComp_of_queriesNone` for query-free computations.
2. **Unconditional `QueriesIn (fun _ => False)` and `compQFit` for all `SplitRo` / `AuthCoreK`
   AVL table operations** (`avlSearchB192C`, `avlSearchPair32C`, `avlInsertAtPathC`,
   `roShadowStepC`, `roRootShadowStepC`, `ro{,Root}{Base,Fixed}ShadowArmC`, `syncRoHead*`,
   `syncRoBothC`, `sync{Base,Fixed}ShadowRespC`).
3. **Balancing-free structural & constant-blob invariant `RoBothAvlInv L_key m hBnd` on `roBothAvlTy`:**
   * Bounds `root ≤ m`, `count ≤ m`, every `shapeTbl i` entry by `(m, m, hBnd)`, every key length
     by a step-count-independent bound `L_key` (e.g. `max 192 n` for `n`-bit adversary `roQuery` /
     `roRootQuery` inputs), and **every** value entry by exact 32-byte protocol bounds
     (`DrKeyBytes32` on `roAvlTy`, `Pair32Bytes32` on `roRootAvlTy`).
   * Yields **constant-in-`k`** `Ty.BaseFits (max 1 ((L_key + 31) / 32))` (avoiding `2 ^ 64`
     overflow at `w = 64, b.q_on = 0`), `Ty.Fits`, and `ValFitsW w sEnc roBothAvlTy`, while
     guaranteeing `DrKeyBytes32` (`spqrKey.length ≤ 32` for `AuthDomShort`) on every `roAvlTy` hit.
   * Preserved across `emptyRoBothAvlE` (`L_key = 0, m = 0, hBnd = 0`), `avlSearch*`,
     `avlInsertAtPathC`, `ro{,Root}ShadowStepC`, and `syncRoBothC`, with explicit satisfiability
     witnesses at **`w = 64`** and **`w = 192, n = 2 ^ 130`**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PB Sig Ty Var bits drKeyT findML
  anyML mapML consumeFirstML foldML iterM pqAtomicOps pqAtomicSig)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface mapSamp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlCountE avlEmptyE avlHeightCap avlInsertAtPathC avlKvE avlLoopAccTy avlMkE avlPathItemTy
   avlRebalanceStepE avlRootE avlSearchB192C avlSearchPair32C avlSearchResTy avlShapeE avlShapeTy
   avlTy dfltB192E dfltDrKeyE dfltPair32E dfltPbytesPair32E mkShapeNodeE orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableBalance
  (avlBalanceNodePure avlRebalanceStepE_eval avlRebalanceStepPure eval_ite eval_letE joinHeightPure
   joinHeightPure_eq tsetPure)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authBaseAtomicTy authBaseShadowStTy authFixedAtomicTy authFixedShadowStTy authRespAtomicTy
   baseRoCacheE baseRootRoCacheE emptyRoAvlE emptyRoBothAvlE emptyRoRootAvlE fixedHasWonE
   fixedRoCacheE fixedRootRoCacheE listHeadOptE listHeadOptE_eval roAvlTy roBaseShadowArmC
   roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy roRootBaseShadowArmC
   roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncBaseShadowRespC
   syncFixedShadowRespC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_foldML_fits
  gsupp_iterM_fits mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)

/-! ## 1. `gsupp`, `compFitsW`, and `compQFit` Transport Across `reSampC` and `mapQueryComp` -/

section GsuppOne

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem mem_gsupp_pure_iff (A : AnsPred I) {α : Type} {a y : α} :
    y ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) ↔ y = a := by
  constructor
  · exact mem_gsupp_pure
  · rintro rfl
    simp [gsupp]

theorem mem_gsupp_bind_iff (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= g) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (g x) := by
  constructor
  · exact mem_gsupp_bind
  · rintro ⟨x, hx, hy⟩
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
      mem_support_bind_iff] at hx hy ⊢
    exact ⟨some x, hx, hy⟩

theorem gsupp_coins_eq (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rw [simulateQ_pure]
    exact (mem_gsupp_pure_iff A).mpr rfl
  | query_bind t mx ih =>
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨u, _, hy'⟩ := hy
    rw [simulateQ_query_bind]
    simp only [gsupp, Set.mem_ofPred_eq, wireCoins]
    change some y ∈ support (simulateQ (ansGuard I A)
      (liftM ((unifSpec + wireSpec I).query (.inl t)) >>=
        fun v => simulateQ (wireCoins I) (mx v))).run
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
    exact ⟨u, by simp only [support_liftM]; exact ⟨u, rfl⟩, ih u hy'⟩

end GsuppOne

section GsuppTwo

variable {S : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
  {I₁ : Iface S T₁} {I₂ : Iface S T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)

private theorem gsupp_pure_sub {α : Type} (a : α) :
    gsupp I₁ A₁ (pure a : OracleComp (unifSpec + wireSpec I₁) α) ⊆
      gsupp I₂ A₂ (pure a : OracleComp (unifSpec + wireSpec I₂) α) := by
  intro y hy
  have h := (mem_gsupp_pure_iff A₁).mp hy
  exact (mem_gsupp_pure_iff A₂).mpr h

theorem gsupp_bind_congr_sub {α β : Type}
    {oa₁ : OracleComp (unifSpec + wireSpec I₁) α}
    {oa₂ : OracleComp (unifSpec + wireSpec I₂) α}
    {g₁ : α → OracleComp (unifSpec + wireSpec I₁) β}
    {g₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
    (hoa : gsupp I₁ A₁ oa₁ ⊆ gsupp I₂ A₂ oa₂)
    (hg : ∀ x ∈ gsupp I₁ A₁ oa₁, gsupp I₁ A₁ (g₁ x) ⊆ gsupp I₂ A₂ (g₂ x)) :
    gsupp I₁ A₁ (oa₁ >>= g₁) ⊆ gsupp I₂ A₂ (oa₂ >>= g₂) := by
  intro y hy
  obtain ⟨x, hx, hy'⟩ := (mem_gsupp_bind_iff A₁ oa₁ g₁ y).mp hy
  exact (mem_gsupp_bind_iff A₂ oa₂ g₂ y).mpr ⟨x, hoa hx, hg x hx hy'⟩

private theorem gsupp_iterM_sub {α : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) α}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hf : ∀ a, gsupp I₁ A₁ (f₁ a) ⊆ gsupp I₂ A₂ (f₂ a)) :
    ∀ (n : ℕ) (a : α), gsupp I₁ A₁ (iterM f₁ n a) ⊆ gsupp I₂ A₂ (iterM f₂ n a)
  | 0, a => by simp only [iterM]; exact gsupp_pure_sub A₁ A₂ a
  | n + 1, a => by
    simp only [iterM]
    exact gsupp_bind_congr_sub A₁ A₂ (hf a) fun x _ => gsupp_iterM_sub hf n x

private theorem gsupp_findML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (findML p₁ xs) ⊆ gsupp I₂ A₂ (findML p₂ xs)
  | [] => by simp only [findML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [findML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_findML_sub hp xs
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_anyML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (anyML p₁ xs) ⊆ gsupp I₂ A₂ (anyML p₂ xs)
  | [] => by simp only [anyML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [anyML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_anyML_sub hp xs
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_mapML_sub {α β : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x, gsupp I₁ A₁ (f₁ x) ⊆ gsupp I₂ A₂ (f₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (mapML f₁ xs) ⊆ gsupp I₂ A₂ (mapML f₂ xs)
  | [] => by simp only [mapML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [mapML]
    exact gsupp_bind_congr_sub A₁ A₂ (hf x) fun _ _ =>
      gsupp_bind_congr_sub A₁ A₂ (gsupp_mapML_sub hf xs) fun _ _ => gsupp_pure_sub A₁ A₂ _

private theorem gsupp_consumeFirstML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (mk : α → α)
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α),
      gsupp I₁ A₁ (consumeFirstML p₁ mk xs) ⊆ gsupp I₂ A₂ (consumeFirstML p₂ mk xs)
  | [] => by simp only [consumeFirstML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [consumeFirstML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_bind_congr_sub A₁ A₂ (gsupp_consumeFirstML_sub mk hp xs) fun _ _ =>
        gsupp_pure_sub A₁ A₂ _
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_foldML_sub {α β : Type}
    {f₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x acc, gsupp I₁ A₁ (f₁ x acc) ⊆ gsupp I₂ A₂ (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I₁ A₁ (foldML f₁ b xs) ⊆ gsupp I₂ A₂ (foldML f₂ b xs)
  | [], _ => by simp only [foldML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs, b => by
    simp only [foldML]
    exact gsupp_bind_congr_sub A₁ A₂ (hf x b) fun b' _ => gsupp_foldML_sub hf xs b'

end GsuppTwo

section ReSampTransport

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **`gsupp` invariance across `reSampC`** whenever `f` has the same sampler supports as `I`. -/
theorem gsupp_reSampC_eq (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x)) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) = gsupp I A (wireEval cm ρ) := by
  have hSub :
      ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
        gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) ⊆ gsupp I A (wireEval cm ρ) ∧
          gsupp I A (wireEval cm ρ) ⊆ gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) := by
    intro Γ t cm
    induction cm with
    | ret _ | query _ _ =>
      intro ρ; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | sample s e =>
      intro ρ
      let A_re : AnsPred (reSampI I f) := A
      show gsupp (reSampI I f) A_re (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ))) ⊆
          gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))) ∧
        gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))) ⊆
          gsupp (reSampI I f) A_re (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ)))
      rw [gsupp_coins_eq A_re, gsupp_coins_eq A, hf s (e.eval ρ)]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | bind c k ihc ihk =>
      intro ρ
      exact ⟨gsupp_bind_congr_sub (I₁ := reSampI I f) (I₂ := I) A A (ihc ρ).1
          (fun x _ => (ihk (.cons x ρ)).1),
        gsupp_bind_congr_sub (I₁ := I) (I₂ := reSampI I f) A A (ihc ρ).2
          (fun x _ => (ihk (.cons x ρ)).2)⟩
    | ite b c d ihc ihd =>
      intro ρ; dsimp only [reSampC, wireEval]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
    | caseOpt e n s ihn ihs =>
      intro ρ; dsimp only [reSampC, wireEval]
      cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
    | caseSum e l r ihl ihr =>
      intro ρ; dsimp only [reSampC, wireEval]
      cases e.eval ρ <;> [exact ihl _; exact ihr _]
    | iter n e body ihb =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => (ihb (.cons a ρ)).1) n (e.eval ρ),
        gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => (ihb (.cons a ρ)).2) n (e.eval ρ)⟩
    | findM K l p ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_findML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_findML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihp (.cons x ρ)).2) _⟩
    | anyM K l p ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_anyML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_anyML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihp (.cons x ρ)).2) _⟩
    | mapM K l g ihg =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_mapML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihg (.cons x ρ)).1) _,
        gsupp_mapML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihg (.cons x ρ)).2) _⟩
    | consumeFirstM K l p mk ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_consumeFirstML_sub (I₁ := reSampI I f) (I₂ := I) A A _
          (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_consumeFirstML_sub (I₁ := I) (I₂ := reSampI I f) A A _
          (fun x => (ihp (.cons x ρ)).2) _⟩
    | foldM K l z g ihg =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x acc => (ihg (.cons x (.cons acc ρ))).1) _ _,
        gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x acc => (ihg (.cons x (.cons acc ρ))).2) _ _⟩
  intro Γ t cm ρ
  exact Set.Subset.antisymm (hSub cm ρ).1 (hSub cm ρ).2

/-- **`gsupp` invariance across `reSampC`** from distributional equality `f s x =ᵈ I.smp.samp s x`. -/
theorem gsupp_reSampC_eq_of_deq (f : SampFn I)
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) :
    gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) = gsupp I A (wireEval cm ρ) :=
  gsupp_reSampC_eq f (fun s x => support_eq_of_evalDistEq (hf s x)) A cm ρ

/-- **`compFitsW` equivalence across `reSampC`** whenever `f` preserves sampler supports. -/
theorem compFitsW_reSampC_iff (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc A (reSampC f cm) ρ ↔
        compFitsW (I := I) w enc A cm ρ
  | _, _, .ret _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .sample s e, ρ => by
    dsimp only [reSampC, compFitsW, reSampI]
    rw [hf s (e.eval ρ)]
  | _, _, .bind c k, ρ => by
    dsimp only [reSampC, compFitsW]
    rw [compFitsW_reSampC_iff f hf w enc A c ρ, gsupp_reSampC_eq f hf A c ρ]
    exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    dsimp only [reSampC, compFitsW]
    split_ifs <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A c ρ;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A d ρ]
  | _, _, .caseOpt e n s, ρ => by
    dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A n ρ;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A s _]
  | _, _, .caseSum e l r, ρ => by
    dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A l _;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A r _]
  | _, _, .iter n e body, ρ => by
    dsimp only [reSampC, compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => ?_
    have hIter :
        gsupp (reSampI I f) A
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      apply Set.Subset.antisymm
      · exact gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
      · exact gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
    rw [hIter]
    exact forall_congr' fun a => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
    dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ =>
        compFitsW_reSampC_iff f hf w enc A p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
    dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ =>
        and_congr_left fun _ => compFitsW_reSampC_iff f hf w enc A p (.cons x ρ)
  | _, _, .foldM K l z g, ρ => by
    dsimp only [reSampC, compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => ?_
    have hFold :
        gsupp (reSampI I f) A
          (foldML (fun x' acc => wireEval (reSampC f g) (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x' acc => wireEval g (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      apply Set.Subset.antisymm
      · exact gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
      · exact gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
    rw [hFold]
    exact forall_congr' fun acc => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A g (.cons x (.cons acc ρ))

/-- **`compQFit` equivalence across `reSampC`** whenever `f` preserves sampler supports. -/
theorem compQFit_reSampC_iff (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit (I := reSampI I f) A Q (reSampC f cm) ρ ↔ compQFit (I := I) A Q cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .bind c k, ρ => by
    dsimp only [reSampC, compQFit]
    rw [compQFit_reSampC_iff f hf A Q c ρ, gsupp_reSampC_eq f hf A c ρ]
    exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    dsimp only [reSampC, compQFit]
    split_ifs <;> [
      exact compQFit_reSampC_iff f hf A Q c ρ;
      exact compQFit_reSampC_iff f hf A Q d ρ]
  | _, _, .caseOpt e n s, ρ => by
    dsimp only [reSampC, compQFit]
    cases e.eval ρ <;> [
      exact compQFit_reSampC_iff f hf A Q n ρ;
      exact compQFit_reSampC_iff f hf A Q s _]
  | _, _, .caseSum e l r, ρ => by
    dsimp only [reSampC, compQFit]
    cases e.eval ρ <;> [
      exact compQFit_reSampC_iff f hf A Q l _;
      exact compQFit_reSampC_iff f hf A Q r _]
  | _, _, .iter n e body, ρ => by
    dsimp only [reSampC, compQFit]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    have hIter :
        gsupp (reSampI I f) A
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      apply Set.Subset.antisymm
      · exact gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
      · exact gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
    rw [hIter]
    exact forall_congr' fun a => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => by
    dsimp only [reSampC, compQFit]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q p (.cons x ρ)
  | _, _, .foldM K l z g, ρ => by
    dsimp only [reSampC, compQFit]
    refine forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
      imp_congr_right fun _ => ?_
    have hFold :
        gsupp (reSampI I f) A
          (foldML (fun x' acc => wireEval (reSampC f g) (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x' acc => wireEval g (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      apply Set.Subset.antisymm
      · exact gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
      · exact gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
    rw [hFold]
    exact forall_congr' fun acc => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q g (.cons x (.cons acc ρ))

/-- Any query-free computation (`QueriesIn (fun _ => False)`) trivially satisfies `compQFit`. -/
theorem compQFit_of_queriesNone (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn (fun _ => False) cm → ∀ ρ : Env Γ, compQFit A Q cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => False.elim h
  | _, _, .bind c k, h, ρ =>
    ⟨compQFit_of_queriesNone A Q c h.1 ρ,
      fun x _ => compQFit_of_queriesNone A Q k h.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, h, ρ => by
    dsimp only [compQFit]
    split_ifs <;> [exact compQFit_of_queriesNone A Q c h.1 ρ;
      exact compQFit_of_queriesNone A Q d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesNone A Q n h.1 ρ;
      exact compQFit_of_queriesNone A Q s h.2 _]
  | _, _, .caseSum e l r, h, ρ => by
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesNone A Q l h.1 _;
      exact compQFit_of_queriesNone A Q r h.2 _]
  | _, _, .iter _ _ body, hb, ρ =>
    fun _ _ a _ => compQFit_of_queriesNone A Q body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ | _, _, .mapM _ _ p, hp, ρ
  | _, _, .consumeFirstM _ _ p _, hp, ρ =>
    fun x _ => compQFit_of_queriesNone A Q p hp (.cons x ρ)
  | _, _, .foldM _ _ _ g, hg, ρ =>
    fun _ _ x _ acc _ => compQFit_of_queriesNone A Q g hg (.cons x (.cons acc ρ))

end ReSampTransport

section MapQueryTransport

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-- **`gsupp` inclusion across `mapQueryComp`** when `fQ` shrinks or preserves `gsupp` on `R`. -/
theorem gsupp_mapQueryComp_subset
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {R : I.Tag → Prop} {A A' : AnsPred I}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), R g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
        gsupp I A (wireEval (fQ g e) ρ) ⊆ gsupp I A' (wireEval (.query g e) ρ)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t),
      QueriesIn R cm → ∀ ρ : Env Γ,
        gsupp I A (wireEval (mapQueryComp @fQ cm) ρ) ⊆ gsupp I A' (wireEval cm ρ)
  | _, _, .ret _, _, _ => Set.Subset.rfl
  | _, _, .sample s e, _, ρ => by
    dsimp only [mapQueryComp, wireEval]
    rw [gsupp_coins_eq A, gsupp_coins_eq A']
  | _, _, .query g e, hR, ρ => hfQ g hR e ρ
  | _, _, .bind c k, h, ρ =>
    gsupp_bind_congr_sub A A' (gsupp_mapQueryComp_subset fQ hfQ c h.1 ρ)
      (fun x _ => gsupp_mapQueryComp_subset fQ hfQ k h.2 (.cons x ρ))
  | _, _, .ite _ c d, h, ρ => by
    dsimp only [mapQueryComp, wireEval]
    split_ifs <;> [exact gsupp_mapQueryComp_subset fQ hfQ c h.1 ρ;
      exact gsupp_mapQueryComp_subset fQ hfQ d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
    dsimp only [mapQueryComp, wireEval]
    cases e.eval ρ <;> [exact gsupp_mapQueryComp_subset fQ hfQ n h.1 ρ;
      exact gsupp_mapQueryComp_subset fQ hfQ s h.2 _]
  | _, _, .caseSum e l r, h, ρ => by
    dsimp only [mapQueryComp, wireEval]
    cases e.eval ρ <;> [exact gsupp_mapQueryComp_subset fQ hfQ l h.1 _;
      exact gsupp_mapQueryComp_subset fQ hfQ r h.2 _]
  | _, _, .iter n e body, hb, ρ =>
    gsupp_iterM_sub A A' (fun a => gsupp_mapQueryComp_subset fQ hfQ body hb (.cons a ρ))
      n (e.eval ρ)
  | _, _, .findM _ _ p, hp, ρ =>
    gsupp_findML_sub A A' (fun x => gsupp_mapQueryComp_subset fQ hfQ p hp (.cons x ρ)) _
  | _, _, .anyM _ _ p, hp, ρ =>
    gsupp_anyML_sub A A' (fun x => gsupp_mapQueryComp_subset fQ hfQ p hp (.cons x ρ)) _
  | _, _, .mapM _ _ g, hg, ρ =>
    gsupp_mapML_sub A A' (fun x => gsupp_mapQueryComp_subset fQ hfQ g hg (.cons x ρ)) _
  | _, _, .consumeFirstM _ _ p _, hp, ρ =>
    gsupp_consumeFirstML_sub A A' _
      (fun x => gsupp_mapQueryComp_subset fQ hfQ p hp (.cons x ρ)) _
  | _, _, .foldM _ _ _ g, hg, ρ =>
    gsupp_foldML_sub A A'
      (fun x acc => gsupp_mapQueryComp_subset fQ hfQ g hg (.cons x (.cons acc ρ))) _ _

end MapQueryTransport

/-! ## 2. Query-Free Proofs (`QueriesIn (fun _ => False)`) for `SplitRo` & `AuthCoreK` AVL Ops -/

section AvlQueriesNone

theorem avlSearchB192C_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)) (keyE : Expr pqAtomicOps Γ (B 192)) :
    QueriesIn (fun _ => False) (avlSearchB192C (I := I) cap tblE keyE) := by
  simp [avlSearchB192C, QueriesIn]

theorem avlSearchPair32C_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32))) :
    QueriesIn (fun _ => False) (avlSearchPair32C (I := I) cap tblE keyE) := by
  simp [avlSearchPair32C, QueriesIn]

theorem avlInsertAtPathC_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    QueriesIn (fun _ => False) (avlInsertAtPathC (I := I) cap tblE pathE keyE valE) := by
  simp [avlInsertAtPathC, QueriesIn]

theorem mapSamp_queriesNone {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    QueriesIn (fun _ => False) (mapSamp Ai (Γ := Γ) s) := by
  cases s <;> simp [mapSamp, QueriesIn]

theorem roShadowStepC_queriesNone {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    QueriesIn (fun _ => False) (roShadowStepC Ai cap roListE tblE secE) := by
  simp [roShadowStepC, QueriesIn, avlSearchB192C_queriesNone, mapSamp_queriesNone,
    avlInsertAtPathC_queriesNone]

theorem roRootShadowStepC_queriesNone {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    QueriesIn (fun _ => False) (roRootShadowStepC Ai cap rootListE tblE inpE) := by
  simp [roRootShadowStepC, QueriesIn, avlSearchPair32C_queriesNone, mapSamp_queriesNone,
    avlInsertAtPathC_queriesNone]

theorem syncRoHeadB192C_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy) :
    QueriesIn (fun _ => False) (syncRoHeadB192C (I := I) cap roListE tblE) := by
  simp [syncRoHeadB192C, QueriesIn, avlSearchB192C_queriesNone, avlInsertAtPathC_queriesNone]

theorem syncRoHeadPair32C_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy) :
    QueriesIn (fun _ => False) (syncRoHeadPair32C (I := I) cap rootListE tblE) := by
  simp [syncRoHeadPair32C, QueriesIn, avlSearchPair32C_queriesNone, avlInsertAtPathC_queriesNone]

theorem syncRoBothC_queriesNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    QueriesIn (fun _ => False) (syncRoBothC (I := I) cap roListE rootListE roBothE) := by
  simp [syncRoBothC, QueriesIn, syncRoHeadB192C_queriesNone, syncRoHeadPair32C_queriesNone]

theorem syncRoBothC_compQFit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    compQFit A Q (syncRoBothC (I := I) cap roListE rootListE roBothE) ρ :=
  compQFit_of_queriesNone A Q _ (syncRoBothC_queriesNone cap roListE rootListE roBothE) ρ

end AvlQueriesNone

/-! ## 3. Balancing-Free Structural & Constant-Blob Invariant `RoBothAvlInv` -/

/-- Exact 32-byte component bound on a `drKeyT` triple `(rk, (ck, spqrKey))`. -/
@[expose] def DrKeyBytes32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Exact 32-byte component bound on a `(PB 32 × PB 32)` pair. -/
@[expose] def Pair32Bytes32 (p : List UInt8 × List UInt8) : Prop :=
  p.1.length ≤ 32 ∧ p.2.length ≤ 32

/-- Generic structural & leaf invariant on `avlTy K V` after `m` insertions with height bound
`hBnd`: `root ≤ m`, `count ≤ m`, every `kvTbl i` satisfies `PK` / `PV`, and every `shapeTbl i`
has child indices `≤ m` and height `≤ hBnd`. -/
@[expose] def AvlStructInv {K V : Ty pqAtomicSig}
    (PK : K.denote → Prop) (PV : V.denote → Prop)
    (m hBnd : ℕ) (t : (avlTy K V).denote) : Prop :=
  t.1 ≤ m ∧
  t.2.1 ≤ m ∧
  (∀ i : ℕ, PK (t.2.2.1 i).1 ∧ PV (t.2.2.1 i).2) ∧
  (∀ i : ℕ, (t.2.2.2 i).1 ≤ m ∧ (t.2.2.2 i).2.1 ≤ m ∧ (t.2.2.2 i).2.2 ≤ hBnd)

/-- Structural & constant-blob invariant on `roAvlTy` (`B 192 → drKeyT`) with step-independent key
byte-length cap `L_key` and exact 32-byte values `DrKeyBytes32`. -/
@[expose] def RoAvlInv (L_key m hBnd : ℕ) (t : roAvlTy.denote) : Prop :=
  AvlStructInv (fun (k : List (BitVec 8)) => k.length ≤ L_key) DrKeyBytes32 m hBnd t

/-- Structural & constant-blob invariant on `roRootAvlTy` (`(B 32 × B 32) → (PB 32 × PB 32)`) with
step-independent key byte-length cap `L_key` and exact 32-byte values `Pair32Bytes32`. -/
@[expose] def RoRootAvlInv (L_key m hBnd : ℕ) (t : roRootAvlTy.denote) : Prop :=
  AvlStructInv
    (fun (p : List (BitVec 8) × List (BitVec 8)) => p.1.length ≤ L_key ∧ p.2.length ≤ L_key)
    Pair32Bytes32 m hBnd t

/-- Combined structural & constant-blob invariant on `roBothAvlTy`. -/
@[expose] def RoBothAvlInv (L_key m hBnd : ℕ) (t : roBothAvlTy.denote) : Prop :=
  RoAvlInv L_key m hBnd t.1 ∧ RoRootAvlInv L_key m hBnd t.2

theorem AvlStructInv.mono {K V : Ty pqAtomicSig}
    {PK₁ PK₂ : K.denote → Prop} {PV : V.denote → Prop}
    (hPK : ∀ k, PK₁ k → PK₂ k)
    {m₁ m₂ h₁ h₂ : ℕ} (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {t : (avlTy K V).denote} (ht : AvlStructInv PK₁ PV m₁ h₁ t) :
    AvlStructInv PK₂ PV m₂ h₂ t :=
  ⟨le_trans ht.1 hm, le_trans ht.2.1 hm, fun i => ⟨hPK _ (ht.2.2.1 i).1, (ht.2.2.1 i).2⟩,
    fun i => ⟨le_trans (ht.2.2.2 i).1 hm, le_trans (ht.2.2.2 i).2.1 hm,
      le_trans (ht.2.2.2 i).2.2 hh⟩⟩

theorem RoAvlInv.mono {L₁ L₂ m₁ m₂ h₁ h₂ : ℕ} (hL : L₁ ≤ L₂) (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {t : roAvlTy.denote} (ht : RoAvlInv L₁ m₁ h₁ t) : RoAvlInv L₂ m₂ h₂ t :=
  AvlStructInv.mono (fun _ hk => le_trans hk hL) hm hh ht

theorem RoRootAvlInv.mono {L₁ L₂ m₁ m₂ h₁ h₂ : ℕ} (hL : L₁ ≤ L₂) (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {t : roRootAvlTy.denote} (ht : RoRootAvlInv L₁ m₁ h₁ t) : RoRootAvlInv L₂ m₂ h₂ t :=
  AvlStructInv.mono (fun _ hp => ⟨le_trans hp.1 hL, le_trans hp.2 hL⟩) hm hh ht

theorem RoBothAvlInv.mono {L₁ L₂ m₁ m₂ h₁ h₂ : ℕ} (hL : L₁ ≤ L₂) (hm : m₁ ≤ m₂) (hh : h₁ ≤ h₂)
    {t : roBothAvlTy.denote} (ht : RoBothAvlInv L₁ m₁ h₁ t) : RoBothAvlInv L₂ m₂ h₂ t :=
  ⟨ht.1.mono hL hm hh, ht.2.mono hL hm hh⟩

/-! ### Empty table initialization -/

theorem roAvlInv_empty (L_key : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    RoAvlInv L_key 0 0 (emptyRoAvlE.eval ρ) := by
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => ?_,
    fun _ => ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩⟩
  simp [emptyRoAvlE, avlEmptyE, avlMkE, dfltB192E, dfltDrKeyE, aop, Expr.eval, DrKeyBytes32,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]

theorem roRootAvlInv_empty (L_key : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    RoRootAvlInv L_key 0 0 (emptyRoRootAvlE.eval ρ) := by
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => ?_,
    fun _ => ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩⟩
  simp [emptyRoRootAvlE, avlEmptyE, avlMkE, dfltPair32E, dfltPbytesPair32E, aop, Expr.eval,
    Pair32Bytes32, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.eval]

theorem roBothAvlInv_empty (L_key : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    RoBothAvlInv L_key 0 0 (emptyRoBothAvlE.eval ρ) :=
  ⟨roAvlInv_empty L_key ρ, roRootAvlInv_empty L_key ρ⟩

/-! ### Extraction of `ValFitsW`, constant `Ty.BaseFits`, and `Ty.Fits` -/

private theorem bv8_encode_length : ∀ l : List (BitVec 8),
    (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := BitVec 8)) l).length = 9 * l.length + 1
  | [] => by simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]
  | _ :: l => by
    have ih := bv8_encode_length l
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append, List.length_ofFn] at ih ⊢
    omega

private theorem valFitsW_bytes {w L_key : ℕ} (hKey : Fits w (9 * L_key + 1)) (n : ℕ+)
    {bs : List (BitVec 8)} (hbs : bs.length ≤ L_key) :
    ValFitsW w sEnc (B n : Ty pqAtomicSig) bs := by
  change Fits w (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := BitVec 8)) bs).length
  rw [bv8_encode_length]
  exact Nat.lt_of_le_of_lt (by omega) hKey

private theorem valFitsW_pbytes32 {w : ℕ} (hw : 9 ≤ w) {bs : List UInt8}
    (hbs : bs.length ≤ 32) : ValFitsW w sEnc (PB 32 : Ty pqAtomicSig) bs := by
  change Fits w (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) bs).length
  rw [bytes_encode_length]
  unfold Fits
  have h9 : (2 : ℕ) ^ 9 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

theorem roAvlInv_valFitsW {w L_key m hBnd : ℕ} (hw : 9 ≤ w)
    (hKey : Fits w (9 * L_key + 1)) (hm : Fits w m) (hh : Fits w hBnd)
    {t : roAvlTy.denote} (ht : RoAvlInv L_key m hBnd t) :
    ValFitsW w sEnc roAvlTy t := by
  have fits_le : ∀ {a b : ℕ}, a ≤ b → Fits w b → Fits w a := fun hab hb =>
    Nat.lt_of_le_of_lt hab hb
  refine ⟨fits_le ht.1 hm, fits_le ht.2.1 hm, fun i _ => ?_, fun i _ => ?_⟩
  · obtain ⟨hk, h1, h2, h3⟩ := ht.2.2.1 i
    exact ⟨valFitsW_bytes hKey 192 hk, valFitsW_pbytes32 hw h1, valFitsW_pbytes32 hw h2,
      valFitsW_pbytes32 hw h3⟩
  · obtain ⟨hl, hr, hht⟩ := ht.2.2.2 i
    exact ⟨fits_le hl hm, fits_le hr hm, fits_le hht hh⟩

theorem roRootAvlInv_valFitsW {w L_key m hBnd : ℕ} (hw : 9 ≤ w)
    (hKey : Fits w (9 * L_key + 1)) (hm : Fits w m) (hh : Fits w hBnd)
    {t : roRootAvlTy.denote} (ht : RoRootAvlInv L_key m hBnd t) :
    ValFitsW w sEnc roRootAvlTy t := by
  have fits_le : ∀ {a b : ℕ}, a ≤ b → Fits w b → Fits w a := fun hab hb =>
    Nat.lt_of_le_of_lt hab hb
  refine ⟨fits_le ht.1 hm, fits_le ht.2.1 hm, fun i _ => ?_, fun i _ => ?_⟩
  · obtain ⟨⟨hk1, hk2⟩, hv1, hv2⟩ := ht.2.2.1 i
    exact ⟨⟨valFitsW_bytes hKey 32 hk1, valFitsW_bytes hKey 32 hk2⟩,
      valFitsW_pbytes32 hw hv1, valFitsW_pbytes32 hw hv2⟩
  · obtain ⟨hl, hr, hht⟩ := ht.2.2.2 i
    exact ⟨fits_le hl hm, fits_le hr hm, fits_le hht hh⟩

theorem roBothAvlInv_valFitsW {w L_key m hBnd : ℕ} (hw : 64 ≤ w)
    (hKey : Fits w (9 * L_key + 1)) (hm : Fits w m) (hh : Fits w hBnd)
    {t : roBothAvlTy.denote} (ht : RoBothAvlInv L_key m hBnd t) :
    ValFitsW w sEnc roBothAvlTy t :=
  ⟨roAvlInv_valFitsW (by omega) hKey hm hh ht.1,
    roRootAvlInv_valFitsW (by omega) hKey hm hh ht.2⟩

private theorem blocks_le_of_len {len bsz W : ℕ} (hbsz : 32 ≤ bsz)
    (hL : (len + 31) / 32 ≤ W) :
    (len + bsz - 1) / bsz ≤ W := by
  by_cases h0 : len = 0
  · subst h0
    have hlt : 0 + bsz - 1 < bsz * 1 := by omega
    exact le_trans (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)) (Nat.zero_le W)
  · have hlt : len + bsz - 1 < bsz * ((len + 31) / 32 + 1) := by
      have hdiv : 32 * ((len + 31) / 32) + (len + 31) % 32 = len + 31 := Nat.div_add_mod _ _
      have hmod : (len + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hmul : 32 * ((len + 31) / 32) ≤ bsz * ((len + 31) / 32) := Nat.mul_le_mul_right _ hbsz
      have hcomm : bsz * ((len + 31) / 32 + 1) = bsz * ((len + 31) / 32) + bsz :=
        Nat.mul_add_one bsz _
      omega
    exact le_trans (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)) hL

private theorem blocks32_le_one {len : ℕ} (h : len ≤ 32) : (len + 32 - 1) / 32 ≤ 1 := by
  have hlt : len + 32 - 1 < 32 * 2 := by omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

/-- **Step-count-independent `Ty.BaseFits` bound**: depends ONLY on `L_key` (never on `m`, `hBnd`,
or step count `k`). When `L_key ≤ 32`, `W = 1` suffices; for general `L_key`, `W = max 1 ((L_key + 31) / 32)` suffices. -/
theorem roBothAvlInv_baseFits {W L_key m hBnd : ℕ} (h1 : 1 ≤ W) (hW : (L_key + 31) / 32 ≤ W)
    {t : roBothAvlTy.denote} (ht : RoBothAvlInv L_key m hBnd t) :
    roBothAvlTy.BaseFits W t := by
  obtain ⟨htRo, htRoot⟩ := ht
  have b192 : ∀ xs : List (BitVec 8), xs.length ≤ L_key →
      (B 192 : Ty pqAtomicSig).BaseFits W xs := fun xs h =>
    blocks_le_of_len (by decide) (le_trans (Nat.div_le_div_right (by omega)) hW)
  have b32 : ∀ xs : List (BitVec 8), xs.length ≤ L_key →
      (B 32 : Ty pqAtomicSig).BaseFits W xs := fun xs h =>
    blocks_le_of_len (by decide) (le_trans (Nat.div_le_div_right (by omega)) hW)
  have pb32 : ∀ xs : List UInt8, xs.length ≤ 32 →
      (PB 32 : Ty pqAtomicSig).BaseFits W xs := fun xs h =>
    le_trans (blocks32_le_one h) h1
  refine ⟨⟨trivial, trivial, fun i => ?_, fun _ => ⟨trivial, trivial, trivial⟩⟩,
    ⟨trivial, trivial, fun i => ?_, fun _ => ⟨trivial, trivial, trivial⟩⟩⟩
  · obtain ⟨hk, hv1, hv2, hv3⟩ := htRo.2.2.1 i
    exact ⟨b192 _ hk, pb32 _ hv1, pb32 _ hv2, pb32 _ hv3⟩
  · obtain ⟨⟨hk1, hk2⟩, hv1, hv2⟩ := htRoot.2.2.1 i
    exact ⟨⟨b32 _ hk1, b32 _ hk2⟩, pb32 _ hv1, pb32 _ hv2⟩

/-- **`Ty.Fits` bound** from `1 ≤ B_fit`, `(L_key + 31) / 32 ≤ B_fit`, `bits m ≤ B_fit`, and
`bits hBnd ≤ B_fit`. -/
theorem roBothAvlInv_tyFits {B_fit L_key m hBnd : ℕ}
    (h1 : 1 ≤ B_fit) (hW : (L_key + 31) / 32 ≤ B_fit)
    (hm : bits m ≤ B_fit) (hh : bits hBnd ≤ B_fit)
    {t : roBothAvlTy.denote} (ht : RoBothAvlInv L_key m hBnd t) :
    roBothAvlTy.Fits B_fit t := by
  have natF : ∀ {x u : ℕ}, x ≤ u → bits u ≤ B_fit → (Ty.nat : Ty pqAtomicSig).Fits B_fit x :=
    fun hxu hu => le_trans (_root_.ReductionDsl.bits_mono hxu) hu
  have hb := roBothAvlInv_baseFits h1 hW ht
  obtain ⟨htRo, htRoot⟩ := ht
  refine ⟨⟨natF htRo.1 hm, natF htRo.2.1 hm, fun i => hb.1.2.2.1 i, fun i => ?_⟩,
    ⟨natF htRoot.1 hm, natF htRoot.2.1 hm, fun i => hb.2.2.2.1 i, fun i => ?_⟩⟩
  · obtain ⟨hl, hr, hht⟩ := htRo.2.2.2 i
    exact ⟨natF hl hm, natF hr hm, natF hht hh⟩
  · obtain ⟨hl, hr, hht⟩ := htRoot.2.2.2 i
    exact ⟨natF hl hm, natF hr hm, natF hht hh⟩

/-! ### Step Preservation Across Search, Insert, RO Shadow Steps, and `syncRoBothC` -/

section Preservation

private theorem tsetPure_inv {m hBnd : ℕ} {sh : ℕ → ℕ × (ℕ × ℕ)}
    (hsh : ∀ i, (sh i).1 ≤ m ∧ (sh i).2.1 ≤ m ∧ (sh i).2.2 ≤ hBnd)
    (idx l r h : ℕ) (hl : l ≤ m) (hr : r ≤ m) (hh : h ≤ hBnd) :
    ∀ i, (tsetPure sh idx (l, (r, h)) i).1 ≤ m ∧
      (tsetPure sh idx (l, (r, h)) i).2.1 ≤ m ∧
      (tsetPure sh idx (l, (r, h)) i).2.2 ≤ hBnd := by
  intro i
  unfold tsetPure
  split_ifs
  · exact ⟨hl, hr, hh⟩
  · exact hsh i

private theorem avlRebalanceStepPure_preserves {m hBnd : ℕ}
    (item : ℕ × Bool) (acc : ℕ × (ℕ → ℕ × (ℕ × ℕ)))
    (hp : item.1 ≤ m) (hc : acc.1 ≤ m)
    (hsh : ∀ i, (acc.2 i).1 ≤ m ∧ (acc.2 i).2.1 ≤ m ∧ (acc.2 i).2.2 ≤ hBnd) :
    (avlRebalanceStepPure item acc).1 ≤ m ∧
      ∀ i, ((avlRebalanceStepPure item acc).2 i).1 ≤ m ∧
        ((avlRebalanceStepPure item acc).2 i).2.1 ≤ m ∧
        ((avlRebalanceStepPure item acc).2 i).2.2 ≤ hBnd + 2 := by
  rcases item with ⟨p, wl⟩
  rcases acc with ⟨c, sh⟩
  dsimp only at hp hc hsh
  unfold avlRebalanceStepPure avlBalanceNodePure
  dsimp only
  set l := if wl = true then c else (sh p).1
  set r := if wl = true then (sh p).2.1 else c
  have hl : l ≤ m := by dsimp only [l]; split_ifs <;> [exact hc; exact (hsh p).1]
  have hr : r ≤ m := by dsimp only [r]; split_ifs <;> [exact (hsh p).2.1; exact hc]
  have hsh2 : ∀ i, (sh i).1 ≤ m ∧ (sh i).2.1 ≤ m ∧ (sh i).2.2 ≤ hBnd + 2 :=
    fun i => ⟨(hsh i).1, (hsh i).2.1, le_trans (hsh i).2.2 (by omega)⟩
  have join_le : ∀ {a b B0 : ℕ}, a ≤ B0 → b ≤ B0 →
      joinHeightPure a b ≤ B0 + 1 := by
    intro a b B0 ha hb; rw [joinHeightPure_eq]; omega
  split_ifs
  · have hhl' : _ ≤ hBnd + 1 := join_le (hsh (sh l).1).2.2 (hsh (sh (sh l).2.1).1).2.2
    have hhp' : _ ≤ hBnd + 1 := join_le (hsh (sh (sh l).2.1).2.1).2.2 (hsh r).2.2
    have htop : _ ≤ hBnd + 2 := join_le hhl' hhp'
    refine ⟨(hsh l).2.1, ?_⟩
    apply tsetPure_inv _ _ _ _ _ hl hp htop
    apply tsetPure_inv _ _ _ _ _ (hsh (sh l).2.1).2.1 hr (le_trans hhp' (by omega))
    exact tsetPure_inv hsh2 _ _ _ _ (hsh l).1 (hsh (sh l).2.1).1 (le_trans hhl' (by omega))
  · have hhp' : _ ≤ hBnd + 1 := join_le (hsh (sh l).2.1).2.2 (hsh r).2.2
    have htop : _ ≤ hBnd + 2 := join_le (le_trans (hsh (sh l).1).2.2 (Nat.le_succ _)) hhp'
    refine ⟨hl, ?_⟩
    apply tsetPure_inv _ _ _ _ _ (hsh l).1 hp htop
    exact tsetPure_inv hsh2 _ _ _ _ (hsh l).2.1 hr (le_trans hhp' (by omega))
  · have hhp' : _ ≤ hBnd + 1 := join_le (hsh l).2.2 (hsh (sh (sh r).1).1).2.2
    have hhr' : _ ≤ hBnd + 1 := join_le (hsh (sh (sh r).1).2.1).2.2 (hsh (sh r).2.1).2.2
    have htop : _ ≤ hBnd + 2 := join_le hhp' hhr'
    refine ⟨(hsh r).1, ?_⟩
    apply tsetPure_inv _ _ _ _ _ hp hr htop
    apply tsetPure_inv _ _ _ _ _ (hsh (sh r).1).2.1 (hsh r).2.1 (le_trans hhr' (by omega))
    exact tsetPure_inv hsh2 _ _ _ _ hl (hsh (sh r).1).1 (le_trans hhp' (by omega))
  · have hhp' : _ ≤ hBnd + 1 := join_le (hsh l).2.2 (hsh (sh r).1).2.2
    have htop : _ ≤ hBnd + 2 := join_le hhp' (le_trans (hsh (sh r).2.1).2.2 (Nat.le_succ _))
    refine ⟨hr, ?_⟩
    apply tsetPure_inv _ _ _ _ _ hp (hsh r).2.1 htop
    exact tsetPure_inv hsh2 _ _ _ _ hl (hsh r).1 (le_trans hhp' (by omega))
  · have htop : _ ≤ hBnd + 1 := join_le (hsh l).2.2 (hsh r).2.2
    exact ⟨hp, tsetPure_inv hsh2 _ _ _ _ hl hr (le_trans htop (by omega))⟩

/-- **`avlInsertAtPathC` preserves `AvlStructInv`**, advancing `m ↦ m + 1` and
`hBnd ↦ max 1 hBnd + 2 * avlHeightCap cap` along any `gsupp` outcome. -/
theorem avlInsertAtPathC_preserves {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {PK : K.denote → Prop} {PV : V.denote → Prop} {m hBnd : ℕ}
    {tblE : Expr pqAtomicOps Γ (avlTy K V)}
    {pathE : Expr pqAtomicOps Γ (.list avlPathItemTy)}
    {keyE : Expr pqAtomicOps Γ K} {valE : Expr pqAtomicOps Γ V} {ρ : Env Γ}
    {tbl0 : (avlTy K V).denote} {t' : (avlTy K V).denote}
    (ht' : t' ∈ gsupp I A (wireEval (avlInsertAtPathC (I := I) cap tblE pathE keyE valE) ρ))
    (hTbl : tblE.eval ρ = tbl0)
    (ht : AvlStructInv PK PV m hBnd tbl0)
    (hpath : ∀ p ∈ pathE.eval ρ, p.1 ≤ m + 1)
    (hk : PK (keyE.eval ρ)) (hv : PV (valE.eval ρ)) :
    AvlStructInv PK PV (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) t' := by
  simp only [avlInsertAtPathC, wireEval] at ht'
  obtain ⟨v1, hv1, ht'⟩ := mem_gsupp_bind ht'
  have hv1_eq : v1 = ((tbl0, pathE.eval ρ), (keyE.eval ρ, valE.eval ρ)) := by
    have := mem_gsupp_pure hv1; simpa [Expr.eval, hTbl] using this
  obtain ⟨v2, hv2, ht'⟩ := mem_gsupp_bind ht'
  have hv2_eq : v2 = (tbl0.2.1 + 1,
      (fun i => if i = tbl0.2.1 + 1 then (keyE.eval ρ, valE.eval ρ) else tbl0.2.2.1 i,
       (fun i => if i = tbl0.2.1 + 1 then (0, (0, 1)) else tbl0.2.2.2 i,
        pathE.eval ρ))) := by
    have := mem_gsupp_pure hv2
    simpa [Expr.eval, Env.get, Expr.v0, avlCountE, avlKvE, avlShapeE, mkShapeNodeE, hv1_eq]
      using this
  obtain ⟨reb, hreb, ht'⟩ := mem_gsupp_bind ht'
  have ht'_eq : t' = (reb.1, (v2.1, (v2.2.1, reb.2))) := by
    have := mem_gsupp_pure ht'
    simpa [avlMkE, Expr.eval, Env.get, Expr.v0, Expr.v1] using this
  let T1 : Ty pqAtomicSig := .prod (.prod (avlTy K V) (.list avlPathItemTy)) (.prod K V)
  let T2 : Ty pqAtomicSig :=
    .prod .nat (.prod (.tbl (.prod K V)) (.prod (.tbl avlShapeTy) (.list avlPathItemTy)))
  let Γ2 : List (Ty pqAtomicSig) := T2 :: T1 :: Γ
  have hInitEq : ((Expr.pair (.fst .v0) (.fst (.snd (.snd .v0))) :
      Expr pqAtomicOps Γ2 (.prod .nat (.tbl avlShapeTy))).eval (.cons v2 (.cons v1 ρ))) =
      (v2.1, v2.2.2.1) := by
    simp [Expr.eval, Env.get, Expr.v0]
  have hListEq : ((Expr.snd (.snd (.snd .v0)) :
      Expr pqAtomicOps Γ2 (.list avlPathItemTy)).eval (.cons v2 (.cons v1 ρ))) =
      pathE.eval ρ := by
    simp [Expr.eval, Env.get, Expr.v0, hv2_eq]
  rw [hInitEq, hListEq] at hreb
  have hNewId : v2.1 ≤ m + 1 := by rw [hv2_eq]; exact Nat.succ_le_succ ht.2.1
  have hkv1 : ∀ i, PK (v2.2.1 i).1 ∧ PV (v2.2.1 i).2 := by
    intro i; rw [hv2_eq]; dsimp only
    split_ifs <;> [exact ⟨hk, hv⟩; exact ht.2.2.1 i]
  have hsh1 : ∀ i, (v2.2.2.1 i).1 ≤ m + 1 ∧ (v2.2.2.1 i).2.1 ≤ m + 1 ∧
      (v2.2.2.1 i).2.2 ≤ max 1 hBnd := by
    intro i; rw [hv2_eq]; dsimp only
    split_ifs
    · exact ⟨Nat.zero_le _, Nat.zero_le _, le_max_left 1 hBnd⟩
    · obtain ⟨h1, h2, h3⟩ := ht.2.2.2 i
      exact ⟨le_trans h1 (Nat.le_succ m), le_trans h2 (Nat.le_succ m),
        le_trans h3 (le_max_right 1 hBnd)⟩
  have hFold := gsupp_foldML_fits A
    (fun H (acc : ℕ × (ℕ → ℕ × (ℕ × ℕ))) =>
      acc.1 ≤ m + 1 ∧ ∀ i, (acc.2 i).1 ≤ m + 1 ∧ (acc.2 i).2.1 ≤ m + 1 ∧ (acc.2 i).2.2 ≤ H)
    (fun (item : ℕ × Bool) => item.1 ≤ m + 1) 2
    _
    (fun H item acc hitem hacc acc' hacc' => by
      obtain rfl := mem_gsupp_pure hacc'
      rw [avlRebalanceStepE_eval]
      exact avlRebalanceStepPure_preserves item acc hitem hacc.1 hacc.2)
    ((pathE.eval ρ).take (avlHeightCap cap)) (max 1 hBnd)
    (v2.1, v2.2.2.1)
    (fun x hx => hpath x (List.mem_of_mem_take hx))
    ⟨hNewId, hsh1⟩ reb hreb
  have hLen : ((pathE.eval ρ).take (avlHeightCap cap)).length ≤ avlHeightCap cap :=
    List.length_take_le _ _
  rw [ht'_eq]
  refine ⟨hFold.1, hNewId, hkv1, fun i => ?_⟩
  have hhi := (hFold.2 i).2.2
  exact ⟨(hFold.2 i).1, (hFold.2 i).2.1, le_trans hhi (Nat.add_le_add_left (by omega) _)⟩

/-- **`avlSearchB192C` output invariant**: any returned value satisfies `PV`, and every recorded
path parent ID is `≤ m` with path length `≤ avlHeightCap cap`. -/
theorem avlSearchB192C_gsupp_inv {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {PK : (B 192 : Ty pqAtomicSig).denote → Prop} {PV : V.denote → Prop} {m hBnd : ℕ}
    {tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)}
    {keyE : Expr pqAtomicOps Γ (B 192)} {ρ : Env Γ}
    {tbl0 : (avlTy (B 192) V).denote} {res : (avlSearchResTy V).denote}
    (hres : res ∈ gsupp I A (wireEval (avlSearchB192C (I := I) cap tblE keyE) ρ))
    (hTbl : tblE.eval ρ = tbl0)
    (ht : AvlStructInv PK PV m hBnd tbl0) :
    (∀ v, res.1 = some v → PV v) ∧
      res.2.length ≤ avlHeightCap cap ∧
      (∀ p ∈ res.2, p.1 ≤ m) := by
  simp only [avlSearchB192C, wireEval] at hres
  obtain ⟨tk, htk, hres⟩ := mem_gsupp_bind hres
  have htk_eq : tk = (tbl0, keyE.eval ρ) := by
    have := mem_gsupp_pure htk; simpa [Expr.eval, hTbl] using this
  obtain ⟨acc, hacc, hres⟩ := mem_gsupp_bind hres
  have hres_eq := mem_gsupp_pure hres
  let Γ1 : List (Ty pqAtomicSig) := .prod (avlTy (B 192) V) (B 192) :: Γ
  have hInitEq : ((Expr.pair (avlRootE (.fst .v0)) (.pair (.nat 0) .nil) :
      Expr pqAtomicOps Γ1 avlLoopAccTy).eval (.cons tk ρ)) =
      (tbl0.1, (0, [])) := by
    simp [Expr.eval, Env.get, Expr.v0, htk_eq]
  rw [hInitEq] at hacc
  have hIter := gsupp_iterM_fits A
    (fun L (a : avlLoopAccTy.denote) =>
      a.1 ≤ m ∧ a.2.1 ≤ m ∧ a.2.2.length ≤ L ∧ ∀ p ∈ a.2.2, p.1 ≤ m) 1
    _ (fun L a ha a' ha' => by
      split_ifs at ha'
      · have ha'_eq := mem_gsupp_pure ha'
        simp only [Expr.eval, Env.get, Expr.v0] at ha'_eq
        subst ha'_eq
        exact ⟨ha.1, ha.2.1, le_trans ha.2.2.1 (Nat.le_succ L), ha.2.2.2⟩
      · have ha'_eq := mem_gsupp_pure ha'
        rw [eval_letE] at ha'_eq
        simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, htk_eq] at ha'_eq
        subst ha'_eq
        have hsh := ht.2.2.2 a.1
        split_ifs
        · exact ⟨hsh.1, ha.2.1, Nat.succ_le_succ ha.2.2.1,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp' <;> [exact ha.1; exact ha.2.2.2 p hp']⟩
        · exact ⟨hsh.2.1, ha.1, Nat.succ_le_succ ha.2.2.1,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp' <;> [exact ha.1; exact ha.2.2.2 p hp']⟩)
    (avlHeightCap cap) 0 (tbl0.1, (0, []))
    ⟨ht.1, Nat.zero_le m, Nat.le_refl 0, fun _ h => nomatch h⟩ acc hacc
  have hLenAcc : acc.2.2.length ≤ avlHeightCap cap := by have := hIter.2.2.1; omega
  rw [eval_ite] at hres_eq
  split_ifs at hres_eq
  · simp only [Expr.eval, Env.get, Expr.v0] at hres_eq
    rw [hres_eq]
    exact ⟨fun _ h => (by dsimp only at h; cases h), hLenAcc, hIter.2.2.2⟩
  · rw [eval_letE, eval_ite] at hres_eq
    split_ifs at hres_eq
    · simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, htk_eq] at hres_eq
      rw [hres_eq]
      refine ⟨fun v hv => ?_, hLenAcc, hIter.2.2.2⟩
      dsimp only at hv
      injection hv with hv'; subst hv'; exact (ht.2.2.1 acc.2.1).2
    · simp only [Expr.eval, Env.get, Expr.v1] at hres_eq
      rw [hres_eq]
      exact ⟨fun _ h => (by dsimp only at h; cases h), hLenAcc, hIter.2.2.2⟩

/-- **`avlSearchPair32C` output invariant**: any returned value satisfies `PV`, and every recorded
path parent ID is `≤ m` with path length `≤ avlHeightCap cap`. -/
theorem avlSearchPair32C_gsupp_inv {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {PK : (Ty.prod (B 32) (B 32) : Ty pqAtomicSig).denote → Prop} {PV : V.denote → Prop}
    {m hBnd : ℕ}
    {tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V)}
    {keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32))} {ρ : Env Γ}
    {tbl0 : (avlTy (.prod (B 32) (B 32)) V).denote} {res : (avlSearchResTy V).denote}
    (hres : res ∈ gsupp I A (wireEval (avlSearchPair32C (I := I) cap tblE keyE) ρ))
    (hTbl : tblE.eval ρ = tbl0)
    (ht : AvlStructInv PK PV m hBnd tbl0) :
    (∀ v, res.1 = some v → PV v) ∧
      res.2.length ≤ avlHeightCap cap ∧
      (∀ p ∈ res.2, p.1 ≤ m) := by
  simp only [avlSearchPair32C, wireEval] at hres
  obtain ⟨tk, htk, hres⟩ := mem_gsupp_bind hres
  have htk_eq : tk = (tbl0, keyE.eval ρ) := by
    have := mem_gsupp_pure htk; simpa [Expr.eval, hTbl] using this
  obtain ⟨acc, hacc, hres⟩ := mem_gsupp_bind hres
  have hres_eq := mem_gsupp_pure hres
  let KP : Ty pqAtomicSig := .prod (B 32) (B 32)
  let Γ1 : List (Ty pqAtomicSig) := .prod (avlTy KP V) KP :: Γ
  have hInitEq : ((Expr.pair (avlRootE (.fst .v0)) (.pair (.nat 0) .nil) :
      Expr pqAtomicOps Γ1 avlLoopAccTy).eval (.cons tk ρ)) =
      (tbl0.1, (0, [])) := by
    simp [Expr.eval, Env.get, Expr.v0, htk_eq]
  rw [hInitEq] at hacc
  have hIter := gsupp_iterM_fits A
    (fun L (a : avlLoopAccTy.denote) =>
      a.1 ≤ m ∧ a.2.1 ≤ m ∧ a.2.2.length ≤ L ∧ ∀ p ∈ a.2.2, p.1 ≤ m) 1
    _ (fun L a ha a' ha' => by
      split_ifs at ha'
      · have ha'_eq := mem_gsupp_pure ha'
        simp only [Expr.eval, Env.get, Expr.v0] at ha'_eq
        subst ha'_eq
        exact ⟨ha.1, ha.2.1, le_trans ha.2.2.1 (Nat.le_succ L), ha.2.2.2⟩
      · have ha'_eq := mem_gsupp_pure ha'
        rw [eval_letE, eval_ite] at ha'_eq
        have hsh := ht.2.2.2 a.1
        split_ifs at ha'_eq
        · simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, htk_eq] at ha'_eq
          subst ha'_eq
          exact ⟨hsh.1, ha.2.1, Nat.succ_le_succ ha.2.2.1,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp' <;> [exact ha.1; exact ha.2.2.2 p hp']⟩
        · simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, htk_eq] at ha'_eq
          subst ha'_eq
          exact ⟨hsh.2.1, ha.1, Nat.succ_le_succ ha.2.2.1,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp' <;> [exact ha.1; exact ha.2.2.2 p hp']⟩)
    (avlHeightCap cap) 0 (tbl0.1, (0, []))
    ⟨ht.1, Nat.zero_le m, Nat.le_refl 0, fun _ h => nomatch h⟩ acc hacc
  have hLenAcc : acc.2.2.length ≤ avlHeightCap cap := by have := hIter.2.2.1; omega
  rw [eval_ite] at hres_eq
  split_ifs at hres_eq
  · simp only [Expr.eval, Env.get, Expr.v0] at hres_eq
    rw [hres_eq]
    exact ⟨fun _ h => (by dsimp only at h; cases h), hLenAcc, hIter.2.2.2⟩
  · rw [eval_letE, eval_ite] at hres_eq
    split_ifs at hres_eq
    · simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, htk_eq] at hres_eq
      rw [hres_eq]
      refine ⟨fun v hv => ?_, hLenAcc, hIter.2.2.2⟩
      dsimp only at hv
      injection hv with hv'; subst hv'; exact (ht.2.2.1 acc.2.1).2
    · simp only [Expr.eval, Env.get, Expr.v1] at hres_eq
      rw [hres_eq]
      exact ⟨fun _ h => (by dsimp only at h; cases h), hLenAcc, hIter.2.2.2⟩

private theorem pbytesToBytes_len_eq (k : ℕ+) (bs : List UInt8) :
    ((pqAtomicOps.eval (.pbytesToBytes k) bs) : List (BitVec 8)).length = bs.length := by
  change (CryptoVerification.E2E.ofU8 bs).length = bs.length
  simp [CryptoVerification.E2E.ofU8]

private theorem bv256ToPbytes32_len (v : BitVec 256) :
    ((pqAtomicOps.eval .bv256ToPbytes32 v) : List UInt8).length ≤ 32 := by
  change (SignalPqxdh.word256ToBytes v).length ≤ 32
  simp [SignalPqxdh.word256ToBytes]

theorem mapSamp_bytes32_len {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {bs : List UInt8} (hbs : bs ∈ gsupp Ai.toIface A (wireEval (mapSamp Ai .bytes32) ρ)) :
    bs.length ≤ 32 := by
  simp only [mapSamp, wireEval] at hbs
  obtain ⟨bv, -, hbs⟩ := mem_gsupp_bind hbs
  obtain rfl := mem_gsupp_pure hbs
  exact bv256ToPbytes32_len bv

theorem mapSamp_drKey96_inv {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {dk : (drKeyT (ℓ := 0) (Pt := Empty)).denote}
    (hdk : dk ∈ gsupp Ai.toIface A (wireEval (mapSamp Ai .drKey96) ρ)) :
    DrKeyBytes32 dk := by
  simp only [mapSamp, wireEval] at hdk
  obtain ⟨b1, -, hdk⟩ := mem_gsupp_bind hdk
  obtain ⟨b2, -, hdk⟩ := mem_gsupp_bind hdk
  obtain ⟨b3, -, hdk⟩ := mem_gsupp_bind hdk
  obtain rfl := mem_gsupp_pure hdk
  exact ⟨bv256ToPbytes32_len b1, bv256ToPbytes32_len b2, bv256ToPbytes32_len b3⟩

/-- **`syncRoHeadB192C` preserves `RoAvlInv`** when the head entry (if any) has key length `≤ L_key`
and value satisfying `DrKeyBytes32`. -/
theorem syncRoHeadB192C_preserves {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy) (ρ : Env Γ)
    {tbl0 : roAvlTy.denote}
    (hTbl : tblE.eval ρ = tbl0)
    (ht : RoAvlInv L_key m hBnd tbl0)
    (hHead : ∀ kv, (roListE.eval ρ).head? = some kv →
      kv.1.length ≤ L_key ∧ DrKeyBytes32 kv.2)
    {t' : roAvlTy.denote}
    (ht' : t' ∈ gsupp I A (wireEval (syncRoHeadB192C (I := I) cap roListE tblE) ρ)) :
    RoAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) t' := by
  simp only [syncRoHeadB192C, wireEval] at ht'
  obtain ⟨p0, hp0, ht'⟩ := mem_gsupp_bind ht'
  have hp0_eq : p0 = (roListE.eval ρ, tbl0) := by
    have := mem_gsupp_pure hp0; simpa [Expr.eval, hTbl] using this
  have hHdOpt : (listHeadOptE (.fst .v0)).eval (.cons p0 ρ) = (roListE.eval ρ).head? := by
    rw [listHeadOptE_eval]; simp [Expr.eval, Env.get, Expr.v0, hp0_eq]
  rw [hHdOpt] at ht'
  cases hhd : (roListE.eval ρ).head? with
  | none =>
    simp only [hhd] at ht'
    have ht'_eq := mem_gsupp_pure ht'
    simp only [Expr.eval, Env.get, Expr.v0, hp0_eq] at ht'_eq
    rw [ht'_eq]
    exact ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega)
  | some kv =>
    simp only [hhd] at ht'
    obtain ⟨p1, hp1, ht'⟩ := mem_gsupp_bind ht'
    have hp1_eq : p1 = (tbl0, (pqAtomicOps.eval (.pbytesToBytes 192) kv.1, kv.2)) := by
      have := mem_gsupp_pure hp1
      simpa [aop, Expr.eval, Env.get, Expr.v0, Expr.v1, hp0_eq] using this
    obtain ⟨srch, hsrch, ht'⟩ := mem_gsupp_bind ht'
    have ⟨_, _, hPathM⟩ := avlSearchB192C_gsupp_inv A cap hsrch
      (by simp [Expr.eval, Env.get, Expr.v0, hp1_eq]) ht
    obtain ⟨hkL, hv32⟩ := hHead kv hhd
    have hFstSrch : ((Expr.fst .v0 : Expr pqAtomicOps (_ :: _) _).eval
        (.cons srch (.cons p1 (.cons kv (.cons p0 ρ))))) = srch.1 := by
      simp [Expr.eval, Env.get, Expr.v0]
    rw [hFstSrch] at ht'
    cases hhit : srch.1 with
    | none =>
      simp only [hhit] at ht'
      refine avlInsertAtPathC_preserves A cap ht'
        (by simp [Expr.eval, Env.get, Expr.v1, hp1_eq]) ht
        (fun p hp => le_trans (hPathM p hp) (Nat.le_succ m)) ?_
        (by simpa [Expr.eval, Env.get, Expr.v1, hp1_eq] using hv32)
      simp only [Expr.eval, Env.get, Expr.v1, hp1_eq]
      rw [pbytesToBytes_len_eq]
      exact hkL
    | some _ =>
      simp only [hhit] at ht'
      have ht'_eq := mem_gsupp_pure ht'
      simp only [Expr.eval, Env.get, Expr.v2, hp1_eq] at ht'_eq
      rw [ht'_eq]
      exact ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega)

/-- **`syncRoHeadPair32C` preserves `RoRootAvlInv`** when the head entry (if any) has key pair
lengths `≤ L_key` and value satisfying `Pair32Bytes32`. -/
theorem syncRoHeadPair32C_preserves {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roRootAvlTy) (ρ : Env Γ)
    {tbl0 : roRootAvlTy.denote}
    (hTbl : tblE.eval ρ = tbl0)
    (ht : RoRootAvlInv L_key m hBnd tbl0)
    (hHead : ∀ kv, (rootListE.eval ρ).head? = some kv →
      (kv.1.1.length ≤ L_key ∧ kv.1.2.length ≤ L_key) ∧ Pair32Bytes32 kv.2)
    {t' : roRootAvlTy.denote}
    (ht' : t' ∈ gsupp I A (wireEval (syncRoHeadPair32C (I := I) cap rootListE tblE) ρ)) :
    RoRootAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) t' := by
  simp only [syncRoHeadPair32C, wireEval] at ht'
  obtain ⟨p0, hp0, ht'⟩ := mem_gsupp_bind ht'
  have hp0_eq : p0 = (rootListE.eval ρ, tbl0) := by
    have := mem_gsupp_pure hp0; simpa [Expr.eval, hTbl] using this
  have hHdOpt : (listHeadOptE (.fst .v0)).eval (.cons p0 ρ) = (rootListE.eval ρ).head? := by
    rw [listHeadOptE_eval]; simp [Expr.eval, Env.get, Expr.v0, hp0_eq]
  rw [hHdOpt] at ht'
  cases hhd : (rootListE.eval ρ).head? with
  | none =>
    simp only [hhd] at ht'
    have ht'_eq := mem_gsupp_pure ht'
    simp only [Expr.eval, Env.get, Expr.v0, hp0_eq] at ht'_eq
    rw [ht'_eq]
    exact ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega)
  | some kv =>
    simp only [hhd] at ht'
    obtain ⟨p1, hp1, ht'⟩ := mem_gsupp_bind ht'
    have hp1_eq : p1 = (tbl0,
        ((pqAtomicOps.eval (.pbytesToBytes 32) kv.1.1,
          pqAtomicOps.eval (.pbytesToBytes 32) kv.1.2), kv.2)) := by
      have := mem_gsupp_pure hp1
      simpa [aop, Expr.eval, Env.get, Expr.v0, Expr.v1, hp0_eq] using this
    obtain ⟨srch, hsrch, ht'⟩ := mem_gsupp_bind ht'
    have ⟨_, _, hPathM⟩ := avlSearchPair32C_gsupp_inv A cap hsrch
      (by simp [Expr.eval, Env.get, Expr.v0, hp1_eq]) ht
    obtain ⟨⟨hk1, hk2⟩, hv32⟩ := hHead kv hhd
    have hFstSrch : ((Expr.fst .v0 : Expr pqAtomicOps (_ :: _) _).eval
        (.cons srch (.cons p1 (.cons kv (.cons p0 ρ))))) = srch.1 := by
      simp [Expr.eval, Env.get, Expr.v0]
    rw [hFstSrch] at ht'
    cases hhit : srch.1 with
    | none =>
      simp only [hhit] at ht'
      refine avlInsertAtPathC_preserves A cap ht'
        (by simp [Expr.eval, Env.get, Expr.v1, hp1_eq]) ht
        (fun p hp => le_trans (hPathM p hp) (Nat.le_succ m)) ?_
        (by simpa [Expr.eval, Env.get, Expr.v1, hp1_eq] using hv32)
      simp only [Expr.eval, Env.get, Expr.v1, hp1_eq]
      rw [pbytesToBytes_len_eq, pbytesToBytes_len_eq]
      exact ⟨hk1, hk2⟩
    | some _ =>
      simp only [hhit] at ht'
      have ht'_eq := mem_gsupp_pure ht'
      simp only [Expr.eval, Env.get, Expr.v2, hp1_eq] at ht'_eq
      rw [ht'_eq]
      exact ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega)

/-- **`syncRoBothC` preserves `RoBothAvlInv`** along every `gsupp` outcome. -/
theorem syncRoBothC_preserves {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : RoBothAvlInv L_key m hBnd (roBothE.eval ρ))
    (hRoHead : ∀ kv, (roListE.eval ρ).head? = some kv →
      kv.1.length ≤ L_key ∧ DrKeyBytes32 kv.2)
    (hRootHead : ∀ kv, (rootListE.eval ρ).head? = some kv →
      (kv.1.1.length ≤ L_key ∧ kv.1.2.length ≤ L_key) ∧ Pair32Bytes32 kv.2)
    {both' : roBothAvlTy.denote}
    (hboth' : both' ∈ gsupp I A (wireEval (syncRoBothC (I := I) cap roListE rootListE roBothE) ρ)) :
    RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) both' := by
  simp only [syncRoBothC, wireEval] at hboth'
  obtain ⟨v0, hv0, hboth'⟩ := mem_gsupp_bind hboth'
  have hv0_eq : v0 = (roListE.eval ρ, (rootListE.eval ρ, roBothE.eval ρ)) :=
    mem_gsupp_pure hv0
  obtain ⟨t1, ht1, hboth'⟩ := mem_gsupp_bind hboth'
  obtain ⟨t2, ht2, hboth'⟩ := mem_gsupp_bind hboth'
  have hboth'_eq : both' = (t1, t2) := mem_gsupp_pure hboth'
  rw [hboth'_eq]
  refine ⟨syncRoHeadB192C_preserves A cap (.fst .v0) (.fst (.snd (.snd .v0))) (.cons v0 ρ)
      (by simp [Expr.eval, Env.get, Expr.v0, hv0_eq]) ht.1
      (by simpa [Expr.eval, Env.get, Expr.v0, hv0_eq] using hRoHead) ht1,
    syncRoHeadPair32C_preserves A cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1)))
      (.cons t1 (.cons v0 ρ))
      (by simp [Expr.eval, Env.get, Expr.v1, hv0_eq]) ht.2
      (by simpa [Expr.eval, Env.get, Expr.v1, hv0_eq] using hRootHead) ht2⟩

private theorem elim_gsupp_comp_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {y : b.denote}
    {P : Prop}
    (h : y ∈ gsupp I A (wireEval (.bind c k) ρ))
    (hk : ∀ (x : a.denote), x ∈ gsupp I A (wireEval c ρ) →
      y ∈ gsupp I A (wireEval k (.cons x ρ)) → P) : P := by
  rcases mem_gsupp_bind h with ⟨x, hx, hy⟩
  exact hk x hx hy

private theorem mem_gsupp_comp_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure h

private theorem mem_gsupp_caseOpt_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = none)
    (h : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    y ∈ gsupp I A (wireEval n ρ) := by
  simpa only [wireEval, he] using h

private theorem mem_gsupp_caseOpt_some {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {v : a.denote} {y : b.denote}
    (he : e.eval ρ = some v)
    (h : y ∈ gsupp I A (wireEval (.caseOpt e n s) ρ)) :
    y ∈ gsupp I A (wireEval s (.cons v ρ)) := by
  simpa only [wireEval, he] using h

private theorem roShadowStepMiss_preserves {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    {roList0 : roListAtomicTy.denote} {tbl0 : roAvlTy.denote}
    {sec0 : (PB 192 : Ty pqAtomicSig).denote}
    {v0 : (Ty.prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (B 192)))).denote}
    {srch : (avlSearchResTy (drKeyT (ℓ := 0) (Pt := Empty))).denote} {ρ : Env Γ}
    (hv0_eq : v0 = (roList0, (tbl0, (sec0, pqAtomicOps.eval (.pbytesToBytes 192) sec0))))
    (ht : RoAvlInv L_key m hBnd tbl0)
    (hSec : sec0.length ≤ L_key)
    (hPathM : ∀ p ∈ srch.2, p.1 ≤ m)
    {out : (Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval
      (.bind (mapSamp Ai .drKey96)
        (.bind (avlInsertAtPathC cap (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
          (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
      (.cons srch (.cons v0 ρ)))) :
    DrKeyBytes32 out.1 ∧
      RoAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ roList0 ∨ (kv.1 = sec0 ∧ DrKeyBytes32 kv.2)) := by
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun dk hdk hout => ?_
  have hdk32 : DrKeyBytes32 dk := mapSamp_drKey96_inv Ai A _ hdk
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun t' ht' hout => ?_
  have hout_eq : out = (dk, ((sec0, dk) :: roList0, t')) := by
    have := mem_gsupp_comp_ret (I := Ai.toIface) hout
    simpa [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v3, hv0_eq] using this
  rw [hout_eq]
  refine ⟨hdk32, ?_, fun kv hkv => ?_⟩
  · refine avlInsertAtPathC_preserves (I := Ai.toIface) A cap
      (K := B 192) (V := drKeyT (ℓ := 0) (Pt := Empty))
      (PK := fun (bs : List (BitVec 8)) => bs.length ≤ L_key) (PV := DrKeyBytes32)
      ht' (by simp [Expr.eval, Env.get, Expr.v2, hv0_eq]) ht
      (fun p hp => by
        have hp' : p ∈ srch.2 := by simpa [Expr.eval, Env.get, Expr.v1] using hp
        exact le_trans (hPathM p hp') (Nat.le_succ m)) ?_
      (by simpa [Expr.eval, Env.get, Expr.v0] using hdk32)
    simp only [Expr.eval, Env.get, Expr.v2, hv0_eq]
    rw [pbytesToBytes_len_eq]
    exact hSec
  · rcases List.mem_cons.mp hkv with rfl | hmem
    · exact Or.inr ⟨rfl, hdk32⟩
    · exact Or.inl hmem

/-- **`roShadowStepC` preserves `RoAvlInv`** and returns a `DrKeyBytes32` value (and prepends an
entry with key `≤ L_key` and value `DrKeyBytes32` on a miss). -/
theorem roShadowStepC_preserves {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {tbl0 : roAvlTy.denote} (hTbl : tblE.eval ρ = tbl0)
    (ht : RoAvlInv L_key m hBnd tbl0)
    (hSec : (secE.eval ρ).length ≤ L_key)
    {out : (Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roShadowStepC Ai cap roListE tblE secE) ρ)) :
    DrKeyBytes32 out.1 ∧
      RoAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) := by
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun v0 hv0 hout => ?_
  have hv0_eq : v0 = (roListE.eval ρ,
      (tbl0, (secE.eval ρ, pqAtomicOps.eval (.pbytesToBytes 192) (secE.eval ρ)))) := by
    have := mem_gsupp_comp_ret (I := Ai.toIface) hv0
    simpa [aop, Expr.eval, hTbl] using this
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun srch hsrch hout => ?_
  have ⟨hHitV, _, hPathM⟩ := avlSearchB192C_gsupp_inv (I := Ai.toIface) A cap
    (V := drKeyT (ℓ := 0) (Pt := Empty))
    (PK := fun (bs : List (BitVec 8)) => bs.length ≤ L_key) (PV := DrKeyBytes32)
    hsrch (by simp [Expr.eval, Env.get, Expr.v0, hv0_eq]) ht
  cases hhit : srch.1 with
  | none =>
    exact roShadowStepMiss_preserves Ai A cap hv0_eq ht hSec hPathM
      (mem_gsupp_caseOpt_none (I := Ai.toIface) (by simp [Expr.eval, Env.get, Expr.v0, hhit]) hout)
  | some dk =>
    have hout := mem_gsupp_caseOpt_some (I := Ai.toIface) (v := dk)
      (by simp [Expr.eval, Env.get, Expr.v0, hhit]) hout
    have hout_eq : out = (dk, (roListE.eval ρ, tbl0)) := by
      have := mem_gsupp_comp_ret (I := Ai.toIface) hout
      simpa [Expr.eval, Env.get, Expr.v0, Expr.v2, hv0_eq] using this
    rw [hout_eq]
    exact ⟨hHitV dk hhit, ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega),
      fun _ hmem => Or.inl hmem⟩

private theorem roRootShadowStepMiss_preserves {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    {rootList0 : roRootListAtomicTy.denote} {tbl0 : roRootAvlTy.denote}
    {inp0 : (Ty.prod (PB 32) (PB 32)).denote}
    {v0 : (Ty.prod roRootListAtomicTy (.prod roRootAvlTy
      (.prod (.prod (PB 32) (PB 32)) (.prod (B 32) (B 32))))).denote}
    {srch : (avlSearchResTy (.prod (PB 32) (PB 32))).denote} {ρ : Env Γ}
    (hv0_eq : v0 = (rootList0, (tbl0, (inp0,
      (pqAtomicOps.eval (.pbytesToBytes 32) inp0.1,
       pqAtomicOps.eval (.pbytesToBytes 32) inp0.2)))))
    (ht : RoRootAvlInv L_key m hBnd tbl0)
    (hInp : inp0.1.length ≤ L_key ∧ inp0.2.length ≤ L_key)
    (hPathM : ∀ p ∈ srch.2, p.1 ≤ m)
    {out : (Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval
      (.bind (.bind (mapSamp Ai .bytes32) (.bind (mapSamp Ai .bytes32) (.ret (.pair .v1 .v0))))
        (.bind (avlInsertAtPathC cap (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
          (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
      (.cons srch (.cons v0 ρ)))) :
    Pair32Bytes32 out.1 ∧
      RoRootAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ rootList0 ∨ (kv.1 = inp0 ∧ Pair32Bytes32 kv.2)) := by
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun kp hkp hout => ?_
  have hkp32 : Pair32Bytes32 kp := by
    refine elim_gsupp_comp_bind (I := Ai.toIface) hkp fun k1 hk1 hkp => ?_
    refine elim_gsupp_comp_bind (I := Ai.toIface) hkp fun k2 hk2 hkp => ?_
    have hkp_eq : kp = (k1, k2) := by
      have := mem_gsupp_comp_ret (I := Ai.toIface) hkp
      simpa [Expr.eval, Env.get, Expr.v0, Expr.v1] using this
    rw [hkp_eq]
    exact ⟨mapSamp_bytes32_len Ai A _ hk1, mapSamp_bytes32_len Ai A _ hk2⟩
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun t' ht' hout => ?_
  have hout_eq : out = (kp, ((inp0, kp) :: rootList0, t')) := by
    have := mem_gsupp_comp_ret (I := Ai.toIface) hout
    simpa [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v3, hv0_eq] using this
  rw [hout_eq]
  refine ⟨hkp32, ?_, fun kv hkv => ?_⟩
  · refine avlInsertAtPathC_preserves (I := Ai.toIface) A cap
      (K := .prod (B 32) (B 32)) (V := .prod (PB 32) (PB 32))
      (PK := fun (p : List (BitVec 8) × List (BitVec 8)) => p.1.length ≤ L_key ∧ p.2.length ≤ L_key)
      (PV := Pair32Bytes32)
      ht' (by simp [Expr.eval, Env.get, Expr.v2, hv0_eq]) ht
      (fun p hp => by
        have hp' : p ∈ srch.2 := by simpa [Expr.eval, Env.get, Expr.v1] using hp
        exact le_trans (hPathM p hp') (Nat.le_succ m)) ?_
      (by simpa [Expr.eval, Env.get, Expr.v0] using hkp32)
    simp only [Expr.eval, Env.get, Expr.v2, hv0_eq]
    rw [pbytesToBytes_len_eq, pbytesToBytes_len_eq]
    exact hInp
  · rcases List.mem_cons.mp hkv with rfl | hmem
    · exact Or.inr ⟨rfl, hkp32⟩
    · exact Or.inl hmem

/-- **`roRootShadowStepC` preserves `RoRootAvlInv`** and returns a `Pair32Bytes32` value. -/
theorem roRootShadowStepC_preserves {ι : Type} {T : OracleSpec ι} (Ai : AtomicIface T)
    (A : AnsPred Ai.toIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    {tbl0 : roRootAvlTy.denote} (hTbl : tblE.eval ρ = tbl0)
    (ht : RoRootAvlInv L_key m hBnd tbl0)
    (hInp : (inpE.eval ρ).1.length ≤ L_key ∧ (inpE.eval ρ).2.length ≤ L_key)
    {out : (Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)).denote}
    (hout : out ∈ gsupp Ai.toIface A (wireEval (roRootShadowStepC Ai cap rootListE tblE inpE) ρ)) :
    Pair32Bytes32 out.1 ∧
      RoRootAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
      (∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) := by
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun v0 hv0 hout => ?_
  have hv0_eq : v0 = (rootListE.eval ρ, (tbl0, (inpE.eval ρ,
      (pqAtomicOps.eval (.pbytesToBytes 32) (inpE.eval ρ).1,
       pqAtomicOps.eval (.pbytesToBytes 32) (inpE.eval ρ).2)))) := by
    have := mem_gsupp_comp_ret (I := Ai.toIface) hv0
    simpa [eval_letE, aop, Expr.eval, Env.get, Expr.v0, hTbl] using this
  refine elim_gsupp_comp_bind (I := Ai.toIface) hout fun srch hsrch hout => ?_
  have ⟨hHitV, _, hPathM⟩ := avlSearchPair32C_gsupp_inv (I := Ai.toIface) A cap
    (V := .prod (PB 32) (PB 32))
    (PK := fun (p : List (BitVec 8) × List (BitVec 8)) => p.1.length ≤ L_key ∧ p.2.length ≤ L_key)
    (PV := Pair32Bytes32)
    hsrch (by simp [Expr.eval, Env.get, Expr.v0, hv0_eq]) ht
  cases hhit : srch.1 with
  | none =>
    exact roRootShadowStepMiss_preserves Ai A cap hv0_eq ht hInp hPathM
      (mem_gsupp_caseOpt_none (I := Ai.toIface) (by simp [Expr.eval, Env.get, Expr.v0, hhit]) hout)
  | some kp =>
    have hout := mem_gsupp_caseOpt_some (I := Ai.toIface) (v := kp)
      (by simp [Expr.eval, Env.get, Expr.v0, hhit]) hout
    have hout_eq : out = (kp, (rootListE.eval ρ, tbl0)) := by
      have := mem_gsupp_comp_ret (I := Ai.toIface) hout
      simpa [Expr.eval, Env.get, Expr.v0, Expr.v2, hv0_eq] using this
    rw [hout_eq]
    exact ⟨hHitV kp hhit, ht.mono (Nat.le_refl L_key) (Nat.le_succ m) (by omega),
      fun _ hmem => Or.inl hmem⟩

end Preservation

/-! ## 4. Non-Vacuity & Satisfiability Witnesses (`w = 64` and `w = 192, n = 2 ^ 130`) -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
