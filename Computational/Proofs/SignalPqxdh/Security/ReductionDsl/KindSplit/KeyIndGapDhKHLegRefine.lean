/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine -- proof-setup: allow-public-import

/-!
# Refinement of the Hoisted `KeyInd` Gap-DH Session Legs (E8 lane A1)

Under `primElimL gapDhOracleSpec P`, each hoisted `KeyIndGapDhKH` leg agrees with its `KeyIndGapDhK`
original when the simulator state is related by `liftSm P` / `liftSt P`; the output state is
related the same way.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec gapDhOracleSpec
  Setup xeddsaVerifyRef)
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface)

/-! ## Coin-drop relation and base-key invariant -/

@[expose] def coinImplX {ι : Type} (X : OracleSpec.{0, 0} ι) :
    QueryImpl unifSpec (OracleComp (PrimBaseSpec + X)) :=
  fun n => query (spec := PrimBaseSpec + X) (.inl (.inl n))

/-- Relational refinement allowing the right-hand (unhoisted) computation to draw unused uniform
coins via `coinImplX X` before returning the same result as the left-hand (hoisted) computation. -/
inductive CoinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} :
    {α : Type} → OracleComp (PrimBaseSpec + X) α → OracleComp (PrimBaseSpec + X) α → Prop
  | refl {α : Type} (m : OracleComp (PrimBaseSpec + X) α) : CoinDropRel m m
  | dropUnif {α β : Type} (u : ProbComp β) (m₁ m₂ : OracleComp (PrimBaseSpec + X) α) :
      CoinDropRel m₁ m₂ → CoinDropRel m₁ (simulateQ (coinImplX X) u >>= fun _ => m₂)
  | bind {α β : Type} (c : OracleComp (PrimBaseSpec + X) β)
      (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α) :
      (∀ x ∈ support c, CoinDropRel (k₁ x) (k₂ x)) →
      CoinDropRel (c >>= k₁) (c >>= k₂)
  | trans {α : Type} (m₁ m₂ m₃ : OracleComp (PrimBaseSpec + X) α) :
      CoinDropRel m₁ m₂ → CoinDropRel m₂ m₃ → CoinDropRel m₁ m₃

theorem CoinDropRel.of_eq {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : m₁ = m₂) : CoinDropRel m₁ m₂ :=
  h ▸ CoinDropRel.refl m₁

theorem CoinDropRel.map {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type} (f : α → β)
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : CoinDropRel m₁ m₂) :
    CoinDropRel (f <$> m₁) (f <$> m₂) := by
  induction h with
  | refl m => exact .refl (f <$> m)
  | dropUnif u m₁ m₂ _ ih =>
    rw [map_bind]
    exact .dropUnif u (f <$> m₁) (f <$> m₂) ih
  | bind c k₁ k₂ _ ih =>
    rw [map_bind, map_bind]
    exact .bind c (fun x => f <$> k₁ x) (fun x => f <$> k₂ x) ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem CoinDropRel.bind_left {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    {c₁ c₂ : OracleComp (PrimBaseSpec + X) β}
    (hc : CoinDropRel c₁ c₂) (k : β → OracleComp (PrimBaseSpec + X) α) :
    CoinDropRel (c₁ >>= k) (c₂ >>= k) := by
  induction hc with
  | refl c => exact .refl (c >>= k)
  | dropUnif u m₁ m₂ _ ih => rw [bind_assoc]; exact .dropUnif u _ _ ih
  | bind c g₁ g₂ _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .bind c (fun y => g₁ y >>= k) (fun y => g₂ y >>= k) ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem probComp_support_nonempty {β : Type} (u : ProbComp β) : ∃ b, b ∈ support u := by
  induction u using OracleComp.inductionOn with
  | pure b => exact ⟨b, by simp⟩
  | query_bind n k ih =>
    obtain ⟨b, hb⟩ := ih (0 : Fin (n + 1))
    refine ⟨b, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨0, by simp, hb⟩

theorem coinImplX_support_nonempty {ι : Type} (X : OracleSpec.{0, 0} ι) {β : Type}
    (u : ProbComp β) : ∃ b, b ∈ support (simulateQ (coinImplX X) u) := by
  induction u using OracleComp.inductionOn with
  | pure b => exact ⟨b, by simp⟩
  | query_bind n k ih =>
    obtain ⟨b, hb⟩ := ih (0 : Fin (n + 1))
    refine ⟨b, ?_⟩
    simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rw [mem_support_bind_iff]
    exact ⟨0, by simp, hb⟩

theorem CoinDropRel.support_subset {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : CoinDropRel m₁ m₂) :
    support m₁ ⊆ support m₂ := by
  induction h with
  | refl _ => exact Set.Subset.rfl
  | dropUnif u _ m₂ _ ih =>
    intro x hx
    obtain ⟨b, hb⟩ := coinImplX_support_nonempty X u
    rw [mem_support_bind_iff]
    exact ⟨b, hb, ih hx⟩
  | bind c k₁ k₂ _ ih =>
    intro x hx
    rw [mem_support_bind_iff] at hx ⊢
    obtain ⟨y, hy, hx'⟩ := hx
    exact ⟨y, hy, ih y hy hx'⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem CoinDropRel.bind_rel {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    {c₁ c₂ : OracleComp (PrimBaseSpec + X) β}
    {k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α}
    (hc : CoinDropRel c₁ c₂)
    (hk : ∀ x ∈ support c₂, CoinDropRel (k₁ x) (k₂ x)) :
    CoinDropRel (c₁ >>= k₁) (c₂ >>= k₂) :=
  CoinDropRel.trans _ (c₂ >>= k₁) _ (hc.bind_left k₁) (.bind c₂ k₁ k₂ hk)

/-! ## Relational stepping lemmas for `simulateQ` of `Comp.eval` -/

section Framework

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} (so : QueryImpl T (OracleComp T'))

theorem ref_bind {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (g : t.denote → t.denote) (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (c' : Comp O I Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : g <$> simulateQ so (c.eval env) = simulateQ so (c'.eval env'))
    (h2 : ∀ x, f <$> simulateQ so (k.eval (.cons x env)) =
      simulateQ so (k'.eval (.cons (g x) env'))) :
    f <$> simulateQ so ((Comp.bind c k).eval env) =
      simulateQ so ((Comp.bind c' k').eval env') := by
  simp only [Comp.eval, simulateQ_bind, map_bind, ← h1, bind_map_left]
  exact congrArg _ (funext h2)

theorem ref_bind_eq {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (c' : Comp O I Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : simulateQ so (c.eval env) = simulateQ so (c'.eval env'))
    (h2 : ∀ x, f <$> simulateQ so (k.eval (.cons x env)) =
      simulateQ so (k'.eval (.cons x env'))) :
    f <$> simulateQ so ((Comp.bind c k).eval env) =
      simulateQ so ((Comp.bind c' k').eval env') := by
  simp only [Comp.eval, simulateQ_bind, map_bind, ← h1]
  exact congrArg _ (funext h2)

theorem ref_let {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (g : t.denote → t.denote) (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (e' : Expr O Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : e'.eval env' = g (e.eval env))
    (h2 : f <$> simulateQ so (k.eval (.cons (e.eval env) env)) =
      simulateQ so (k'.eval (.cons (g (e.eval env)) env'))) :
    f <$> simulateQ so ((Comp.bind (Comp.ret e) k).eval env) =
      simulateQ so ((Comp.bind (Comp.ret e') k').eval env') := by
  simp only [Comp.eval, pure_bind, h1]
  exact h2

theorem ref_let_eq {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (e' : Expr O Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : e'.eval env' = e.eval env)
    (h2 : f <$> simulateQ so (k.eval (.cons (e.eval env) env)) =
      simulateQ so (k'.eval (.cons (e.eval env) env'))) :
    f <$> simulateQ so ((Comp.bind (Comp.ret e) k).eval env) =
      simulateQ so ((Comp.bind (Comp.ret e') k').eval env') := by
  simp only [Comp.eval, pure_bind, h1]
  exact h2

theorem ref_ret {Γ Γ' : List (Ty S)} {u : Ty S} (f : u.denote → u.denote)
    (e : Expr O Γ u) (e' : Expr O Γ' u) (env : Env Γ) (env' : Env Γ')
    (h : f (e.eval env) = e'.eval env') :
    f <$> simulateQ so ((Comp.ret (I := I) e).eval env) =
      simulateQ so ((Comp.ret (I := I) e').eval env') := by
  simp only [Comp.eval, simulateQ_pure, map_pure, h]

theorem ref_ite {Γ Γ' : List (Ty S)} {u : Ty S} (f : u.denote → u.denote)
    (b : Expr O Γ .bool) (c d : Comp O I Γ u) (b' : Expr O Γ' .bool) (c' d' : Comp O I Γ' u)
    (env : Env Γ) (env' : Env Γ') (hb : b'.eval env' = b.eval env)
    (ht : b.eval env = true →
      f <$> simulateQ so (c.eval env) = simulateQ so (c'.eval env'))
    (he : b.eval env = false →
      f <$> simulateQ so (d.eval env) = simulateQ so (d'.eval env')) :
    f <$> simulateQ so ((Comp.ite b c d).eval env) =
      simulateQ so ((Comp.ite b' c' d').eval env') := by
  simp only [Comp.eval, hb]
  cases hc : b.eval env
  · simpa only [Bool.false_eq_true, ↓reduceIte] using he hc
  · simpa only [↓reduceIte] using ht hc

theorem ref_caseOpt {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (g : t.denote → t.denote) (o : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (o' : Expr O Γ' (.opt t)) (n' : Comp O I Γ' u)
    (s' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (ho : o'.eval env' = (o.eval env).map g)
    (hn : o.eval env = none → f <$> simulateQ so (n.eval env) = simulateQ so (n'.eval env'))
    (hs : ∀ x, o.eval env = some x → f <$> simulateQ so (s.eval (.cons x env)) =
      simulateQ so (s'.eval (.cons (g x) env'))) :
    f <$> simulateQ so ((Comp.caseOpt o n s).eval env) =
      simulateQ so ((Comp.caseOpt o' n' s').eval env') := by
  simp only [Comp.eval]
  rw [ho]
  cases hc : o.eval env with
  | none => exact hn hc
  | some x => exact hs x hc

theorem ref_caseOpt_eq {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (o : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (o' : Expr O Γ' (.opt t)) (n' : Comp O I Γ' u)
    (s' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (ho : o'.eval env' = o.eval env)
    (hn : o.eval env = none → f <$> simulateQ so (n.eval env) = simulateQ so (n'.eval env'))
    (hs : ∀ x, o.eval env = some x → f <$> simulateQ so (s.eval (.cons x env)) =
      simulateQ so (s'.eval (.cons x env'))) :
    f <$> simulateQ so ((Comp.caseOpt o n s).eval env) =
      simulateQ so ((Comp.caseOpt o' n' s').eval env') := by
  simp only [Comp.eval]
  rw [ho]
  cases hc : o.eval env with
  | none => exact hn hc
  | some x => exact hs x hc

/-- A right-hand bind whose head is deterministic under `so`. -/
theorem ref_pureR {Γ' : List (Ty S)} {t u : Ty S} {α : Type} (f : α → u.denote)
    (m : OracleComp T' α) (c' : Comp O I Γ' t) (k' : Comp O I (t :: Γ') u) (env' : Env Γ')
    (a : t.denote) (h1 : simulateQ so (c'.eval env') = pure a)
    (h2 : f <$> m = simulateQ so (k'.eval (.cons a env'))) :
    f <$> m = simulateQ so ((Comp.bind c' k').eval env') := by
  simp only [Comp.eval, simulateQ_bind, h1, pure_bind]
  exact h2

/-- A right-hand `let`. -/
theorem ref_letR {Γ' : List (Ty S)} {t u : Ty S} {α : Type} (f : α → u.denote)
    (m : OracleComp T' α) (e' : Expr O Γ' t) (k' : Comp O I (t :: Γ') u) (env' : Env Γ')
    (h2 : f <$> m = simulateQ so (k'.eval (.cons (e'.eval env') env'))) :
    f <$> m = simulateQ so ((Comp.bind (Comp.ret e') k').eval env') := by
  simp only [Comp.eval, pure_bind]
  exact h2

/-- `ref_let` with the bound value generalised (keeps environments atomic). -/
theorem ref_letG {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (g : t.denote → t.denote) (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (e' : Expr O Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : e'.eval env' = g (e.eval env))
    (h2 : ∀ a, f <$> simulateQ so (k.eval (.cons a env)) =
      simulateQ so (k'.eval (.cons (g a) env'))) :
    f <$> simulateQ so ((Comp.bind (Comp.ret e) k).eval env) =
      simulateQ so ((Comp.bind (Comp.ret e') k').eval env') :=
  ref_let so f g e k e' k' env env' h1 (h2 _)

/-- `ref_let_eq` with the bound value generalised. -/
theorem ref_letG_eq {Γ Γ' : List (Ty S)} {t u : Ty S} (f : u.denote → u.denote)
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (e' : Expr O Γ' t)
    (k' : Comp O I (t :: Γ') u) (env : Env Γ) (env' : Env Γ')
    (h1 : e'.eval env' = e.eval env)
    (h2 : ∀ a, f <$> simulateQ so (k.eval (.cons a env)) =
      simulateQ so (k'.eval (.cons a env'))) :
    f <$> simulateQ so ((Comp.bind (Comp.ret e) k).eval env) =
      simulateQ so ((Comp.bind (Comp.ret e') k').eval env') :=
  ref_let_eq so f e k e' k' env env' h1 (h2 _)

end Framework

/-! ## Context-independence of shared subcomputations -/

open _root_.SignalPqxdh.LegacyCosted (B U32 pqSig pqxdhOps pqPrimIface pqGapDhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_pure')
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bindV caseOptV computeOptPosInitC
  computePosC drKeyTy eCaseOpt eCaseSum eFind ephSidMatchesE fgPatchEntryTy fgPosTy gPrim initQTy
  initSidE isSomeE keyIndRespTy keyIndSessionEntryTy keyIndStateTy letV nat2Eq natEq optFst optSnd
  pa2DhFlag pa2EphTarget pa2U params2Ty qKemEncaps qSigVerify qX25519Base rHdr rInitUnfresh rNone
  sBytes32 seUpd simTy smFgL smLog smMk smPows smRaw smUpd stPrin stSpks stOpks stSess stUpd v
  paramsTy paU paDhFlag paOpkMode paEphIdx buIkB buSpkB buOpkB buPqspkB buSpkSig buPqspkSig
  lenB takeKB encEC encKEM koskBundleOkPowsC resolveSigPkC findHonestC isGameSpkC isGameOpkC
  isAdvPowsE orE eqB eAny eLet anyMV findMV qPow8 peIkAPk sbSpkPk oeOpkPk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy seqFgEntryTy fgPatchShadowC initiateGdh2ShadowB
  initiateGdhActiveShadowInnerB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval' findHonest_refine resolveSigPk_refine honestPeer_refine
  checkProv_refine bundleP8_elim koskBundleOkPows_refine lookupSpkSk_refine
  simulateQ_findML simulateQ_anyML qPow8_eval_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  gPrim_refine liftSm chooseInitRand_refine stPrin_lift simulateQ_primElimL_embedPrim
  embedPrim_query)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine (
  sessSidAny_lift)

section Shared

variable {Γ Γ' : List PT}

theorem qSigVerify_eval_congr (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64))))
    (e' : Expr pqxdhOps Γ' (.prod (B 32) (.prod (B m) (B 64)))) (env : Env Γ) (env' : Env Γ')
    (h : e.eval env = e'.eval env') : (qSigVerify m e).eval env = (qSigVerify m e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (.prod (B 32) (.prod (B m) (B 64))))
      (env₀ : Env Γ₀), (qSigVerify m e₀).eval env₀ =
        (qSigVerify m (Γ := [.prod (B 32) (.prod (B m) (B 64))]) (.var .zero)).eval
          (Env.cons (e₀.eval env₀) Env.nil) := fun _ _ => rfl
  rw [hc e env, hc e' env', h]

theorem qKemEncaps_eval_congr (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32)))
    (e' : Expr pqxdhOps Γ' (.prod (B 1568) (B 32))) (env : Env Γ) (env' : Env Γ')
    (h : e.eval env = e'.eval env') : (qKemEncaps e).eval env = (qKemEncaps e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (.prod (B 1568) (B 32))) (env₀ : Env Γ₀),
      (qKemEncaps e₀).eval env₀ =
        (qKemEncaps (Γ := [.prod (B 1568) (B 32)]) (.var .zero)).eval
          (Env.cons (e₀.eval env₀) Env.nil) := fun _ _ => rfl
  rw [hc e env, hc e' env', h]

theorem qX25519Base_eval_congr (e : Expr pqxdhOps Γ (B 32)) (e' : Expr pqxdhOps Γ' (B 32))
    (env : Env Γ) (env' : Env Γ') (h : e.eval env = e'.eval env') :
    (qX25519Base e).eval env = (qX25519Base e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (B 32)) (env₀ : Env Γ₀),
      (qX25519Base e₀).eval env₀ =
        (qX25519Base (Γ := [B 32]) (.var .zero)).eval (Env.cons (e₀.eval env₀) Env.nil) :=
    fun _ _ => rfl
  rw [hc e env, hc e' env', h]

theorem sBytes32_eval_congr (env : Env Γ) (env' : Env Γ') :
    (gPrim (sBytes32 (Γ := Γ))).eval env = (gPrim (sBytes32 (Γ := Γ'))).eval env' := rfl

theorem computePos_congr (a b c d : Expr pqxdhOps Γ (B 32)) (a' b' c' d' : Expr pqxdhOps Γ' (B 32))
    (env : Env Γ) (env' : Env Γ') (ha : a.eval env = a'.eval env')
    (hb : b.eval env = b'.eval env') (hc : c.eval env = c'.eval env')
    (hd : d.eval env = d'.eval env') :
    (computePosC a b c d).eval env = (computePosC a' b' c' d').eval env' := by
  have hcan : ∀ {Γ₀ : List PT} (a₀ b₀ c₀ d₀ : Expr pqxdhOps Γ₀ (B 32)) (env₀ : Env Γ₀),
      (computePosC a₀ b₀ c₀ d₀).eval env₀ =
        (computePosC (Γ := [B 32, B 32, B 32, B 32]) (.var .zero) (.var (.succ .zero))
          (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
          (Env.cons (a₀.eval env₀) (Env.cons (b₀.eval env₀) (Env.cons (c₀.eval env₀)
            (Env.cons (d₀.eval env₀) Env.nil)))) := fun _ _ _ _ _ => rfl
  rw [hcan a b c d env, hcan a' b' c' d' env', ha, hb, hc, hd]

theorem computeOptPosInit_congr (a b : Expr pqxdhOps Γ (B 32))
    (o : Expr pqxdhOps Γ (.opt (.prod U32 (B 32)))) (a' b' : Expr pqxdhOps Γ' (B 32))
    (o' : Expr pqxdhOps Γ' (.opt (.prod U32 (B 32)))) (env : Env Γ) (env' : Env Γ')
    (ha : a.eval env = a'.eval env') (hb : b.eval env = b'.eval env')
    (ho : o.eval env = o'.eval env') :
    (computeOptPosInitC a b o).eval env = (computeOptPosInitC a' b' o').eval env' := by
  have hcan : ∀ {Γ₀ : List PT} (a₀ b₀ : Expr pqxdhOps Γ₀ (B 32))
      (o₀ : Expr pqxdhOps Γ₀ (.opt (.prod U32 (B 32)))) (env₀ : Env Γ₀),
      (computeOptPosInitC a₀ b₀ o₀).eval env₀ =
        (computeOptPosInitC (Γ := [B 32, B 32, .opt (.prod U32 (B 32))]) (.var .zero)
          (.var (.succ .zero)) (.var (.succ (.succ .zero)))).eval
          (Env.cons (a₀.eval env₀) (Env.cons (b₀.eval env₀) (Env.cons (o₀.eval env₀) Env.nil))) :=
    fun _ _ _ _ => rfl
  rw [hcan a b o env, hcan a' b' o' env', ha, hb, ho]

/-- Canonical context for `fgPatchShadowC`. -/
abbrev fgPatchCtx : List PT :=
  [fgPosTy, fgPosTy, fgPosTy, .opt fgPosTy, B 32, .list fgPatchEntryTy, .list seqFgEntryTy, .nat]

theorem fgPatchShadow_eval_eq (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy) (p3 : Var Γ₃ fgPosTy)
    (p4 : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy)) (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) (env : Env Δ) :
    (fgPatchShadowC kFg p1 p2 p3 p4 ss fgL fgSess ctr).eval env =
      (fgPatchShadowC (Γ₁ := fgPatchCtx) (Γ₂ := fgPatchCtx) (Γ₃ := fgPatchCtx)
        (Γ₄ := fgPatchCtx) (Γ₅ := fgPatchCtx) (Δ := fgPatchCtx) kFg
        .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))
        (.succ (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))).eval
        (Env.cons ((v p1).eval env) (Env.cons ((v p2).eval env) (Env.cons ((v p3).eval env)
          (Env.cons ((v p4).eval env) (Env.cons ((v ss).eval env) (Env.cons (fgL.eval env)
            (Env.cons (fgSess.eval env) (Env.cons (ctr.eval env) Env.nil)))))))) := rfl

theorem fgPatchShadow_congr (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ' : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ']
    (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy) (p3 : Var Γ₃ fgPosTy)
    (p4 : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy)) (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat)
    (p1' : Var Γ₁' fgPosTy) (p2' : Var Γ₂' fgPosTy) (p3' : Var Γ₃' fgPosTy)
    (p4' : Var Γ₄' (.opt fgPosTy)) (ss' : Var Γ₅' (B 32))
    (fgL' : Expr pqxdhOps Δ' (.list fgPatchEntryTy))
    (fgSess' : Expr pqxdhOps Δ' (.list seqFgEntryTy)) (ctr' : Expr pqxdhOps Δ' .nat)
    (env : Env Δ) (env' : Env Δ')
    (h1 : (v p1).eval env = (v p1').eval env') (h2 : (v p2).eval env = (v p2').eval env')
    (h3 : (v p3).eval env = (v p3').eval env') (h4 : (v p4).eval env = (v p4').eval env')
    (h5 : (v ss).eval env = (v ss').eval env') (h6 : fgL.eval env = fgL'.eval env')
    (h7 : fgSess.eval env = fgSess'.eval env') (h8 : ctr.eval env = ctr'.eval env') :
    (fgPatchShadowC kFg p1 p2 p3 p4 ss fgL fgSess ctr).eval env =
      (fgPatchShadowC kFg p1' p2' p3' p4' ss' fgL' fgSess' ctr').eval env' := by
  rw [fgPatchShadow_eval_eq kFg p1 p2 p3 p4 ss fgL fgSess ctr env,
    fgPatchShadow_eval_eq kFg p1' p2' p3' p4' ss' fgL' fgSess' ctr' env', h1, h2, h3, h4, h5, h6,
    h7, h8]

end Shared

/-! ## Session legs -/

section Legs

variable (P : Primitives) (S : Setup) (f : KeyIndKFuels)

theorem prinFindX_congr (K : Nat) {Γ₁ Γ₂ Γ₁' Γ₂' Δ Δ' : List PT}
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (x' : Var Γ₂' initQTy) [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hx : ((v x').eval env').1 = ((v x).eval env).1) :
    (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x))).eval env =
      (eFind K (stPrin (v st')) fun e => natEq (.fst (v e)) (.fst (v x'))).eval env' := by
  simp only [Expr.eval] at hPrin
  simp only [eFind, natEq, Expr.eval, hPrin]
  refine congrArg (List.find? · _) (funext fun e => ?_)
  simp only [v_eval_cons', hx]
  rfl

/-- Definitional unfolding of `Expr.eval` and the DSL accessors (no hypotheses). -/
local macro "evd" : tactic => `(tactic| (try dsimp only [Expr.eval, v_eval_cons', v_zero_eval',
  rNone, rHdr, rInitUnfresh, isSomeE, optSnd, optFst, smPows, smFgL, eCaseOpt, eCaseSum, initSidE,
  ephSidMatchesE, nat2Eq, natEq, smUpd, smMk, pa2U, pa2DhFlag, pa2EphTarget, paU, paDhFlag,
  paOpkMode, paEphIdx, stSess, ↓reduceIte]))

set_option hygiene false in
/-- Evaluation normaliser for the leg refinements (uses the leg hypotheses by name). -/
local macro "ev" : tactic => `(tactic| (evd <;> (try simp only [Expr.eval, v_eval_cons',
  v_zero_eval', hpa, hsm, hbSt, hfg, hx, liftSm, liftSt, liftSe, List.map_cons,
    Bool.false_eq_true, ↓reduceIte]) <;> try rfl))

set_option hygiene false in
/-- A `rNone` early return on both sides. -/
local macro "rnone" : tactic => `(tactic| (refine ref_ret _ _ _ _ _ _ ?_; ev))

/-- The simulator-state update at the end of an initiator leg. -/
@[expose] def smVE {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] (sm : Var Γ₁ simTy) (bSt : Var Γ₂ keyIndStateTy) (sI : Var Γ₃ keyIndSessionEntryTy)
    (dk : Var Γ₄ drKeyTy) (fgL : Var Γ₅ (.list fgPatchEntryTy)) : Expr pqxdhOps Δ simTy :=
  smUpd (v sm) (base := stUpd (v bSt) (sess := .cons (seUpd (v sI) (drRand := v dk))
    (stSess (v bSt)))) (fgL := v fgL)

theorem smVE_lift {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ' : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ']
    (sm : Var Γ₁ simTy) (bSt : Var Γ₂ keyIndStateTy) (sI : Var Γ₃ keyIndSessionEntryTy)
    (dk : Var Γ₄ drKeyTy) (fgL : Var Γ₅ (.list fgPatchEntryTy))
    (sm' : Var Γ₁' simTy) (bSt' : Var Γ₂' keyIndStateTy) (sI' : Var Γ₃' keyIndSessionEntryTy)
    (dk' : Var Γ₄' drKeyTy) (fgL' : Var Γ₅' (.list fgPatchEntryTy)) (env : Env Δ) (env' : Env Δ')
    (hsm : (v sm').eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt').eval env' = liftSt P ((v bSt).eval env))
    (hs : (v sI').eval env' = liftSe P ((v sI).eval env))
    (hd : (v dk').eval env' = (v dk).eval env) (hf : (v fgL').eval env' = (v fgL).eval env) :
    (smVE sm' bSt' sI' dk' fgL').eval env' = liftSm P ((smVE sm bSt sI dk fgL).eval env) := by
  simp only [smVE, smUpd, smMk, smRaw, smLog, smPows, Expr.eval, hsm, hbSt, hs,
    hd, hf]
  rfl

/-- All honest public keys in `bSt` are `P.x25519Base` outputs, and all entries in `pows` have
second projection `P.pow8 (P.x25519Base _)`. -/
@[expose] def BaseKeysInv (bSt : keyIndStateTy.denote)
    (pows : List (Bytes × Bytes)) : Prop :=
  (∀ kv ∈ bSt.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ bSt.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ bSt.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ pows, ∃ sk, kv.2 = P.pow8 (P.x25519Base sk))

private theorem sigVerify_len_64 (hP : CryptoWellFormedPrimitivesδ P) {pk msg sig : Bytes}
    (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

private theorem findML_pure_eval {α : Type} (g : α → Bool) :
    ∀ l : List α,
      _root_.ReductionDsl.findML (m := OracleComp PrimBaseSpec) (fun x => pure (g x)) l =
        pure (l.find? g)
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.findML, pure_bind, List.find?]
    cases h : g x
    · exact findML_pure_eval g xs
    · rfl

private theorem anyML_pure_eval {α : Type} (g : α → Bool) :
    ∀ l : List α,
      _root_.ReductionDsl.anyML (m := OracleComp PrimBaseSpec) (fun x => pure (g x)) l =
        pure (l.any g)
  | [] => by simp [_root_.ReductionDsl.anyML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.anyML, pure_bind, List.any_cons]
    cases h : g x
    · simpa using anyML_pure_eval g xs
    · simp

private theorem findML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) (l : List α) :
    _root_.ReductionDsl.findML f l = pure (l.find? g) := by
  have : f = fun x => pure (g x) := funext hf
  rw [this]; exact findML_pure_eval g l

private theorem anyML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) (l : List α) :
    _root_.ReductionDsl.anyML f l = pure (l.any g) := by
  have : f = fun x => pure (g x) := funext hf
  rw [this]; exact anyML_pure_eval g l

private theorem simulateQ_primElimL_gPrim_sBytes32 {Γ₀ : List PT} (env₀ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P) ((gPrim (sBytes32 (Γ := Γ₀))).eval env₀) =
      simulateQ (coinImplX gapDhOracleSpec)
        (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.samp .bytes32 ()) := by
  rw [gPrim_eval, simulateQ_primElimL_embedPrim]
  change _root_.SignalPqxdh.Security.embedPrim (spec := gapDhOracleSpec)
      (simulateQ (primElim0 P)
        (simulateQ _root_.SignalPqxdh.LegacyCosted.pqPrimIface.fwdU
          (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.samp .bytes32 ()))) = _
  generalize _root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.samp .bytes32 () = u
  induction u using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    have hstep :
        simulateQ _root_.SignalPqxdh.LegacyCosted.pqPrimIface.fwdU
          (liftM (unifSpec.query n) >>= k) =
        liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
          fun x => simulateQ _root_.SignalPqxdh.LegacyCosted.pqPrimIface.fwdU (k x) := by
      rw [simulateQ_bind]
      simp only [_root_.SignalPqxdh.LegacyCosted.pqPrimIface, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rfl
    rw [hstep, simulateQ_bind, _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_bind']
    have hq :
        _root_.SignalPqxdh.Security.embedPrim (spec := gapDhOracleSpec)
          (simulateQ (primElim0 P) (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)))) =
        liftM (OracleSpec.query (spec := PrimBaseSpec + gapDhOracleSpec) (Sum.inl (Sum.inl n))) := by
      unfold _root_.SignalPqxdh.Security.embedPrim
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        primElim0]
      rfl
    rw [hq, simulateQ_bind]
    simp only [simulateQ_query, coinImplX, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact congrArg _ (funext ih)

private theorem qSigVerify_primElimL (m : ℕ+) {Γ₀ : List PT}
    (e : Expr pqxdhOps Γ₀ (.prod (B 32) (.prod (B m) (B 64)))) (env₀ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P) ((gPrim (qSigVerify m e)).eval env₀) =
      pure (P.sigVerify (e.eval env₀).1 (e.eval env₀).2.1 (e.eval env₀).2.2) := by
  rw [gPrim_eval, simulateQ_primElimL_embedPrim]
  simp [qSigVerify, Comp.eval, _root_.SignalPqxdh.LegacyCosted.pqPrimIface,
    _root_.SignalPqxdh.LegacyCosted.PTag.enc, _root_.SignalPqxdh.LegacyCosted.PTag.dec,
    primElim0, KeyIndPrimElim.primVal,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure']

private theorem qKemEncaps_primElimL {Γ₀ : List PT}
    (e : Expr pqxdhOps Γ₀ (.prod (B 1568) (B 32))) (env₀ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P) ((gPrim (qKemEncaps e)).eval env₀) =
      pure (P.kemEncaps (e.eval env₀).1 (e.eval env₀).2) := by
  rw [gPrim_eval, simulateQ_primElimL_embedPrim]
  simp [qKemEncaps, Comp.eval, _root_.SignalPqxdh.LegacyCosted.pqPrimIface,
    _root_.SignalPqxdh.LegacyCosted.PTag.enc, _root_.SignalPqxdh.LegacyCosted.PTag.dec,
    primElim0, KeyIndPrimElim.primVal,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure']

private theorem resolveSigPk_primElimL (K : ℕ) {Γ₁ Δ₀ : List PT} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ keyIndStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (env₀ : Env Δ₀) :
    ∃ sigPk : Bytes,
      simulateQ (primElimL gapDhOracleSpec P) ((gPrim (resolveSigPkC S K st ik)).eval env₀) =
        pure sigPk := by
  rw [gPrim_eval, simulateQ_primElimL_embedPrim]
  simp only [resolveSigPkC, findHonestC, letV, bindV, findMV, Comp.eval, pure_bind,
    simulateQ_bind, simulateQ_findML]
  rw [findML_eq_pure (fun e => P.pow8 (ik.eval env₀) == P.pow8 e.2.2.1) (fun e => by
    rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, simulateQ_pure]
    simp only [eqB, Expr.eval, v_eval_cons', v_zero_eval']; rfl)]
  simp only [pure_bind, simulateQ_pure,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure']
  exact ⟨_, rfl⟩

private theorem bind_resolveSigPk_primElimL {α : Type} (K : ℕ) {Γ₁ Δ₀ : List PT} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ keyIndStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (env₀ : Env Δ₀)
    (k : (B 32).denote → OracleComp (PrimBaseSpec + gapDhOracleSpec) α)
    (r : OracleComp (PrimBaseSpec + gapDhOracleSpec) α)
    (hk : ∀ sigPk : (B 32).denote, k sigPk = r) :
    (simulateQ (primElimL gapDhOracleSpec P) ((gPrim (resolveSigPkC S K st ik)).eval env₀) >>= k) =
      r := by
  obtain ⟨sigPk, h⟩ := resolveSigPk_primElimL P S K st ik env₀
  rw [h, pure_bind, hk sigPk]

private theorem orE_eval_loc {Γ₀ : List PT} (a b : Expr pqxdhOps Γ₀ .bool) (ρ : Env Γ₀) :
    (orE a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  simp only [orE, Expr.eval]
  cases a.eval ρ <;> rfl

private theorem isSomeE_eval_loc {τ : PT} {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (.opt τ))
    (ρ : Env Γ₀) :
    (isSomeE e).eval ρ = (e.eval ρ).isSome := by
  simp only [isSomeE, Expr.eval]
  cases e.eval ρ <;> rfl

private theorem koskBundleOkPows_primElimL (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ)
    {Γ₁ Γ₂ Δ₀ : List PT} [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀]
    (st : Var Γ₁ keyIndStateTy) (pows : Expr pqxdhOps Δ₀ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.bundleT) (env₀ : Env Δ₀)
    (hInv : BaseKeysInv P ((v st).eval env₀) (pows.eval env₀)) :
    ∃ ok : Bool,
      simulateQ (primElimL gapDhOracleSpec P)
        ((gPrim (koskBundleOkPowsC S K st pows bu)).eval env₀) = pure ok ∧
      (ok = true →
        ((v bu).eval env₀).1.length = 32 ∧
        ((v bu).eval env₀).2.2.1.length = 32 ∧
        ∀ p, ((v bu).eval env₀).2.2.2.2.1 = some p → p.2.length = 32) := by
  rw [gPrim_eval, simulateQ_primElimL_embedPrim]
  simp only [koskBundleOkPowsC, findHonestC, isGameSpkC, isGameOpkC,
    letV, bindV, caseOptV, findMV, anyMV, Comp.eval, pure_bind, simulateQ_bind,
    simulateQ_findML, simulateQ_anyML]
  rw [findML_eq_pure (fun e => P.pow8 ((buIkB (v bu)).eval env₀) == P.pow8 e.2.2.1) (fun e => by
    rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, simulateQ_pure]
    simp only [eqB, Expr.eval, v_eval_cons', v_zero_eval']; rfl)]
  rw [pure_bind, qPow8_eval_elim, pure_bind]
  rw [anyML_eq_pure (fun e => P.pow8 e.2.2.1 == P.pow8 ((buSpkB (v bu)).eval env₀)) (fun e => by
    rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, simulateQ_pure]
    simp only [eqB, Expr.eval, v_eval_cons', v_zero_eval']; rfl)]
  rw [pure_bind, qPow8_eval_elim, pure_bind]
  have hAdvLen : ∀ {pk : Bytes},
      ((pows.eval env₀).take K).any (fun kv => kv.2 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hInv.2.2.2 kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  have hPrinLen : ∀ (pk : Bytes) (e : ℕ × _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy.denote),
      (((v st).eval env₀).2.1.take (min K S.N_dh)).find?
        (fun e => P.pow8 pk == P.pow8 e.2.2.1) = some e → pk.length = 32 := by
    intro pk e hFind
    have hmem := List.mem_of_mem_take (List.mem_of_find?_eq_some hFind)
    have heq := List.find?_some hFind
    obtain ⟨sk, hsk⟩ := hInv.1 _ hmem
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact beq_iff_eq.mp heq)
  have hSpkLen : ∀ {pk : Bytes},
      (((v st).eval env₀).2.2.1.take (min K S.N_dh)).any
        (fun e => P.pow8 e.2.2.1 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hInv.2.1 kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  have hOpkLen : ∀ {pk : Bytes},
      (((v st).eval env₀).2.2.2.1.take (min K S.N_dh)).any
        (fun e => P.pow8 e.2.2.1 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hInv.2.2.1 kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  simp only [Expr.eval, v_eval_cons']
  cases hbuOpk : ((v bu).eval env₀).2.2.2.2.1 with
  | none =>
    dsimp only []
    simp only [simulateQ_pure, pure_bind,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure']
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [orE_eval_loc, isSomeE_eval_loc, isAdvPowsE, eLet, eAny, eqB,
      Expr.eval, v_eval_cons', v_zero_eval', Bool.and_eq_true, Bool.or_eq_true]
      at hok
    refine ⟨?_, ?_, fun p hp => by cases hp⟩
    · rcases hok.1.1 with hF | hA
      · obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp hF
        exact hPrinLen _ _ hf
      · exact hAdvLen hA
    · rcases hok.1.2 with hG | hA
      · exact hSpkLen hG
      · exact hAdvLen hA
  | some p =>
    dsimp only []
    simp only [simulateQ_bind, simulateQ_anyML]
    rw [anyML_eq_pure (fun e => P.pow8 e.2.2.1 == P.pow8 p.2) (fun e => by
      rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, simulateQ_pure]
      simp only [eqB, Expr.eval, v_eval_cons', v_zero_eval']; rfl)]
    rw [pure_bind, qPow8_eval_elim, pure_bind]
    simp only [simulateQ_pure, pure_bind,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure']
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [orE_eval_loc, isSomeE_eval_loc, isAdvPowsE, eLet, eAny, eqB,
      Expr.eval, v_eval_cons', v_zero_eval', Bool.and_eq_true, Bool.or_eq_true] at hok
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rcases hok.1.1 with hF | hA
      · obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp hF
        exact hPrinLen _ _ hf
      · exact hAdvLen hA
    · rcases hok.1.2 with hG | hA
      · exact hSpkLen hG
      · exact hAdvLen hA
    · injection hq with hq'; subst hq'
      rcases hok.2 with hG | hA
      · exact hOpkLen hG
      · exact hAdvLen hA

private theorem takeKB_eval_loc {w k : ℕ+} {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B w)) (ρ : Env Γ₀) :
    (takeKB w k e).eval ρ = (e.eval ρ).take k := rfl

private theorem encEC_eval_loc {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) :
    (encEC e).eval ρ = _root_.SignalPqxdh.TAG_EC_DJB :: e.eval ρ := rfl

private theorem encKEM_eval_loc {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) :
    (encKEM e).eval ρ = _root_.SignalPqxdh.TAG_KYBER_1024 :: e.eval ρ := rfl

private theorem letV_eval_loc {Γ₀ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) _

private theorem letV_eval_ex_loc {Γ₀ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    ∃ a : τ₁.denote, (letV e k).eval ρ = (k .zero).eval (.cons a ρ) :=
  ⟨e.eval ρ, letV_eval_loc e k ρ⟩

private theorem bindV_eval_loc {Γ₀ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqGapDhIface Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (bindV m k).eval ρ = (m.eval ρ >>= fun a => (k .zero).eval (.cons a ρ)) := rfl

private theorem ite_eval_loc {Γ₀ : List PT} {τ : PT} (b : Expr pqxdhOps Γ₀ .bool)
    (t e : Comp pqxdhOps pqGapDhIface Γ₀ τ) (ρ : Env Γ₀) :
    (Comp.ite b t e).eval ρ = if b.eval ρ then t.eval ρ else e.eval ρ := rfl

private theorem caseOptV_eval_loc {Γ₀ : List PT} {τ₁ τ₂ : PT} (o : Expr pqxdhOps Γ₀ (.opt τ₁))
    (kn : Comp pqxdhOps pqGapDhIface Γ₀ τ₂)
    (ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (caseOptV o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some a => (ks .zero).eval (.cons a ρ) := by
  simp only [caseOptV, Comp.eval]
  cases o.eval ρ <;> rfl

private theorem ret_eval_loc {Γ₀ : List PT} {τ : PT} (e : Expr pqxdhOps Γ₀ τ) (ρ : Env Γ₀) :
    (Comp.ret (I := pqGapDhIface) e).eval ρ = pure (e.eval ρ) := rfl

private theorem ite_false_loc {α : Type} {b : Bool} (h : b = false) (t e : α) :
    (if b = true then t else e) = e := by
  subst h; rfl

private theorem ite_true_loc {α : Type} {b : Bool} (h : b = true) (t e : α) :
    (if b = true then t else e) = t := by
  subst h; rfl

private theorem guardOkH_not_eval {Δ : List PT} (hasOpk : Bool)
    (bu : _root_.SignalPqxdh.LegacyCosted.bundleT.denote) (ρ : Env Δ) :
    (Expr.not
      (.and (.and (.and (.and (.and
        (if hasOpk then
          eCaseOpt (buOpkB (v (Var.zero : Var (_ :: Δ) _))) (.bool false)
            fun p => natEq (lenB (.snd (v p))) (.nat 32)
         else .not (isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))))
        (natEq (lenB (buIkB (v (Var.zero : Var (_ :: Δ) _)))) (.nat 32)))
        (natEq (lenB (buSpkB (v (Var.zero : Var (_ :: Δ) _)))) (.nat 32)))
        (natEq (lenB (buPqspkB (v (Var.zero : Var (_ :: Δ) _)))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v (Var.zero : Var (_ :: Δ) _)))) (.nat 64)))
        (natEq (lenB (buPqspkSig (v (Var.zero : Var (_ :: Δ) _)))) (.nat 64)))).eval
      (Env.cons bu ρ) =
    !((if hasOpk then
        match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
       else !bu.2.2.2.2.1.isSome) &&
      decide (bu.1.length = 32) &&
      decide (bu.2.2.1.length = 32) &&
      decide (bu.2.2.2.2.2.2.1.length = 1568) &&
      decide (bu.2.2.2.1.length = 64) &&
      decide (bu.2.2.2.2.2.2.2.length = 64)) := by
  rcases bu with ⟨_, _, _, _, opk, _, _, _⟩
  cases hasOpk <;> cases opk <;> rfl

theorem initiateGdh2_refine (hP : CryptoWellFormedPrimitivesδ P) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env)
    (hInv : BaseKeysInv P ((v bSt).eval env) ((smPows (v sm)).eval env)) :
    CoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P)
        ((initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x).eval env'))
      ((fun r => (r.1, (liftSm P r.2.1, r.2.2))) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((initiateGdh2ShadowB S f pa sm bSt fgSh hasOpk x).eval env)) := by
  unfold initiateGdh2ShadowB initiateGdh2ShadowBH
  rw [letV_eval_loc, letV_eval_loc, ite_eval_loc, ite_eval_loc]
  have hbuEq : (Expr.snd (.snd (v x))).eval env' = (Expr.snd (.snd (v x))).eval env := by
    simp only [Expr.eval, hx]
  rw [hbuEq]
  set bu := (Expr.snd (.snd (v x))).eval env
  by_cases hGuard :
      ((if hasOpk then match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
        else !bu.2.2.2.2.1.isSome) &&
        decide (bu.1.length = 32) &&
        decide (bu.2.2.1.length = 32) &&
        decide (bu.2.2.2.2.2.2.1.length = 1568) &&
        decide (bu.2.2.2.1.length = 64) &&
        decide (bu.2.2.2.2.2.2.2.length = 64)) = true
  · -- `guardOk = true`: hoisted and lifted unhoisted are propositionally equal
    have hGuard' := hGuard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard'
    rcases hGuard' with ⟨⟨⟨⟨⟨hOpkOk, hIkLen⟩, hSpkLen⟩, hPqLen⟩, hSig1Len⟩, hSig2Len⟩
    have hOpkU_false :
        (Expr.not (if hasOpk then isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))
          else .not (isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))))).eval (Env.cons bu env) =
        false := by
      cases hasOpk <;> cases hopt : bu.2.2.2.2.1
      · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt]
      · simp [hopt] at hOpkOk
      · simp [hopt] at hOpkOk
      · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt]
    rw [ite_false_loc (by rw [guardOkH_not_eval, hGuard]; rfl), ite_false_loc hOpkU_false]
    refine CoinDropRel.of_eq (Eq.symm ?_)
    simp only [letV, bindV, caseOptV]
    -- sid
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by cases hasOpk <;> ev) fun _ => ?_
    -- duplicate session
    refine ref_ite _ _ _ _ _ _ _ _ _ _
      ((sessSidAny_lift P f.kOn _ _ _ _ _ _ (by ev) (by ev)).symm) (fun _ => by rnone) (fun _ => ?_)
    -- initiator principal
    refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _
      ((prinFindX_congr f.kOn _ _ _ _ _ _ (stPrin_lift P _ _ _ _ (by ev)) (by ev)).symm)
      (fun _ => by rnone) (fun ue _ => ?_)
    -- hoisted bundle pow8s (right only)
    refine ref_pureR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?a ?hp8 ?_
    case hp8 => rw [gPrim_eval, simulateQ_primElimL_embedPrim, bundleP8_elim, embedPrim_pure']
    refine ref_letR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?_
    refine ref_letR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?_
    refine ref_letR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?_
    -- KOSK bundle check
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (koskBundleOkPows_refine P S f.kOn _ _ _ _ _ _ _ _ _ _
        (by ev) (by ev) (by ev) (by ev) (by ev) (by ev) (by ev))) fun ok => ?_
    refine ref_ite _ _ _ _ _ _ _ _ _ _ (by ev) (fun _ => by rnone) (fun _ => ?_)
    -- isTE
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    -- ekSkRaw, coins
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _ (sBytes32_eval_congr _ _)) fun ekSkRaw => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _ (sBytes32_eval_congr _ _)) fun coins => ?_
    -- signing key
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (resolveSigPk_refine P S f.kOn _ _ _ _ _ _ _ (by ev) (by ev) (by ev))) fun sigPk => ?_
    -- signature checks
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qSigVerify_eval_congr _ _ _ _ _ (by
        simp only [encEC_eval_loc, takeKB_eval_loc, buSpkB, Expr.eval, v_eval_cons',
          v_zero_eval', PNat.val_ofNat, List.take_of_length_le hSpkLen.le])))) fun v1 => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qSigVerify_eval_congr _ _ _ _ _ (by
        simp only [encKEM_eval_loc, takeKB_eval_loc, buPqspkB, Expr.eval, v_eval_cons',
          v_zero_eval', PNat.val_ofNat, List.take_of_length_le hPqLen.le])))) fun v2 => ?_
    refine ref_ite _ _ _ _ _ _ _ _ _ _ (by ev) (fun _ => by rnone) (fun _ => ?_)
    -- KEM
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qKemEncaps_eval_congr _ _ _ _ (by ev)))) fun krOpt => ?_
    refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by ev) (fun _ => by rnone) (fun kr _ => ?_)
    -- ephemeral key
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qX25519Base_eval_congr _ _ _ _ (by ev)))) fun ekPkRaw => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    -- signed-prekey secret
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (lookupSpkSk_refine P S f.kOn _ _ _ _ _ _ _ _ (by ev) (by ev) (by ev))) fun spkSk => ?_
    -- DH positions
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by ev) (by ev) (by ev) (by ev))) fun p1 => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by ev) (by ev) (by ev) (by ev))) fun p2 => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by ev) (by ev) (by ev) (by ev))) fun p3 => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computeOptPosInit_congr _ _ _ _ _ _ _ _ (by ev) (by ev) (by ev))) fun p4 => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    -- forgery-table patch
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (fgPatchShadow_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by ev) (by ev) (by ev) (by ev) (by ev) (by ev) (by ev) (by ev))) fun patchR => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by ev) fun _ => ?_
    -- peer lookups
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (honestPeer_refine P S f.kOn _ _ _ _ _ _ (by ev) (by ev))) fun hp => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (checkProv_refine P S f.kOn _ _ _ _ _ _ _ _ _
        (by ev) (by ev) (by ev) (by ev) (by ev) (by ev) (by ev))) fun prov => ?_
    -- new session entry
    refine ref_letG _ _ (liftSe P) _ _ _ _ _ _
      (by ev; cases bu.2.2.2.2.1 <;> rfl) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _
      (chooseInitRand_refine P S f.kOn _ _ _ _ _ _ (by exact hbSt) rfl) fun dkRand => ?_
    refine ref_letG _ _ (liftSm P) _ _ _ _ _ _
      (by exact smVE_lift P _ _ _ _ _ _ _ _ _ _ _ _ (by exact hsm) (by exact hbSt) rfl rfl rfl)
      fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (findHonest_refine P S f.kOn _ _ _ _ _ _ (by ev) (by ev))) fun fh => ?_
    refine ref_ret _ _ _ _ _ _ ?_
    cases fh <;> ev
  · -- `guardOk = false`: hoisted rejects immediately; unhoisted rejects before or right after coins
    have hGuardF :
        ((if hasOpk then match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
          else !bu.2.2.2.2.1.isSome) &&
          decide (bu.1.length = 32) &&
          decide (bu.2.2.1.length = 32) &&
          decide (bu.2.2.2.2.2.2.1.length = 1568) &&
          decide (bu.2.2.2.1.length = 64) &&
          decide (bu.2.2.2.2.2.2.2.length = 64)) = false :=
      Bool.eq_false_iff.mpr hGuard
    rw [ite_true_loc (by rw [guardOkH_not_eval, hGuardF]; rfl), ret_eval_loc, simulateQ_pure]
    have hOutEq : (Expr.pair rNone (.pair (v sm) (v fgSh))).eval (Env.cons bu env') =
        (rNone.eval (Env.cons bu env), (liftSm P ((v sm).eval env), (v fgSh).eval env)) := by
      simp only [rNone, Expr.eval, v_eval_cons', hsm, hfg]
    conv_lhs => rw [hOutEq]
    cases hopkU :
        (Expr.not (if hasOpk then isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))
          else .not (isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))))).eval (Env.cons bu env)
    · rw [ite_false_loc rfl]
      obtain ⟨sid_val, hSid⟩ := letV_eval_ex_loc _ _ (Env.cons bu env)
      rw [hSid, ite_eval_loc]
      cases hdup : (eAny f.kOn (stSess (v bSt)) fun s =>
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sidEq
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.seSid (v s))
              (v (Var.zero : Var (_root_.SignalPqxdh.LegacyCosted.sidT ::
                _root_.SignalPqxdh.LegacyCosted.bundleT :: Δ) _))).eval
          (Env.cons sid_val (Env.cons bu env))
      · rw [ite_false_loc rfl, caseOptV_eval_loc]
        cases hprin : (eFind f.kOn (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x))).eval
            (Env.cons sid_val (Env.cons bu env)) with
        | none =>
          dsimp only []
          rw [ret_eval_loc, simulateQ_pure, map_pure]
          simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
        | some ue =>
          dsimp only []
          rw [bindV_eval_loc, simulateQ_bind]
          have hInv' : BaseKeysInv P ((v bSt).eval
              (Env.cons ue (Env.cons sid_val (Env.cons bu env))))
              ((smPows (v sm)).eval
                (Env.cons ue (Env.cons sid_val (Env.cons bu env)))) := by
            simpa only [smPows, Expr.eval, v_eval_cons'] using hInv
          obtain ⟨ok, hOkEval, hOkLen⟩ := koskBundleOkPows_primElimL P S hP f.kOn bSt
            (smPows (v sm)) (Var.zero : Var (_root_.SignalPqxdh.LegacyCosted.bundleT :: Δ) _)
            (Env.cons ue (Env.cons sid_val (Env.cons bu env))) hInv'
          rw [hOkEval, pure_bind, ite_eval_loc]
          cases ok with
          | false =>
            rw [ite_true_loc (by rfl), ret_eval_loc, simulateQ_pure, map_pure]
            simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
          | true =>
            rw [ite_false_loc (by rfl)]
            obtain ⟨isTE_val, hIsTE⟩ := letV_eval_ex_loc _ _
              (Env.cons true (Env.cons ue (Env.cons sid_val (Env.cons bu env))) : Env (.bool :: _))
            rw [hIsTE, bindV_eval_loc, simulateQ_bind,
              map_bind, simulateQ_primElimL_gPrim_sBytes32]
            obtain ⟨hIk32, hSpk32, hOpk32⟩ := hOkLen rfl
            simp only [v_eval_cons', v_zero_eval'] at hIk32 hSpk32 hOpk32
            have hOpkH_true :
                (if hasOpk then
                  match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
                 else !bu.2.2.2.2.1.isSome) = true := by
              cases hasOpk <;> cases hopt : bu.2.2.2.2.1
              · rfl
              · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt] at hopkU
              · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt] at hopkU
              · simp [hOpk32 _ hopt]
            have hBad3 : bu.2.2.2.2.2.2.1.length ≠ 1568 ∨
                bu.2.2.2.1.length ≠ 64 ∨ bu.2.2.2.2.2.2.2.length ≠ 64 := by
              by_cases h1 : bu.2.2.2.2.2.2.1.length = 1568
              · by_cases h2 : bu.2.2.2.1.length = 64
                · by_cases h3 : bu.2.2.2.2.2.2.2.length = 64
                  · exfalso; apply hGuard
                    rw [hOpkH_true, hIk32, hSpk32, h1, h2, h3]; rfl
                  · exact Or.inr (Or.inr h3)
                · exact Or.inr (Or.inl h2)
              · exact Or.inl h1
            let u32 := _root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.samp .bytes32 ()
            refine .trans _ _ _ (.dropUnif u32 _ _ (.dropUnif u32 _ _ (.refl _)))
              (CoinDropRel.of_eq ?_)
            refine congrArg _ (funext fun (ekSkRaw : (B 32).denote) => ?_)
            rw [bindV_eval_loc, simulateQ_bind, map_bind, simulateQ_primElimL_gPrim_sBytes32]
            refine congrArg _ (funext fun (coins : (B 32).denote) => Eq.symm ?_)
            rw [bindV_eval_loc, simulateQ_bind, map_bind]
            refine bind_resolveSigPk_primElimL P S f.kOn _ _ _ _ _ fun (sigPk : (B 32).denote) => ?_
            rw [bindV_eval_loc, simulateQ_bind, qSigVerify_primElimL,
              pure_bind, bindV_eval_loc, simulateQ_bind, qSigVerify_primElimL, pure_bind,
              ite_eval_loc]
            by_cases hv :
                (P.sigVerify sigPk (_root_.SignalPqxdh.encodeEC bu.2.2.1) bu.2.2.2.1 &&
                  P.sigVerify sigPk (_root_.SignalPqxdh.encodeKEM bu.2.2.2.2.2.2.1)
                    bu.2.2.2.2.2.2.2) = true
            · have hv12 : P.sigVerify sigPk (_root_.SignalPqxdh.encodeEC bu.2.2.1) bu.2.2.2.1 = true ∧
                  P.sigVerify sigPk (_root_.SignalPqxdh.encodeKEM bu.2.2.2.2.2.2.1)
                    bu.2.2.2.2.2.2.2 = true := by
                simpa only [Bool.and_eq_true] using hv
              have hs1 := sigVerify_len_64 P hP hv12.1
              have hs2 := sigVerify_len_64 P hP hv12.2
              have hpqNe : bu.2.2.2.2.2.2.1.length ≠ 1568 := by
                rcases hBad3 with h | h | h
                · exact h
                · exact absurd hs1 h
                · exact absurd hs2 h
              rw [ite_false_loc (by
                simp [Expr.eval, v_eval_cons', v_zero_eval', hv]),
                bindV_eval_loc, simulateQ_bind, qKemEncaps_primElimL, pure_bind, caseOptV_eval_loc]
              simp only [Expr.eval, v_eval_cons', v_zero_eval']
              rw [hP.kemEncaps_len_reject bu.2.2.2.2.2.2.1 coins hpqNe]
              dsimp only []
              rw [ret_eval_loc, simulateQ_pure, map_pure]
              simp only [rNone, Expr.eval, v_eval_cons']
            · have hvF := Bool.eq_false_iff.mpr hv
              rw [ite_true_loc (by
                simp [Expr.eval, v_eval_cons', v_zero_eval', hvF]),
                ret_eval_loc, simulateQ_pure, map_pure]
              simp only [rNone, Expr.eval, v_eval_cons']
      · rw [ite_true_loc rfl, ret_eval_loc, simulateQ_pure, map_pure]
        simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
    · rw [ite_true_loc rfl, ret_eval_loc, simulateQ_pure, map_pure]
      simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _

set_option hygiene false in
/-- Evaluation normaliser for the active leg (adds `sendOpkCnt`). -/
local macro "eva" : tactic => `(tactic| (evd <;> (try simp only [Expr.eval, v_eval_cons',
  v_zero_eval', hpa, hsm, hbSt, hfg, hx, hcnt, liftSm, liftSt, liftSe, List.length_map,
    List.map_cons, Bool.false_eq_true, ↓reduceIte]) <;>
  try rfl))

set_option hygiene false in
/-- A `rNone` early return on both sides (active leg). -/
local macro "rnonea" : tactic => `(tactic| (refine ref_ret _ _ _ _ _ _ ?_; eva))

private theorem initiateGdhActive_refine_true
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (hasOpk : Bool)
    (x : Var Γ₄ initQTy) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env)
    (hcnt : (v sendOpkCnt).eval env' = (v sendOpkCnt).eval env)
    (hGuard :
      let bu := (Expr.snd (.snd (v x))).eval env
      ((if hasOpk then match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
        else !bu.2.2.2.2.1.isSome) &&
        decide (bu.1.length = 32) &&
        decide (bu.2.2.1.length = 32) &&
        decide (bu.2.2.2.2.2.2.1.length = 1568) &&
        decide (bu.2.2.2.1.length = 64) &&
        decide (bu.2.2.2.2.2.2.2.length = 64)) = true) :
    CoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P)
        ((initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval env'))
      ((fun r => (r.1, ((liftSm P r.2.1.1, r.2.1.2), r.2.2))) <$>
        simulateQ (primElimL gapDhOracleSpec P)
          ((initiateGdhActiveShadowInnerB S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval env)) := by
  unfold initiateGdhActiveShadowInnerB initiateGdhActiveShadowInnerBH
  rw [letV_eval_loc, letV_eval_loc, ite_eval_loc, ite_eval_loc]
  have hbuEq : (Expr.snd (.snd (v x))).eval env' = (Expr.snd (.snd (v x))).eval env := by
    simp only [Expr.eval, hx]
  rw [hbuEq]
  dsimp only [] at hGuard
  set bu := (Expr.snd (.snd (v x))).eval env
  have hGuard' := hGuard
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard'
  rcases hGuard' with ⟨⟨⟨⟨⟨hOpkOk, hIkLen⟩, hSpkLen⟩, hPqLen⟩, hSig1Len⟩, hSig2Len⟩
  have hOpkU_false :
      (Expr.not (if hasOpk then isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))
        else .not (isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))))).eval (Env.cons bu env) =
      false := by
    cases hasOpk <;> cases hopt : bu.2.2.2.2.1
    · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt]
    · simp [hopt] at hOpkOk
    · simp [hopt] at hOpkOk
    · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt]
  rw [ite_false_loc (by rw [guardOkH_not_eval, hGuard]; rfl), ite_false_loc hOpkU_false]
  refine CoinDropRel.of_eq (Eq.symm ?_)
  simp only [letV, bindV, caseOptV]
  -- sid
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by cases hasOpk <;> eva) fun _ => ?_
  -- duplicate session
  refine ref_ite _ _ _ _ _ _ _ _ _ _
    ((sessSidAny_lift P f.kOn _ _ _ _ _ _ (by eva) (by eva)).symm)
      (fun _ => by rnonea) (fun _ => ?_)
  -- initiator principal
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _
    ((prinFindX_congr f.kOn _ _ _ _ _ _ (stPrin_lift P _ _ _ _ (by eva)) (by eva)).symm)
    (fun _ => by rnonea) (fun ue _ => ?_)
  -- hoisted bundle pow8s (right only)
  refine ref_pureR (u := .prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat))
    _ _ _ _ _ _ ?a ?hp8 ?_
  case hp8 => rw [gPrim_eval, simulateQ_primElimL_embedPrim, bundleP8_elim, embedPrim_pure']
  refine ref_letR (u := .prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)) _ _ _ _ _ _ ?_
  refine ref_letR (u := .prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)) _ _ _ _ _ _ ?_
  refine ref_letR (u := .prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)) _ _ _ _ _ _ ?_
  -- KOSK bundle check
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (koskBundleOkPows_refine P S f.kOn _ _ _ _ _ _ _ _ _ _
      (by eva) (by eva) (by eva) (by eva) (by eva) (by eva) (by eva))) fun ok => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by eva) (fun _ => by rnonea) (fun _ => ?_)
  -- isTE
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by cases hasOpk <;> eva) fun _ => ?_
  -- ekSkRaw, coins
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _ (sBytes32_eval_congr _ _)) fun ekSkRaw => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _ (sBytes32_eval_congr _ _)) fun coins => ?_
  -- signing key
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (resolveSigPk_refine P S f.kOn _ _ _ _ _ _ _ (by eva) (by eva) (by eva))) fun sigPk => ?_
  -- signature checks
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qSigVerify_eval_congr _ _ _ _ _ (by
      simp only [encEC_eval_loc, takeKB_eval_loc, buSpkB, Expr.eval, v_eval_cons',
        v_zero_eval', PNat.val_ofNat, List.take_of_length_le hSpkLen.le])))) fun v1 => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qSigVerify_eval_congr _ _ _ _ _ (by
      simp only [encKEM_eval_loc, takeKB_eval_loc, buPqspkB, Expr.eval, v_eval_cons',
        v_zero_eval', PNat.val_ofNat, List.take_of_length_le hPqLen.le])))) fun v2 => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by eva) (fun _ => by rnonea) (fun _ => ?_)
  -- KEM
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qKemEncaps_eval_congr _ _ _ _ (by eva)))) fun krOpt => ?_
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by eva) (fun _ => by rnonea) (fun kr _ => ?_)
  -- ephemeral key
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qX25519Base_eval_congr _ _ _ _ (by eva)))) fun ekPkRaw => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  -- signed-prekey secret
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (lookupSpkSk_refine P S f.kOn _ _ _ _ _ _ _ _ (by eva) (by eva) (by eva))) fun spkSk => ?_
  -- DH positions
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by eva) (by eva) (by eva) (by eva))) fun p1 => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by eva) (by eva) (by eva) (by eva))) fun p2 => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by eva) (by eva) (by eva) (by eva))) fun p3 => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computeOptPosInit_congr _ _ _ _ _ _ _ _ (by eva) (by eva) (by eva))) fun p4 => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  -- forgery-table patch
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (fgPatchShadow_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by eva) (by eva) (by eva) (by eva) (by eva) (by eva) (by eva) (by eva))) fun patchR => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by eva) fun _ => ?_
  -- peer lookups
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (honestPeer_refine P S f.kOn _ _ _ _ _ _ (by eva) (by eva))) fun hp => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (checkProv_refine P S f.kOn _ _ _ _ _ _ _ _ _
      (by eva) (by eva) (by eva) (by eva) (by eva) (by eva) (by eva))) fun prov => ?_
  -- new session entry
  refine ref_letG _ _ (liftSe P) _ _ _ _ _ _
    (by eva; cases bu.2.2.2.2.1 <;> rfl) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _
    (chooseInitRand_refine P S f.kOn _ _ _ _ _ _ (by exact hbSt) rfl) fun dkRand => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _
    (by exact smVE_lift P _ _ _ _ _ _ _ _ _ _ _ _ (by exact hsm) (by exact hbSt) rfl rfl rfl)
    fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by cases hasOpk <;> eva) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (findHonest_refine P S f.kOn _ _ _ _ _ _ (by eva) (by eva))) fun fh => ?_
  refine ref_ret _ _ _ _ _ _ ?_
  cases fh <;> eva

theorem initiateGdhActive_refine (hP : CryptoWellFormedPrimitivesδ P) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (hasOpk : Bool)
    (x : Var Γ₄ initQTy) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env)
    (hcnt : (v sendOpkCnt).eval env' = (v sendOpkCnt).eval env)
    (hInv : BaseKeysInv P ((v bSt).eval env) ((smPows (v sm)).eval env)) :
    CoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P)
        ((initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval env'))
      ((fun r => (r.1, ((liftSm P r.2.1.1, r.2.1.2), r.2.2))) <$>
        simulateQ (primElimL gapDhOracleSpec P)
          ((initiateGdhActiveShadowInnerB S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval env)) := by
  by_cases hGuard :
      ((if hasOpk then
          match ((Expr.snd (.snd (v x))).eval env).2.2.2.2.1 with
          | none => false | some p => decide (p.2.length = 32)
        else !((Expr.snd (.snd (v x))).eval env).2.2.2.2.1.isSome) &&
        decide (((Expr.snd (.snd (v x))).eval env).1.length = 32) &&
        decide (((Expr.snd (.snd (v x))).eval env).2.2.1.length = 32) &&
        decide (((Expr.snd (.snd (v x))).eval env).2.2.2.2.2.2.1.length = 1568) &&
        decide (((Expr.snd (.snd (v x))).eval env).2.2.2.1.length = 64) &&
        decide (((Expr.snd (.snd (v x))).eval env).2.2.2.2.2.2.2.length = 64)) = true
  · exact initiateGdhActive_refine_true P S f pa sm bSt fgSh sendOpkCnt hasOpk x env env'
      hpa hsm hbSt hfg hx hcnt hGuard
  · unfold initiateGdhActiveShadowInnerB initiateGdhActiveShadowInnerBH
    rw [letV_eval_loc, letV_eval_loc, ite_eval_loc, ite_eval_loc]
    have hbuEq : (Expr.snd (.snd (v x))).eval env' = (Expr.snd (.snd (v x))).eval env := by
      simp only [Expr.eval, hx]
    rw [hbuEq]
    set bu := (Expr.snd (.snd (v x))).eval env
    have hGuardF :
        ((if hasOpk then match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
          else !bu.2.2.2.2.1.isSome) &&
          decide (bu.1.length = 32) &&
          decide (bu.2.2.1.length = 32) &&
          decide (bu.2.2.2.2.2.2.1.length = 1568) &&
          decide (bu.2.2.2.1.length = 64) &&
          decide (bu.2.2.2.2.2.2.2.length = 64)) = false :=
      Bool.eq_false_iff.mpr hGuard
    rw [ite_true_loc (by rw [guardOkH_not_eval, hGuardF]; rfl), ret_eval_loc, simulateQ_pure]
    have hOutEq :
        (Expr.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))).eval (Env.cons bu env') =
        (rNone.eval (Env.cons bu env), ((liftSm P ((v sm).eval env), (v fgSh).eval env),
          (v sendOpkCnt).eval env)) := by
      simp only [rNone, Expr.eval, v_eval_cons', hsm, hfg, hcnt]
    conv_lhs => rw [hOutEq]
    cases hopkU :
        (Expr.not (if hasOpk then isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))
          else .not (isSomeE (buOpkB (v (Var.zero : Var (_ :: Δ) _)))))).eval (Env.cons bu env)
    · rw [ite_false_loc rfl]
      obtain ⟨sid_val, hSid⟩ := letV_eval_ex_loc _ _ (Env.cons bu env)
      rw [hSid, ite_eval_loc]
      cases hdup : (eAny f.kOn (stSess (v bSt)) fun s =>
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sidEq
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.seSid (v s))
              (v (Var.zero : Var (_root_.SignalPqxdh.LegacyCosted.sidT ::
                _root_.SignalPqxdh.LegacyCosted.bundleT :: Δ) _))).eval
          (Env.cons sid_val (Env.cons bu env))
      · rw [ite_false_loc rfl, caseOptV_eval_loc]
        cases hprin : (eFind f.kOn (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x))).eval
            (Env.cons sid_val (Env.cons bu env)) with
        | none =>
          dsimp only []
          rw [ret_eval_loc, simulateQ_pure, map_pure]
          simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
        | some ue =>
          dsimp only []
          rw [bindV_eval_loc, simulateQ_bind]
          have hInv' : BaseKeysInv P ((v bSt).eval
              (Env.cons ue (Env.cons sid_val (Env.cons bu env))))
              ((smPows (v sm)).eval
                (Env.cons ue (Env.cons sid_val (Env.cons bu env)))) := by
            simpa only [smPows, Expr.eval, v_eval_cons'] using hInv
          obtain ⟨ok, hOkEval, hOkLen⟩ := koskBundleOkPows_primElimL P S hP f.kOn bSt
            (smPows (v sm)) (Var.zero : Var (_root_.SignalPqxdh.LegacyCosted.bundleT :: Δ) _)
            (Env.cons ue (Env.cons sid_val (Env.cons bu env))) hInv'
          rw [hOkEval, pure_bind, ite_eval_loc]
          cases ok with
          | false =>
            rw [ite_true_loc (by rfl), ret_eval_loc, simulateQ_pure, map_pure]
            simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
          | true =>
            rw [ite_false_loc (by rfl)]
            obtain ⟨isTE_val, hIsTE⟩ := letV_eval_ex_loc _ _
              (Env.cons true (Env.cons ue (Env.cons sid_val (Env.cons bu env))) : Env (.bool :: _))
            rw [hIsTE, bindV_eval_loc, simulateQ_bind,
              map_bind, simulateQ_primElimL_gPrim_sBytes32]
            obtain ⟨hIk32, hSpk32, hOpk32⟩ := hOkLen rfl
            simp only [v_eval_cons', v_zero_eval'] at hIk32 hSpk32 hOpk32
            have hOpkH_true :
                (if hasOpk then
                  match bu.2.2.2.2.1 with | none => false | some p => decide (p.2.length = 32)
                 else !bu.2.2.2.2.1.isSome) = true := by
              cases hasOpk <;> cases hopt : bu.2.2.2.2.1
              · rfl
              · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt] at hopkU
              · simp [isSomeE_eval_loc, Expr.eval, v_zero_eval', hopt] at hopkU
              · simp [hOpk32 _ hopt]
            have hBad3 : bu.2.2.2.2.2.2.1.length ≠ 1568 ∨
                bu.2.2.2.1.length ≠ 64 ∨ bu.2.2.2.2.2.2.2.length ≠ 64 := by
              by_cases h1 : bu.2.2.2.2.2.2.1.length = 1568
              · by_cases h2 : bu.2.2.2.1.length = 64
                · by_cases h3 : bu.2.2.2.2.2.2.2.length = 64
                  · exfalso; apply hGuard
                    rw [hOpkH_true, hIk32, hSpk32, h1, h2, h3]; rfl
                  · exact Or.inr (Or.inr h3)
                · exact Or.inr (Or.inl h2)
              · exact Or.inl h1
            let u32 := _root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.samp .bytes32 ()
            refine .trans _ _ _ (.dropUnif u32 _ _ (.dropUnif u32 _ _ (.refl _)))
              (CoinDropRel.of_eq ?_)
            refine congrArg _ (funext fun (ekSkRaw : (B 32).denote) => ?_)
            rw [bindV_eval_loc, simulateQ_bind, map_bind, simulateQ_primElimL_gPrim_sBytes32]
            refine congrArg _ (funext fun (coins : (B 32).denote) => Eq.symm ?_)
            rw [bindV_eval_loc, simulateQ_bind, map_bind]
            refine bind_resolveSigPk_primElimL P S f.kOn _ _ _ _ _ fun (sigPk : (B 32).denote) => ?_
            rw [bindV_eval_loc, simulateQ_bind, qSigVerify_primElimL,
              pure_bind, bindV_eval_loc, simulateQ_bind, qSigVerify_primElimL, pure_bind,
              ite_eval_loc]
            by_cases hv :
                (P.sigVerify sigPk (_root_.SignalPqxdh.encodeEC bu.2.2.1) bu.2.2.2.1 &&
                  P.sigVerify sigPk (_root_.SignalPqxdh.encodeKEM bu.2.2.2.2.2.2.1)
                    bu.2.2.2.2.2.2.2) = true
            · have hv12 : P.sigVerify sigPk (_root_.SignalPqxdh.encodeEC bu.2.2.1) bu.2.2.2.1 = true ∧
                  P.sigVerify sigPk (_root_.SignalPqxdh.encodeKEM bu.2.2.2.2.2.2.1)
                    bu.2.2.2.2.2.2.2 = true := by
                simpa only [Bool.and_eq_true] using hv
              have hs1 := sigVerify_len_64 P hP hv12.1
              have hs2 := sigVerify_len_64 P hP hv12.2
              have hpqNe : bu.2.2.2.2.2.2.1.length ≠ 1568 := by
                rcases hBad3 with h | h | h
                · exact h
                · exact absurd hs1 h
                · exact absurd hs2 h
              rw [ite_false_loc (by
                simp [Expr.eval, v_eval_cons', v_zero_eval', hv]),
                bindV_eval_loc, simulateQ_bind, qKemEncaps_primElimL, pure_bind, caseOptV_eval_loc]
              simp only [Expr.eval, v_eval_cons', v_zero_eval']
              rw [hP.kemEncaps_len_reject bu.2.2.2.2.2.2.1 coins hpqNe]
              dsimp only []
              rw [ret_eval_loc, simulateQ_pure, map_pure]
              simp only [rNone, Expr.eval, v_eval_cons']
            · have hvF := Bool.eq_false_iff.mpr hv
              rw [ite_true_loc (by
                simp [Expr.eval, v_eval_cons', v_zero_eval', hvF]),
                ret_eval_loc, simulateQ_pure, map_pure]
              simp only [rNone, Expr.eval, v_eval_cons']
      · rw [ite_true_loc rfl, ret_eval_loc, simulateQ_pure, map_pure]
        simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _
    · rw [ite_true_loc rfl, ret_eval_loc, simulateQ_pure, map_pure]
      simp only [rNone, Expr.eval, v_eval_cons']; exact .refl _

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine
