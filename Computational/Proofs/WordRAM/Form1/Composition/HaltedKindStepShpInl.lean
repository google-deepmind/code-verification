/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`topE` / `prepE` / `inlRetE` / `stepCtx` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`kindReachShp` / `kindDrvShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem

/-!
# Early-return shape fact of the halted DR step (`HaltedKindStepShpInl`, #66 Track B)

Untrusted, proofs only. The `hInl` premise of `HaltedKindStepShpAsm.stepGenC_shpImp`: on the
`prep = inl` early return, the step result `(ans, (σ', sess))` keeps the shape
`kindReachShp k` of the input `(σ, sess)`, and so has shape `kindReachShp k'` for any `k' ≥ k`.

* `listSetE_eval_sub`: `listSetE` never grows the list and only adds the set value
  (no length premise);
* `prepLocalSmE2EE_eval_inl_st`: an `inl` driver state differs from the input only in `instMeta`,
  whose new entries are input entries or accepted rewrites `(true, (true, im.2.2))` of them;
* `appLiftPrep_inl_sat`: hence the lifted `prep` keeps `Sat (kindDrvShpK k)`;
* `kindDrvShpK_le` / `kindReachShp_le`: monotonicity in `k`;
* `inlRetE_sat`: the shape of the early-return value (the `hInl` content).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Ty Env Expr atomicSig atomicE2EOps)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig e2eOps GhostStT smQT smRT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal liftVal_heq
  liftTy_denote_eq)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE listSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmE2EE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindDrvShpK
  kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (listGetOptE_eval_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepCtx topE prepE
  inlRetE)

/-! ## `listSetE` only shrinks and adds the set value -/

private theorem foldr_set_sub {α : Type} (val : α) (F : α → ℕ × List α → ℕ × List α)
    (hF : ∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = val)) :
    ∀ xs : List α, (xs.foldr F (0, [])).2.length = xs.length ∧
      ∀ z ∈ (xs.foldr F (0, [])).2, z ∈ xs ∨ z = val
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | x :: xs => by
    obtain ⟨ih1, ih2⟩ := foldr_set_sub val F hF xs
    obtain ⟨z, hz, hzx⟩ := hF x (xs.foldr F (0, []))
    rw [List.foldr_cons, hz]
    refine ⟨by simp only [List.length_cons, ih1], fun z' hz' => ?_⟩
    rcases List.mem_cons.1 hz' with rfl | h
    · rcases hzx with rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inr rfl
    · rcases ih2 z' h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

/-- `listSetE K l i v` has length `≤ |l|`, and each entry is an entry of `l` or `v`
(no length premise). -/
theorem listSetE_eval_sub {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t))
    (iE : Expr O Γ .nat) (vE : Expr O Γ t) (ρ : Env Γ) :
    ((listSetE K lE iE vE).eval ρ).length ≤ (lE.eval ρ).length ∧
      ∀ z ∈ (listSetE K lE iE vE).eval ρ, z ∈ lE.eval ρ ∨ z = vE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  have key : ∀ F : t.denote → ℕ × List t.denote → ℕ × List t.denote,
      (∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = vE.eval ρ)) →
      ((((lE.eval ρ).take K).foldr F (0, [])).2.length ≤ (lE.eval ρ).length ∧
        ∀ z ∈ (((lE.eval ρ).take K).foldr F (0, [])).2, z ∈ lE.eval ρ ∨ z = vE.eval ρ) := by
    intro F hF
    obtain ⟨h1, h2⟩ := foldr_set_sub (vE.eval ρ) F hF ((lE.eval ρ).take K)
    refine ⟨h1.trans_le (by rw [List.length_take]; exact Nat.min_le_right _ _), fun z hz => ?_⟩
    rcases h2 z hz with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr h
  apply key
  intro x acc
  refine ⟨_, rfl, ?_⟩
  simp only [Env.get]
  split <;> simp

/-! ## Unlifted `prep` on `inl`: only `instMeta` changes -/

section Inv

variable {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}

private theorem ite_inv {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {v : t.denote} (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  by_cases hc : c.eval ρ = true
  · left; simpa only [Expr.eval, hc, ite_true] using h
  · right; simpa only [Expr.eval, hc, Bool.false_eq_true, ite_false] using h

private theorem caseOpt_inv {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

end Inv

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- The `inl` driver-state relation: `st` is `s` with `instMeta` replaced by a list `ms` no longer
than `s`'s, whose entries are entries `im` of `s`'s `instMeta` or their accepted rewrites
`(true, (true, im.2.2))`. -/
@[expose] def InlSt (S : Setup) (ℓ : ℕ) (s st : (e2eDrvStateTy S ℓ).denote) : Prop :=
  ∃ ms : List (e2eInstMetaTy S ℓ).denote,
    st = (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1, (ms, s.2.2.2.2.2))))) ∧
    ms.length ≤ s.2.2.2.2.1.length ∧
    ∀ z ∈ ms, z ∈ s.2.2.2.2.1 ∨ ∃ im ∈ s.2.2.2.2.1, z = (true, (true, im.2.2))

private theorem inlSt_refl (s : (e2eDrvStateTy S ℓ).denote) : InlSt S ℓ s s :=
  ⟨_, rfl, le_rfl, fun _ hz => Or.inl hz⟩

/-- An `inl` result of `prepLocalSmE2EE` changes only `instMeta` (`InlSt`). -/
theorem prepLocalSmE2EE_eval_inl_st (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    InlSt S ℓ x.1 p.2 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; exact inlSt_refl _
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact inlSt_refl _
  rcases caseOpt_inv h with h | ⟨mt, hmt, h⟩
  · obtain rfl := Sum.inl.inj h; exact inlSt_refl _
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h
    have hm := listGetOptE_eval_mem _ _ _ _ hmt
    obtain ⟨hlen, hsub⟩ := listSetE_eval_sub qStart _ _
      (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.setInstMetaAcceptE
        (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) .v1 (.bool true)) _
    refine ⟨_, rfl, hlen, fun z hz => ?_⟩
    rcases hsub z hz with hz | rfl
    · exact Or.inl hz
    · exact Or.inr ⟨mt, hm, rfl⟩
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact inlSt_refl _
  rcases caseOpt_inv h with h | ⟨fq, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact inlSt_refl _
  exact (Sum.inr_ne_inl h).elim

/-! ## Lifted `prep` on `inl` keeps `Sat (kindDrvShpK k)` -/

/-- Type-cast inverse of `liftVal` (`(liftTy t).denote = t.denote`). -/
private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

/-- The `instMeta` list part of `InlSt` keeps any list shape `(k, sh)` after lifting. -/
private theorem sat_metas [BitCodec Pt] (k : ℕ) (sh : Shp (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
    (metas ms : List (e2eInstMetaTy S ℓ).denote) (hlen : ms.length ≤ metas.length)
    (hmem : ∀ z ∈ ms, z ∈ metas ∨ ∃ im ∈ metas, z = (true, (true, im.2.2)))
    (hs : Sat (aEnc ℓ Pt) (.list (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))) (k, sh)
      (liftVal (Pt := Pt) (t := .list (e2eInstMetaTy S ℓ)) metas)) :
    Sat (aEnc ℓ Pt) (.list (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))) (k, sh)
      (liftVal (Pt := Pt) (t := .list (e2eInstMetaTy S ℓ)) ms) := by
  obtain ⟨hl, he⟩ := hs
  simp only [liftVal, List.length_map] at hl he ⊢
  refine ⟨by simpa only [List.length_map] using hlen.trans hl, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  rcases hmem y hy with h | ⟨im, him, rfl⟩
  · exact he _ (List.mem_map_of_mem h)
  · have hi := he _ (List.mem_map_of_mem him)
    obtain ⟨b1, b2, r⟩ := im
    exact ⟨trivial, trivial, hi.2.2⟩

/-- **Lifted `inl` shape.** If the lifted `prep` returns `inl pa`, the driver state `pa.2` keeps
the shape `kindDrvShpK k` of the atomic input state. -/
theorem appLiftPrep_inl_sat [BitCodec Pt] (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins nIO k : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa)
    (hs : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k) (argE.eval ρ).1) :
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k) pa.2 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx] at hs
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h hs
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr p => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h
    have hp : liftVal (Pt := Pt) p = pa := Sum.inl.inj h
    subst hp
    obtain ⟨ms, hst, hlen, hmem⟩ := prepLocalSmE2EE_eval_inl_st qStart nCorr nPrins x p hr
    obtain ⟨a, st⟩ := p
    obtain ⟨⟨b0, cp, adv, insts, metas, tail⟩, rest⟩ := x
    dsimp only at hst hlen hmem
    subst hst
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    exact ⟨h1, h2, h3, h4, sat_metas k _ metas ms hlen hmem h5, h6⟩

/-! ## Monotonicity in `k` -/

theorem kindDrvShpK_le (S : Setup) (ℓ nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k₁) (kindDrvShpK S ℓ nIO k₂) := by
  have hs := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hw := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (nIO + 500)) (le_refl (nIO + 2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hg := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) hk (Nat.add_le_add_right hk (2 ^ 32)) t
  have h0 := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) (le_refl 0) (le_refl 0) t
  exact ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩,
    ⟨hk, hs _⟩, ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩,
    ⟨hk, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hk, hs _⟩, h0 _, trivial, trivial⟩

theorem kindReachShp_le (S : Setup) (ℓ nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (kindReachShp S ℓ nIO k₁) (kindReachShp S ℓ nIO k₂) :=
  ⟨kindDrvShpK_le S ℓ nIO hk, hk, kindSessHShp_le ℓ hk⟩

/-! ## The early-return shape (`hInl`) -/

variable {MP : ModelPrimArgs ℓ Pt}

/-- **`inlRetE_sat`** (content of `hInl`): if `top = topE ρ`, `po = prepE (top :: ρ)` and
`po = inl ans`, then the early-return state `(inlRetE …).2 = (ans.2, sess)` has shape
`kindReachShp k₂`, given shape `kindReachShp k₁` (`k₁ ≤ k₂`) on the input `(σ, sess)`. -/
theorem inlRetE_sat [BitCodec Pt] {Γ' : List (Ty (atomicSig ℓ Pt))} (nIO : ℕ) (b : QueryBudget)
    (qSt k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (ans po top) (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k₁) (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ)) (hinl : po = .inl ans) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k₂)
      ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  refine sat_mono _ _ _ _ _ (kindReachShp_le S ℓ nIO hk) ?_
  subst htop
  rw [hinl] at hpo
  exact ⟨appLiftPrep_inl_sat _ _ _ _ nIO k₁ _ _ ans hpo.symm hσ.1, hσ.2⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl
