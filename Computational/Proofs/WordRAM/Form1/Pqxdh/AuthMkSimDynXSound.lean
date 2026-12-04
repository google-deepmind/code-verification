/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import

/-!
# Soundness of the `dynX` Evaluator for `Auth.msgk` (`AuthMkSimDynXSound`)

Untrusted, proof-side only (`std3` axioms only). Continuation of `AuthMkSimDynXEval` (split for the
file-size cap): `OpHookOK` / `CompHooksOK`, expression soundness `evalExprDXG_sound` and computation
soundness `evalCompDXG_sound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.add BLin.c BLin.eval
  BLin.kq BLin.le BLin.max BLin.mk BShp BShp.bot BShp.join BShp.le BShpOK CompHooks CompHooks.mk
  CompHooks.qOut CompHooks.sOut DXRes EnvBShp EnvBShp.cons EnvBShp.get EnvBShp.nil EnvBShpOK
  FuelPoly FuelPoly.add FuelPoly.c FuelPoly.const FuelPoly.eval FuelPoly.kDh FuelPoly.kDh2
  FuelPoly.kH FuelPoly.kHL FuelPoly.kL FuelPoly.kOn FuelPoly.kOn2 FuelPoly.kRo FuelPoly.max
  FuelPoly.mk FuelPoly.mulTag FuelPoly.smul FuelPoly.zero LoopCapTag LoopCapTag.const
  LoopCapTag.hCap LoopCapTag.kDh LoopCapTag.kDh4 LoopCapTag.kOn LoopCapTag.kRo LoopCapTag.ok OpHook
  baseOK compLoopCaps evalCompDXG evalExprDXG exprLoopCaps guardB natAdd natLe natMulK natOK popCap)

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicSort Comp Env Expr Iface Ty Var pqAtomicOps pqAtomicSig iterM
  foldML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX foldrX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_iterM_fits gsupp_foldML_fits gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem gsupp_coins_subset)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-! ## §5. Soundness -/

section Sound

variable (F : AuthKindFuels) (M L : ℕ)

/-! ### Fuel-polynomial arithmetic -/

theorem FuelPoly.eval_add (p q : FuelPoly) :
    (p.add q).eval F M L = p.eval F M L + q.eval F M L := by
  simp only [FuelPoly.eval, FuelPoly.add]; ring

theorem FuelPoly.eval_zero : FuelPoly.zero.eval F M L = 0 := by
  simp [FuelPoly.eval, FuelPoly.zero]

theorem FuelPoly.eval_mono {p q : FuelPoly} (h1 : p.c ≤ q.c) (h2 : p.kOn ≤ q.kOn)
    (h3 : p.kOn2 ≤ q.kOn2) (h4 : p.kDh ≤ q.kDh) (h5 : p.kDh2 ≤ q.kDh2) (h6 : p.kRo ≤ q.kRo)
    (h7 : p.kH ≤ q.kH) (h8 : p.kL ≤ q.kL) (h9 : p.kHL ≤ q.kHL) (h10 : p.kOnL ≤ q.kOnL)
    (h11 : p.kDhL ≤ q.kDhL) : p.eval F M L ≤ q.eval F M L := by
  unfold FuelPoly.eval
  gcongr

theorem FuelPoly.eval_le_max_left (p q : FuelPoly) : p.eval F M L ≤ (p.max q).eval F M L :=
  FuelPoly.eval_mono F M L (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _)

theorem FuelPoly.eval_le_max_right (p q : FuelPoly) : q.eval F M L ≤ (p.max q).eval F M L :=
  FuelPoly.eval_mono F M L (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem FuelPoly.max_eval_le (p q : FuelPoly) :
    Max.max (p.eval F M L) (q.eval F M L) ≤ (p.max q).eval F M L :=
  max_le (FuelPoly.eval_le_max_left F M L p q) (FuelPoly.eval_le_max_right F M L p q)

/-- **Loop multiplication is sound** for every bound `K` admitted by the tag. -/
theorem FuelPoly.mulTag_sound {tg : LoopCapTag} {K : ℕ} (hK : tg.ok F M K) {p m : FuelPoly}
    (h : p.mulTag tg = some m) : K * p.eval F M L ≤ m.eval F M L := by
  cases tg with
  | const k =>
    simp only [FuelPoly.mulTag, Option.some.injEq] at h; subst h
    simp only [LoopCapTag.ok] at hK
    calc K * p.eval F M L ≤ k * p.eval F M L := Nat.mul_le_mul_right _ hK
      _ = (p.smul k).eval F M L := by simp only [FuelPoly.eval, FuelPoly.smul]; ring
  | kOn =>
    simp only [FuelPoly.mulTag] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [LoopCapTag.ok] at hK
      calc K * p.eval F M L ≤ F.K_on * p.eval F M L := Nat.mul_le_mul_right _ hK
        _ = _ := by simp only [FuelPoly.eval, hc]; ring
    · simp at h
  | kDh =>
    simp only [FuelPoly.mulTag] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [LoopCapTag.ok] at hK
      calc K * p.eval F M L ≤ M * p.eval F M L := Nat.mul_le_mul_right _ hK
        _ = _ := by simp only [FuelPoly.eval, hc]; ring
    · simp at h
  | kDh4 =>
    simp only [FuelPoly.mulTag] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [LoopCapTag.ok] at hK
      calc K * p.eval F M L ≤ (4 * M) * p.eval F M L := Nat.mul_le_mul_right _ hK
        _ = _ := by simp only [FuelPoly.eval, hc]; ring
    · simp at h
  | kRo =>
    simp only [FuelPoly.mulTag] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [LoopCapTag.ok] at hK
      calc K * p.eval F M L ≤ F.K_ro * p.eval F M L := Nat.mul_le_mul_right _ hK
        _ = _ := by simp only [FuelPoly.eval, hc]; ring
    · simp at h
  | hCap =>
    simp only [FuelPoly.mulTag] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [LoopCapTag.ok] at hK
      calc K * p.eval F M L ≤ avlHeightCap F.K_cap * p.eval F M L := Nat.mul_le_mul_right _ hK
        _ = _ := by simp only [FuelPoly.eval, hc]; ring
    · simp at h

/-! ### Shape lemmas -/

theorem BLin.eval_max_left (a b : BLin) : a.eval L ≤ (BLin.max a b).eval L :=
  Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem BLin.eval_max_right (a b : BLin) : b.eval L ≤ (BLin.max a b).eval L :=
  Nat.add_le_add (le_max_right _ _) (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem BLin.eval_of_le {a b : BLin} (h : BLin.le a b = true) : a.eval L ≤ b.eval L := by
  simp only [BLin.le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

theorem baseOK_mono {b : AtomicSort} {s s' : BLin} {x : pqAtomicSig.den b}
    (hs : s.eval L ≤ s'.eval L) (h : baseOK L b s x) : baseOK L b s' x := by
  cases b <;> simp only [baseOK] at h ⊢ <;> omega

theorem BShp.join_ok_left : ∀ (t : Ty pqAtomicSig) (a b : BShp t) (x : t.denote),
    BShpOK L t a x → BShpOK L t (BShp.join t a b) x
  | .base _, a, b, _, h => baseOK_mono L (BLin.eval_max_left L a b) h
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, some a, some b, _, h => le_trans h (BLin.eval_max_left L a b)
  | .nat, some _, none, _, _ => trivial
  | .nat, none, _, _, _ => trivial
  | .opt t, a, b, _, h => fun v hv => BShp.join_ok_left t a b v (h v hv)
  | .prod t u, _, _, _, h => ⟨BShp.join_ok_left t _ _ _ h.1, BShp.join_ok_left u _ _ _ h.2⟩
  | .sum t u, _, _, _, h => ⟨fun v hv => BShp.join_ok_left t _ _ _ (h.1 v hv),
      fun v hv => BShp.join_ok_left u _ _ _ (h.2 v hv)⟩
  | .list t, a, b, _, h => fun y hy => BShp.join_ok_left t a b y (h y hy)
  | .tbl t, a, b, _, h => fun i => BShp.join_ok_left t a b _ (h i)

theorem BShp.join_ok_right : ∀ (t : Ty pqAtomicSig) (a b : BShp t) (x : t.denote),
    BShpOK L t b x → BShpOK L t (BShp.join t a b) x
  | .base _, a, b, _, h => baseOK_mono L (BLin.eval_max_right L a b) h
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, some a, some b, _, h => le_trans h (BLin.eval_max_right L a b)
  | .nat, none, _, _, _ => trivial
  | .nat, some _, none, _, _ => trivial
  | .opt t, a, b, _, h => fun v hv => BShp.join_ok_right t a b v (h v hv)
  | .prod t u, _, _, _, h => ⟨BShp.join_ok_right t _ _ _ h.1, BShp.join_ok_right u _ _ _ h.2⟩
  | .sum t u, _, _, _, h => ⟨fun v hv => BShp.join_ok_right t _ _ _ (h.1 v hv),
      fun v hv => BShp.join_ok_right u _ _ _ (h.2 v hv)⟩
  | .list t, a, b, _, h => fun y hy => BShp.join_ok_right t a b y (h y hy)
  | .tbl t, a, b, _, h => fun i => BShp.join_ok_right t a b _ (h i)

theorem BShp.le_ok : ∀ (t : Ty pqAtomicSig) (a b : BShp t) (x : t.denote),
    BShp.le t a b = true → BShpOK L t a x → BShpOK L t b x
  | .base _, a, b, _, hl, h => baseOK_mono L (BLin.eval_of_le L hl) h
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _ => trivial
  | .nat, _, none, _, _, _ => trivial
  | .nat, some a, some b, _, hl, h => le_trans h (BLin.eval_of_le L hl)
  | .nat, none, some _, _, hl, _ => by simp [BShp.le, natLe] at hl
  | .opt t, a, b, _, hl, h => fun v hv => BShp.le_ok t a b v hl (h v hv)
  | .prod t u, a, b, _, hl, h => by
    simp only [BShp.le, Bool.and_eq_true] at hl
    exact ⟨BShp.le_ok t _ _ _ hl.1 h.1, BShp.le_ok u _ _ _ hl.2 h.2⟩
  | .sum t u, a, b, _, hl, h => by
    simp only [BShp.le, Bool.and_eq_true] at hl
    exact ⟨fun v hv => BShp.le_ok t _ _ _ hl.1 (h.1 v hv), fun v hv => BShp.le_ok u _ _ _ hl.2 (h.2 v hv)⟩
  | .list t, a, b, _, hl, h => fun y hy => BShp.le_ok t a b y hl (h y hy)
  | .tbl t, a, b, _, hl, h => fun i => BShp.le_ok t a b _ hl (h i)

theorem EnvBShpOK.get : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvBShp Γ)
    (ρ : Env Γ) (v : Var Γ t), EnvBShpOK L sh ρ → BShpOK L t (sh.get v) (ρ.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ sh, .cons _ ρ, .succ v, h => EnvBShpOK.get sh ρ v h.2

theorem natAdd_ok {a b : Option BLin} {x y : ℕ} (ha : natOK L a x) (hb : natOK L b y) :
    natOK L (natAdd a b) (x + y) := by
  cases a <;> cases b <;> simp only [natAdd, natOK, BLin.add, BLin.eval] at ha hb ⊢
  rw [Nat.add_mul]; omega

theorem natOK_of_le {a : Option BLin} {x y : ℕ} (ha : natOK L a x) (hy : y ≤ x) : natOK L a y := by
  cases a <;> simp only [natOK] at ha ⊢; omega

theorem natMulK_ok (k : ℕ) {a : Option BLin} {x : ℕ} (ha : natOK L a x) :
    natOK L (natMulK k a) (k * x) := by
  cases a with
  | none => trivial
  | some a =>
    simp only [natMulK, natOK, BLin.eval] at ha ⊢
    calc k * x ≤ k * (a.c + a.kq * L) := Nat.mul_le_mul_left _ ha
      _ = k * a.c + k * a.kq * L := by ring

theorem guardB_eq {b : Bool} {u : Unit} (h : guardB b = some u) : b = true := by
  cases b <;> simp_all [guardB]

/-! ### Cap tags -/

/-- The cap tags `cs` admit the syntactic loop bounds `Ks` (prefix-wise). -/
@[expose] def CapsOK : List ℕ → List LoopCapTag → Prop
  | [], _ => True
  | _ :: _, [] => False
  | K :: Ks, tg :: ts => tg.ok F M K ∧ CapsOK Ks ts

theorem popCap_eq {cs : List LoopCapTag} {pc : LoopCapTag × List LoopCapTag}
    (h : popCap cs = some pc) : cs = pc.1 :: pc.2 := by
  cases cs with
  | nil => simp [popCap] at h
  | cons t ts => simp only [popCap, Option.some.injEq] at h; subst h; rfl

theorem capsOK_cons {K : ℕ} {Ks : List ℕ} {cs : List LoopCapTag} {pc : LoopCapTag × List LoopCapTag}
    (hp : popCap cs = some pc) (h : CapsOK F M (K :: Ks) cs) : pc.1.ok F M K ∧ CapsOK F M Ks pc.2 := by
  rw [popCap_eq hp] at h; exact h

/-! ### Loop work bounds -/

theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x hx)
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := List.length_take_le K xs
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ K * c := Nat.mul_le_mul_right c h3

theorem foldrX_le_inv {α β : Type} (f : α → β → β) (g : α → β → ℕ) (P : β → Prop) (Q : α → Prop)
    (c : ℕ) (hg : ∀ x acc, Q x → P acc → g x acc ≤ c) (hP : ∀ x acc, Q x → P acc → P (f x acc)) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Q x) → P z →
      foldrX f g xs z ≤ xs.length * c ∧ P (xs.foldr f z)
  | [], _, _, hz => ⟨Nat.zero_le _, hz⟩
  | x :: xs, z, hQ, hz => by
    obtain ⟨ih1, ih2⟩ := foldrX_le_inv f g P Q c hg hP xs z
      (fun y hy => hQ y (List.mem_cons_of_mem _ hy)) hz
    have hx : Q x := hQ x (by simp)
    refine ⟨?_, ?_⟩
    · simp only [foldrX, List.length_cons]
      calc g x (xs.foldr f z) + foldrX f g xs z ≤ c + xs.length * c :=
            Nat.add_le_add (hg x _ hx ih2) ih1
        _ = (xs.length + 1) * c := by ring
    · simp only [List.foldr_cons]; exact hP x _ hx ih2

/-! ### Hook soundness -/

/-- Operator hook soundness against the operator weights `Wf`. -/
@[expose] def OpHookOK (Wf : (o : pqAtomicOps.Op) → (pqAtomicOps.dom o).denote → ℕ) (H : OpHook) :
    Prop :=
  ∀ o s r, H o s = some r → ∀ x, BShpOK L _ s x →
    Wf o x ≤ r.1.eval F M L ∧ BShpOK L _ r.2 (pqAtomicOps.eval o x)

/-! ### Expression soundness -/

/-- **Expression soundness.** On success, the evaluator's fuel polynomial bounds `exprWork` and its
output shape covers the value, on every environment matching the input shapes; the consumed cap tags
admit the syntactic loop bounds. -/
theorem evalExprDXG_sound (Wf : (o : pqAtomicOps.Op) → (pqAtomicOps.dom o).denote → ℕ)
    (H : OpHook) (hH : OpHookOK F M L Wf H) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ (cs : List LoopCapTag) (sh : EnvBShp Γ) (r : DXRes t), evalExprDXG H cs sh e = some r →
      ∀ Ks, CapsOK F M (exprLoopCaps e ++ Ks) cs → CapsOK F M Ks r.2.2 ∧
        ∀ ρ, EnvBShpOK L sh ρ → exprWork Wf e ρ ≤ r.1.eval F M L ∧ BShpOK L t r.2.1 (e.eval ρ) := by
  induction e with
  | var v =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ hρ =>
      ⟨by simp [exprWork], EnvBShpOK.get L sh ρ v hρ⟩⟩
  | unit =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ _ => ⟨by simp [exprWork], trivial⟩⟩
  | bool b =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ _ => ⟨by simp [exprWork], trivial⟩⟩
  | nat n =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ _ =>
      ⟨by simp [exprWork], by simp [BShpOK, natOK, BLin.eval, Expr.eval]⟩⟩
  | add a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
    refine ⟨?_, natAdd_ok L va vb⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | sub a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
    refine ⟨?_, natOK_of_le L va (Nat.sub_le _ _)⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | mulK k a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ
    exact ⟨wa, natMulK_ok L k va⟩
  | divK k a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ
    exact ⟨wa, natOK_of_le L va (Nat.div_le_self _ _)⟩
  | modK k a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ
    exact ⟨wa, natOK_of_le L va (Nat.mod_le _ _)⟩
  | lt a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ⟨?_, trivial⟩⟩
    obtain ⟨wa, _⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
    simp only [exprWork, FuelPoly.eval_add]; omega
  | eqN a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ⟨?_, trivial⟩⟩
    obtain ⟨wa, _⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
    simp only [exprWork, FuelPoly.eval_add]; omega
  | not a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    exact ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, trivial⟩⟩
  | and a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ⟨?_, trivial⟩⟩
    obtain ⟨wa, _⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
    simp only [exprWork, FuelPoly.eval_add]; omega
  | ite c a b ihc iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rc, hrc, ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sc⟩ := ihc cs sh rc hrc _ hc
    obtain ⟨hc2, sa⟩ := iha _ sh ra hra _ hc1
    obtain ⟨hc3, sb⟩ := ihb _ sh rb hrb _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨wc, _⟩ := sc ρ hρ; obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
    refine ⟨?_, ?_⟩
    · simp only [exprWork, FuelPoly.eval_add]
      have := FuelPoly.max_eval_le F M L ra.1 rb.1
      have : max (exprWork Wf a ρ) (exprWork Wf b ρ) ≤ max (ra.1.eval F M L) (rb.1.eval F M L) :=
        max_le_max wa wb
      omega
    · simp only [Expr.eval]
      split
      · exact BShp.join_ok_left L _ _ _ _ va
      · exact BShp.join_ok_right L _ _ _ _ vb
  | pair a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
    refine ⟨?_, ⟨va, vb⟩⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | fst a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    exact ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, (sa ρ hρ).2.1⟩⟩
  | snd a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    exact ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, (sa ρ hρ).2.2⟩⟩
  | inl a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, fun v hv => ?_, fun v hv => ?_⟩⟩
    · simp only [Expr.eval, Sum.inl.injEq] at hv; subst hv; exact (sa ρ hρ).2
    · simp [Expr.eval] at hv
  | inr a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, fun v hv => ?_, fun v hv => ?_⟩⟩
    · simp [Expr.eval] at hv
    · simp only [Expr.eval, Sum.inr.injEq] at hv; subst hv; exact (sa ρ hρ).2
  | none =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ _ =>
      ⟨by simp [exprWork], fun v hv => by simp [Expr.eval] at hv⟩⟩
  | some a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, fun v hv => ?_⟩⟩
    simp only [Expr.eval, Option.some.injEq] at hv; subst hv; exact (sa ρ hρ).2
  | caseOpt e n s ihe ihn ihs =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, rn, hrn, rs, hrs, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, se⟩ := ihe cs sh re hre _ hc
    obtain ⟨hc2, sn⟩ := ihn _ sh rn hrn _ hc1
    obtain ⟨hc3, ss⟩ := ihs _ _ rs hrs _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    have hmax := FuelPoly.max_eval_le F M L rn.1 rs.1
    cases hE : e.eval ρ with
    | none =>
      obtain ⟨wn, vn⟩ := sn ρ hρ
      refine ⟨?_, ?_⟩
      · simp only [exprWork, hE, Option.elim, FuelPoly.eval_add]
        have := le_max_left (rn.1.eval F M L) (rs.1.eval F M L)
        omega
      · simp only [Expr.eval, hE]; exact BShp.join_ok_left L _ _ _ _ vn
    | some v =>
      obtain ⟨ws, vs⟩ := ss (.cons v ρ) ⟨ve v hE, hρ⟩
      refine ⟨?_, ?_⟩
      · simp only [exprWork, hE, Option.elim, FuelPoly.eval_add]
        have := le_max_right (rn.1.eval F M L) (rs.1.eval F M L)
        omega
      · simp only [Expr.eval, hE]; exact BShp.join_ok_right L _ _ _ _ vs
  | caseSum e l r' ihe ihl ihr =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, rl, hrl, rr, hrr, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, se⟩ := ihe cs sh re hre _ hc
    obtain ⟨hc2, sl⟩ := ihl _ _ rl hrl _ hc1
    obtain ⟨hc3, sr⟩ := ihr _ _ rr hrr _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    have hmax := FuelPoly.max_eval_le F M L rl.1 rr.1
    cases hE : e.eval ρ with
    | inl v =>
      obtain ⟨wl, vl⟩ := sl (.cons v ρ) ⟨ve.1 v hE, hρ⟩
      refine ⟨?_, ?_⟩
      · simp only [exprWork, hE, Sum.elim_inl, FuelPoly.eval_add]
        have := le_max_left (rl.1.eval F M L) (rr.1.eval F M L)
        omega
      · simp only [Expr.eval, hE]; exact BShp.join_ok_left L _ _ _ _ vl
    | inr v =>
      obtain ⟨wr, vr⟩ := sr (.cons v ρ) ⟨ve.2 v hE, hρ⟩
      refine ⟨?_, ?_⟩
      · simp only [exprWork, hE, Sum.elim_inr, FuelPoly.eval_add]
        have := le_max_right (rl.1.eval F M L) (rr.1.eval F M L)
        omega
      · simp only [Expr.eval, hE]; exact BShp.join_ok_right L _ _ _ _ vr
  | letE x b ihx ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rx, hrx, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sx⟩ := ihx cs sh rx hrx _ hc
    obtain ⟨hc2, sb⟩ := ihb _ _ rb hrb _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wx, vx⟩ := sx ρ hρ
    obtain ⟨wb, vb⟩ := sb (.cons (x.eval ρ) ρ) ⟨vx, hρ⟩
    refine ⟨?_, vb⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | op o a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, ro, hro, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    refine ⟨hca, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ
    obtain ⟨wo, vo⟩ := hH o _ ro hro _ va
    refine ⟨?_, vo⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | nil =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.some.injEq] at h; subst h
    exact ⟨by simpa [exprLoopCaps] using hc, fun ρ _ =>
      ⟨by simp [exprWork], fun v hv => by simp [Expr.eval] at hv⟩⟩
  | cons x l ihx ihl =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rx, hrx, rl, hrl, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sx⟩ := ihx cs sh rx hrx _ hc
    obtain ⟨hc2, sl⟩ := ihl _ sh rl hrl _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wx, vx⟩ := sx ρ hρ; obtain ⟨wl, vl⟩ := sl ρ hρ
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [exprWork, FuelPoly.eval_add]; omega
    · simp only [Expr.eval, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact BShp.join_ok_left L _ _ _ _ vx
      · exact BShp.join_ok_right L _ _ _ _ (vl y hy)
  | len l ihl =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rl, hrl, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sl⟩ := ihl cs sh rl hrl _ hc
    exact ⟨hca, fun ρ hρ => ⟨(sl ρ hρ).1, trivial⟩⟩
  | take n l ihn ihl =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rn, hrn, rl, hrl, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sn⟩ := ihn cs sh rn hrn _ hc
    obtain ⟨hc2, sl⟩ := ihl _ sh rl hrl _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wn, _⟩ := sn ρ hρ; obtain ⟨wl, vl⟩ := sl ρ hρ
    refine ⟨?_, fun y hy => vl y (List.mem_of_mem_take hy)⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | appendL K a b iha ihb =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rb, hrb, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    obtain ⟨hcb, sb⟩ := ihb _ sh rb hrb _ hca
    refine ⟨hcb, fun ρ hρ => ?_⟩
    obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [exprWork, FuelPoly.eval_add]; omega
    · simp only [Expr.eval] at hy
      rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
      · exact BShp.join_ok_left L _ _ _ _ (va y hy)
      · exact BShp.join_ok_right L _ _ _ _ (vb y hy)
  | findB K l p ihl ihp =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
    simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := ihl _ sh rl hrl _ hc0
    obtain ⟨hc2, sp⟩ := ihp _ _ rp hrp _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : loopX K (l.eval ρ) (fun x => exprWork Wf p (.cons x ρ)) ≤ K * rp.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun v hv => vl v (List.mem_of_mem_take (List.mem_of_find?_eq_some hv))⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | anyB K l p ihl ihp =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
    simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := ihl _ sh rl hrl _ hc0
    obtain ⟨hc2, sp⟩ := ihp _ _ rp hrp _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : loopX K (l.eval ρ) (fun x => exprWork Wf p (.cons x ρ)) ≤ K * rp.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, trivial⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | mapB K l f ihl ihf =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rf, hrf, m, hm, rfl⟩ := h
    simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := ihl _ sh rl hrl _ hc0
    obtain ⟨hc2, sf⟩ := ihf _ _ rf hrf _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : loopX K (l.eval ρ) (fun x => exprWork Wf f (.cons x ρ)) ≤ K * rf.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [exprWork, FuelPoly.eval_add]; omega
    · simp only [Expr.eval, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2
  | foldrB K l z f ihl ihz ihf =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rz, hrz, rf0, -, rf, hrf, u, hg, m, hm, rfl⟩ := h
    have hle := guardB_eq hg
    simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := ihl _ sh rl hrl _ hc0
    obtain ⟨hc2, sz⟩ := ihz _ sh rz hrz _ hc1
    obtain ⟨hc3, sf⟩ := ihf _ _ rf hrf _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ; obtain ⟨wz, vz⟩ := sz ρ hρ
    obtain ⟨hfx, hfv⟩ := foldrX_le_inv (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => exprWork Wf f (.cons x (.cons acc ρ)))
      (fun acc => BShpOK L _ (BShp.join _ rz.2.1 rf0.2.1) acc)
      (fun x => x ∈ (l.eval ρ).take K) (rf.1.eval F M L)
      (fun x acc hx hacc => (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hacc, hρ⟩).1)
      (fun x acc hx hacc => BShp.le_ok L _ _ _ _ hle
        (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hacc, hρ⟩).2)
      ((l.eval ρ).take K) (z.eval ρ) (fun _ hx => hx) (BShp.join_ok_left L _ _ _ _ vz)
    have hlen : ((l.eval ρ).take K).length * rf.1.eval F M L ≤ K * rf.1.eval F M L :=
      Nat.mul_le_mul_right _ (List.length_take_le K _)
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, hfv⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | tconst a iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, hra, rfl⟩ := h
    simp only [exprLoopCaps] at hc
    obtain ⟨hca, sa⟩ := iha cs sh ra hra _ hc
    exact ⟨hca, fun ρ hρ => ⟨(sa ρ hρ).1, fun _ => (sa ρ hρ).2⟩⟩
  | tget m i ihm ihi =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rm, hrm, ri, hri, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sm⟩ := ihm cs sh rm hrm _ hc
    obtain ⟨hc2, si⟩ := ihi _ sh ri hri _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wm, vm⟩ := sm ρ hρ; obtain ⟨wi, _⟩ := si ρ hρ
    refine ⟨?_, vm _⟩
    simp only [exprWork, FuelPoly.eval_add]; omega
  | tset m i a ihm ihi iha =>
    intro cs sh r h Ks hc
    simp only [evalExprDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rm, hrm, ri, hri, ra, hra, rfl⟩ := h
    simp only [exprLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sm⟩ := ihm cs sh rm hrm _ hc
    obtain ⟨hc2, si⟩ := ihi _ sh ri hri _ hc1
    obtain ⟨hc3, sa⟩ := iha _ sh ra hra _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨wm, vm⟩ := sm ρ hρ; obtain ⟨wi, _⟩ := si ρ hρ; obtain ⟨wa, va⟩ := sa ρ hρ
    refine ⟨?_, fun j => ?_⟩
    · simp only [exprWork, FuelPoly.eval_add]; omega
    · simp only [Expr.eval]
      split
      · exact BShp.join_ok_right L _ _ _ _ va
      · exact BShp.join_ok_left L _ _ _ _ (vm j)

/-! ### Computation soundness -/

/-- Sampler / query hook soundness: charges bound the site weights and output shapes cover every
sampler-support value / every guard-admitted answer. -/
@[expose] def CompHooksOK (A : AnsPred I) (W : SiteD pqAtomicOps I) (CH : CompHooks I) : Prop :=
  (∀ s sh r, CH.sOut s sh = some r → ∀ x, BShpOK L _ sh x →
    W.s s x ≤ r.1.eval F M L ∧ ∀ y ∈ support (I.smp.samp s x), BShpOK L _ r.2 y) ∧
  (∀ g sh r, CH.qOut g sh = some r → ∀ x, BShpOK L _ sh x →
    W.q g x ≤ r.1.eval F M L ∧ ∀ y, A g x y → BShpOK L _ r.2 y)

/-- **Computation soundness.** On success, the evaluator's fuel polynomial bounds the run-local site
sum `dynX` and its output shape covers every guarded-reachable result, on every environment
matching the input shapes; the consumed cap tags admit the syntactic loop bounds. -/
theorem evalCompDXG_sound (A : AnsPred I) (W : SiteD pqAtomicOps I) (H : OpHook)
    (hH : OpHookOK F M L W.f H) (CH : CompHooks I) (hCH : CompHooksOK F M L A W CH)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ (cs : List LoopCapTag) (sh : EnvBShp Γ) (r : DXRes t), evalCompDXG H CH cs sh c = some r →
      ∀ Ks, CapsOK F M (compLoopCaps c ++ Ks) cs → CapsOK F M Ks r.2.2 ∧
        ∀ ρ, EnvBShpOK L sh ρ → dynX A W c ρ ≤ r.1.eval F M L ∧
          ∀ y ∈ gsupp I A (wireEval c ρ), BShpOK L t r.2.1 y := by
  induction c with
  | ret e =>
    intro cs sh r h Ks hc
    simp only [compLoopCaps] at hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e cs sh r h Ks hc
    refine ⟨hc1, fun ρ hρ => ⟨?_, fun y hy => ?_⟩⟩
    · simp only [dynX]; exact (se ρ hρ).1
    · simp only [wireEval] at hy
      rw [mem_gsupp_pure hy]; exact (se ρ hρ).2
  | bind c k ihc ihk =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rc, hrc, rk, hrk, rfl⟩ := h
    simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sc⟩ := ihc cs sh rc hrc _ hc
    obtain ⟨hc2, sk⟩ := ihk _ _ rk hrk _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wc, vc⟩ := sc ρ hρ
    have hS : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
        rk.1.eval F M L :=
      csSup_le' (by
        rintro _ ⟨x, hx, rfl⟩
        exact (sk (.cons x ρ) ⟨vc x hx, hρ⟩).1)
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · simp only [wireEval] at hy
      obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
      exact (sk (.cons x ρ) ⟨vc x hx, hρ⟩).2 y hy
  | ite b c d ihc ihd =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rb, hrb, rc, hrc, rd, hrd, rfl⟩ := h
    simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sb⟩ := evalExprDXG_sound F M L W.f H hH b cs sh rb hrb _ hc
    obtain ⟨hc2, sc⟩ := ihc _ sh rc hrc _ hc1
    obtain ⟨hc3, sd⟩ := ihd _ sh rd hrd _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    have wb := (sb ρ hρ).1
    have hl := FuelPoly.eval_le_max_left F M L rc.1 rd.1
    have hr := FuelPoly.eval_le_max_right F M L rc.1 rd.1
    obtain ⟨wc, vc⟩ := sc ρ hρ
    obtain ⟨wd, vd⟩ := sd ρ hρ
    cases hB : b.eval ρ
    · refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hB, FuelPoly.eval_add, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [wireEval, hB, Bool.false_eq_true, ↓reduceIte] at hy
        exact BShp.join_ok_right L _ _ _ _ (vd y hy)
    · refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hB, FuelPoly.eval_add, ↓reduceIte]; omega
      · simp only [wireEval, hB, ↓reduceIte] at hy
        exact BShp.join_ok_left L _ _ _ _ (vc y hy)
  | caseOpt e n s ihn ihs =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, rn, hrn, rs, hrs, rfl⟩ := h
    simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e cs sh re hre _ hc
    obtain ⟨hc2, sn⟩ := ihn _ sh rn hrn _ hc1
    obtain ⟨hc3, ss⟩ := ihs _ _ rs hrs _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    have hl := FuelPoly.eval_le_max_left F M L rn.1 rs.1
    have hr := FuelPoly.eval_le_max_right F M L rn.1 rs.1
    cases hE : e.eval ρ with
    | none =>
      obtain ⟨wn, vn⟩ := sn ρ hρ
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hE, Option.elim, FuelPoly.eval_add]; omega
      · simp only [wireEval, hE] at hy
        exact BShp.join_ok_left L _ _ _ _ (vn y hy)
    | some v =>
      obtain ⟨ws, vs⟩ := ss (.cons v ρ) ⟨ve v hE, hρ⟩
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hE, Option.elim, FuelPoly.eval_add]; omega
      · simp only [wireEval, hE] at hy
        exact BShp.join_ok_right L _ _ _ _ (vs y hy)
  | caseSum e l r' ihl ihr =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, rl, hrl, rr, hrr, rfl⟩ := h
    simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e cs sh re hre _ hc
    obtain ⟨hc2, sl⟩ := ihl _ _ rl hrl _ hc1
    obtain ⟨hc3, sr⟩ := ihr _ _ rr hrr _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    have hl := FuelPoly.eval_le_max_left F M L rl.1 rr.1
    have hr := FuelPoly.eval_le_max_right F M L rl.1 rr.1
    cases hE : e.eval ρ with
    | inl v =>
      obtain ⟨wl, vl⟩ := sl (.cons v ρ) ⟨ve.1 v hE, hρ⟩
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hE, Sum.elim_inl, FuelPoly.eval_add]; omega
      · simp only [wireEval, hE] at hy
        exact BShp.join_ok_left L _ _ _ _ (vl y hy)
    | inr v =>
      obtain ⟨wr, vr⟩ := sr (.cons v ρ) ⟨ve.2 v hE, hρ⟩
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [dynX, hE, Sum.elim_inr, FuelPoly.eval_add]; omega
      · simp only [wireEval, hE] at hy
        exact BShp.join_ok_right L _ _ _ _ (vr y hy)
  | sample s e =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, ro, hro, rfl⟩ := h
    simp only [compLoopCaps] at hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e cs sh re hre _ hc
    refine ⟨hc1, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    obtain ⟨wo, vo⟩ := hCH.1 s _ ro hro _ ve
    refine ⟨?_, fun y hy => vo y (gsupp_coins_subset A _ (by simpa only [wireEval] using hy))⟩
    simp only [dynX, FuelPoly.eval_add]; omega
  | query g e =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, hre, ro, hro, rfl⟩ := h
    simp only [compLoopCaps] at hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e cs sh re hre _ hc
    refine ⟨hc1, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    obtain ⟨wo, vo⟩ := hCH.2 g _ ro hro _ ve
    refine ⟨?_, fun y hy => by
      simp only [wireEval] at hy; exact vo y (gsupp_query_inr_subset A g _ hy)⟩
    simp only [dynX, FuelPoly.eval_add]; omega
  | iter n e body ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, re, hre, rb0, -, rb, hrb, u, hg, m, hm, rfl⟩ := h
    have hle := guardB_eq hg
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, se⟩ := evalExprDXG_sound F M L W.f H hH e _ sh re hre _ hc0
    obtain ⟨hc2, sb⟩ := ih _ _ rb hrb _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨we, ve⟩ := se ρ hρ
    have hinv : ∀ k, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        BShpOK L _ (BShp.join _ re.2.1 rb0.2.1) a := fun k a ha =>
      gsupp_iterM_fits A (fun _ a => BShpOK L _ (BShp.join _ re.2.1 rb0.2.1) a) 0
        (fun a => wireEval body (.cons a ρ))
        (fun _ a ha y hy => BShp.le_ok L _ _ _ _ hle ((sb (.cons a ρ) ⟨ha, hρ⟩).2 y hy))
        k 0 (e.eval ρ) (BShp.join_ok_left L _ _ _ _ ve) a ha
    have hS : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
        (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = dynX A W body (.cons a ρ)} ≤ rb.1.eval F M L :=
      csSup_le' (by
        rintro _ ⟨k, -, a, ha, rfl⟩
        exact (sb (.cons a ρ) ⟨hinv k a ha, hρ⟩).1)
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    have hmul := Nat.mul_le_mul_left n hS
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · simp only [wireEval] at hy; exact hinv n y hy
  | findM K l p ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := evalExprDXG_sound F M L W.f H hH l _ sh rl hrl _ hc0
    obtain ⟨hc2, sp⟩ := ih _ _ rp hrp _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ) (fun x => dynX A W p (.cons x ρ)) ≤ K * rp.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun y hy v hv => ?_⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · subst hv
      simp only [wireEval] at hy
      exact vl v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))
  | anyM K l p ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := evalExprDXG_sound F M L W.f H hH l _ sh rl hrl _ hc0
    obtain ⟨hc2, sp⟩ := ih _ _ rp hrp _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ) (fun x => dynX A W p (.cons x ρ)) ≤ K * rp.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [dynX, FuelPoly.eval_add]; omega
  | mapM K l f ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rf, hrf, m, hm, rfl⟩ := h
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := evalExprDXG_sound F M L W.f H hH l _ sh rl hrl _ hc0
    obtain ⟨hc2, sf⟩ := ih _ _ rf hrf _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ) (fun x => dynX A W f (.cons x ρ)) ≤ K * rf.1.eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun ys hys z hz => ?_⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · simp only [wireEval] at hys
      obtain ⟨x, hx, hz'⟩ := (gsupp_mapML_mem A _ _ _ hys).2 z hz
      exact (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2 z hz'
  | consumeFirstM K l p mk ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rp, hrp, rm, hrm, m, hm, rfl⟩ := h
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := evalExprDXG_sound F M L W.f H hH l _ sh rl hrl _ hc0
    obtain ⟨hc2, sp⟩ := ih _ _ rp hrp _ hc1
    obtain ⟨hc3, sm⟩ := evalExprDXG_sound F M L W.f H hH mk _ _ rm hrm _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
        (fun x => dynX A W p (.cons x ρ) + exprWork W.f mk (.cons x ρ)) ≤
          K * (rp.1.add rm.1).eval F M L :=
      loopX_le_mul_mem K _ _ fun x hx => by
        have h1 := (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
        have h2 := (sm (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
        rw [FuelPoly.eval_add]; omega
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    refine ⟨?_, fun y hy => ⟨trivial, fun z hz => ?_⟩⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · simp only [wireEval] at hy
      obtain ⟨x, hx, hzx⟩ := (gsupp_consumeFirstML_mem A _ _ _ _ hy).2 z hz
      rcases hzx with rfl | rfl
      · exact BShp.join_ok_left L _ _ _ _ (vl _ (List.mem_of_mem_take hx))
      · exact BShp.join_ok_right L _ _ _ _
          (sm (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2
  | foldM K l z f ih =>
    intro cs sh r h Ks hc
    simp only [evalCompDXG, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hrl, rz, hrz, rf0, -, rf, hrf, u, hg, m, hm, rfl⟩ := h
    have hle := guardB_eq hg
    simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
    obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
    obtain ⟨hc1, sl⟩ := evalExprDXG_sound F M L W.f H hH l _ sh rl hrl _ hc0
    obtain ⟨hc2, sz⟩ := evalExprDXG_sound F M L W.f H hH z _ sh rz hrz _ hc1
    obtain ⟨hc3, sf⟩ := ih _ _ rf hrf _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩
    obtain ⟨wl, vl⟩ := sl ρ hρ
    obtain ⟨wz, vz⟩ := sz ρ hρ
    have hinv : ∀ k, ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)), BShpOK L _ (BShp.join _ rz.2.1 rf0.2.1) acc :=
      fun k acc hacc =>
      gsupp_foldML_fits A (fun _ b => BShpOK L _ (BShp.join _ rz.2.1 rf0.2.1) b)
        (fun x => x ∈ l.eval ρ) 0 _
        (fun _ x b hx hb b' hb' => BShp.le_ok L _ _ _ _ hle
          ((sf (.cons x (.cons b ρ)) ⟨vl x hx, hb, hρ⟩).2 b' hb'))
        _ 0 _ (fun _ hx => List.mem_of_mem_take hx) (BShp.join_ok_left L _ _ _ _ vz) acc hacc
    have hS : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A (foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
          v = dynX A W f (.cons x (.cons acc ρ))} ≤ rf.1.eval F M L :=
      csSup_le' (by
        rintro _ ⟨k, -, x, hx, acc, hacc, rfl⟩
        exact (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hinv k acc hacc, hρ⟩).1)
    have hm' := FuelPoly.mulTag_sound F M L hK hm
    have hmul := Nat.mul_le_mul_left K hS
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [dynX, FuelPoly.eval_add]; omega
    · simp only [wireEval] at hy; exact hinv K y hy

end Sound

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
