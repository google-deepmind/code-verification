/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compRename` in the statement of `sok_rename`)
public import Computational.Proofs.SignalPqxdh.AtomicLift
-- proof-setup: allow-public-import (`runAt2` in the statement of `sok_runAt2`)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
-- proof-setup: allow-public-import (`AEnv`, `Shp`, `NatReach` in the statements)
public import Computational.Proofs.WordRAM.Compile.NatRangeReach
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Semantic value-range obligations with cuts (`NatRangeCut`)

Untrusted. `aComp` threads the *computed* shape of a bound value into its continuation, so a
long `bind` chain is walked in one piece. For large programs that one piece is too big to
unfold. `SOK ε c U` is the semantic content of an `aComp` obligation (from `EnvSat ε`: `compFitsW`
and every guarded output satisfies `U`). It follows from the `aComp` obligation (`sok_of_aok`,
via `aComp_sound`), and it is closed under `bind` with an arbitrary *chosen* intermediate shape
(`sok_bind`, the cut), `ite`, `caseSum`, and shrinking the environment (`sok_cons_le`).
`RangeSOK` is `RangeOK` with `SOK` fields, and `natRange_holesS` is `natRange_holes` for it.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCut

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRange (aComp aComp_sound AEnv aExpr aExpr_sound Caps EnvSat
  envSat_cons IfHooks OpHooks Sat sat_mono Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (NatReach Shp.snd)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)

/-- Semantic value-range obligation: from `EnvSat ε`, `compFitsW` and outputs in `U`. -/
@[expose] def SOK {Γ : List (Ty S)} {t : Ty S} (ε : AEnv Γ) (c : Comp O I Γ t) (U : Shp t) : Prop :=
  ∀ ρ : Env Γ, EnvSat enc ε ρ →
    compFitsW w enc A c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Sat enc t U y

variable {w enc A}

theorem sok_of_aok (H : OpHooks O) (Gh : IfHooks I) (hH : H.Sound enc) (hS : Gh.SmpSound enc)
    (hA : Gh.AnsSound enc A) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t}
    {U : Shp t} (hok : (aComp w H Gh ε c).2) (hle : Shp.Le t (aComp w H Gh ε c).1 U) :
    SOK w enc A ε c U := fun ρ hρ =>
  have h := aComp_sound w enc A H Gh hH hS hA c ε ρ hρ hok
  ⟨h.1, fun y hy => sat_mono enc t _ _ y hle (h.2 y hy)⟩

/-- **Cut.** A `bind` with a chosen intermediate shape `U₁` (which must satisfy `Caps`). -/
theorem sok_bind {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) t} {U : Shp t} (U₁ : Shp a) (hc : SOK w enc A ε c U₁)
    (hcap : Caps w a U₁) (hk : SOK w enc A (.cons U₁ ε) k U) :
    SOK w enc A ε (.bind c k) U := fun ρ hρ => by
  obtain ⟨fc, sc⟩ := hc ρ hρ
  refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat enc w _ _ _ hcap (sc x hx),
    (hk _ (envSat_cons enc (sc x hx) hρ)).1⟩⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy
  obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
  exact (hk _ (envSat_cons enc (sc x hx) hρ)).2 y hy

theorem sok_ite (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : Shp t} (hb : (aExpr w H ε b).2)
    (hc : SOK w enc A ε c U) (hd : SOK w enc A ε d U) : SOK w enc A ε (.ite b c d) U :=
  fun ρ hρ => by
  obtain ⟨fb, _⟩ := aExpr_sound w enc H hH b ε ρ hρ hb
  refine ⟨⟨fb, ?_⟩, fun y hy => ?_⟩
  · split
    · exact (hc ρ hρ).1
    · exact (hd ρ hρ).1
  · simp only [wireEval] at hy
    split at hy
    · exact (hc ρ hρ).2 y hy
    · exact (hd ρ hρ).2 y hy

theorem sok_caseSum (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a b t : Ty S}
    {ε : AEnv Γ} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {U : Shp t} (he : (aExpr w H ε e).2)
    (hl : SOK w enc A (.cons (aExpr w H ε e).1.1 ε) l U)
    (hr : SOK w enc A (.cons (aExpr w H ε e).1.2 ε) r U) : SOK w enc A ε (.caseSum e l r) U :=
  fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with x | x
    · rw [hx] at se
      exact (hl _ (envSat_cons enc se hρ)).1
    · rw [hx] at se
      exact (hr _ (envSat_cons enc se hρ)).1
  · simp only [wireEval] at hy
    rcases hx : e.eval ρ with x | x
    · rw [hx] at se hy
      exact (hl _ (envSat_cons enc se hρ)).2 y hy
    · rw [hx] at se hy
      exact (hr _ (envSat_cons enc se hρ)).2 y hy

theorem sok_caseOpt (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a t : Ty S}
    {ε : AEnv Γ} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {U : Shp t} (he : (aExpr w H ε e).2)
    (hn : SOK w enc A ε n U)
    (hs : SOK w enc A (.cons (show Shp a from (aExpr w H ε e).1) ε) s U) :
    SOK w enc A ε (.caseOpt e n s) U :=
  fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with _ | x
    · exact (hn ρ hρ).1
    · rw [hx] at se
      exact (hs _ (envSat_cons enc se hρ)).1
  · simp only [wireEval] at hy
    rcases hx : e.eval ρ with _ | x
    · rw [hx] at hy
      exact (hn ρ hρ).2 y hy
    · rw [hx] at se hy
      exact (hs _ (envSat_cons enc se hρ)).2 y hy

/-- `ret` from the expression walker. -/
theorem sok_ret (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {e : Expr O Γ t} {U : Shp t} (he : (aExpr w H ε e).2) (hle : Shp.Le t (aExpr w H ε e).1 U) :
    SOK w enc A ε (.ret e : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  refine ⟨fe, fun y hy => ?_⟩
  simp only [wireEval] at hy
  cases mem_gsupp_pure hy
  exact sat_mono enc t _ _ _ hle se

/-- `findM` with the predicate body as a separate `SOK` obligation (its output shape is free). -/
theorem sok_findM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a : Ty S} {ε : AEnv Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {U : Shp (.opt a)}
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hp : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) p ())
    (hle : Shp.Le a (aExpr w H ε l).1.2 U) :
    SOK w enc A ε (.findM K l p) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ)
    (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy
  rcases y with _ | v
  · trivial
  · exact sat_mono enc a _ _ v hle
      (sl.2 v (List.mem_of_mem_take (GsuppFits.gsupp_findML_mem A _ _ v hy)))

/-- `anyM` with the predicate body as a separate `SOK` obligation. -/
theorem sok_anyM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a : Ty S} {ε : AEnv Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hp : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) p ()) :
    SOK w enc A ε (.anyM K l p) () := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  exact ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ)
    (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)).1⟩, fun _ _ => trivial⟩

/-- `mapM` with the body as a separate `SOK` obligation at a chosen element shape `Uf`. -/
theorem sok_mapM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {a b : Ty S}
    {ε : AEnv Γ} {K : Nat} {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b} {Uf : Shp b}
    {U : Shp (.list b)} (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2)
    (hf : SOK w enc A (.cons (show Shp a from (aExpr w H ε l).1.2) ε) f Uf)
    (hle : Shp.Le (.list b) ((min K (aExpr w H ε l).1.1 : Nat), Uf) U) :
    SOK w enc A ε (.mapM K l f) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) => hf (.cons x ρ)
    (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy
  obtain ⟨hlen, hm⟩ := GsuppFits.gsupp_mapML_mem A _ _ y hy
  refine sat_mono enc (.list b) _ _ y hle ⟨?_, fun z hz => ?_⟩
  · rw [hlen, List.length_take]
    exact min_le_min (Nat.le_refl K) sl.1
  · obtain ⟨x, hx, hz⟩ := hm z hz
    exact (hf' x hx).2 z hz

/-- `iter` with an explicit indexed invariant family `sh` (the body as a separate `SOK`
obligation from `sh j` to `sh (j + 1)`). -/
theorem sok_iter (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} {U : Shp t} (sh : Nat → Shp t)
    (hn : MainSecurity.Fits w n) (he : (aExpr w H ε e).2) (h0 : Shp.Le t (aExpr w H ε e).1 (sh 0))
    (hb : ∀ j, j < n → SOK w enc A (.cons (sh j) ε) body (sh (j + 1)))
    (hcap : ∀ j, j < n → Caps w t (sh j)) (hout : Shp.Le t (sh n) U) :
    SOK w enc A ε (.iter n e body) U := fun ρ hρ => by
  obtain ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  have hinv : ∀ (j : Nat), j ≤ n → ∀ y ∈ gsupp I A
      (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), Sat enc t (sh j) y := by
    intro j hj y hy
    have := GsuppFits.gsupp_iterM_fits A
      (fun B a => B ≤ n → Sat enc t (sh B) a) 1
      (fun a => wireEval body (.cons a ρ))
      (fun B a ha y hy hB => (hb B (by omega) _ (envSat_cons enc (ha (by omega)) hρ)).2 y hy)
      j 0 (e.eval ρ) (fun _ => sat_mono enc _ _ _ _ h0 se) y hy
    simpa using this (by simpa using hj)
  refine ⟨⟨hn, fe, fun j hj a ha => ?_⟩, fun y hy => ?_⟩
  · have hsa := hinv j (Nat.le_of_lt hj) a ha
    exact ⟨valFitsW_of_sat enc w _ _ _ (hcap j hj) hsa,
      (hb j hj _ (envSat_cons enc hsa hρ)).1⟩
  · simp only [wireEval] at hy
    exact sat_mono enc _ _ _ _ hout (hinv n (Nat.le_refl n) y hy)

/-- `foldM` with an explicit indexed invariant family `sh` for the accumulator. -/
theorem sok_foldM (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t u : Ty S}
    {ε : AEnv Γ} {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} {U : Shp u} (sh : Nat → Shp u)
    (hK : MainSecurity.Fits w K) (hl : (aExpr w H ε l).2) (hz : (aExpr w H ε z).2)
    (h0 : Shp.Le u (aExpr w H ε z).1 (sh 0))
    (hb : ∀ j, j < min K (aExpr w H ε l).1.1 →
      SOK w enc A (.cons (show Shp t from (aExpr w H ε l).1.2) (.cons (sh j) ε)) f (sh (j + 1)))
    (hcap : ∀ j, j < min K (aExpr w H ε l).1.1 → Caps w u (sh j))
    (hout : ∀ j, j ≤ min K (aExpr w H ε l).1.1 → Shp.Le u (sh j) U) :
    SOK w enc A ε (.foldM K l z f) U := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := aExpr_sound w enc H hH l ε ρ hρ hl
  obtain ⟨fz, sz⟩ := aExpr_sound w enc H hH z ε ρ hρ hz
  have hstep : ∀ j x acc, j < min K (aExpr w H ε l).1.1 → Sat enc _ (aExpr w H ε l).1.2 x →
      Sat enc _ (sh j) acc →
      compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
        ∀ y ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))), Sat enc _ (sh (j + 1)) y :=
    fun j x acc hj hx hacc => hb j hj _ (envSat_cons enc hx (envSat_cons enc hacc hρ))
  have hinv : ∀ (xs : List _), (∀ x ∈ xs, Sat enc _ (aExpr w H ε l).1.2 x) →
      xs.length ≤ min K (aExpr w H ε l).1.1 →
      ∀ y ∈ gsupp I A (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) xs), Sat enc _ (sh xs.length) y := by
    intro xs hxs hl y hy
    have := GsuppFits.gsupp_foldML_fits A
      (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
      (fun x => Sat enc _ (aExpr w H ε l).1.2 x) 1
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun B x b hx hb' b' hb'' hB => (hstep B x b (by omega) hx (hb' (by omega))).2 b' hb'')
      xs 0 (z.eval ρ) hxs (fun _ => sat_mono enc _ _ _ _ h0 sz) y hy
    simpa using this (by simpa using hl)
  have hsl : ∀ j, ∀ v ∈ (l.eval ρ).take j, Sat enc _ (aExpr w H ε l).1.2 v :=
    fun j v hv => sl.2 v (List.mem_of_mem_take hv)
  refine ⟨⟨hK, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_⟩
  · have hjl : j < (l.eval ρ).length := by
      rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    have hjm : j < min K (aExpr w H ε l).1.1 := by
      have h1 : (l.eval ρ).length ≤ (aExpr w H ε l).1.1 := sl.1
      omega
    have hlt : ((l.eval ρ).take j).length = j := by
      rw [List.length_take]; omega
    have hsa := hinv _ (hsl j) (by omega) acc hacc
    rw [hlt] at hsa
    exact ⟨valFitsW_of_sat enc w _ _ _ (hcap j hjm) hsa,
      (hstep j x acc hjm (sl.2 x (List.mem_of_getElem? hx)) hsa).1⟩
  · simp only [wireEval] at hy
    have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
    exact sat_mono enc _ _ _ _ (hout _ hlen) (hinv _ (hsl K) hlen y hy)

/-- Shrinking the head of the environment. -/
theorem sok_cons_le {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {c : Comp O I (a :: Γ) t}
    {U : Shp t} {s s' : Shp a} (hle : Shp.Le a s s') (h : SOK w enc A (.cons s' ε) c U) :
    SOK w enc A (.cons s ε) c U := fun ρ hρ => by
  cases ρ with
  | cons v ρ => exact h _ ⟨sat_mono enc a _ _ v hle hρ.1, hρ.2⟩

/-- Enlarging the output shape. -/
theorem sok_out_le {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t} {U U' : Shp t}
    (hle : Shp.Le t U U') (h : SOK w enc A ε c U) : SOK w enc A ε c U' := fun ρ hρ =>
  ⟨(h ρ hρ).1, fun y hy => sat_mono enc t _ _ y hle ((h ρ hρ).2 y hy)⟩

/-! ## Renaming (semantic) -/

section Rename

open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen exprRename compRename exprRename_eval)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)

theorem lift_get {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a)
    {ρ : Env Γ} {ρ' : Env Δ} (hρ : ∀ {a} (v : ReductionDsl.Var Γ a), ρ'.get (ξ v) = ρ.get v)
    (x : u.denote) :
    ∀ {a} (v : ReductionDsl.Var (u :: Γ) a),
      (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v := by
  intro a v; cases v <;> simp [liftRen, Env.get, hρ]

variable (w enc) in
theorem exprFitsW_rename {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a) (ρ : Env Γ)
      (ρ' : Env Δ), (∀ {a} (v : ReductionDsl.Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      exprFitsW w enc (exprRename ξ e) ρ' = exprFitsW w enc e ρ := by
  induction e with
  | var v => intros; rfl
  | unit | bool _ | nat _ | none | nil => intros; rfl
  | add a b iha ihb | cons a b iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ,
      exprRename_eval b ξ ρ ρ' hρ]
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | mulK _ a iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | op _ a iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha | inl a iha | inr a iha
  | some a iha | len a iha | tconst a iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, iha ξ ρ ρ' hρ]
  | ite c a b ihc iha ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ,
      exprRename_eval c ξ ρ ρ' hρ]
  | tset m i a ihm ihi iha =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, ihm ξ ρ ρ' hρ, ihi ξ ρ ρ' hρ, iha ξ ρ ρ' hρ]
  | caseOpt e n s ihe ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, ihe ξ ρ ρ' hρ, ihn ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => rfl
    | some x => simp only [ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  | caseSum e l r ihe ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  | letE e b ihe ihb =>
    intro Δ ξ ρ ρ' hρ
    simp only [exprRename, exprFitsW, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ,
      ihb (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ') (lift_get ξ hρ _)]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [exprRename, exprFitsW, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ, hp]
  | foldrB K l z f ihl ihz ihf =>
    intro Δ ξ ρ ρ' hρ
    have hfe := fun y acc => exprRename_eval f (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    have hf := fun y acc => ihf (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [exprRename, exprFitsW, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      exprRename_eval z ξ ρ ρ' hρ, hfe, hf]

theorem wireEval_rename {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a) (ρ : Env Γ)
      (ρ' : Env Δ), (∀ {a} (v : ReductionDsl.Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c with
  | ret e => intro Δ ξ ρ ρ' hρ; simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    intro Δ ξ ρ ρ' hρ
    have hk := fun x => ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, wireEval, ihc ξ ρ ρ' hρ, hk]
  | ite b c d ihc ihd =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
  | caseSum e l r ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)
  | sample s e => intro Δ ξ ρ ρ' hρ; simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | query g e =>
    intro Δ ξ ρ ρ' hρ; simp only [compRename, wireEval]
    rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    intro Δ ξ ρ ρ' hρ
    have hb := fun x => ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ, hb]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, hp]
  | consumeFirstM K l p mk ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hm := fun x => exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, hp, hm]
  | foldM K l z f ihf =>
    intro Δ ξ ρ ρ' hρ
    have hf := fun y acc => ihf (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ, hf]

variable (w enc A) in
theorem compFitsW_rename {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a) (ρ : Env Γ)
      (ρ' : Env Δ), (∀ {a} (v : ReductionDsl.Var Γ a), ρ'.get (ξ v) = ρ.get v) →
      compFitsW w enc A (compRename ξ c) ρ' = compFitsW w enc A c ρ := by
  induction c with
  | ret e => intro Δ ξ ρ ρ' hρ; simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    intro Δ ξ ρ ρ' hρ
    have hk := fun x => ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, compFitsW, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ, hk]
  | ite b c d ihc ihd =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compFitsW, exprFitsW_rename w enc b ξ ρ ρ' hρ,
      exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [ihn ξ ρ ρ' hρ]
    | some x => simp only [ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
  | caseSum e l r ihl ihr =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp only [ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)]
    | inr y => simp only [ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (lift_get ξ hρ y)]
  | sample s e =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
  | query g e =>
    intro Δ ξ ρ ρ' hρ
    simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    intro Δ ξ ρ ρ' hρ
    have hb := fun x => ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hw := fun x => wireEval_rename (I := I) body (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (lift_get ξ hρ x)
    simp only [compRename, compFitsW, exprFitsW_rename w enc e ξ ρ ρ' hρ,
      exprRename_eval e ξ ρ ρ' hρ, hb, hw]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    simp only [compRename, compFitsW, exprFitsW_rename w enc l ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, hp]
  | consumeFirstM K l p mk ihp =>
    intro Δ ξ ρ ρ' hρ
    have hp := fun x => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (lift_get ξ hρ x)
    have hm := fun x => exprFitsW_rename w enc mk (liftRen ξ) (.cons x ρ) (.cons x ρ')
      (lift_get ξ hρ x)
    simp only [compRename, compFitsW, exprFitsW_rename w enc l ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, hp, hm]
  | foldM K l z f ihf =>
    intro Δ ξ ρ ρ' hρ
    have hf := fun y acc => ihf (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
      (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    have hw := fun y acc => wireEval_rename (I := I) f (liftRen (liftRen ξ))
      (.cons y (.cons acc ρ)) (.cons y (.cons acc ρ')) (lift_get _ (lift_get ξ hρ acc) y)
    simp only [compRename, compFitsW, exprFitsW_rename w enc l ξ ρ ρ' hρ,
      exprFitsW_rename w enc z ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ,
      exprRename_eval z ξ ρ ρ' hρ, hf, hw]

/-- `SOK` transported along a renaming, given a pull-back of satisfying environments. -/
theorem sok_rename {Γ Δ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {ε' : AEnv Δ} {c : Comp O I Γ t}
    {U : Shp t} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a)
    (hε : ∀ ρ' : Env Δ, EnvSat enc ε' ρ' →
      ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : ReductionDsl.Var Γ a), ρ'.get (ξ v) = ρ.get v)
    (h : SOK w enc A ε c U) : SOK w enc A ε' (compRename ξ c) U := fun ρ' hρ' => by
  obtain ⟨ρ, hρ, hget⟩ := hε ρ' hρ'
  rw [compFitsW_rename w enc A c ξ ρ ρ' hget, wireEval_rename c ξ ρ ρ' hget]
  exact h ρ hρ

end Rename

/-! ## `runAt2` (atomic lifting into a two-variable context) -/

section RunAt2

open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 ren2)
open _root_.SignalPqxdh.Costed (pqAtomicOps)
open _root_.ReductionDsl (pqAtomicSig)

/-- `runAt2 aE bE m` from walker obligations on `aE`, `bE` and an `SOK` of `m` on the closed
two-variable environment `[sA, sB]`. -/
theorem sok_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {Γ : List (Ty pqAtomicSig)} {a b r : Ty pqAtomicSig} {ε : AEnv Γ}
    {aE : Expr pqAtomicOps Γ a} {bE : Expr pqAtomicOps Γ b} {m : Comp pqAtomicOps I [a, b] r}
    {U : Shp r} (sA : Shp a) (sB : Shp b)
    (ha : (aExpr w H ε aE).2) (hla : Shp.Le a (aExpr w H ε aE).1 sA) (hcA : Caps w a sA)
    (hb : (aExpr w H ε bE).2) (hlb : Shp.Le b (aExpr w H ε bE).1 sB) (hcB : Caps w b sB)
    (hm : SOK w enc A (.cons sA (.cons sB .nil)) m U) :
    SOK w enc A ε (runAt2 aE bE m) U := by
  refine sok_bind sB (sok_ret H hH hb hlb) hcB (sok_bind sA ?_ hcA ?_)
  · refine sok_rename (c := (.ret aE : Comp pqAtomicOps I Γ a)) (ε := ε) .succ ?_
      (sok_ret H hH ha hla)
    intro ρ' hρ'
    cases ρ' with
    | cons y ρ => exact ⟨ρ, hρ'.2, fun v => rfl⟩
  · refine sok_rename ren2 ?_ hm
    intro ρ' hρ'
    cases ρ' with
    | cons x ρ' =>
      cases ρ' with
      | cons y ρ =>
        refine ⟨.cons x (.cons y .nil), ⟨hρ'.1, hρ'.2.1, trivial⟩, fun v => ?_⟩
        rcases v with _ | _ | v
        · rfl
        · rfl
        · cases v

end RunAt2

variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

variable (w enc A) in
/-- `RangeOK` with semantic (`SOK`) fields. -/
structure RangeSOK (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat)
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut) : Prop where
  init : ∃ U, SOK w enc A (.cons xA .nil) R.init U ∧ Shp.Le R.σ (Shp.snd U) (σA 0)
  step : ∀ k, k < qFuel → ∃ U, SOK w enc A (.cons (σA k) (.cons qA .nil)) R.handle U ∧
    Shp.Le R.σ (Shp.snd U) (σA (k + 1))
  fin : ∀ k, k ≤ qFuel → ∃ U, SOK w enc A (.cons (σA k) (.cons bA .nil)) R.finish U

/-- **Value-range compiler holes from `RangeSOK`** (same conclusion as `natRange_holes`). -/
theorem natRange_holesS (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat)
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut)
    (hok : RangeSOK w enc A R qFuel σA xA qA bA)
    (x : rIn.denote) (hx : Sat enc rIn xA x)
    (Q_in : G.Domain → Prop) (hQ : ∀ t, Q_in t → Sat enc Cd.Q qA (Cd.qenc t))
    (hb : ∀ b : aOut.denote, Sat enc aOut bA b)
    {X : Type} (Inv : Nat → X → R.σ.denote → Prop) :
    let Reach := NatReach enc R qFuel σA
    compFitsW w enc A R.init (.cons x .nil) ∧
    (∀ n t snap s, n < qFuel → Q_in t → Inv (n + 1) snap s → Reach (n + 1) s →
      compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n snap s b, n ≤ qFuel → Inv n snap s → Reach n s →
      compFitsW w enc A R.finish (.cons s (.cons b .nil))) ∧
    (∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2) ∧
    (∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2) := by
  intro Reach
  obtain ⟨UI, hI, hIo⟩ := hok.init
  have sI := hI (.cons x .nil) (envSat_cons enc hx trivial)
  refine ⟨sI.1, ?_, ?_, ?_, ?_⟩
  · intro n t _ s hn ht _ hs
    obtain ⟨U, hU, _⟩ := hok.step _ (show qFuel - (n + 1) < qFuel by omega)
    exact (hU (.cons s (.cons (Cd.qenc t) .nil)) (envSat_cons enc hs (envSat_cons enc (hQ t ht) trivial))).1
  · intro n _ s b hn _ hs
    obtain ⟨U, hU⟩ := hok.fin _ (show qFuel - n ≤ qFuel by omega)
    exact (hU (.cons s (.cons b .nil)) (envSat_cons enc hs (envSat_cons enc (hb b) trivial))).1
  · intro v hv
    have h := (sI.2 v hv).2
    show Sat enc R.σ (σA (qFuel - qFuel)) v.2
    rw [Nat.sub_self]
    exact sat_mono enc R.σ _ _ v.2 hIo h
  · intro n s hn hs t ht v hv
    obtain ⟨U, hU, hUo⟩ := hok.step _ (show qFuel - (n + 1) < qFuel by omega)
    have h := ((hU (.cons s (.cons (Cd.qenc t) .nil)) (envSat_cons enc hs (envSat_cons enc (hQ t ht) trivial))).2 v hv).2
    have e : qFuel - n = qFuel - (n + 1) + 1 := by omega
    show Sat enc R.σ (σA (qFuel - n)) v.2
    rw [e]
    exact sat_mono enc R.σ _ _ v.2 hUo h

end Computational.Proofs.WordRAM.Compile.NatRangeCut
