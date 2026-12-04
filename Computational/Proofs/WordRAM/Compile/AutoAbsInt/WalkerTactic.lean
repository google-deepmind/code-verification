/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Proof-Producing `MetaM` Abstract-Interpretation Walker (`Compile/AutoAbsInt/WalkerTactic`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero `maxHeartbeats 0`).

Implements a forward, single-pass, path-sensitive abstract interpreter in `MetaM` that emits
compact `O(|DAG|)` kernel proof terms via `Auto.Analyzer` and `AutoAbsInt.RefinedAnalyzer`
soundness lemmas:

* **`absint_expr`**: top-down checking + bottom-up synthesis for `AutoExprOK`, with tag-based
  dead-branch pruning on `Expr.caseOpt`/`Expr.caseSum`, join-free checking on nested branches
  (solving 26-branch `stepBaseMirrorHop1Expr` and nested `findB`/`anyB` `guardPromoteHop1Expr`
  without `AbsVal.join` or `Nat.max` blowup), `0`-addition elimination, and modular `O(1)`
  helper-lemma dispatch.
* **`absint_comp`**: top-down `AutoOK` / `AutoOKAcc` walker with:
  1. Path-sensitive `.lt (proj var) (.nat k)` branch refinement (`autoOKAcc_ite_lt_nat_extract`),
  2. Tag-based dead-branch pruning on `BoolAbs`, `OptTag`, and `SumTag`,
  3. Fused `.bind (.ret e) k` and `.bind (.query g e) k` steps with `0 + w` / `w + 0`
     elimination in `MetaM` (avoiding Lean 4's unary `Nat.add` zero-alignment OOM on `≥ 10^9`),
  4. Modular `O(1)` helper-lemma dispatch (`lemmas:=[...]`),
  5. Large-constant-safe structural leaf splitting (`AbsVal.Le`, `AbsVal.Caps`, `Nat.max_le`,
     `And`, `True`, `le_rfl`, `Nat.min_le_left/right`, user-supplied `leaf:=...`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic

open Lean Meta Elab Tactic
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks autoExpr_add autoExpr_and autoExpr_anyB autoExpr_bool autoExpr_eqN autoExpr_findB
  autoExpr_fst autoExpr_inl autoExpr_inr autoExpr_len autoExpr_lt autoExpr_nat autoExpr_nil
  autoExpr_none autoExpr_not autoExpr_op_hook autoExpr_pair autoExpr_snd autoExpr_some
  autoExpr_sub autoExpr_take autoExpr_tconst autoExpr_tget autoExpr_unit autoExpr_var_succ
  autoExpr_var_zero autoOKAcc_ret autoOK_of_acc)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (autoExpr_caseOpt_bot
  autoExpr_caseOpt_check autoExpr_caseOpt_none autoExpr_caseOpt_some autoExpr_caseSum_bot
  autoExpr_caseSum_check autoExpr_caseSum_inl autoExpr_caseSum_inr autoExpr_ite_check
  autoExpr_letE_work autoExpr_work_le autoOKAcc_bind_query_acc autoOKAcc_bind_ret_acc
  autoOKAcc_caseOpt_acc autoOKAcc_caseOpt_bot autoOKAcc_caseOpt_none_acc autoOKAcc_caseOpt_some_acc
  autoOKAcc_caseSum_acc autoOKAcc_caseSum_bot autoOKAcc_caseSum_inl_acc autoOKAcc_caseSum_inr_acc
  autoOKAcc_ite_acc autoOKAcc_ite_bot autoOKAcc_ite_ff_acc autoOKAcc_ite_lt_nat_extract
  autoOKAcc_ite_tt_acc extractPathVar)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)

/-! ## §1. Work-Clean & Join-Free Cut Lemmas for `MetaM` Emission -/

section CutLemmas

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoExpr_weaken_out {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U₁ U₂ : AbsVal B t} {w₁ w₂ : Nat}
    (h : AutoExprOK w enc B opW ε e U₁ w₁)
    (hle : AbsVal.Le B t U₁ U₂) (hw : w₁ ≤ w₂) :
    AutoExprOK w enc B opW ε e U₂ w₂ :=
  h.weaken (AbsEnv.le_refl B ε) hle hw

theorem autoExpr_pair_work {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {a : Expr O Γ t} {b : Expr O Γ u} {aa : AbsVal B t} {ab : AbsVal B u} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.pair a b) (aa, ab) wOut :=
  autoExpr_work_le (autoExpr_pair ha hb) hw

theorem autoExpr_add_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hf : Fits w (aa.cap + ab.cap)) (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.add a b) ⟨aa.cap + ab.cap, false⟩ wOut :=
  autoExpr_work_le (autoExpr_add ha hb hf) hw

theorem autoExpr_sub_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.sub a b) ⟨aa.cap, aa.short⟩ wOut :=
  autoExpr_work_le (autoExpr_sub ha hb) hw

theorem autoExpr_lt_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.lt a b) .top wOut :=
  autoExpr_work_le (autoExpr_lt ha hb) hw

theorem autoExpr_eqN_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.eqN a b) .top wOut :=
  autoExpr_work_le (autoExpr_eqN ha hb) hw

theorem autoExpr_and_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .bool}
    {aa ab : BoolAbs} {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.and a b) (BoolAbs.and aa ab) wOut :=
  autoExpr_work_le (autoExpr_and ha hb) hw

theorem autoExpr_take_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {n : Expr O Γ .nat} {l : Expr O Γ (.list t)} {an : NatAbs} {L wn wl wOut : Nat}
    {al : AbsVal B t}
    (hn : AutoExprOK w enc B opW ε n an wn) (hl : AutoExprOK w enc B opW ε l (L, al) wl)
    (hw : wn + wl ≤ wOut) :
    AutoExprOK w enc B opW ε (.take n l) (min an.cap L, al) wOut :=
  autoExpr_work_le (autoExpr_take hn hl) hw

/-- Join-free `Expr.cons` rule: checks `ax ≤ al` directly without building `AbsVal.join`. -/
theorem autoExpr_cons_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {x : Expr O Γ t} {l : Expr O Γ (.list t)} {ax al : AbsVal B t} {L wx wl wOut : Nat}
    (hx : AutoExprOK w enc B opW ε x ax wx)
    (hl : AutoExprOK w enc B opW ε l (L, al) wl)
    (hle : AbsVal.Le B t ax al)
    (hL : Fits w (L + 1))
    (hw : wx + wl ≤ wOut) :
    AutoExprOK w enc B opW ε (.cons x l) (L + 1, al) wOut := fun ρ hF hρ => by
  obtain ⟨fx, sx, hwx⟩ := hx ρ hF hρ
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hL⟩,
    ⟨Nat.add_le_add_right sl.1 1, fun y hy => ?_⟩, Nat.le_trans (Nat.add_le_add hwx hwl) hw⟩
  rcases List.mem_cons.1 hy with rfl | hmem
  · exact AbsVal.sat_mono B w t ax al _ hle sx
  · exact sl.2 y hmem

theorem autoExpr_tget_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {am : AbsVal B t} {ai : NatAbs}
    {wm wi wOut : Nat}
    (hm : AutoExprOK w enc B opW ε m am wm) (hi : AutoExprOK w enc B opW ε i ai wi)
    (hw : wm + wi ≤ wOut) :
    AutoExprOK w enc B opW ε (.tget m i) am wOut :=
  autoExpr_work_le (autoExpr_tget hm hi) hw

/-- Join-free `Expr.tset` rule: checks `av ≤ am` directly without building `AbsVal.join`. -/
theorem autoExpr_tset_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t}
    {am av : AbsVal B t} {ai : NatAbs} {wm wi wv wOut : Nat}
    (hm : AutoExprOK w enc B opW ε m am wm)
    (hi : AutoExprOK w enc B opW ε i ai wi)
    (hv : AutoExprOK w enc B opW ε v av wv)
    (hle : AbsVal.Le B t av am)
    (hw : wm + wi + wv ≤ wOut) :
    AutoExprOK w enc B opW ε (.tset m i v) am wOut := fun ρ hF hρ => by
  obtain ⟨fm, sm, hwm⟩ := hm ρ hF hρ
  obtain ⟨fi, _, hwi⟩ := hi ρ hF hρ
  obtain ⟨fv, sv, hwv⟩ := hv ρ hF hρ
  refine ⟨⟨fm, fi, fv⟩, fun j hj => ?_,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hwm hwi) hwv) hw⟩
  dsimp only [Expr.eval]
  split
  · exact AbsVal.sat_mono B w t av am _ hle sv
  · exact sm j hj

theorem autoExpr_op_hook_work (H : OpAbsHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (O.dom o)} {a : AbsVal B (O.dom o)}
    {we wOut : Nat}
    (he : AutoExprOK w enc B opW ε e a we)
    (out : AbsVal B (O.cod o)) (io ow : Nat)
    (hcond : H.opCond o a)
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out)
    (hfit : Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (io + 1)))
    (hw : we + ow ≤ wOut) :
    AutoExprOK w enc B opW ε (.op o e) out wOut :=
  autoExpr_work_le (autoExpr_op_hook H hH o he out io ow hcond hout hio hwork hcap hfit) hw

theorem autoExpr_anyB_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp)
    (hw : wl + K * wp ≤ wOut) :
    AutoExprOK w enc B opW ε (.anyB K l p) .top wOut :=
  autoExpr_work_le (autoExpr_anyB hK hl hp)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right wp (Nat.min_le_left K L)) wl) hw)

theorem autoExpr_findB_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp)
    (hw : wl + K * wp ≤ wOut) :
    AutoExprOK w enc B opW ε (.findB K l p) (.any, ae) wOut :=
  autoExpr_work_le (autoExpr_findB hK hl hp)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right wp (Nat.min_le_left K L)) wl) hw)

theorem autoExpr_ite_join_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {bc : BoolAbs} {Ua Ub U : AbsVal B t} {wc wa wb wOut : Nat}
    (hc : AutoExprOK w enc B opW ε c bc wc)
    (ha : AutoExprOK w enc B opW ε a Ua wa)
    (hb : AutoExprOK w enc B opW ε b Ub wb)
    (hEq : AbsVal.join B t Ua Ub = U)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.ite c a b) U wOut :=
  autoExpr_ite_check hc
    (ha.weaken (AbsEnv.le_refl B ε) (hEq ▸ AbsVal.le_join_left B t Ua Ub) (Nat.le_refl _))
    (hb.weaken (AbsEnv.le_refl B ε) (hEq ▸ AbsVal.le_join_right B t Ua Ub) (Nat.le_refl _))
    hwa hwb

theorem autoExpr_caseOpt_join_work {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {Un Us U : AbsVal B u} {we wn ws wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, ae) we)
    (hn : AutoExprOK w enc B opW ε n Un wn)
    (hs : AutoExprOK w enc B opW (.cons ae ε) s Us ws)
    (hEq : AbsVal.join B u Un Us = U)
    (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) U wOut :=
  autoExpr_caseOpt_check he
    (hn.weaken (AbsEnv.le_refl B ε) (hEq ▸ AbsVal.le_join_left B u Un Us) (Nat.le_refl _))
    (hs.weaken (AbsEnv.le_refl B _) (hEq ▸ AbsVal.le_join_right B u Un Us) (Nat.le_refl _))
    hwn hws

theorem autoExpr_caseSum_join_work {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {Ul Ur U : AbsVal B v} {we wl wr wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, al, ar) we)
    (hl : AutoExprOK w enc B opW (.cons al ε) l Ul wl)
    (hr : AutoExprOK w enc B opW (.cons ar ε) r Ur wr)
    (hEq : AbsVal.join B v Ul Ur = U)
    (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseSum e l r) U wOut :=
  autoExpr_caseSum_check he
    (hl.weaken (AbsEnv.le_refl B _) (hEq ▸ AbsVal.le_join_left B v Ul Ur) (Nat.le_refl _))
    (hr.weaken (AbsEnv.le_refl B _) (hEq ▸ AbsVal.le_join_right B v Ul Ur) (Nat.le_refl _))
    hwl hwr

theorem autoOKAcc_ret_pair_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e₁ : Expr O Γ t} {e₂ : Expr O Γ u} {V₁ : AbsVal B t} {V₂ : AbsVal B u}
    {w₁ w₂ wPair used cap : Nat}
    (h₁ : AutoExprOK w enc B W.f ε e₁ V₁ w₁)
    (h₂ : AutoExprOK w enc B W.f ε e₂ V₂ w₂)
    (hPair : w₁ + w₂ ≤ wPair)
    (hw : used + wPair ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.ret (.pair e₁ e₂) : Comp O I Γ (.prod t u)) (V₁, V₂) used cap :=
  autoOKAcc_ret (autoExpr_pair_work h₁ h₂ hPair) (AbsVal.le_refl B (.prod t u) (V₁, V₂)) hw

theorem autoExpr_pair_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {a : Expr O Γ t} {b : Expr O Γ u} {Ua : AbsVal B t} {Ub : AbsVal B u}
    {wa wb wOut : Nat}
    (ha : AutoExprOK w enc B opW ε a Ua wa)
    (hb : AutoExprOK w enc B opW ε b Ub wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.pair a b) (Ua, Ub) wOut :=
  autoExpr_pair_work ha hb hw

theorem autoExpr_none_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {tg : OptTag} {ae : AbsVal B t} {wOut : Nat}
    (htg : OptTag.Le .none tg) :
    AutoExprOK w enc B opW ε (.none : Expr O Γ (.opt t)) (tg, ae) wOut := fun _ _ _ =>
  ⟨trivial, by cases tg <;> simp [OptTag.Le, AbsVal.Sat, Expr.eval] at htg ⊢, Nat.zero_le _⟩

theorem autoExpr_some_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ t} {tg : OptTag} {ae : AbsVal B t} {wOut : Nat}
    (he : AutoExprOK w enc B opW ε e ae wOut)
    (htg : OptTag.Le .some tg) :
    AutoExprOK w enc B opW ε (.some e) (tg, ae) wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, by cases tg <;> simp [OptTag.Le] at htg ⊢ <;> exact se, hwe⟩

theorem autoExpr_inl_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ t} {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {wOut : Nat}
    (he : AutoExprOK w enc B opW ε e al wOut)
    (htg : SumTag.Le .inl tg) :
    AutoExprOK w enc B opW ε (.inl e) (tg, al, ar) wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact se, hwe⟩

theorem autoExpr_inr_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ u} {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {wOut : Nat}
    (he : AutoExprOK w enc B opW ε e ar wOut)
    (htg : SumTag.Le .inr tg) :
    AutoExprOK w enc B opW ε (.inr e) (tg, al, ar) wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact se, hwe⟩

theorem le_zero_add_right {a : Nat} : 0 + a ≤ a := Nat.le_of_eq (Nat.zero_add a)
theorem le_add_zero_left {a : Nat} : a + 0 ≤ a := Nat.le_of_eq (Nat.add_zero a)
theorem le_of_zero_add_le {a c : Nat} (h : a ≤ c) : 0 + a ≤ c := by rw [Nat.zero_add]; exact h
theorem le_of_add_zero_le {a c : Nat} (h : a ≤ c) : a + 0 ≤ c := by rw [Nat.add_zero]; exact h
theorem le_of_zero_add_zero_le {c : Nat} : 0 + 0 ≤ c := Nat.zero_le c

end CutLemmas

/-! ## §2. Core `MetaM` Utilities (Unfolding, Tag Inspection, Zero-Work Normalization, Leaves) -/

/-- Unfold definitions at head until the head is a constructor, stopping early if the head
matches a registered modular helper lemma name. -/
meta partial def unfoldToCtorStop (stopHeads : NameSet) (e : Expr) (fuel : Nat := 32) :
    MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if stopHeads.contains n then
        return cur
      if let some (.ctorInfo _) := (← getEnv).find? n then
        return cur
    match ← unfoldDefinition? cur with
    | some next => cur ← whnfCore (next.cleanupAnnotations)
    | none => return cur
  return cur

/-- Check if an expression is syntactically the natural number literal `0`. -/
meta def isNatZero (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  let e := e.cleanupAnnotations
  if e.nat? == some 0 then return true
  if e.isAppOf ``Nat.zero then return true
  if e.isAppOf ``OfNat.ofNat then
    let args := e.getAppArgs
    if args.size ≥ 2 && args[1]!.nat? == some 0 then return true
  return false

/-- Extract `(a, b)` if `e` is `a + b` (`HAdd.hAdd` or `Nat.add`). -/
meta def splitNatAdd (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``HAdd.hAdd && e.getAppArgs.size == 6 then
    some (e.getAppArgs[4]!, e.getAppArgs[5]!)
  else if e.isAppOf ``Nat.add && e.getAppArgs.size == 2 then
    some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else
    none

/-- Strip `0 +` / `+ 0` from the LHS of `a + b ≤ rhs`, returning `(g', simplifiedLhs, rhs)`. -/
meta def stripZeroAddLhs (g : MVarId) : MetaM (Option (MVarId × Expr × Expr)) := do
  if ← g.isAssigned then return none
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 do return none
  let lhs := ty.getAppArgs[2]!.cleanupAnnotations
  let rhs := ty.getAppArgs[3]!.cleanupAnnotations
  let some (a, b) := splitNatAdd lhs | return some (g, lhs, rhs)
  let za ← isNatZero a
  let zb ← isNatZero b
  if za && zb then
    if rhs.isMVar then
      let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
      return some (g', b, rhs)
    else
      let _ ← g.applyConst ``le_of_zero_add_zero_le
      return none
  else if za then
    let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
    return some (g', b, rhs)
  else if zb then
    let [g'] ← g.applyConst ``le_of_add_zero_le | return some (g, lhs, rhs)
    return some (g', a, rhs)
  else
    return some (g, lhs, rhs)

/-- Extract a `Nat` literal value from either a raw `Expr.lit (.natVal n)` or `OfNat.ofNat _ n _`. -/
meta def natLitVal? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.nat? then some n
  else if e.isAppOf ``Nat.zero then some 0
  else if e.isAppOf ``OfNat.ofNat && e.getAppArgs.size ≥ 2 then
    e.getAppArgs[1]!.cleanupAnnotations.nat?
  else none

/-- Fast head-filtered assumption check: first tries `O(1)` syntactic equality against every local
hypothesis with the same head constant (safe even on `Fits w <huge>` with zero Peano unfolding!),
then falls back to reducible `isDefEq` only for non-`Fits` goals. -/
meta def tryAssumptionHead (g : MVarId) : MetaM Bool := do
  g.withContext do
    let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let gHead := gTy.getAppFn.constName?
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let rawTy := ldecl.type.cleanupAnnotations
      if rawTy.getAppFn.constName? == gHead || rawTy.isMVar then
        let hTy := (← instantiateMVars rawTy).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead && hTy == gTy then
          g.assign ldecl.toExpr
          return true
    if gHead.isSome && gHead != some ``Fits then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hTy := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead then
          let saved ← saveState
          if ← withTransparency .reducible (isDefEq hTy gTy) then
            g.assign ldecl.toExpr
            return true
          restoreState saved
    return false

/-- Eliminate `0 + w` / `w + 0` on a goal `a + b ≤ rhs` (either assigning metavariable `rhs`
to the simplified sum, or normalizing `0 +` / `+ 0` before deferring to `leaves`). -/
meta def solveSumWork (leaves : IO.Ref (Array MVarId)) (g : MVarId) : MetaM Unit := do
  if ← g.isAssigned then return
  match ← stripZeroAddLhs g with
  | none => return
  | some (g', lhs, rhs) =>
      let lhs ← g'.withContext do instantiateMVars lhs
      let rhs ← g'.withContext do instantiateMVars rhs
      if rhs.isMVar then
        rhs.mvarId!.assign lhs
        let _ ← g'.applyConst ``Nat.le_refl
      else if ← isNatZero lhs then
        let _ ← g'.applyConst ``Nat.zero_le
      else if lhs == rhs then
        let _ ← g'.applyConst ``Nat.le_refl
      else
        leaves.modify (·.push g')

/-- Close two branch work bounds `lhsA ≤ wOut` and `lhsB ≤ wOut` cleanly; if `wOut` is a
metavariable, assign `wOut` to `lhsA`, `lhsB`, or `max lhsA lhsB` (avoiding `max 0 x` / `max x x`). -/
meta def solveBranchWork (leaves : IO.Ref (Array MVarId)) (gwa gwb : MVarId) : MetaM Unit := do
  let ra ← stripZeroAddLhs gwa
  let rb ← stripZeroAddLhs gwb
  match ra, rb with
  | none, none => return
  | some (ga, a, rhs), none =>
      if rhs.isMVar then
        rhs.mvarId!.assign a
        let _ ← ga.applyConst ``Nat.le_refl
      else
        solveSumWork leaves ga
  | none, some (gb, b, rhs) =>
      if rhs.isMVar then
        rhs.mvarId!.assign b
        let _ ← gb.applyConst ``Nat.le_refl
      else
        solveSumWork leaves gb
  | some (ga, a, rhs), some (gb, b, _) =>
      let a ← ga.withContext do instantiateMVars a
      let b ← gb.withContext do instantiateMVars b
      let rhs ← ga.withContext do instantiateMVars rhs
      if rhs.isMVar then
        if (← isNatZero a) then
          rhs.mvarId!.assign b
          let _ ← ga.applyConst ``Nat.zero_le
          let _ ← gb.applyConst ``Nat.le_refl
        else if (← isNatZero b) then
          rhs.mvarId!.assign a
          let _ ← ga.applyConst ``Nat.le_refl
          let _ ← gb.applyConst ``Nat.zero_le
        else if a == b then
          rhs.mvarId!.assign a
          let _ ← ga.applyConst ``Nat.le_refl
          let _ ← gb.applyConst ``Nat.le_refl
        else
          let maxE ← ga.withContext do mkAppM ``Max.max #[a, b]
          rhs.mvarId!.assign maxE
          let _ ← ga.applyConst ``Nat.le_max_left
          let _ ← gb.applyConst ``Nat.le_max_right
      else
        solveSumWork leaves ga
        solveSumWork leaves gb

/-- Normalize a 3-way work sum `a + b + c ≤ ?out` (`tset`). -/
meta def solveSum3Work (leaves : IO.Ref (Array MVarId)) (g : MVarId) : MetaM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 do
    leaves.modify (·.push g); return
  let lhs := ty.getAppArgs[2]!.cleanupAnnotations
  let rhs := ty.getAppArgs[3]!.cleanupAnnotations
  if rhs.isMVar then
    if let some (ab, c) := splitNatAdd lhs then
      if let some (a, b) := splitNatAdd ab then
        if (← isNatZero a) && (← isNatZero b) && (← isNatZero c) then
          rhs.mvarId!.assign (mkNatLit 0)
          let _ ← g.applyConst ``Nat.le_refl
          return
    rhs.mvarId!.assign lhs
    let _ ← g.applyConst ``Nat.le_refl
  else
    leaves.modify (·.push g)

/-- Reduce a small hook/join equality goal `lhs = ?rhs` using optional `dsimp` tactic and `rfl`. -/
meta def solveEqByDsimp (dsimpTac? : Option Syntax) (gEq : MVarId) : TacticM Unit := do
  if ← gEq.isAssigned then return
  setGoals [gEq]
  if let some tac := dsimpTac? then
    try evalTactic tac catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return
  let g1 := gs.head!
  if ← g1.isAssigned then return
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let some (_, lhs, rhs) := ty.eq? |
    throwError "absint: expected equality goal for hook/join reduction, got{indentD (MessageData.ofGoal g1)}"
  if rhs.isMVar then
    rhs.mvarId!.assign lhs
  g1.refl

/-- Apply optional `dsimp` to a goal and return the updated `MVarId?`. -/
meta def dsimpGoalWith (dsimpTac? : Option Syntax) (g : MVarId) : TacticM (Option MVarId) := do
  if ← g.isAssigned then return none
  if let some tac := dsimpTac? then
    setGoals [g]
    try evalTactic tac catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return none
    return some gs.head!
  return some g

/-- Reduce `BoolAbs` head expression (`ofBool`, `not`, `and`, `join`) in `MetaM` to detect
concrete `bot`, `tt`, `ff`, or `top` tags for dead-branch pruning. -/
meta partial def inspectBoolTag (e : Expr) : MetaM (Option Name) := do
  let e ← instantiateMVars e
  let e ← whnfCore e.cleanupAnnotations
  match e.getAppFn.constName? with
  | some ``BoolAbs.bot => return some ``BoolAbs.bot
  | some ``BoolAbs.tt => return some ``BoolAbs.tt
  | some ``BoolAbs.ff => return some ``BoolAbs.ff
  | some ``BoolAbs.top => return some ``BoolAbs.top
  | some ``BoolAbs.ofBool =>
      let b ← whnfCore e.getAppArgs.back!
      if b.isAppOf ``Bool.true then return some ``BoolAbs.tt
      if b.isAppOf ``Bool.false then return some ``BoolAbs.ff
      return none
  | _ =>
      match ← unfoldDefinition? e with
      | some e' => inspectBoolTag e'
      | none => return none

/-- Reduce tag head expression (`OptTag` / `SumTag`) to constructor name. -/
meta partial def inspectTagCtor (e : Expr) (fuel : Nat := 16) : MetaM (Option Name) := do
  let mut cur ← whnfCore (← instantiateMVars e).cleanupAnnotations
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if let some (.ctorInfo _) := (← getEnv).find? n then
        return some n
    match ← unfoldDefinition? cur with
    | some next => cur ← whnfCore next.cleanupAnnotations
    | none => return cur.getAppFn.constName?
  return cur.getAppFn.constName?

/-- Unpack a pair `(a, b)` in `MetaM` (unfolding defs if needed) to inspect its `.1` tag. -/
meta def inspectPairFirstTag (e : Expr) : MetaM (Option Name) := do
  let e ← instantiateMVars e
  let e ← unfoldToCtorStop {} e 16
  if e.isAppOf ``Prod.mk && e.getAppArgs.size ≥ 4 then
    inspectTagCtor e.getAppArgs[2]!
  else
    return none

/-- Check whether `lhs : Expr O Γ .nat` is a pure `.fst`/`.snd` projection chain ending at `.var v`. -/
meta partial def isPathVarExpr (e : Expr) : MetaM Bool := do
  let e ← unfoldToCtorStop {} e 16
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var => return true
  | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd =>
      isPathVarExpr e.getAppArgs.back!
  | _ => return false

/-- Peel outer `∀`, `let`, `have` (`letFun`), and `mdata` wrappers WITHOUT calling `whnf`
(so `AutoExprOK`/`AutoOK`/`AutoOKAcc` are never unfolded into their inner `∀ ρ, ...` defs). -/
meta partial def peelBindersNoUnfold (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .forallE _ _ body _ => peelBindersNoUnfold body
  | .letE _ _ _ body _ => peelBindersNoUnfold body
  | _ =>
      if e.getAppFn.consumeMData.isConstOf ``letFun && e.getAppArgs.size == 4 then
        match e.getAppArgs[3]!.consumeMData with
        | .lam _ _ body _ => peelBindersNoUnfold body
        | _ => e
      else e

/-- Extract the AST head constant of a registered helper lemma (`AutoExprOK`/`AutoOK`/`AutoOKAcc`)
so we only attempt matching lemmas in `O(1)`. Never calls `whnf` on `AutoExprOK`/`AutoOK`/`AutoOKAcc`. -/
meta def helperAstHead (lem : Expr) : MetaM (Option Name) := do
  let ty ← instantiateMVars (← inferType lem)
  let body := peelBindersNoUnfold ty
  let fn := body.getAppFn.consumeMData
  let args := body.getAppArgs
  if fn.isConstOf ``AutoExprOK && args.size ≥ 3 then
    return args[args.size - 3]!.consumeMData.getAppFn.consumeMData.constName?
  else if fn.isConstOf ``AutoOK && args.size ≥ 3 then
    return args[args.size - 3]!.consumeMData.getAppFn.consumeMData.constName?
  else if fn.isConstOf ``AutoOKAcc && args.size ≥ 4 then
    return args[args.size - 4]!.consumeMData.getAppFn.consumeMData.constName?
  else
    return none

/-- Registered modular helper lemmas indexed by AST head constant name. -/
structure HelperTable where
  stopHeads : NameSet := {}
  entries : Array (Option Name × Expr) := #[]

/-- Build a `HelperTable` from user-supplied `lemmas:=[...]` terms in `g`'s local context. -/
meta def buildHelperTable (g : MVarId) (terms : Array Term) : TacticM HelperTable := do
  g.withContext do
    let mut stopHeads : NameSet := {}
    let mut entries : Array (Option Name × Expr) := #[]
    for t in terms do
      let e ← elabTerm t none
      let hd ← helperAstHead e
      match hd with
      | some n => stopHeads := stopHeads.insert n
      | none =>
          let ty ← instantiateMVars (← inferType e)
          let body := peelBindersNoUnfold ty
          throwError "absint: could not extract AST head from helper `{t}` (fn={body.getAppFn.consumeMData}, nArgs={body.getAppArgs.size}) of type{indentD ty}"
      entries := entries.push (hd, e)
    return { stopHeads, entries }

/-- Try applying a matching helper lemma to `g` (directly or via `autoExpr_weaken_out`), returning
the remaining subgoals (to be dispatched recursively if `AutoExprOK`, or pushed to `leaves`), or
`none` if no registered helper lemma for `astHead` applies. -/
meta def tryHelperOn (helpers : HelperTable) (astHead : Option Name)
    (leaves : IO.Ref (Array MVarId)) (g : MVarId) : MetaM (Option (Array MVarId)) := do
  let some hd := astHead | return none
  unless helpers.stopHeads.contains hd do return none
  let ty ← g.withContext do instantiateMVars (← g.getType)
  for (h?, lem) in helpers.entries do
    if h? == some hd then
      let saved ← saveState
      try
        let gs ← g.apply lem { newGoals := .nonDependentOnly }
        return some gs.toArray
      catch _ =>
        restoreState saved
      if ty.cleanupAnnotations.isAppOf ``AutoExprOK then
        let saved2 ← saveState
        try
          let [ge, gLe, gW] ← g.applyConst ``autoExpr_weaken_out { newGoals := .nonDependentOnly } |
            throwError "weaken"
          let gs ← ge.apply lem { newGoals := .nonDependentOnly }
          leaves.modify (·.push gLe)
          solveSumWork leaves gW
          return some gs.toArray
        catch _ =>
          restoreState saved2
  return none

/-- Unfold `raw` until constructor or a registered helper lemma applies. If a `stopHeads` constant
has no applicable helper lemma, unfold it one step and continue via `unfoldToCtorStop`, throwing a
clear error if it cannot be unfolded (preventing infinite loops). -/
meta def unfoldOrApplyHelper (helpers : HelperTable) (leaves : IO.Ref (Array MVarId))
    (g : MVarId) (raw : Expr) (fuel : Nat := 32) : MetaM (Sum (Array MVarId) Expr) := do
  let mut cur ← g.withContext do unfoldToCtorStop helpers.stopHeads raw
  for _ in [:fuel] do
    let hd := cur.getAppFn.constName?
    if let some gs ← tryHelperOn helpers hd leaves g then
      return .inl gs
    match hd with
    | some n =>
        if helpers.stopHeads.contains n then
          match ← g.withContext (unfoldDefinition? cur) with
          | some next =>
              cur ← g.withContext do unfoldToCtorStop helpers.stopHeads next
          | none =>
              throwError "absint: helper for `{n}` failed to apply and `{n}` cannot be unfolded in{indentD (MessageData.ofGoal g)}"
        else
          return .inr cur
    | none => return .inr cur
  throwError "absint: exceeded unfold fuel resolving helper head `{cur.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- Structural decomposition of `AbsVal.Le`, `AbsVal.Caps`, `NatAbs.Le`, `BoolAbs.Le`, `OptTag.Le`,
`SumTag.Le`, `max a b ≤ c`, `And`, `True`, and reflexivity before handing remaining atomic goals
to `leafTac`. -/
meta partial def solveAbsLeaf (dsimpBase? : Option Syntax) (leafTac? : Option Syntax)
    (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let runLeaf (gLeaf : MVarId) : TacticM Unit := do
    match leafTac? with
    | some tac =>
        setGoals [gLeaf]
        evalTactic tac
        let rem ← getGoals
        unless rem.isEmpty do
          throwError "absint: leaf tactic left {rem.length} unsolved goal(s); first:{indentD (MessageData.ofGoal rem.head!)}"
    | none => throwError "absint: unhandled leaf goal (supply `leaf:= ...`):{indentD (MessageData.ofGoal gLeaf)}"
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``True then
    g.assign (mkConst ``True.intro); return
  if let some (eqTy, a, b) := ty.eq? then
    if a == b || (eqTy.isConstOf ``Bool && (← g.withContext (isDefEq a b))) ||
        (← g.withContext (withTransparency .reducible (isDefEq a b))) then
      g.refl; return
  if let .forallE _ dom body _ := ty then
    if !body.hasLooseBVars then
      if let some (_, a, b) := dom.cleanupAnnotations.eq? then
        if a.isAppOf ``Bool.false && b.isAppOf ``Bool.true then
          let (_, g1) ← g.intro1
          g1.contradiction; return
      if let some (_, a, b) := body.cleanupAnnotations.eq? then
        if a == b then
          let (_, g1) ← g.intro1
          g1.refl; return
  if ty.isAppOf ``And then
    let [g1, g2] ← g.applyConst ``And.intro | return
    solveAbsLeaf dsimpBase? leafTac? g1
    solveAbsLeaf dsimpBase? leafTac? g2
    return
  if ty.isAppOf ``Or && ty.getAppArgs.size == 2 then
    let saved ← Tactic.saveState
    let okL ← try
      let [g1] ← g.applyConst ``Or.inl | pure false
      solveAbsLeaf dsimpBase? leafTac? g1
      pure ((← g1.isAssigned) && (← getMVars (mkMVar g1)).isEmpty)
    catch _ =>
      pure false
    if okL then return
    saved.restore
    let okR ← try
      let [g2] ← g.applyConst ``Or.inr | pure false
      solveAbsLeaf dsimpBase? leafTac? g2
      pure ((← g2.isAssigned) && (← getMVars (mkMVar g2)).isEmpty)
    catch _ =>
      pure false
    if okR then return
    saved.restore
    runLeaf g
    return
  if ty.isAppOf ``AbsVal.Le then
    let args := ty.getAppArgs
    if args.size ≥ 2 && (args[args.size - 2]! == args[args.size - 1]! ||
        (← g.withContext (withTransparency .reducible (isDefEq args[args.size - 2]! args[args.size - 1]!)))) then
      let _ ← g.applyConst ``AbsVal.le_refl
      return
    let g1 ← do
      setGoals [g]
      try
        evalTactic (← `(tactic| dsimp only [AbsVal.Le, AbsVal.bot, NatAbs.Le, NatAbs.join,
          BoolAbs.Le, BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
          OptTag.Le, OptTag.bot, OptTag.join, SumTag.Le, SumTag.bot, SumTag.join]))
      catch _ => pure ()
      if let some d := dsimpBase? then
        try evalTactic d catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then pure none else pure (some gs.head!)
    match g1 with
    | none => return
    | some g' =>
        let ty' ← g'.withContext do instantiateMVars (← g'.getType)
        if ty' != ty then
          solveAbsLeaf dsimpBase? leafTac? g'
          return
        runLeaf g'; return
  if ty.isAppOf ``AbsVal.Caps then
    let g1 ← do
      setGoals [g]
      try
        evalTactic (← `(tactic| dsimp only [AbsVal.Caps, AbsVal.bot, NatAbs.join,
          BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
          OptTag.bot, OptTag.join, SumTag.bot, SumTag.join]))
      catch _ => pure ()
      if let some d := dsimpBase? then
        try evalTactic d catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then pure none else pure (some gs.head!)
    match g1 with
    | none => return
    | some g' =>
        let ty' ← g'.withContext do instantiateMVars (← g'.getType)
        if ty' != ty then
          solveAbsLeaf dsimpBase? leafTac? g'
          return
        runLeaf g'; return
  if ty.isAppOf ``NatAbs.Le || ty.isAppOf ``BoolAbs.Le || ty.isAppOf ``OptTag.Le || ty.isAppOf ``SumTag.Le then
    let g1 ← do
      setGoals [g]
      try
        evalTactic (← `(tactic| dsimp only [NatAbs.Le, NatAbs.join,
          BoolAbs.Le, BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
          OptTag.Le, OptTag.bot, OptTag.join, SumTag.Le, SumTag.bot, SumTag.join]))
      catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then pure none else pure (some gs.head!)
    match g1 with
    | none => return
    | some g' =>
        let ty' ← g'.withContext do instantiateMVars (← g'.getType)
        if ty' != ty then
          solveAbsLeaf dsimpBase? leafTac? g'
          return
  if ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 then
    let lhs := ty.getAppArgs[2]!.cleanupAnnotations
    let rhs := ty.getAppArgs[3]!.cleanupAnnotations
    if lhs == rhs ||
        (natLitVal? lhs == natLitVal? rhs && (natLitVal? lhs).isSome) ||
        ((natLitVal? lhs).isNone && (natLitVal? rhs).isNone &&
          (← g.withContext (withTransparency .reducible (isDefEq lhs rhs)))) then
      let _ ← g.applyConst ``Nat.le_refl; return
    if ← isNatZero lhs then
      let _ ← g.applyConst ``Nat.zero_le; return
    if lhs.isAppOf ``Max.max && lhs.getAppArgs.size == 4 then
      let [g1, g2] ← g.applyConst ``max_le | do runLeaf g; return
      solveAbsLeaf dsimpBase? leafTac? g1
      solveAbsLeaf dsimpBase? leafTac? g2
      return
    if lhs.isAppOf ``Min.min && lhs.getAppArgs.size == 4 then
      let m1 := lhs.getAppArgs[2]!
      let m2 := lhs.getAppArgs[3]!
      if m1 == rhs then
        let _ ← g.applyConst ``Nat.min_le_left; return
      if m2 == rhs then
        let _ ← g.applyConst ``Nat.min_le_right; return
    let leTy := ty.getAppArgs[0]!.cleanupAnnotations
    if !leTy.isConstOf ``Nat || lhs.containsConst (· == ``AbsVal.bot) ||
        rhs.containsConst (· == ``AbsVal.bot) || lhs.containsConst (· == ``AbsVal.join) ||
        rhs.containsConst (· == ``AbsVal.join) then
      setGoals [g]
      try evalTactic (← `(tactic| dsimp only [AbsVal, AbsVal.bot, AbsVal.join])) catch _ => pure ()
      if let some d := dsimpBase? then
        try evalTactic d catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then return
      let g' := gs.head!
      let ty' ← g'.withContext do instantiateMVars (← g'.getType)
      if ty' != ty then
        solveAbsLeaf dsimpBase? leafTac? g'
        return
  runLeaf g

/-! ## §3. Path-Sensitive, Checking + Synthesis `AutoExprOK` Walker -/

/-- Assign `val` to `g` AFTER unifying `g`'s goal type with `inferType val` so all pattern
metavariables (like `?tg`, `?al`, `?ar`, `?we` in `caseOpt`/`caseSum`/`ite` rules) are instantiated. -/
meta def assignExact (g : MVarId) (val : Expr) : MetaM Unit := do
  let ok ← g.withContext do isDefEq (← g.getType) (← inferType val)
  unless ok do
    throwError "absint: cannot unify goal{indentD (MessageData.ofGoal g)}with{indentD (← g.withContext do inferType val)}"
  g.assign val

mutual

/-- Synthesize a scrutinee `AutoExprOK` subgoal `(scrMVar, scrU, scrW)` for `caseOpt`/`caseSum`. -/
meta partial def synthExprScr (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId))
    (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) : TacticM (Expr × Expr × Expr) := do
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) tyArgs[0]! tyArgs[3]! tyArgs[4]! scrTy))
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy ← g.withContext do
    mkAppOptM ``AutoExprOK #[some tyArgs[0]!, some tyArgs[1]!, some tyArgs[2]!, some tyArgs[3]!,
      some tyArgs[4]!, some tyArgs[5]!, some tyArgs[6]!, some scrTy,
      some tyArgs[8]!, some scr, some scrU, some scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves scrMVar.mvarId!
  return (scrMVar, scrU, scrW)

/-- Bottom-up `AutoExprOK w enc B opW ε e ?U ?w` synthesizer with tag-based dead-branch pruning
and `0`-addition elimination. -/
meta partial def stepExprSynth (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOK do
    throwError "absint_expr: expected `AutoExprOK` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let eRaw := args[args.size - 3]!
  let e ← match ← unfoldOrApplyHelper helpers leaves g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            let a' := ty'.cleanupAnnotations.getAppArgs
            if a'[a'.size - 2]!.isMVar then
              stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
            else
              stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var =>
      let v ← g.withContext do unfoldToCtorStop {} e.getAppArgs.back!
      match v.getAppFn.constName? with
      | some ``ReductionDsl.Var.zero => let _ ← applyRule ``autoExpr_var_zero
      | some ``ReductionDsl.Var.succ =>
          let [g'] ← applyRule ``autoExpr_var_succ | throwError "absint_expr: var.succ"
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
      | _ => throwError "absint_expr: cannot reduce Var `{v}`"
  | some ``ReductionDsl.Expr.unit => let _ ← applyRule ``autoExpr_unit
  | some ``ReductionDsl.Expr.bool => let _ ← applyRule ``autoExpr_bool
  | some ``ReductionDsl.Expr.nat =>
      let [gf] ← applyRule ``autoExpr_nat | throwError "absint_expr: nat"
      leaves.modify (·.push gf)
  | some ``ReductionDsl.Expr.not =>
      let [ge] ← applyRule ``autoExpr_not | throwError "absint_expr: not"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.and =>
      let [ga, gb, gw] ← applyRule ``autoExpr_and_work | throwError "absint_expr: and"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.add =>
      let [ga, gb, gf, gw] ← applyRule ``autoExpr_add_work | throwError "absint_expr: add"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      leaves.modify (·.push gf)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.sub =>
      let [ga, gb, gw] ← applyRule ``autoExpr_sub_work | throwError "absint_expr: sub"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.lt =>
      let [ga, gb, gw] ← applyRule ``autoExpr_lt_work | throwError "absint_expr: lt"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.eqN =>
      let [ga, gb, gw] ← applyRule ``autoExpr_eqN_work | throwError "absint_expr: eqN"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.pair =>
      let [ga, gb, gw] ← applyRule ``autoExpr_pair_work | throwError "absint_expr: pair"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.fst =>
      let [gp] ← applyRule ``autoExpr_fst | throwError "absint_expr: fst"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
  | some ``ReductionDsl.Expr.snd =>
      let [gp] ← applyRule ``autoExpr_snd | throwError "absint_expr: snd"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
  | some ``ReductionDsl.Expr.none => let _ ← applyRule ``autoExpr_none
  | some ``ReductionDsl.Expr.some =>
      let [ge] ← applyRule ``autoExpr_some | throwError "absint_expr: some"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.inl =>
      let [ge] ← applyRule ``autoExpr_inl | throwError "absint_expr: inl"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.inr =>
      let [ge] ← applyRule ``autoExpr_inr | throwError "absint_expr: inr"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.nil => let _ ← applyRule ``autoExpr_nil
  | some ``ReductionDsl.Expr.len =>
      let [gl] ← applyRule ``autoExpr_len | throwError "absint_expr: len"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
  | some ``ReductionDsl.Expr.take =>
      let [gn, gl, gw] ← applyRule ``autoExpr_take_work | throwError "absint_expr: take"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.cons =>
      let [gx, gl, gLe, gL, gw] ← applyRule ``autoExpr_cons_le | throwError "absint_expr: cons"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      leaves.modify (·.push gLe)
      leaves.modify (·.push gL)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.tconst =>
      let [ge] ← applyRule ``autoExpr_tconst | throwError "absint_expr: tconst"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.tget =>
      let [gm, gi, gw] ← applyRule ``autoExpr_tget_work | throwError "absint_expr: tget"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gm
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gi
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.tset =>
      let [gm, gi, gv, gLe, gw] ← applyRule ``autoExpr_tset_le | throwError "absint_expr: tset"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gm
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gi
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gv
      leaves.modify (·.push gLe)
      solveSum3Work leaves gw
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gb, gw] ← applyRule ``autoExpr_letE_work | throwError "absint_expr: letE"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.anyB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExpr_anyB_work | throwError "absint_expr: anyB"
      leaves.modify (·.push gK)
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.findB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExpr_findB_work | throwError "absint_expr: findB"
      leaves.modify (·.push gK)
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.op =>
      setGoals [g]
      let fn ← g.withContext do elabTerm (← `(autoExpr_op_hook_work $H $hH)) none
      let [ge, gCond, gOut, gIo, gWork, gCap, gFit, gw] ←
        g.apply fn { newGoals := .nonDependentOnly } | throwError "absint_expr: op"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gIo
      solveEqByDsimp dsimpHooks? gWork
      if let some gCond' ← dsimpGoalWith dsimpHooks? gCond then
        leaves.modify (·.push gCond')
      if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then
        leaves.modify (·.push gCap')
      leaves.modify (·.push gFit)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gEq, gwa, gwb] ← applyRule ``autoExpr_ite_join_work |
        throwError "absint_expr: ite"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gc
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveEqByDsimp dsimpJoin? gEq
      solveBranchWork leaves gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ←
        synthExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExpr_caseOpt_none | throwError "absint_expr: caseOpt.none"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
          solveSumWork leaves gw
      | some ``OptTag.some =>
          let [ge, gs, gw] ← applyRule ``autoExpr_caseOpt_some | throwError "absint_expr: caseOpt.some"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveSumWork leaves gw
      | _ =>
          let [ge, gn, gs, gEq, gwn, gws] ← applyRule ``autoExpr_caseOpt_join_work |
            throwError "absint_expr: caseOpt"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveEqByDsimp dsimpJoin? gEq
          solveBranchWork leaves gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ←
        synthExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gl, gw] ← applyRule ``autoExpr_caseSum_inl | throwError "absint_expr: caseSum.inl"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
          solveSumWork leaves gw
      | some ``SumTag.inr =>
          let [ge, gr, gw] ← applyRule ``autoExpr_caseSum_inr | throwError "absint_expr: caseSum.inr"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveSumWork leaves gw
      | _ =>
          let [ge, gl, gr, gEq, gwl, gwr] ← applyRule ``autoExpr_caseSum_join_work |
            throwError "absint_expr: caseSum"
          assignExact ge scrMVar
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveEqByDsimp dsimpJoin? gEq
          solveBranchWork leaves gwl gwr
  | _ =>
      throwError "absint_expr: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- Top-down checking mode for `AutoExprOK w enc B opW ε e U wCap`: checks branches (`letE`,
`ite`, `caseOpt`, `caseSum`) directly against target `U` with ZERO `AbsVal.join`! Handles both
concrete `wCap` and metavariable `?wCap` seamlessly. -/
meta partial def stepExprCheck (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOK do
    throwError "absint_expr: expected `AutoExprOK` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let eRaw := args[args.size - 3]!
  let wCap := args[args.size - 1]!
  let e ← match ← unfoldOrApplyHelper helpers leaves g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            let a' := ty'.cleanupAnnotations.getAppArgs
            if a'[a'.size - 2]!.isMVar then
              stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
            else
              stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gb, gw] ← applyRule ``autoExpr_letE_work | throwError "absint_expr check: letE"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      let tyW ← gw.withContext do instantiateMVars (← gw.getType)
      let some (wx, wb) := splitNatAdd tyW.getAppArgs[2]! |
        do stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb; solveSumWork leaves gw; return
      if !wCap.isMVar && wb.isMVar && (← isNatZero wx) then
        wb.mvarId!.assign wCap
      stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gwa, gwb] ← applyRule ``autoExpr_ite_check |
        throwError "absint_expr check: ite"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gc
      let tyWa ← gwa.withContext do instantiateMVars (← gwa.getType)
      let tyWb ← gwb.withContext do instantiateMVars (← gwb.getType)
      if let (some (wc, wa), some (_, wb)) := (splitNatAdd tyWa.getAppArgs[2]!, splitNatAdd tyWb.getAppArgs[2]!) then
        if !wCap.isMVar && (← isNatZero wc) then
          if wa.isMVar then wa.mvarId!.assign wCap
          if wb.isMVar then wb.mvarId!.assign wCap
      stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveBranchWork leaves gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ←
        synthExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExpr_caseOpt_none | throwError "absint_expr check: caseOpt.none"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wn) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wn.isMVar && (← isNatZero scrW) then wn.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gn
          solveSumWork leaves gw
      | some ``OptTag.some =>
          let [ge, gs, gw] ← applyRule ``autoExpr_caseOpt_some | throwError "absint_expr check: caseOpt.some"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, ws) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && ws.isMVar && (← isNatZero scrW) then ws.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveSumWork leaves gw
      | _ =>
          let [ge, gn, gs, gwn, gws] ← applyRule ``autoExpr_caseOpt_check |
            throwError "absint_expr check: caseOpt"
          assignExact ge scrMVar
          let tyWn ← gwn.withContext do instantiateMVars (← gwn.getType)
          let tyWs ← gws.withContext do instantiateMVars (← gws.getType)
          if let (some (_, wn), some (_, ws)) := (splitNatAdd tyWn.getAppArgs[2]!, splitNatAdd tyWs.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZero scrW) then
              if wn.isMVar then wn.mvarId!.assign wCap
              if ws.isMVar then ws.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gn
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveBranchWork leaves gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ←
        synthExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gl, gw] ← applyRule ``autoExpr_caseSum_inl | throwError "absint_expr check: caseSum.inl"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wl) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wl.isMVar && (← isNatZero scrW) then wl.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gl
          solveSumWork leaves gw
      | some ``SumTag.inr =>
          let [ge, gr, gw] ← applyRule ``autoExpr_caseSum_inr | throwError "absint_expr check: caseSum.inr"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wr) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wr.isMVar && (← isNatZero scrW) then wr.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveSumWork leaves gw
      | _ =>
          let [ge, gl, gr, gwl, gwr] ← applyRule ``autoExpr_caseSum_check |
            throwError "absint_expr check: caseSum"
          assignExact ge scrMVar
          let tyWl ← gwl.withContext do instantiateMVars (← gwl.getType)
          let tyWr ← gwr.withContext do instantiateMVars (← gwr.getType)
          if let (some (_, wl), some (_, wr)) := (splitNatAdd tyWl.getAppArgs[2]!, splitNatAdd tyWr.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZero scrW) then
              if wl.isMVar then wl.mvarId!.assign wCap
              if wr.isMVar then wr.mvarId!.assign wCap
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gl
          stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveBranchWork leaves gwl gwr
  | some ``ReductionDsl.Expr.pair =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ga, gb, gw] ← applyRule ``autoExpr_pair_check | throwError "absint_expr check: pair"
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ga
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
        solveSumWork leaves gw
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "absint_expr check: weaken"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.none =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        if wCap.isMVar then wCap.mvarId!.assign (mkNatLit 0)
        let [gTag] ← applyRule ``autoExpr_none_check | throwError "absint_expr check: none"
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "absint_expr check: weaken"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.some =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_some_check | throwError "absint_expr check: some"
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "absint_expr check: weaken"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.inl =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_inl_check | throwError "absint_expr check: inl"
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "absint_expr check: weaken"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.inr =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_inr_check | throwError "absint_expr check: inr"
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "absint_expr check: weaken"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | _ =>
      let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out |
        throwError "absint_expr check: weaken"
      stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      leaves.modify (·.push gLe)
      solveSumWork leaves gW

end

/-! ## §4. Path-Sensitive, Tag-Pruning `AutoOKAcc` Computation Walker -/

/-- Synthesize a scrutinee `AutoExprOK` subgoal from an `AutoOKAcc` goal. -/
meta def synthCompScr (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId))
    (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) : TacticM (Expr × Expr) := do
  let sE := tyArgs[0]!
  let opWE ← g.withContext do mkProjection tyArgs[10]! `f
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) sE tyArgs[6]! tyArgs[7]! scrTy))
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy ← g.withContext do
    mkAppOptM ``AutoExprOK #[some sE, some tyArgs[1]!, some tyArgs[5]!, some tyArgs[6]!,
      some tyArgs[7]!, some opWE, some tyArgs[11]!, some scrTy,
      some tyArgs[13]!, some scr, some scrU, some scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves scrMVar.mvarId!
  return (scrMVar, scrU)

/-- Goal-directed path-sensitive abstract-interpretation walker for
`AutoOKAcc w enc B A Q W ε c U used cap`. -/
meta partial def stepCompAcc (H G hH hS hQ : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoOKAcc do
    throwError "absint_comp: expected `AutoOKAcc` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let cRaw := args[args.size - 4]!
  let uRaw := args[args.size - 3]!
  let c ← match ← unfoldOrApplyHelper helpers leaves g cRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoOKAcc then
            stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves g'
          else if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr c => pure c
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret =>
      let eRaw := c.getAppArgs.back!
      let e ← g.withContext do unfoldToCtorStop helpers.stopHeads eRaw
      if e.getAppFn.constName? == some ``ReductionDsl.Expr.pair && uRaw.cleanupAnnotations.isAppOf ``Prod.mk then
        let [g1, g2, gPair, gW] ← applyRule ``autoOKAcc_ret_pair_check |
          throwError "absint_comp: ret pair"
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g1
        stepExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g2
        solveSumWork leaves gPair
        solveSumWork leaves gW
      else
        let [ge, gLe, gW] ← applyRule ``autoOKAcc_ret | throwError "absint_comp: ret"
        stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Comp.bind =>
      let cArgs := c.getAppArgs
      let lhs ← g.withContext do unfoldToCtorStop helpers.stopHeads cArgs[cArgs.size - 2]!
      match lhs.getAppFn.constName? with
      | some ``ReductionDsl.Comp.ret =>
          let [ge, gUsed, gk] ← applyRule ``autoOKAcc_bind_ret_acc |
            throwError "absint_comp: bind ret"
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
      | some ``ReductionDsl.Comp.query =>
          setGoals [g]
          let fn ← g.withContext do elabTerm (← `(autoOKAcc_bind_query_acc $G $hQ)) none
          let [ge, gDom, gOut, gWork, gCap, gUsed, gCapLe, gk] ←
            g.apply fn { newGoals := .nonDependentOnly } |
            throwError "absint_comp: bind query"
          stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
          solveEqByDsimp dsimpHooks? gOut
          solveEqByDsimp dsimpHooks? gWork
          if let some gDom' ← dsimpGoalWith dsimpHooks? gDom then
            leaves.modify (·.push gDom')
          if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then
            leaves.modify (·.push gCap')
          solveSumWork leaves gUsed
          leaves.modify (·.push gCapLe)
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
      | _ =>
          throwError "absint_comp: unsupported bind LHS `{lhs.getAppFn}`"
  | some ``ReductionDsl.Comp.ite =>
      let cArgs := c.getAppArgs
      let bRaw := cArgs[cArgs.size - 3]!
      let b ← g.withContext do unfoldToCtorStop helpers.stopHeads bRaw
      let mut didRefine := false
      if b.getAppFn.constName? == some ``ReductionDsl.Expr.lt then
        let ltArgs := b.getAppArgs
        let lhs := ltArgs[ltArgs.size - 2]!
        let rhs ← g.withContext do unfoldToCtorStop {} ltArgs[ltArgs.size - 1]!
        if rhs.getAppFn.constName? == some ``ReductionDsl.Expr.nat && (← g.withContext (isPathVarExpr lhs)) then
          let saved ← Tactic.saveState
          let extracted? : Option (MVarId × MVarId × MVarId × MVarId × MVarId) ← try
            let [gHex, gLhs, gFk, gUsed, gc, gd] ← applyRule ``autoOKAcc_ite_lt_nat_extract |
              pure none
            setGoals [gHex]
            evalTactic (← `(tactic| dsimp only [extractPathVar,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compFst,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compSnd]; rfl))
            if (← gHex.isAssigned) && (← getMVars (mkMVar gHex)).isEmpty then
              pure (some (gLhs, gFk, gUsed, gc, gd))
            else
              pure none
          catch _ =>
            pure none
          match extracted? with
          | none => saved.restore
          | some (gLhs, gFk, gUsed, gc, gd) =>
              stepExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gLhs
              leaves.modify (·.push gFk)
              solveSumWork leaves gUsed
              let gc' ← do
                setGoals [gc]
                evalTactic (← `(tactic| dsimp only [
                  Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt,
                  Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt]))
                getMainGoal
              stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc'
              stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
              didRefine := true
      if !didRefine then
        let boolTy := mkApp (mkConst ``Ty.bool) args[0]!
        let (bMVar, btMVar) ←
          synthCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args boolTy bRaw
        match ← g.withContext (inspectBoolTag btMVar) with
        | some ``BoolAbs.bot =>
            let pf ← g.withContext do mkAppM ``autoOKAcc_ite_bot #[bMVar]
            g.assign pf
        | some ``BoolAbs.tt =>
            let [gb, gUsed, gc] ← applyRule ``autoOKAcc_ite_tt_acc | throwError "absint_comp: ite.tt"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc
        | some ``BoolAbs.ff =>
            let [gb, gUsed, gd] ← applyRule ``autoOKAcc_ite_ff_acc | throwError "absint_comp: ite.ff"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
        | _ =>
            let [gb, gUsed, gc, gd] ← applyRule ``autoOKAcc_ite_acc | throwError "absint_comp: ite"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc
            stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
  | some ``ReductionDsl.Comp.caseOpt =>
      let cArgs := c.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ←
        synthCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy cArgs[cArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKAcc_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gUsed, gn] ← applyRule ``autoOKAcc_caseOpt_none_acc | throwError "absint_comp: caseOpt.none"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gn
      | some ``OptTag.some =>
          let [ge, gUsed, gs] ← applyRule ``autoOKAcc_caseOpt_some_acc | throwError "absint_comp: caseOpt.some"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gs
      | _ =>
          let [ge, gUsed, gn, gs] ← applyRule ``autoOKAcc_caseOpt_acc | throwError "absint_comp: caseOpt"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gn
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gs
  | some ``ReductionDsl.Comp.caseSum =>
      let cArgs := c.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! cArgs[cArgs.size - 6]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ←
        synthCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy cArgs[cArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKAcc_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gUsed, gl] ← applyRule ``autoOKAcc_caseSum_inl_acc | throwError "absint_comp: caseSum.inl"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gl
      | some ``SumTag.inr =>
          let [ge, gUsed, gr] ← applyRule ``autoOKAcc_caseSum_inr_acc | throwError "absint_comp: caseSum.inr"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gr
      | _ =>
          let [ge, gUsed, gl, gr] ← applyRule ``autoOKAcc_caseSum_acc | throwError "absint_comp: caseSum"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gl
          stepCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gr
  | _ =>
      throwError "absint_comp: unsupported Comp head `{c.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-! ## §5. User-Facing Tactic Commands (`absint_expr`, `absint_comp`) -/

declare_syntax_cat absintHooksArg
syntax "hooks:=" tacticSeq : absintHooksArg
declare_syntax_cat absintJoinArg
syntax "join:=" tacticSeq : absintJoinArg
declare_syntax_cat absintBaseArg
syntax "base:=" tacticSeq : absintBaseArg
declare_syntax_cat absintLemmasArg
syntax "lemmas:=[" term,* "]" : absintLemmasArg
declare_syntax_cat absintLeafArg
syntax "leaf:=" tacticSeq : absintLeafArg

/-- Path-sensitive, join-free top-down checker & bottom-up synthesizer for `AutoExprOK`.

Supported `ReductionDsl.Expr` constructors walked natively:
`var`, `unit`, `bool`, `nat`, `not`, `and`, `add`, `sub`, `lt`, `eqN`, `pair`, `fst`, `snd`,
`none`, `some`, `inl`, `inr`, `nil`, `len`, `take`, `cons`, `tconst`, `tget`, `tset`, `letE`,
`anyB`, `findB`, `op`, `ite`, `caseOpt`, and `caseSum` (with tag-based dead-branch pruning on
`caseOpt`/`caseSum` and join-free top-down checking across nested branches).

Other `Expr` forms (or named helper expressions) can be discharged via `lemmas:=[...]` or through
the full computable analyzer `RefinedAnalyzer.checkExprRefined` / `RefinedAnalyzer.checkCompRefined`. -/
elab (name := absintExprTac)
    "absint_expr " H:term:max hH:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic => do
  let g0 ← getMainGoal
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let baseRaw? := bArg.map (fun s => s.raw.getArg 1)
  let leafRaw? := leafArg.map (fun s => s.raw.getArg 1)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTable g0 lemTerms
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepExprCheck H hH hooksRaw? joinRaw? helpers leaves g0
  for leaf in (← leaves.get) do
    solveAbsLeaf baseRaw? leafRaw? leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "absint_expr: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

/-- Path-sensitive, `.lt`-refining, tag-pruning proof-producing walker for `AutoOK` / `AutoOKAcc`.

Supported `ReductionDsl.Comp` constructors walked natively:
`ret`, `bind (.ret _) _`, `bind (.query _ _) _`, `ite` (with `.lt (proj var) (.nat k)` path
refinement and `BoolAbs` dead-branch pruning), `caseOpt` (with `OptTag` dead-branch pruning), and
`caseSum` (with `SumTag` dead-branch pruning).

Full 13-constructor `Comp` coverage—including standalone `.query`, `.sample`, general `.bind c k`,
and bounded loops (`iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`)—is provided by
`RefinedAnalyzer.checkCompRefined` / `RefinedAnalyzer.autoOK_of_checkCompRefined` (and modular
sub-computation certificates can also be injected via `lemmas:=[...]`). -/
elab (name := absintCompTac)
    "absint_comp " H:term:max G:term:max hH:term:max hS:term:max hQ:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic => do
  let g0 ← getMainGoal
  let g0 ← do
    let tyRaw ← g0.withContext do instantiateMVars (← g0.getType)
    if tyRaw.cleanupAnnotations.isLet then
      let tyZ ← g0.withContext do zetaReduce tyRaw
      g0.change tyZ
    else
      pure g0
  let ty0 ← g0.withContext do instantiateMVars (← g0.getType)
  let gAcc ←
    if ty0.cleanupAnnotations.isAppOf ``AutoOKAcc then
      pure g0
    else
      let [gA] ← g0.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "absint_comp: expected `AutoOK` or `AutoOKAcc` goal"
      pure gA
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let baseRaw? := bArg.map (fun s => s.raw.getArg 1)
  let leafRaw? := leafArg.map (fun s => s.raw.getArg 1)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTable g0 lemTerms
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepCompAcc H G hH hS hQ hooksRaw? joinRaw? helpers leaves gAcc
  for leaf in (← leaves.get) do
    solveAbsLeaf baseRaw? leafRaw? leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "absint_comp: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic
