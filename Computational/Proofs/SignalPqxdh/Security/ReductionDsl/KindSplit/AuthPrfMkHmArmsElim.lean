/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval -- proof-setup: allow-public-import
public meta import Lean -- shake: keep

/-!
# Branch-Level Elimination & Cross-Context Congruence for Hoisted `Auth` `PrfMsgKeys` and `PrfHmac`

Self-contained branch-level `primElim0` equalities and `ceAuto` cross-context congruences for the
`PrfMsgKeys` and `PrfHmac` arms of `AuthCoreKArmsBaseH` / `AuthCoreKArmsBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup authMaxWireLen)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext v idealShadowTy RSF
  authHybridStateFixedTy ahsfHybrid ahsIdealSessions sendQTy recvQTy findHonestHC findHonestC
  authStateTy prfMkCoreTy mkcFhst preKeyBundleTy authHybridStateTy finishSendArgsTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_eval liftRen)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim el_letEq el_letEqH el_let el_letL
  el_bindEq el_bindL el_bindLH el_ret el_bind el_ite el_caseOpt el_caseSum)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine
  (ShElimInv ext_refl_wk get_cons_succ get_cons_zero scanHC_eval scanO_eval scan_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine (findHonest_elim
  resolveSigPk_elim koskBundleOk_celim checkBundleSpkHonIdeal_celim
  checkBundleProvenanceExact_celim spkHonIdealFromPeer_celim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine
  (shOf withSh withShF withShP optSnd_eval finishSend_elim finishSendMk_elim hmSendTail_elim)

/-! ## Cross-context evaluation congruence (`ceAuto`) -/

section CtxCongr

variable {Γ' Γ : List (Ty pqSig)} {ρ' : Env Γ'} {ρ : Env Γ}

theorem ce_ret {t : Ty pqSig} {e' : Expr pqxdhOps Γ' t} {e : Expr pqxdhOps Γ t}
    (h : e'.eval ρ' = e.eval ρ) :
    (Comp.ret e' : Comp pqxdhOps pqPrimIface Γ' t).eval ρ' =
      (Comp.ret e : Comp pqxdhOps pqPrimIface Γ t).eval ρ := by
  simp only [Comp.eval, h]

theorem ce_bind {a t : Ty pqSig} {c' : Comp pqxdhOps pqPrimIface Γ' a}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k' : Comp pqxdhOps pqPrimIface (a :: Γ') t}
    {k : Comp pqxdhOps pqPrimIface (a :: Γ) t} (h : c'.eval ρ' = c.eval ρ)
    (hk : ∀ x, k'.eval (.cons x ρ') = k.eval (.cons x ρ)) :
    (Comp.bind c' k').eval ρ' = (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h]
  exact bind_congr hk

theorem ce_ite {t : Ty pqSig} {b' : Expr pqxdhOps Γ' .bool} {b : Expr pqxdhOps Γ .bool}
    {c' d' : Comp pqxdhOps pqPrimIface Γ' t} {c d : Comp pqxdhOps pqPrimIface Γ t}
    (hb : b'.eval ρ' = b.eval ρ) (hc : c'.eval ρ' = c.eval ρ) (hd : d'.eval ρ' = d.eval ρ) :
    (Comp.ite b' c' d').eval ρ' = (Comp.ite b c d).eval ρ := by
  simp only [Comp.eval, hb, hc, hd]

theorem ce_caseOpt {a t : Ty pqSig} {e' : Expr pqxdhOps Γ' (.opt a)} {e : Expr pqxdhOps Γ (.opt a)}
    {n' : Comp pqxdhOps pqPrimIface Γ' t} {n : Comp pqxdhOps pqPrimIface Γ t}
    {s' : Comp pqxdhOps pqPrimIface (a :: Γ') t} {s : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hn : n'.eval ρ' = n.eval ρ)
    (hs : ∀ x, s'.eval (.cons x ρ') = s.eval (.cons x ρ)) :
    (Comp.caseOpt e' n' s').eval ρ' = (Comp.caseOpt e n s).eval ρ := by
  simp only [Comp.eval, he]
  cases e.eval ρ with
  | none => exact hn
  | some x => exact hs x

theorem ce_caseSum {a b t : Ty pqSig} {e' : Expr pqxdhOps Γ' (.sum a b)}
    {e : Expr pqxdhOps Γ (.sum a b)}
    {l' : Comp pqxdhOps pqPrimIface (a :: Γ') t} {l : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {r' : Comp pqxdhOps pqPrimIface (b :: Γ') t} {r : Comp pqxdhOps pqPrimIface (b :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hl : ∀ x, l'.eval (.cons x ρ') = l.eval (.cons x ρ))
    (hr : ∀ y, r'.eval (.cons y ρ') = r.eval (.cons y ρ)) :
    (Comp.caseSum e' l' r').eval ρ' = (Comp.caseSum e l r).eval ρ := by
  simp only [Comp.eval, he]
  cases e.eval ρ with
  | inl x => exact hl x
  | inr y => exact hr y

theorem ce_findM {t : Ty pqSig} {K : ℕ} {l' : Expr pqxdhOps Γ' (.list t)}
    {l : Expr pqxdhOps Γ (.list t)} {p' : Comp pqxdhOps pqPrimIface (t :: Γ') .bool}
    {p : Comp pqxdhOps pqPrimIface (t :: Γ) .bool} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Comp.findM K l' p').eval ρ' = (Comp.findM K l p).eval ρ := by
  simp only [Comp.eval, hl, hp]

theorem ce_anyM {t : Ty pqSig} {K : ℕ} {l' : Expr pqxdhOps Γ' (.list t)}
    {l : Expr pqxdhOps Γ (.list t)} {p' : Comp pqxdhOps pqPrimIface (t :: Γ') .bool}
    {p : Comp pqxdhOps pqPrimIface (t :: Γ) .bool} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Comp.anyM K l' p').eval ρ' = (Comp.anyM K l p).eval ρ := by
  simp only [Comp.eval, hl, hp]

theorem ce_mapM {t u : Ty pqSig} {K : ℕ} {l' : Expr pqxdhOps Γ' (.list t)}
    {l : Expr pqxdhOps Γ (.list t)} {f' : Comp pqxdhOps pqPrimIface (t :: Γ') u}
    {f : Comp pqxdhOps pqPrimIface (t :: Γ) u} (hl : l'.eval ρ' = l.eval ρ)
    (hf : ∀ x, f'.eval (.cons x ρ') = f.eval (.cons x ρ)) :
    (Comp.mapM K l' f').eval ρ' = (Comp.mapM K l f).eval ρ := by
  simp only [Comp.eval, hl, hf]

theorem ce_iter {t : Ty pqSig} {n : ℕ} {e' : Expr pqxdhOps Γ' t} {e : Expr pqxdhOps Γ t}
    {b' : Comp pqxdhOps pqPrimIface (t :: Γ') t} {b : Comp pqxdhOps pqPrimIface (t :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hb : ∀ x, b'.eval (.cons x ρ') = b.eval (.cons x ρ)) :
    (Comp.iter n e' b').eval ρ' = (Comp.iter n e b).eval ρ := by
  simp only [Comp.eval, he, hb]

theorem ce_consumeFirstM {t : Ty pqSig} {K : ℕ} {l' : Expr pqxdhOps Γ' (.list t)}
    {l : Expr pqxdhOps Γ (.list t)} {p' : Comp pqxdhOps pqPrimIface (t :: Γ') .bool}
    {p : Comp pqxdhOps pqPrimIface (t :: Γ) .bool} {m' : Expr pqxdhOps (t :: Γ') t}
    {m : Expr pqxdhOps (t :: Γ) t} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ))
    (hm : ∀ x, m'.eval (.cons x ρ') = m.eval (.cons x ρ)) :
    (Comp.consumeFirstM K l' p' m').eval ρ' = (Comp.consumeFirstM K l p m).eval ρ := by
  simp only [Comp.eval, hl, hp, hm]

theorem ce_foldM {t u : Ty pqSig} {K : ℕ} {l' : Expr pqxdhOps Γ' (.list t)}
    {l : Expr pqxdhOps Γ (.list t)} {z' : Expr pqxdhOps Γ' u} {z : Expr pqxdhOps Γ u}
    {f' : Comp pqxdhOps pqPrimIface (t :: u :: Γ') u} {f : Comp pqxdhOps pqPrimIface (t :: u :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hz : z'.eval ρ' = z.eval ρ)
    (hf : ∀ x a, f'.eval (.cons x (.cons a ρ')) = f.eval (.cons x (.cons a ρ))) :
    (Comp.foldM K l' z' f').eval ρ' = (Comp.foldM K l z f).eval ρ := by
  simp only [Comp.eval, hl, hz, hf]

theorem ce_query (g : pqPrimIface.Tag) {e' : Expr pqxdhOps Γ' (pqPrimIface.dom g)}
    {e : Expr pqxdhOps Γ (pqPrimIface.dom g)} (h : e'.eval ρ' = e.eval ρ) :
    (Comp.query g e' : Comp pqxdhOps pqPrimIface Γ' _).eval ρ' =
      (Comp.query g e : Comp pqxdhOps pqPrimIface Γ _).eval ρ := by
  simp only [Comp.eval]
  rw [h]

theorem ce_sample (s : pqPrimIface.smp.Samp) {e' : Expr pqxdhOps Γ' (pqPrimIface.smp.sDom s)}
    {e : Expr pqxdhOps Γ (pqPrimIface.smp.sDom s)} (h : e'.eval ρ' = e.eval ρ) :
    (Comp.sample s e' : Comp pqxdhOps pqPrimIface Γ' _).eval ρ' =
      (Comp.sample s e : Comp pqxdhOps pqPrimIface Γ _).eval ρ := by
  simp only [Comp.eval, h]

end CtxCongr

theorem ckx_step_wk {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

theorem ckx_get_succ {Γ : List (Ty pqSig)} {σ τ : Ty pqSig} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := rfl

theorem ckx_refl_wk {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

theorem ckx_get_zero {Γ : List (Ty pqSig)} {σ : Ty pqSig} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := rfl

section ExprCongr

variable {Γ' Γ : List (Ty pqSig)} {ρ' : Env Γ'} {ρ : Env Γ}

local notation "E'" => Expr pqxdhOps Γ'
local notation "E" => Expr pqxdhOps Γ

theorem ee_pair {t u : Ty pqSig} {a' : E' t} {a : E t} {b' : E' u} {b : E u}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.pair a' b').eval ρ' = (Expr.pair a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_fst {t u : Ty pqSig} {a' : E' (.prod t u)} {a : E (.prod t u)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.fst a').eval ρ' = (Expr.fst a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_snd {t u : Ty pqSig} {a' : E' (.prod t u)} {a : E (.prod t u)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.snd a').eval ρ' = (Expr.snd a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_inl {t u : Ty pqSig} {a' : E' t} {a : E t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.inl (u := u) a').eval ρ' = (Expr.inl (u := u) a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_inr {t u : Ty pqSig} {a' : E' u} {a : E u}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.inr (t := t) a').eval ρ' = (Expr.inr (t := t) a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_some {t : Ty pqSig} {a' : E' t} {a : E t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.some a').eval ρ' = (Expr.some a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_not {a' : E' .bool} {a : E .bool}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.not a').eval ρ' = (Expr.not a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_len {t : Ty pqSig} {a' : E' (.list t)} {a : E (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.len a').eval ρ' = (Expr.len a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_tconst {t : Ty pqSig} {a' : E' t} {a : E t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.tconst a').eval ρ' = (Expr.tconst a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_mulK {k : ℕ} {a' : E' .nat} {a : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.mulK k a').eval ρ' = (Expr.mulK k a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_divK {k : ℕ} {a' : E' .nat} {a : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.divK k a').eval ρ' = (Expr.divK k a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_modK {k : ℕ} {a' : E' .nat} {a : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.modK k a').eval ρ' = (Expr.modK k a).eval ρ := by
  simp only [Expr.eval, ha]
theorem ee_and {a' b' : E' .bool} {a b : E .bool}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.and a' b').eval ρ' = (Expr.and a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_add {a' b' : E' .nat} {a b : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.add a' b').eval ρ' = (Expr.add a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_sub {a' b' : E' .nat} {a b : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.sub a' b').eval ρ' = (Expr.sub a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_lt {a' b' : E' .nat} {a b : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.lt a' b').eval ρ' = (Expr.lt a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_eqN {a' b' : E' .nat} {a b : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.eqN a' b').eval ρ' = (Expr.eqN a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_cons {t : Ty pqSig} {a' : E' t} {a : E t} {b' : E' (.list t)} {b : E (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.cons a' b').eval ρ' = (Expr.cons a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_take {t : Ty pqSig} {a' : E' .nat} {a : E .nat} {b' : E' (.list t)} {b : E (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.take a' b').eval ρ' = (Expr.take a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_appendL {t : Ty pqSig} {K : ℕ} {a' b' : E' (.list t)} {a b : E (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.appendL K a' b').eval ρ' = (Expr.appendL K a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_tget {t : Ty pqSig} {a' : E' (.tbl t)} {a : E (.tbl t)} {b' : E' .nat} {b : E .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.tget a' b').eval ρ' = (Expr.tget a b).eval ρ := by simp only [Expr.eval, ha, hb]
theorem ee_ite {t : Ty pqSig} {c' : E' .bool} {c : E .bool} {a' b' : E' t} {a b : E t}
    (hc : c'.eval ρ' = c.eval ρ) (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.ite c' a' b').eval ρ' = (Expr.ite c a b).eval ρ := by simp only [Expr.eval, hc, ha, hb]
theorem ee_tset {t : Ty pqSig} {m' : E' (.tbl t)} {m : E (.tbl t)} {i' : E' .nat} {i : E .nat}
    {a' : E' t} {a : E t}
    (hm : m'.eval ρ' = m.eval ρ) (hi : i'.eval ρ' = i.eval ρ) (ha : a'.eval ρ' = a.eval ρ) :
    (Expr.tset m' i' a').eval ρ' = (Expr.tset m i a).eval ρ := by simp only [Expr.eval, hm, hi, ha]
theorem ee_caseOpt {t u : Ty pqSig} {e' : E' (.opt t)} {e : E (.opt t)} {n' : E' u} {n : E u}
    {s' : Expr pqxdhOps (t :: Γ') u} {s : Expr pqxdhOps (t :: Γ) u}
    (he : e'.eval ρ' = e.eval ρ) (hn : n'.eval ρ' = n.eval ρ)
    (hs : ∀ x, s'.eval (.cons x ρ') = s.eval (.cons x ρ)) :
    (Expr.caseOpt e' n' s').eval ρ' = (Expr.caseOpt e n s).eval ρ := by
  simp only [Expr.eval, he, hn, hs]
theorem ee_caseSum {t u w : Ty pqSig} {e' : E' (.sum t u)} {e : E (.sum t u)}
    {l' : Expr pqxdhOps (t :: Γ') w} {l : Expr pqxdhOps (t :: Γ) w}
    {r' : Expr pqxdhOps (u :: Γ') w} {r : Expr pqxdhOps (u :: Γ) w}
    (he : e'.eval ρ' = e.eval ρ) (hl : ∀ x, l'.eval (.cons x ρ') = l.eval (.cons x ρ))
    (hr : ∀ x, r'.eval (.cons x ρ') = r.eval (.cons x ρ)) :
    (Expr.caseSum e' l' r').eval ρ' = (Expr.caseSum e l r).eval ρ := by
  simp only [Expr.eval, he, hl, hr]
theorem ee_letE {t u : Ty pqSig} {e' : E' t} {e : E t}
    {b' : Expr pqxdhOps (t :: Γ') u} {b : Expr pqxdhOps (t :: Γ) u}
    (he : e'.eval ρ' = e.eval ρ) (hb : ∀ x, b'.eval (.cons x ρ') = b.eval (.cons x ρ)) :
    (Expr.letE e' b').eval ρ' = (Expr.letE e b).eval ρ := by
  simp only [Expr.eval, he, hb]
theorem ee_findB {t : Ty pqSig} {K : ℕ} {l' : E' (.list t)} {l : E (.list t)}
    {p' : Expr pqxdhOps (t :: Γ') .bool} {p : Expr pqxdhOps (t :: Γ) .bool}
    (hl : l'.eval ρ' = l.eval ρ) (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Expr.findB K l' p').eval ρ' = (Expr.findB K l p).eval ρ := by
  simp only [Expr.eval, hl, hp]
theorem ee_anyB {t : Ty pqSig} {K : ℕ} {l' : E' (.list t)} {l : E (.list t)}
    {p' : Expr pqxdhOps (t :: Γ') .bool} {p : Expr pqxdhOps (t :: Γ) .bool}
    (hl : l'.eval ρ' = l.eval ρ) (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Expr.anyB K l' p').eval ρ' = (Expr.anyB K l p).eval ρ := by
  simp only [Expr.eval, hl, hp]
theorem ee_mapB {t u : Ty pqSig} {K : ℕ} {l' : E' (.list t)} {l : E (.list t)}
    {f' : Expr pqxdhOps (t :: Γ') u} {f : Expr pqxdhOps (t :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hf : ∀ x, f'.eval (.cons x ρ') = f.eval (.cons x ρ)) :
    (Expr.mapB K l' f').eval ρ' = (Expr.mapB K l f).eval ρ := by
  simp only [Expr.eval, hl, hf]
theorem ee_foldrB {t u : Ty pqSig} {K : ℕ} {l' : E' (.list t)} {l : E (.list t)} {z' : E' u} {z : E u}
    {f' : Expr pqxdhOps (t :: u :: Γ') u} {f : Expr pqxdhOps (t :: u :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hz : z'.eval ρ' = z.eval ρ)
    (hf : ∀ x a, f'.eval (.cons x (.cons a ρ')) = f.eval (.cons x (.cons a ρ))) :
    (Expr.foldrB K l' z' f').eval ρ' = (Expr.foldrB K l z f).eval ρ := by
  simp only [Expr.eval, hl, hz, hf]
theorem ee_op (o : pqxdhOps.Op) {a' : E' (pqxdhOps.dom o)} {a : E (pqxdhOps.dom o)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.op o a').eval ρ' = (Expr.op o a).eval ρ := by
  simp only [Expr.eval, ha]

end ExprCongr

section CeAuto

open Lean Elab Tactic Meta

private meta def ceCtorTable : List (Name × Name) :=
  [(``ReductionDsl.Comp.ret, ``ce_ret), (``ReductionDsl.Comp.bind, ``ce_bind),
   (``ReductionDsl.Comp.ite, ``ce_ite), (``ReductionDsl.Comp.caseOpt, ``ce_caseOpt),
   (``ReductionDsl.Comp.caseSum, ``ce_caseSum), (``ReductionDsl.Comp.iter, ``ce_iter),
   (``ReductionDsl.Comp.findM, ``ce_findM), (``ReductionDsl.Comp.anyM, ``ce_anyM),
   (``ReductionDsl.Comp.mapM, ``ce_mapM), (``ReductionDsl.Comp.consumeFirstM, ``ce_consumeFirstM),
   (``ReductionDsl.Comp.foldM, ``ce_foldM),
   (``ReductionDsl.Expr.pair, ``ee_pair), (``ReductionDsl.Expr.fst, ``ee_fst),
   (``ReductionDsl.Expr.snd, ``ee_snd), (``ReductionDsl.Expr.inl, ``ee_inl),
   (``ReductionDsl.Expr.inr, ``ee_inr), (``ReductionDsl.Expr.some, ``ee_some),
   (``ReductionDsl.Expr.not, ``ee_not), (``ReductionDsl.Expr.len, ``ee_len),
   (``ReductionDsl.Expr.tconst, ``ee_tconst), (``ReductionDsl.Expr.mulK, ``ee_mulK),
   (``ReductionDsl.Expr.divK, ``ee_divK), (``ReductionDsl.Expr.modK, ``ee_modK),
   (``ReductionDsl.Expr.and, ``ee_and), (``ReductionDsl.Expr.add, ``ee_add),
   (``ReductionDsl.Expr.sub, ``ee_sub), (``ReductionDsl.Expr.lt, ``ee_lt),
   (``ReductionDsl.Expr.eqN, ``ee_eqN), (``ReductionDsl.Expr.cons, ``ee_cons),
   (``ReductionDsl.Expr.take, ``ee_take), (``ReductionDsl.Expr.appendL, ``ee_appendL),
   (``ReductionDsl.Expr.tget, ``ee_tget), (``ReductionDsl.Expr.ite, ``ee_ite),
   (``ReductionDsl.Expr.tset, ``ee_tset), (``ReductionDsl.Expr.caseOpt, ``ee_caseOpt),
   (``ReductionDsl.Expr.caseSum, ``ee_caseSum), (``ReductionDsl.Expr.letE, ``ee_letE),
   (``ReductionDsl.Expr.findB, ``ee_findB), (``ReductionDsl.Expr.anyB, ``ee_anyB),
   (``ReductionDsl.Expr.mapB, ``ee_mapB), (``ReductionDsl.Expr.foldrB, ``ee_foldrB)]

private meta def ceClosed : List Name :=
  [``ReductionDsl.Expr.unit, ``ReductionDsl.Expr.bool, ``ReductionDsl.Expr.nat,
   ``ReductionDsl.Expr.none, ``ReductionDsl.Expr.nil]

private meta def ceAtomHead (lem : Name) : MetaM Name := do
  let ty ← inferType (← mkConstWithFreshMVarLevels lem)
  forallTelescopeReducing ty fun _ b => do
    let some (_, lhs, _) := b.eq? | throwError "ceAuto: {lem} is not an equation"
    let some n := lhs.appFn!.appArg!.getAppFn.constName? | throwError "ceAuto: bad atom {lem}"
    return n

private meta def ceLeaf (g : MVarId) : TacticM Bool := do
  if ← (try withReducible g.assumption; pure true catch _ => pure false) then return true
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| (simp only [v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
      ckx_get_zero] <;> first | assumption | rfl)))
    if (← getUnsolvedGoals).isEmpty then return true
    saved.restore
  catch _ => saved.restore
  try withDefault g.assumption; return true catch _ => return false

private meta partial def ceNorm (atoms : List (Name × Name)) (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  match e.getAppFn.constName? with
  | some n =>
    if atoms.any (·.1 == n) then return e
    if (← Lean.getEnv).isConstructor n then return e
    match ← unfoldDefinition? e with
    | some e' => ceNorm atoms e'
    | none => return e
  | none => return e

private meta partial def ceGo (atoms : List (Name × Name)) (g : MVarId) : TacticM (List MVarId) :=
  g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then
    let (_, g') ← g.intro1
    return ← ceGo atoms g'
  if ← (try withReducible g.assumption; pure true catch _ => pure false) then return []
  let some (_, lhs, rhs) := t.eq? | return [g]
  let isEval := match lhs.getAppFn.constName? with
    | some n => n == ``ReductionDsl.Comp.eval || n == ``ReductionDsl.Expr.eval
    | none => false
  unless isEval && lhs.getAppNumArgs ≥ 2 && rhs.getAppNumArgs ≥ 2 do
    return if ← ceLeaf g then [] else [g]
  let c' ← ceNorm atoms lhs.appFn!.appArg!
  let c ← ceNorm atoms rhs.appFn!.appArg!
  let nl := Lean.mkApp2 lhs.appFn!.appFn! c' lhs.appArg!
  let nr := Lean.mkApp2 rhs.appFn!.appFn! c rhs.appArg!
  let g ← g.replaceTargetDefEq (← mkEq nl nr)
  let some hn := c'.getAppFn.constName? | return if ← ceLeaf g then [] else [g]
  let lem? : Option Expr ←
    if let some (_, l) := atoms.find? (·.1 == hn) then
      pure (some (← mkConstWithFreshMVarLevels l))
    else if let some (_, l) := ceCtorTable.find? (·.1 == hn) then
      pure (some (← mkConstWithFreshMVarLevels l))
    else if hn == ``ReductionDsl.Comp.query then
      pure (some (← mkConstWithFreshMVarLevels ``ce_query))
    else if hn == ``ReductionDsl.Comp.sample then
      pure (some (← mkConstWithFreshMVarLevels ``ce_sample))
    else if hn == ``ReductionDsl.Expr.op then
      pure (some (← mkConstWithFreshMVarLevels ``ee_op))
    else pure none
  let some lem := lem? | do
    if ceClosed.contains hn then
      if ← (try g.refl; pure true catch _ => pure false) then return []
    return if ← ceLeaf g then [] else [g]
  let gs ← try g.apply lem catch _ => return [g]
  let mut rest := []
  for g' in gs do
    unless ← g'.isAssigned do
      rest := rest ++ (← ceGo atoms g')
  return rest

elab "ceAuto" "[" lems:ident,* "]" : tactic => do
  let mut atoms := []
  for l in lems.getElems do
    let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo l
    atoms := (← ceAtomHead n, n) :: atoms
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let gs ← ceGo atoms g
  setGoals (gs ++ rest)

end CeAuto

section SubCe

variable {S : Setup} {K : ℕ} {opk : Bool} {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ : List (Ty pqSig)} {ρ' : Env Δ'} {ρ : Env Δ}

theorem findHonestC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ik' : Expr pqxdhOps Δ' (B 32)} {ik : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hik : ik'.eval ρ' = ik.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC S K st' ik').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC S K st ik).eval ρ := by
  ceAuto []

theorem isAdvRegC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {pk' : Expr pqxdhOps Δ' (B 32)} {pk : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hpk : pk'.eval ρ' = pk.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isAdvRegC K st' pk').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isAdvRegC K st pk).eval ρ := by
  ceAuto [findHonestC_ce]

theorem isGameSpkC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {pk' : Expr pqxdhOps Δ' (B 32)} {pk : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hpk : pk'.eval ρ' = pk.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameSpkC S K st' pk').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameSpkC S K st pk).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce]

theorem isGameOpkC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {pk' : Expr pqxdhOps Δ' (B 32)} {pk : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hpk : pk'.eval ρ' = pk.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameOpkC S K st' pk').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameOpkC S K st pk).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce]

theorem koskBundleOkC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy}
    {bu' : Var Γ₂' preKeyBundleTy} {bu : Var Γ₂ preKeyBundleTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hbu : ρ'.get (Ext.wk bu') = ρ.get (Ext.wk bu)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskBundleOkC S K st' bu').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskBundleOkC S K st bu).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce]

theorem resolveSigPkC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ik' : Expr pqxdhOps Δ' (B 32)} {ik : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hik : ik'.eval ρ' = ik.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.resolveSigPkC S K st' ik').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.resolveSigPkC S K st ik).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce]

theorem checkBundleSpkHonIdealC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy}
    {bu' : Var Γ₂' preKeyBundleTy} {bu : Var Γ₂ preKeyBundleTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hbu : ρ'.get (Ext.wk bu') = ρ.get (Ext.wk bu)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleSpkHonIdealC S K st' bu').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleSpkHonIdealC S K st bu).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce]

theorem hkdfRoC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {sec' : Expr pqxdhOps Δ' (B 192)} {sec : Expr pqxdhOps Δ (B 192)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hs : sec'.eval ρ' = sec.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC K st' sec').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC K st sec).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce]

theorem rootRoC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {rk' dh' : Expr pqxdhOps Δ' (B 32)} {rk dh : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hr : rk'.eval ρ' = rk.eval ρ)
    (hd : dh'.eval ρ' = dh.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC K st' rk' dh').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC K st rk dh).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce]

theorem sampAtCkC_ce {i' : Expr pqxdhOps Δ' .nat} {i : Expr pqxdhOps Δ .nat}
    {c' : Expr pqxdhOps Δ' (.prod (B 32) (B 32))} {c : Expr pqxdhOps Δ (.prod (B 32) (B 32))}
    {s' : Expr pqxdhOps Δ' .nat} {s : Expr pqxdhOps Δ .nat}
    (hi : i'.eval ρ' = i.eval ρ) (hc : c'.eval ρ' = c.eval ρ) (hs : s'.eval ρ' = s.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC i' c' s').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC i c s).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce]

theorem finishAuthHybridSendC_ce {h' : Var Γ₁' authHybridStateTy} {h : Var Γ₁ authHybridStateTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {a' : Expr pqxdhOps Δ' finishSendArgsTy} {a : Expr pqxdhOps Δ finishSendArgsTy}
    (hh : ρ'.get (Ext.wk h') = ρ.get (Ext.wk h)) (ha : a'.eval ρ' = a.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finishAuthHybridSendC S K h' a').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.finishAuthHybridSendC S K h a).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce]

theorem koskSenderOkC_ce {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] {ik' : Expr pqxdhOps Δ' (B 32)} {ik : Expr pqxdhOps Δ (B 32)}
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st)) (hik : ik'.eval ρ' = ik.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC S K st' ik').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC S K st ik).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce]

theorem matchSentOPKC_ce {r' : Var Γ₁' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdOPKEventTy}
    {r : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdOPKEventTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {s' : Var Γ₂' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventTy}
    {s : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hr : ρ'.get (Ext.wk r') = ρ.get (Ext.wk r)) (hs : ρ'.get (Ext.wk s') = ρ.get (Ext.wk s)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchSentOPKC r' s').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchSentOPKC r s).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce]

theorem matchSentNoOPKC_ce {r' : Var Γ₁' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdNoOPKEventTy}
    {r : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvdNoOPKEventTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {s' : Var Γ₂' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventTy}
    {s : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hr : ρ'.get (Ext.wk r') = ρ.get (Ext.wk r)) (hs : ρ'.get (Ext.wk s') = ρ.get (Ext.wk s)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchSentNoOPKC r' s').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchSentNoOPKC r s).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce]

theorem matchIdealAuthHandshakeC_ce {Γ₃' Γ₃ Γ₄' Γ₄ Γ₅' Γ₅ Γ₆' Γ₆ : List (Ty pqSig)}
    {ikB' : Var Γ₁' (B 32)} {ikB : Var Γ₁ (B 32)} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {spkB' : Var Γ₂' (B 32)} {spkB : Var Γ₂ (B 32)} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {opkB' : Var Γ₃' (.opt (B 32))} {opkB : Var Γ₃ (.opt (B 32))} [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {pqspkB' : Var Γ₄' (B 1568)} {pqspkB : Var Γ₄ (B 1568)} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    {hdr' : Var Γ₅' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.handshakeHdrTy}
    {hdr : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.handshakeHdrTy} [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    {ss' : Var Γ₆' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy}
    {ss : Var Γ₆ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy} [Ext Γ₆' Δ'] [Ext Γ₆ Δ]
    (hikB : ρ'.get (Ext.wk ikB') = ρ.get (Ext.wk ikB)) (hspkB : ρ'.get (Ext.wk spkB') = ρ.get (Ext.wk spkB))
    (hopkB : ρ'.get (Ext.wk opkB') = ρ.get (Ext.wk opkB)) (hpqspkB : ρ'.get (Ext.wk pqspkB') = ρ.get (Ext.wk pqspkB))
    (hhdr : ρ'.get (Ext.wk hdr') = ρ.get (Ext.wk hdr)) (hss : ρ'.get (Ext.wk ss') = ρ.get (Ext.wk ss)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealAuthHandshakeC ikB' spkB' opkB' pqspkB' hdr' ss').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealAuthHandshakeC ikB spkB opkB pqspkB hdr ss).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce]

theorem recvFinishTagRunC_ce {tag' : Var Γ₁' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy}
    {tag : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {res' : Expr pqxdhOps Δ' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishResTy}
    {res : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishResTy}
    (htag : ρ'.get (Ext.wk tag') = ρ.get (Ext.wk tag)) (hres : res'.eval ρ' = res.eval ρ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagRunC S K tag' res').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagRunC S K tag res).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce, koskSenderOkC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce, matchIdealAuthHandshakeC_ce]

theorem prepareAuthHybridRecvC_ce {hst' : Var Γ₁' authHybridStateTy} {hst : Var Γ₁ authHybridStateTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hhst : ρ'.get (Ext.wk hst') = ρ.get (Ext.wk hst)) (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prepareAuthHybridRecvC S K opk hst' x').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prepareAuthHybridRecvC S K opk hst x).eval ρ := by
  cases opk <;> ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce, finishAuthHybridSendC_ce, koskSenderOkC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce, matchIdealAuthHandshakeC_ce, recvFinishTagRunC_ce]

end SubCe

/-! ## Branch-level `primElim0` equalities for `mk` and `hm` -/

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

local macro "norm_eval" : tactic => `(tactic| simp only [v, Expr.eval,
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
  ext_refl_wk, get_cons_succ, get_cons_zero, optSnd_eval,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, Bool.false_eq_true, Bool.true_eq_false,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKAsign,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkSignPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peCorrupted,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeConsumed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrOpkId?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmHdr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerIkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerOpkPk?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMsgKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkcFhst,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natLt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encKEM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberCheckE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionSlotIndexE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aNone,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aInitPrin,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aBundle,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRootKdf,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE,
  ↓reduceIte])

local macro "rett" : tactic => `(tactic| (
  refine Prod.ext rfl ?_
  assumption))

local macro "elL" : tactic => `(tactic| refine el_letEq _ rfl fun _ => ?_)
local macro "elB" : tactic => `(tactic| refine el_bindEq _ rfl fun _ => ?_)
local macro "elR" : tactic => `(tactic| refine el_ite _ rfl (el_ret _ (by rett)) ?_)
local macro "elO" : tactic => `(tactic| refine el_caseOpt _ rfl (el_ret _ (by rett)) fun _ => ?_)

local macro "cB" : tactic => `(tactic| refine CElim.bind (CElim.refl _) ?_)
local macro "cI" : tactic => `(tactic| refine CElim.ite _ (CElim.refl _) ?_)
local macro "cO" : tactic => `(tactic| refine CElim.caseOpt _ (CElim.refl _) ?_)

section MkRecv

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (prepRecv_celimP)
open Computational.Proofs.ReductionDsl.QueryEmul (CElimP CElimP.eval)

theorem authMkRecvPre_elim {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (P : Primitives)
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (mkcFhst (v core)))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authMkRecvPreKB S K_on K_ro opk core x sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ))]
  unfold AuthCoreKArmsBaseH.authMkRecvPreKB AuthCoreKArmsBase.authMkRecvPreKB
  unfold_vhelpers
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hf => ?_
  elL
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elL; elL
  refine el_bindEq _ ((prepRecv_celimP S K_on P opk _ _ _ _ fun _ h => h).eval _ ?_) fun _ => ?_
  · subst hhst; subst hf; revert hI; norm_eval; exact id
  exact (id_map _).symm

end MkRecv

section IntPrep

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

theorem intSendPrep_celim {Γ₁ Γ₂ Δ : List (Ty pqSig)} (P : Primitives)
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (AuthCoreKArmsBaseH.intSendPrepKC S K_on K_ro opk fhst x)
      (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro opk fhst x) := by
  unfold AuthCoreKArmsBaseH.intSendPrepKC AuthCoreKArmsBase.intSendPrepKC
  unfold_vhelpers
  cB; cB; cB; cB; cB; cB; cI; cI; cO; cB
  refine CElim.bind (CElim.atom fun ρ => findHonest_elim S K_on P _ _ ρ) ?_
  cB; cI; cB
  refine CElim.bind (koskBundleOk_celim S K_on P _ _) ?_
  cI; cB; cB; cB; cB; cB; cB; cB; cI; cB; cO; cB; cB; cB
  refine CElim.bind (checkBundleProvenanceExact_celim S K_on P _ _) ?_
  refine CElim.bind (spkHonIdealFromPeer_celim S K_on P _ _ _) ?_
  exact CElim.refl _

end IntPrep

section MkSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfMkStepPreTy)

@[expose] def withShMkPre (P : Primitives) (sh0 : idealShadowTy.denote) :
    (prfMkStepPreTy : Ty pqSig).denote → (Ty.prod prfMkStepPreTy idealShadowTy : Ty pqSig).denote
  | .inl rc => (.inl rc, shOf P rc.2.2.2.2.1.2.2.2)
  | .inr y => (.inr y, sh0)

theorem authMkSendPre_elim {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (P : Primitives)
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (mkcFhst (v core)))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authMkSendPreKB S K_on K_ro opk core x sh).eval ρ) =
      withShMkPre P ((v sh).eval ρ) <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro opk core x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.authMkSendPreKB AuthCoreKArmsBase.authMkSendPreKB
  unfold_vhelpers
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hf => ?_
  elL
  refine el_letEqH _ rfl fun _ hnd => ?_
  subst hnd
  simp only [ShElimInv] at hI
  elR
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elR; elL; elL; elL; elL; elR; elR; elO; elL
  refine el_bindEq _ (findHonest_elim S K_on P _ _ _) fun _ => ?_
  elL; elR; elL
  refine el_bindEq _ ((koskBundleOk_celim S K_on P _ _).eval _) fun _ => ?_
  elR; elB; elB; elB; elB
  refine el_bindEq _ (resolveSigPk_elim S K_on P _ _ _) fun _ => ?_
  elB; elB; elR; elB; elO; elL; elL; elB; elB
  refine el_bindEq _ ((checkBundleSpkHonIdeal_celim S K_on P _ _).eval _) fun _ => ?_
  elL; elL; elL
  refine el_ite _ rfl ?_ ?_
  · elB; elB; elB; elO; elL; elL; elL; elL
    refine el_letEqH _ rfl fun _ hf' => ?_
    refine el_ite _ rfl ?_ ?_
    · elB
      exact el_ret _ (Prod.ext rfl rfl)
    refine el_ite _ rfl ?_ ?_
    · elB; elB
      refine el_bind _ (withShF P) (finishSendMk_elim S K_on P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_)
        fun _ => ?_
      · subst hf' hf; revert hI; norm_eval; exact id
      exact el_ret _ rfl
    · elB; elB; elB
      refine el_bind _ (withShF P) (finishSendMk_elim S K_on P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_)
        fun _ => ?_
      · subst hf' hf; revert hI; norm_eval; exact id
      exact el_ret _ rfl
  · elB; elB; elB; elB; elL; elB; elL; elL; elB; elB; elL; elL; elL; elB; elB; elB; elO; elL; elL
    elB; elL; elB
    refine el_bind _ (withSh P) (finishSend_elim S K_on P _ _ _ _ ?_) fun _ => ?_
    · subst hhst; subst hf; revert hI; norm_eval; exact id
    exact el_ret _ rfl

end MkSend

section HmSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

theorem hmSend_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmSendKC S K_on K_ro opk jt fhst mst x sh).eval ρ) =
      withShP P <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmSendKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.hmSendKC AuthCoreKArmsBase.hmSendKC
  unfold_vhelpers
  simp only [ShElimInv] at hI
  refine el_ite _ rfl (el_ret _ (by refine congrArg Sum.inl (Prod.ext rfl ?_); assumption)) ?_
  refine el_bindEq _ ((intSendPrep_celim S K_on K_ro opk P _ _).eval _) fun _ => ?_
  refine el_caseOpt _ rfl
    (el_ret _ (by refine congrArg Sum.inl (Prod.ext rfl ?_); assumption)) fun _ => ?_
  exact hmSendTail_elim P S K_on opk _ _ _ _ _ _ _ hI

end HmSend

section Scan

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (findMV eCaseOpt idealAuthSessionTy
  handshakeHdrTy matchIdealHC matchIdealAuthHandshakeC p8PeerTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (fstProj_eval)

theorem scanSeg_el {Γs Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : List (Ty pqSig)} {u t' : Ty pqSig} (P : Primitives)
    (n : Nat) (LH : Expr pqxdhOps Γs idealShadowTy)
    (LO : Expr pqxdhOps Γs (.list idealAuthSessionTy))
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Γs] [Ext Γ₂ Γs] [Ext Γ₃ Γs] [Ext Γ₄ Γs] [Ext Γ₅ Γs] (f : u.denote → t'.denote)
    (k' : Comp pqxdhOps pqPrimIface
      (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) t')
    (k : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: Γs) u)
    (ρ : Env Γs) (hl : ShElimInv P (LH.eval ρ) (LO.eval ρ))
    (hk : ∀ a b, simulateQ (primElim0 P) (k'.eval (.cons a (.cons b ρ))) =
      f <$> simulateQ (primElim0 P) (k.eval (.cons a ρ))) :
    simulateQ (primElim0 P)
      ((Comp.bind (findMV n LH fun s => matchIdealHC ikB spkB opkB? pqspkB hdr s)
          (Comp.bind (.ret (eCaseOpt (v (Var.zero : Var (.opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _))
            .none fun p => .some (.fst (v p)))) k')).eval ρ) =
    f <$> simulateQ (primElim0 P)
      ((Comp.bind (findMV n LO fun s => matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s)
          k).eval ρ) := by
  simp only [Comp.eval, pure_bind]
  rw [scanHC_eval, scanO_eval, simulateQ_bind, simulateQ_bind, scan_elim P n _ _ _ _ _ hl,
    bind_map_left, map_bind]
  congr 1
  funext m
  rw [hk, fstProj_eval, Option.map_map]
  congr
  cases m <;> rfl

end Scan

section HmSchedTail

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (spkBundleEntryTy preKeyMsgTy idealAuthSessionTy p8PeerTy samplePrim queryPrim
   hkdfRoC rootRoC letV bindV caseOptV boolOr isSomeE bytesBeq asRoCache asRootRoCache sbSpkSk
   pkmEphAPk pkmPqRatchetMsg iasDrKey iasEphAPk iasRk1 iasMkSeed iasCk1_1)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (iasCk1_0E)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (schedPrepTy)

@[expose] def hmSchedPrepTailK (K_ro : ℕ) {Γst Γsec ΓbE Γmsg Γun Γm Δ : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool)
    (matched? : Var Γm (.opt idealAuthSessionTy))
    [Ext Γst Δ] [Ext Γsec Δ] [Ext ΓbE Δ] [Ext Γmsg Δ] [Ext Γun Δ] [Ext Γm Δ] :
    Comp pqxdhOps pqPrimIface Δ (.opt schedPrepTy) :=
  letV (boolOr (isSomeE (v matched?)) (v isUncorr)) fun useIdeal =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .drKey96) fun dk => .ret (.pair (v dk) (asRoCache (v st))))
        fun s => .ret (.pair (iasDrKey (v s)) (asRoCache (v st))))
      (hkdfRoC K_ro st (v secrets))) fun drOut =>
  letV (.fst (v drOut)) fun drKey =>
  letV (.snd (v drOut)) fun roC' =>
  bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
  bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
      bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
      bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
      .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
          .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))
        fun s => .ite (v sameEph)
          (.ret (.pair (.pair (iasRk1 (v s)) (iasCk1_0E (v s))) (asRootRoCache (v st))))
          (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
            .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st)))))
      (rootRoC K_ro st (.fst (v drKey)) (v dhR))) fun rkOut =>
  letV (.fst (.fst (v rkOut))) fun rk1 =>
  letV (.snd (.fst (v rkOut))) fun ck1_0 =>
  letV (.snd (v rkOut)) fun rootC' =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
          .ret (.pair (v ms) (v cn)))
        fun s => .ite (v sameEph)
          (.ret (.pair (iasMkSeed (v s)) (iasCk1_1 (v s))))
          (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
            .ret (.pair (v ms) (v cn))))
      (bindV (queryPrim .chainKdfSeed (v ck1_0)) fun ms =>
       bindV (queryPrim .chainKdfNext (v ck1_0)) fun cn => .ret (.pair (v ms) (v cn))))
    fun mkc =>
  letV (.fst (v mkc)) fun mkSeed =>
  letV (.snd (v mkc)) fun ck1_1 =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
      (.pair (.snd (.snd (v drKey))) (pkmPqRatchetMsg (v msg)))) fun sp? =>
  caseOptV (v sp?) (.ret .none) fun sp =>
  .ret (.some (.pair (v isUncorr) (.pair (v matched?) (.pair (v useIdeal) (.pair (v drKey)
    (.pair (v roC') (.pair (v sameEph) (.pair (v rk1) (.pair (v ck1_0) (.pair (v rootC')
      (.pair (v mkSeed) (.pair (v ck1_1) (.snd (v sp))))))))))))))

theorem hmSchedPrepTailK_eval (K_ro : ℕ) {Γst Γsec ΓbE Γmsg Γun Γs : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool)
    [Ext Γst Γs] [Ext Γsec Γs] [Ext ΓbE Γs] [Ext Γmsg Γs] [Ext Γun Γs]
    (ρ : Env Γs) (a : (Ty.opt idealAuthSessionTy).denote)
    (b : (Ty.opt (.prod idealAuthSessionTy p8PeerTy)).denote) :
    (hmSchedPrepTailK K_ro st secrets bE msg isUncorr
        (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _)).eval
        (.cons a (.cons b ρ)) =
      (hmSchedPrepTailK K_ro st secrets bE msg isUncorr
        (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)).eval (.cons a ρ) := by
  have hren :
      hmSchedPrepTailK (Δ := .opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs)
          K_ro st secrets bE msg isUncorr
          (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _) =
        compRename (liftRen Var.succ)
          (hmSchedPrepTailK (Δ := .opt idealAuthSessionTy :: Γs) K_ro st secrets bE msg isUncorr
            (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)) := rfl
  rw [hren]
  refine compRename_eval _ _ _ _ fun v => ?_
  cases v <;> rfl

end HmSchedTail

section HmRecv

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (schedPrepArgsTy schedArgsTy hmRecvDataTy
  hmPreTy hmPreHTy muStTy hmRecvPrepC)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
  (hl_letV hl_letV_eq hl_bindV hl_ite hl_caseOptV hl_caseSumV hl_ret)

theorem hmSchedPrep_elim {Γ₀ Δ : List (Ty pqSig)} (P : Primitives) (sh : Var Γ₀ idealShadowTy)
    [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedPrepArgsTy) (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (.fst a)).eval ρ)) :
    simulateQ (primElim0 P) ((AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a).eval ρ) =
      simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmSchedPrepKC AuthCoreKArmsBase.hmSchedPrepKC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => ?_
  refine el_letEqH _ rfl fun _ hh => ?_
  elL; elL; elL; elL; elL; elL; elL; elB; elL; elL; elL; elL
  refine scanSeg_el P _ _ _ _ _ _ _ _ id _ _ _ ?_ fun _ _ => ?_
  · subst hh ha; revert hI; norm_eval; exact id
  rw [id_map]
  exact congrArg _ (hmSchedPrepTailK_eval K_ro _ _ _ _ _ _ _ _)

theorem hmSched_elim {Γ₀ Δ : List (Ty pqSig)} (P : Primitives) (sh : Var Γ₀ idealShadowTy)
    [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedArgsTy) (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ)
      ((ahsIdealSessions (.fst (.fst (.snd (.snd (.snd a)))))).eval ρ)) :
    simulateQ (primElim0 P) ((AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a).eval ρ) =
      simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedKC S K_on K_ro a).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedKC S K_on K_ro a).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmSchedKC AuthCoreKArmsBase.hmSchedKC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => ?_
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hpa => ?_
  elL
  refine el_bindEq _ (hmSchedPrep_elim S K_on K_ro P _ _ _ ?_) fun _ => ?_
  · subst hpa ha; revert hI; norm_eval; exact id
  refine el_caseOpt _ rfl (el_ret _ rfl) fun _ => ?_
  rw [id_map]

theorem hmRecvTail_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (.fst (.snd (.snd (.snd (.snd (v d))))))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk jt fhst mst x d sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmRecvTailKC AuthCoreKArmsBase.hmRecvTailKC
  unfold_vhelpers
  elL; elL; elL; elL; elL; elL
  refine el_letEqH _ rfl fun _ hd => ?_
  elL; elL
  refine el_bindEq _ (hmSched_elim S K_on K_ro P _ _ _ ?_) fun _ => ?_
  · subst hd; revert hI; norm_eval; exact id
  rw [id_map]

theorem holdsOnLeaves_simulateQ {ι ι' : Type} {spec : OracleSpec.{0, 0} ι}
    {spec' : OracleSpec.{0, 0} ι'} {α : Type} (impl : QueryImpl spec (OracleComp spec'))
    {Q : α → Prop} {m : OracleComp spec α} (hm : HoldsOnLeaves Q m) :
    HoldsOnLeaves Q (simulateQ impl m) := by
  classical
  have he : (m >>= fun a => Pure.pure (a, decide (Q a))) = (m >>= fun a => Pure.pure (a, true)) :=
    hm.bind_congr _ _ (fun a ha => by simp [ha])
  refine ⟨fun {β} F G hFG => ?_⟩
  let H : α × Bool → OracleComp spec' β := fun p => if p.2 then G p.1 else F p.1
  have hF : F = fun a => H (a, decide (Q a)) := by
    funext a; by_cases ha : Q a <;> simp [H, ha, hFG a]
  have hG : G = fun a => H (a, true) := by funext a; simp [H]
  have he' := congrArg (fun x => simulateQ impl x >>= H) he
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] at he'
  rw [hF, hG]; exact he'

theorem el_bindEqLeaves {Γ' Γ : List (Ty pqSig)} {a t t' : Ty pqSig} (P : Primitives)
    {f : t.denote → t'.denote} (Q : a.denote → Prop)
    {c' : Comp pqxdhOps pqPrimIface Γ' a} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k' : Comp pqxdhOps pqPrimIface (a :: Γ') t'} {k : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (h : c'.eval ρ' = c.eval ρ) (hQ : HoldsOnLeaves Q (c.eval ρ))
    (hk : ∀ x, Q x → simulateQ (primElim0 P) (k'.eval (.cons x ρ')) =
      f <$> simulateQ (primElim0 P) (k.eval (.cons x ρ))) :
    simulateQ (primElim0 P) ((Comp.bind c' k').eval ρ') =
      f <$> simulateQ (primElim0 P) ((Comp.bind c k).eval ρ) := by
  simp only [Comp.eval, simulateQ_bind, h, map_bind]
  exact (holdsOnLeaves_simulateQ _ hQ).bind_congr _ _ hk

theorem el_caseOptH {Γ' Γ : List (Ty pqSig)} {a t t' : Ty pqSig} (P : Primitives)
    {f : t.denote → t'.denote}
    {e' : Expr pqxdhOps Γ' (.opt a)} {e : Expr pqxdhOps Γ (.opt a)}
    {n' : Comp pqxdhOps pqPrimIface Γ' t'} {n : Comp pqxdhOps pqPrimIface Γ t}
    {s' : Comp pqxdhOps pqPrimIface (a :: Γ') t'} {s : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hn : simulateQ (primElim0 P) (n'.eval ρ') = f <$> simulateQ (primElim0 P) (n.eval ρ))
    (hs : ∀ x, e.eval ρ = some x → simulateQ (primElim0 P) (s'.eval (.cons x ρ')) =
      f <$> simulateQ (primElim0 P) (s.eval (.cons x ρ))) :
    simulateQ (primElim0 P) ((Comp.caseOpt e' n' s').eval ρ') =
      f <$> simulateQ (primElim0 P) ((Comp.caseOpt e n s).eval ρ) := by
  simp only [Comp.eval, he]
  cases h : e.eval ρ with
  | none => exact hn
  | some x => exact hs x h

@[expose] def HstDecIdealEq
    (I0 : (Ty.list _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy : Ty pqSig).denote)
    (d? : (Ty.opt hmRecvDataTy : Ty pqSig).denote) : Prop :=
  ∀ d, d? = some d → d.2.2.2.2.1.2.2.2 = I0

theorem hmRecvPrep_idealS {Γ₁ Γ₂ Δ : List (Ty pqSig)} (K : ℕ)
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env Δ) :
    HoldsOnLeaves (HstDecIdealEq ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ))
      ((hmRecvPrepC S K opk fhst x).eval ρ) := by
  have hNone : ∀ {Γ' : List (Ty pqSig)} (ρ' : Env Γ'),
      HoldsOnLeaves (HstDecIdealEq ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ))
        ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt hmRecvDataTy))).eval ρ') :=
    fun _ => HoldsOnLeaves.pure (by intro _ h; cases h)
  unfold hmRecvPrepC
  refine hl_letV_eq fun hst hhstEq => ?_
  refine hl_letV fun _ => ?_
  iterate 3 refine hl_letV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_ite (hNone _) ?_
  refine hl_bindV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  iterate 2 refine hl_letV fun _ => ?_
  refine hl_bindV fun _ => ?_
  refine hl_caseSumV (fun _ => hNone _) fun _ => ?_
  refine hl_letV fun _ => ?_
  iterate 2 refine hl_bindV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_bindV fun _ => ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  refine hl_letV fun _ => ?_
  refine hl_letV_eq fun hstDec hhstDecEq => ?_
  iterate 4 refine hl_bindV fun _ => ?_
  refine hl_letV fun _ => ?_
  refine hl_bindV fun _ => ?_
  refine hl_ret ?_
  intro d hSome
  simp only [v, Expr.eval,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
    ext_refl_wk, get_cons_succ, get_cons_zero] at hSome
  cases hSome
  subst hhstDecEq hhstEq
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
    ahsIdealSessions, ahsfHybrid, v, Expr.eval]
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
    ext_refl_wk, get_cons_succ, get_cons_zero]

@[expose] def withShK (sh0 : idealShadowTy.denote) : hmPreTy.denote → hmPreHTy.denote :=
  Sum.map (fun r => (r, sh0)) id

theorem hmRecv_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmRecvKC S K_on K_ro opk jt fhst mst x sh).eval ρ) =
      withShK ((v sh).eval ρ) <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.hmRecvKC AuthCoreKArmsBase.hmRecvKC
  unfold_vhelpers
  refine el_bindEqLeaves P (HstDecIdealEq _) rfl (hmRecvPrep_idealS S opk K_on fhst x ρ) fun d hd => ?_
  refine el_caseOptH P rfl (el_ret _ ?_) fun d' hdd => ?_
  · norm_eval; rfl
  refine el_bindEq _ (hmRecvTail_elim S K_on K_ro opk P _ _ _ _ _ _ _ ?_) fun _ => ?_
  · have hd' := hd d' (by revert hdd; norm_eval; exact id)
    revert hI hd'; norm_eval; intro hI hd'; rw [hd']; exact hI
  exact el_ret _ (by norm_eval; rfl)

end HmRecv

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
