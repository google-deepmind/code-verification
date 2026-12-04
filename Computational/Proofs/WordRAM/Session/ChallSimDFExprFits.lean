/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.Theorem1  -- proof-setup: allow-public-import mirror expressions (mEpMgmtE, ...) appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach  -- proof-setup: allow-public-import MirrorReach appears in exported theorems
public import Computational.Proofs.WordRAM.Session.PureAuxExprTransfer  -- proof-setup: allow-public-import srcFitsW appears in exported theorems

/-!
# Source-level word fits of the `Mirror` bookkeeping expressions (C8B)

**Not trusted.** Generic (in `Γ` and in the source op table `O' : Ops (smSig …)`) source-level
fit obligations `srcFitsW` (`PureAuxExprTransfer`) for the ACD19 Theorem 1 `Mirror` bookkeeping
expressions of `ReductionDsl/SM/Theorem1.lean`, used by every SM simulator built on the mirror
state (`challSim`, `privRedB`, `challSimDF`, `challSimDF'Paper`).

* Helper fits: `pGet`, `pSet`, `boolEq`, `maxN`, `posEq`, `sendsInE`, `healedByE`, `maxOptE`,
  `maxAccGet`, `maxAccSet`.
* `MirrorFits w Δ st`: the per-state numeric headroom the mirror expressions need (epoch
  successors, `tL + Δ`, list-length successors), and `MirrorFits.of_reach`, deriving it from
  `MirrorReach` under a single word bound `Fits w (qFuel * qFuel + qFuel + max qep B₀ + Δ + 1)`.
* Mirror fits: `mSafeChE`, `mLeakE`, `mEpMgmtE`, `mRecordE`, `mInTransitE`, `mDeleteE`,
  `mAcceptE`, `mChallContainsE`, `mAfterCorrE`.

Work bounds are not needed here: `exprWork_le_cost_on` gives the static `cOp * e.cost` bound for
any expression once the per-op weight is bounded.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Env Expr Ops Sig Ty)
open _root_.MainSecurity (Fits)
open CryptoGames (Party)
open CryptoGames.SM (Pos Record GameState posTy recTy mirrorTy mirrorEnc gsEnc recEnc posEnc
  partyEnc pGet pSet boolEq maxN leN posEq posSender posEpoch posIdx sendsInE healedByE maxOptE
  maxAccGet maxAccSet otherE recPos recCt mSt mB mWin mEpoch mIdx mTL mTrans mChall mComp mMaxAcc
  mLeaks mCorrs mMk mSafeChE mLeakE mEpMgmtE mRecordE mInTransitE mDeleteE mAcceptE
  mChallContainsE mAfterCorrE smSig smOps SMOp)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFExprFits

theorem fits_mono' {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

/-! ## 1. Generic helpers -/

section Helpers

variable {S' : Sig} {O' : Ops S'} {w : ℕ} {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}

/-- Structural `srcFitsW` closer: splits conjunctions, `ite`s and `match`es, closes `True` leaves
(variables, constants, projections) and hypotheses; fails if any leaf remains. -/
syntax "vfits" : tactic
macro_rules
  | `(tactic| vfits) => `(tactic| first
      | exact True.intro | assumption | (refine ⟨?_, ?_⟩ <;> vfits) | (split <;> vfits))

/-- Like `vfits`, but leaves the leaves it cannot close (numeric `Fits` side conditions on
evaluated terms) as goals. -/
syntax "vfits?" : tactic
macro_rules
  | `(tactic| vfits?) => `(tactic| first
      | exact True.intro | assumption | (refine ⟨?_, ?_⟩ <;> vfits?) | (split <;> vfits?) | skip)

theorem srcFitsW_ite_of {Γ : List (Ty S')} {t : Ty S'} {c : Expr O' Γ .bool} {a b : Expr O' Γ t}
    {ρ : Env Γ} (hc : srcFitsW w OpOK c ρ) (ha : srcFitsW w OpOK a ρ)
    (hb : srcFitsW w OpOK b ρ) : srcFitsW w OpOK (.ite c a b) ρ :=
  ⟨hc, by split <;> assumption⟩

theorem srcFitsW_pGet {Γ : List (Ty S')} {t : Ty S'} {m : Expr O' Γ (.prod t t)}
    {p : Expr O' Γ .bool} {ρ : Env Γ} (hm : srcFitsW w OpOK m ρ) (hp : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (pGet m p) ρ := by vfits

theorem srcFitsW_pSet {Γ : List (Ty S')} {t : Ty S'} {m : Expr O' Γ (.prod t t)}
    {p : Expr O' Γ .bool} {v : Expr O' Γ t} {ρ : Env Γ} (hm : srcFitsW w OpOK m ρ)
    (hp : srcFitsW w OpOK p ρ) (hv : srcFitsW w OpOK v ρ) :
    srcFitsW w OpOK (pSet m p v) ρ := by vfits

theorem srcFitsW_boolEq {Γ : List (Ty S')} {a b : Expr O' Γ .bool} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (boolEq a b) ρ := by vfits

theorem srcFitsW_maxN {Γ : List (Ty S')} {a b : Expr O' Γ .nat} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (maxN a b) ρ := by vfits

theorem srcFitsW_posEq {Γ : List (Ty S')} {a b : Expr O' Γ posTy} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (posEq a b) ρ := by vfits

theorem srcFitsW_sendsInE {Γ : List (Ty S')} {p : Expr O' Γ .bool} {t : Expr O' Γ .nat}
    {ρ : Env Γ} (hw2 : Fits w 2) (hp : srcFitsW w OpOK p ρ) (ht : srcFitsW w OpOK t ρ) :
    srcFitsW w OpOK (sendsInE p t) ρ := by
  have h0 : Fits w 0 := fits_mono' (by omega) hw2
  have h1 : Fits w 1 := fits_mono' (by omega) hw2
  vfits

theorem srcFitsW_maxOptE {Γ : List (Ty S')} {tL : Expr O' Γ (.opt .nat)} {t : Expr O' Γ .nat}
    {ρ : Env Γ} (htL : srcFitsW w OpOK tL ρ) (ht : srcFitsW w OpOK t ρ) :
    srcFitsW w OpOK (maxOptE tL t) ρ := by vfits

theorem srcFitsW_maxAccGet {Γ : List (Ty S')} {ma : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O' Γ .bool} {ep : Expr O' Γ .nat} {ρ : Env Γ}
    (hma : srcFitsW w OpOK ma ρ) (hp : srcFitsW w OpOK p ρ) (hep : srcFitsW w OpOK ep ρ) :
    srcFitsW w OpOK (maxAccGet ma p ep) ρ := by vfits

theorem srcFitsW_maxAccSet {Γ : List (Ty S')} {ma : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O' Γ .bool} {ep val : Expr O' Γ .nat} {ρ : Env Γ}
    (hma : srcFitsW w OpOK ma ρ) (hp : srcFitsW w OpOK p ρ) (hep : srcFitsW w OpOK ep ρ)
    (hval : srcFitsW w OpOK val ρ) : srcFitsW w OpOK (maxAccSet ma p ep val) ρ := by vfits

theorem srcFitsW_healedByE {Γ : List (Ty S')} {tL : Expr O' Γ (.opt .nat)} {Δ : ℕ}
    {t : Expr O' Γ .nat} {ρ : Env Γ} (hΔ : Fits w Δ) (htL : srcFitsW w OpOK tL ρ)
    (ht : srcFitsW w OpOK t ρ) (hadd : ∀ l, tL.eval ρ = some l → Fits w (l + Δ)) :
    srcFitsW w OpOK (healedByE tL Δ t) ρ := by
  refine ⟨⟨htL, ht⟩, trivial, ?_⟩
  split
  · exact True.intro
  · rename_i l h
    have := hadd l h
    vfits

/-- Length of a `foldr` whose step adds at most one element. -/
theorem length_foldr_le {α β : Type} (f : α → List β → List β)
    (hf : ∀ y acc, (f y acc).length ≤ acc.length + 1) :
    ∀ (xs : List α) (z : List β), (xs.foldr f z).length ≤ z.length + xs.length
  | [], _ => by simp
  | y :: ys, z => by
      have ih := length_foldr_le f hf ys z
      have := hf y (ys.foldr f z)
      simp only [List.foldr_cons, List.length_cons]; omega

/-- A `foldr` accumulator over a `take`/`drop` window whose step adds at most one element fits
whenever the start value plus the whole list fits. -/
theorem fits_foldr_window {α β : Type} {w : ℕ} (f : α → List β → List β)
    (hf : ∀ y acc, (f y acc).length ≤ acc.length + 1) (l : List α) (z : List β) (j K : ℕ)
    (hb : Fits w (z.length + l.length + 1)) :
    Fits w ((((l.take K).drop (j + 1)).foldr f z).length + 1) := by
  refine fits_mono' ?_ hb
  have := length_foldr_le f hf ((l.take K).drop (j + 1)) z
  have h2 : ((l.take K).drop (j + 1)).length ≤ l.length := by
    simp only [List.length_drop, List.length_take]; omega
  omega

/-- A conditional `cons` step adds at most one element. -/
theorem length_ite_cons_le {α : Type} (c : Bool) (a : α) (l : List α) :
    (if c = true then a :: l else l).length ≤ l.length + 1 := by
  cases c <;> simp

end Helpers

/-! ## 2. Per-state headroom `MirrorFits` -/

section MirrorFitsSec

variable {Msg C : Type}

/-- Numeric headroom of a mirror state needed by the bookkeeping expressions. -/
structure MirrorFits (w Δ : ℕ) (st : CryptoGames.SM.Thm1.Mirror Msg C) : Prop where
  epoch : ∀ P, Fits w (st.epoch P + 1)
  tL : ∀ l, st.tL = some l → Fits w (l + Δ)
  leaks : Fits w (st.leaks.length + 1)
  trans : Fits w (st.trans.length + 1)
  chall : Fits w (st.chall.length + 1)
  comp : Fits w (st.comp.length + st.trans.length + 1)
  corrs : Fits w (st.corrs.length + 1)

/-- `MirrorReach` gives `MirrorFits` under one word bound. -/
theorem MirrorFits.of_reach {MsgOK : Msg → Prop} {CtOK : C → Prop} {B₀ qep qFuel k w Δ : ℕ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st)
    (hD : Fits w (qFuel * qFuel + qFuel + max qep B₀ + Δ + 1)) : MirrorFits w Δ st := by
  have hcomp : st.comp.length ≤ qFuel * qFuel :=
    hs.comp_le.trans (Nat.mul_le_mul_right qFuel (Nat.sub_le qFuel k))
  refine ⟨fun P => fits_mono' ?_ hD, fun l hl => fits_mono' ?_ hD, fits_mono' ?_ hD,
    fits_mono' ?_ hD, fits_mono' ?_ hD, fits_mono' ?_ hD, fits_mono' ?_ hD⟩
  · have := hs.epoch_le P; omega
  · have := hs.tL_ok l hl; omega
  · have := hs.leaks_le; omega
  · have := hs.trans_le; omega
  · have := hs.chall_le; omega
  · have := hs.trans_le; omega
  · have := hs.corrs_le; omega

end MirrorFitsSec

/-! ## 3. Mirror bookkeeping expressions -/

section MirrorExprs

variable {Key St St₂ Msg Coins RCoins C : Type}

variable {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)} {w : ℕ}
  {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}

theorem srcFitsW_mSafeChE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {Δ : ℕ}
    {s : Expr O' Γ mirrorTy}
    {p : Expr O' Γ .bool} {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mSafeChE Δ s p) ρ := by
  refine ⟨⟨hsF, hpF⟩, srcFitsW_healedByE hΔ trivial (srcFitsW_pGet trivial trivial) ?_⟩
  intro l hl
  simp only [mTL, Expr.eval, Expr.v0, hs] at hl
  exact hF.tL l hl

theorem srcFitsW_mMk {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
    {st : Expr O' Γ (.prod .unit .unit)} {b win : Expr O' Γ .bool}
    {epoch idx : Expr O' Γ (.prod .nat .nat)} {tL : Expr O' Γ (.opt .nat)}
    {trans : Expr O' Γ (.list recTy)} {chall comp : Expr O' Γ (.list posTy)}
    {maxAcc : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))} {leaks : Expr O' Γ (.list .nat)}
    {corrs : Expr O' Γ (.list (.prod .bool .nat))}
    (h1 : srcFitsW w OpOK st ρ) (h2 : srcFitsW w OpOK b ρ) (h3 : srcFitsW w OpOK win ρ)
    (h4 : srcFitsW w OpOK epoch ρ) (h5 : srcFitsW w OpOK idx ρ) (h6 : srcFitsW w OpOK tL ρ)
    (h7 : srcFitsW w OpOK trans ρ) (h8 : srcFitsW w OpOK chall ρ) (h9 : srcFitsW w OpOK comp ρ)
    (h10 : srcFitsW w OpOK maxAcc ρ) (h11 : srcFitsW w OpOK leaks ρ)
    (h12 : srcFitsW w OpOK corrs ρ) :
    srcFitsW w OpOK (mMk st b win epoch idx tL trans chall comp maxAcc leaks corrs) ρ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

section Reads
variable {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {s : Expr O' Γ mirrorTy} {ρ : Env Γ}
  {st : CryptoGames.SM.Thm1.Mirror Msg C}

theorem mTrans_len (hs : s.eval ρ = mirrorEnc st) :
    ((mTrans s).eval ρ).length = st.trans.length := by
  simp only [mTrans, Expr.eval, hs, mirrorEnc, gsEnc, List.length_map]
theorem mChall_len (hs : s.eval ρ = mirrorEnc st) :
    ((mChall s).eval ρ).length = st.chall.length := by
  simp only [mChall, Expr.eval, hs, mirrorEnc, gsEnc, List.length_map]
theorem mComp_len (hs : s.eval ρ = mirrorEnc st) :
    ((mComp s).eval ρ).length = st.comp.length := by
  simp only [mComp, Expr.eval, hs, mirrorEnc, gsEnc, List.length_map]
theorem mLeaks_len (hs : s.eval ρ = mirrorEnc st) :
    ((mLeaks s).eval ρ).length = st.leaks.length := by
  simp only [mLeaks, Expr.eval, hs, mirrorEnc, gsEnc]
theorem mCorrs_len (hs : s.eval ρ = mirrorEnc st) :
    ((mCorrs s).eval ρ).length = st.corrs.length := by
  simp only [mCorrs, Expr.eval, hs, mirrorEnc, gsEnc, List.length_map]
theorem mEpoch_eval (hs : s.eval ρ = mirrorEnc st) :
    (mEpoch s).eval ρ = (st.epoch .A, st.epoch .B) := by
  simp only [mEpoch, Expr.eval, hs, mirrorEnc, gsEnc]

end Reads

/-- `fst v0` of a `letE (pair s _)` environment reads back `s`. -/
theorem eval_fst_v0 {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {t : Ty (smSig Key St St₂ Msg Coins RCoins C)}
    {ρ : Env Γ} {a : mirrorTy.denote} {b : t.denote} :
    (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy t))).eval (Env.cons (a, b) ρ) = a :=
  rfl

/-- `mLeakE` from a leaks-length fit only. -/
theorem srcFitsW_mLeakE' {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {s : Expr O' Γ mirrorTy}
    {l : Expr O' Γ .nat} {ρ : Env Γ}
    (hL : Fits w (((mLeaks s).eval ρ).length + 1))
    (hsF : srcFitsW w OpOK s ρ) (hlF : srcFitsW w OpOK l ρ) :
    srcFitsW w OpOK (mLeakE s l) ρ :=
  ⟨⟨hsF, hlF⟩, srcFitsW_mMk trivial trivial trivial trivial trivial
    (srcFitsW_maxOptE trivial trivial) trivial trivial trivial trivial
    ⟨srcFitsW_maxOptE trivial trivial, trivial, hL⟩ trivial⟩

theorem srcFitsW_mRecordE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {Δ : ℕ}
    {s : Expr O' Γ mirrorTy} {p isChall : Expr O' Γ .bool} {r : Expr O' Γ recTy} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hrF : srcFitsW w OpOK r ρ)
    (hcF : srcFitsW w OpOK isChall ρ) :
    srcFitsW w OpOK (mRecordE Δ s p r isChall) ρ := by
  refine ⟨⟨hsF, hpF, hrF, hcF⟩, srcFitsW_mMk (srcFitsW_pSet trivial trivial trivial) trivial
    trivial trivial (srcFitsW_pSet trivial trivial trivial) trivial ⟨trivial, trivial, ?_⟩
    (srcFitsW_ite_of trivial ⟨trivial, trivial, ?_⟩ trivial)
    (srcFitsW_ite_of (srcFitsW_mSafeChE (st := st) ?_ hF hΔ trivial trivial) trivial
      ⟨trivial, trivial, ?_⟩) trivial trivial trivial⟩
  · rw [mTrans_len (st := st) (by rw [eval_fst_v0]; exact hs)]; exact hF.trans
  · rw [mChall_len (st := st) (by rw [eval_fst_v0]; exact hs)]; exact hF.chall
  · rw [eval_fst_v0]; exact hs
  · rw [mComp_len (st := st) (by rw [eval_fst_v0]; exact hs)]
    exact fits_mono' (by omega) hF.comp

theorem srcFitsW_mChallContainsE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {K : ℕ}
    {s : Expr O' Γ mirrorTy} {pos : Expr O' Γ posTy} {ρ : Env Γ} (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mChallContainsE K s pos) ρ :=
  ⟨⟨hsF, hposF⟩, hK, trivial, fun _ _ => srcFitsW_posEq trivial trivial⟩

theorem srcFitsW_mDeleteE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {K Δ : ℕ}
    {s : Expr O' Γ mirrorTy} {pos : Expr O' Γ posTy} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mDeleteE K s pos) ρ := by
  have hs0 := (show (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy posTy))).eval
    (Env.cons ((Expr.pair s pos).eval ρ) ρ) = mirrorEnc st from hs)
  refine ⟨⟨hsF, hposF⟩, srcFitsW_mMk trivial trivial trivial trivial trivial trivial
    ⟨hK, trivial, trivial, fun j x _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial)
      ⟨trivial, trivial, ?_⟩ trivial⟩
    ⟨hK, trivial, trivial, fun j x _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial)
      ⟨trivial, trivial, ?_⟩ trivial⟩
    ⟨hK, trivial, trivial, fun j x _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial)
      ⟨trivial, trivial, ?_⟩ trivial⟩ trivial trivial trivial⟩
  · refine fits_foldr_window _ (fun y acc => length_ite_cons_le _ _ _) _ _ j K ?_
    rw [mTrans_len hs0]; simpa [Expr.eval] using hF.trans
  · refine fits_foldr_window _ (fun y acc => length_ite_cons_le _ _ _) _ _ j K ?_
    rw [mChall_len hs0]; simpa [Expr.eval] using hF.chall
  · refine fits_foldr_window _ (fun y acc => length_ite_cons_le _ _ _) _ _ j K ?_
    rw [mComp_len hs0]; refine fits_mono' ?_ hF.comp
    simp only [Expr.eval, List.length_nil]; omega

/-! ### Epoch reads, `mAcceptE`, `mAfterCorrE`, `mEpMgmtE` -/

/-- `pGet m q + 1` fits when both components of `m` do. -/
theorem fits_pGet_succ {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {m : Expr O' Γ (.prod .nat .nat)} {q : Expr O' Γ .bool} {ρ : Env Γ} {a b : ℕ}
    (h : m.eval ρ = (a, b)) (ha : Fits w (a + 1)) (hb : Fits w (b + 1)) :
    Fits w ((pGet m q).eval ρ + 1) := by
  simp only [pGet, Expr.eval, Expr.v0, h]
  split
  · exact hb
  · exact ha

/-- The epoch pair of `v0` over an `ite`-bound mirror is that of either branch, if they agree. -/
theorem mEpoch_v0_ite {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {c : Expr O' Γ .bool} {a b : Expr O' Γ mirrorTy} {ρ : Env Γ} {r : ℕ × ℕ}
    (ha : (mEpoch a).eval ρ = r) (hb : (mEpoch b).eval ρ = r) :
    (mEpoch (Expr.v0 (O := O') (Γ := Γ) (t := mirrorTy))).eval
      (Env.cons ((Expr.ite c a b).eval ρ) ρ) = r := by
  simp only [Expr.eval]
  split
  · exact ha
  · exact hb

/-- Final `mMk` that copies every field of one mirror `x` and conses onto its `corrs`. -/
theorem srcFitsW_mMk_projCons {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {x : Expr O' Γ mirrorTy} {h : Expr O' Γ (.prod .bool .nat)} {ρ : Env Γ}
    (hx : srcFitsW w OpOK x ρ) (hh : srcFitsW w OpOK h ρ)
    (hlen : Fits w (((mCorrs x).eval ρ).length + 1)) :
    srcFitsW w OpOK (mMk (mSt x) (mB x) (mWin x) (mEpoch x) (mIdx x) (mTL x) (mTrans x)
      (mChall x) (mComp x) (mMaxAcc x) (mLeaks x) (.cons h (mCorrs x))) ρ :=
  srcFitsW_mMk hx hx hx hx hx hx hx hx hx hx hx ⟨hh, hx, hlen⟩

theorem mLeaks_mMk_eval {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
    {st : Expr O' Γ (.prod .unit .unit)} {b win : Expr O' Γ .bool}
    {epoch idx : Expr O' Γ (.prod .nat .nat)} {tL : Expr O' Γ (.opt .nat)}
    {trans : Expr O' Γ (.list recTy)} {chall comp : Expr O' Γ (.list posTy)}
    {maxAcc : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))} {leaks : Expr O' Γ (.list .nat)}
    {corrs : Expr O' Γ (.list (.prod .bool .nat))} :
    (mLeaks (mMk st b win epoch idx tL trans chall comp maxAcc leaks corrs)).eval ρ =
      leaks.eval ρ := rfl

theorem mCorrs_mMk_eval {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
    {st : Expr O' Γ (.prod .unit .unit)} {b win : Expr O' Γ .bool}
    {epoch idx : Expr O' Γ (.prod .nat .nat)} {tL : Expr O' Γ (.opt .nat)}
    {trans : Expr O' Γ (.list recTy)} {chall comp : Expr O' Γ (.list posTy)}
    {maxAcc : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))} {leaks : Expr O' Γ (.list .nat)}
    {corrs : Expr O' Γ (.list (.prod .bool .nat))} :
    (mCorrs (mMk st b win epoch idx tL trans chall comp maxAcc leaks corrs)).eval ρ =
      corrs.eval ρ := rfl

theorem mCorrs_mLeakE_eval {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
    {s : Expr O' Γ mirrorTy} {l : Expr O' Γ .nat} :
    (mCorrs (mLeakE s l)).eval ρ = (mCorrs s).eval ρ := rfl

theorem srcFitsW_mAcceptE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {K Δ : ℕ}
    {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool} {pos : Expr O' Γ posTy} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mAcceptE K s p pos) ρ :=
  ⟨⟨srcFitsW_mDeleteE hs hF hK hsF hposF, hpF, hposF⟩,
    srcFitsW_mMk (srcFitsW_pSet trivial trivial trivial) trivial trivial
      (srcFitsW_pSet trivial trivial (srcFitsW_maxN (srcFitsW_pGet trivial trivial) trivial))
      trivial trivial trivial trivial trivial
      (srcFitsW_maxAccSet trivial trivial trivial
        (srcFitsW_maxN (srcFitsW_maxAccGet trivial trivial trivial) trivial))
      trivial trivial⟩

theorem srcFitsW_mAfterCorrE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {K Δ : ℕ}
    {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mAfterCorrE K s p) ρ := by
  have hs0 := (show (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy .bool))).eval
    (Env.cons ((Expr.pair s p).eval ρ) ρ) = mirrorEnc st from hs)
  refine ⟨⟨hsF, hpF⟩, srcFitsW_mMk_projCons
    (srcFitsW_mLeakE' ?_ (srcFitsW_mMk trivial trivial trivial trivial trivial trivial trivial
      trivial ⟨hK, trivial, trivial, fun j x _ => srcFitsW_ite_of (srcFitsW_boolEq trivial trivial)
        ⟨trivial, trivial, ?_⟩ trivial⟩ trivial trivial trivial) (srcFitsW_maxN trivial trivial))
    ⟨trivial, srcFitsW_pGet trivial trivial⟩ ?_⟩
  · rw [mLeaks_mMk_eval, mLeaks_len hs0]; exact hF.leaks
  · refine fits_foldr_window _ (fun y acc => length_ite_cons_le _ _ _) _ _ j K ?_
    rw [mComp_len hs0, mTrans_len hs0]; exact hF.comp
  · rw [mCorrs_mLeakE_eval, mCorrs_mMk_eval, mCorrs_len hs0]; exact hF.corrs

theorem srcFitsW_mEpMgmtE {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {Δ qep : ℕ}
    {s : Expr O' Γ mirrorTy} {p bad : Expr O' Γ .bool} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ) (h2 : Fits w 2)
    (hqep : Fits w qep)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hbF : srcFitsW w OpOK bad ρ) :
    srcFitsW w OpOK (mEpMgmtE Δ qep s p bad) ρ := by
  have h0 : Fits w 0 := fits_mono' (by omega) h2
  have h1 : Fits w 1 := fits_mono' (by omega) h2
  have hs0 := (show (Expr.fst (Expr.v0 (O := O') (Γ := Γ)
    (t := .prod mirrorTy (.prod .bool .bool)))).eval
    (Env.cons ((Expr.pair s (Expr.pair p bad)).eval ρ) ρ) = mirrorEnc st from hs)
  have hE := mEpoch_eval hs0
  refine ⟨⟨hsF, hpF, hbF⟩, srcFitsW_ite_of
    (srcFitsW_sendsInE h2 trivial ⟨srcFitsW_pGet trivial trivial, h1,
      fits_pGet_succ hE (hF.epoch .A) (hF.epoch .B)⟩)
    (srcFitsW_ite_of ⟨hqep, srcFitsW_pGet trivial trivial, h1,
        fits_pGet_succ hE (hF.epoch .A) (hF.epoch .B)⟩ trivial
      ⟨srcFitsW_ite_of ⟨trivial, srcFitsW_mSafeChE hs0 hF hΔ trivial trivial⟩
          (srcFitsW_mLeakE' ?_ trivial ⟨srcFitsW_pGet trivial trivial, h1,
            fits_pGet_succ hE (hF.epoch .A) (hF.epoch .B)⟩) trivial,
        srcFitsW_mMk trivial trivial trivial
          (srcFitsW_pSet trivial trivial ⟨srcFitsW_pGet trivial trivial, h1,
            fits_pGet_succ (mEpoch_v0_ite hE hE) (hF.epoch .A) (hF.epoch .B)⟩)
          (srcFitsW_pSet trivial trivial h0) trivial trivial trivial trivial trivial trivial
          trivial⟩)
    (srcFitsW_ite_of ⟨hqep, srcFitsW_pGet trivial trivial⟩ trivial trivial)⟩
  rw [mLeaks_len hs0]; exact hF.leaks

end MirrorExprs

/-! ### `mInTransitE` (concrete `smOps`, one `eqCt` op per scanned record) -/

section InTransit

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St}
  {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg} {injOK : C → Bool}
  {stOK : Party → St → Bool} {φ : St → Option St₂} {w : ℕ}
  {OpOK : (o : (smOps init send receive eqMsg eqCt blank injOK stOK φ).Op) →
    ((smOps init send receive eqMsg eqCt blank injOK stOK φ).dom o).denote → Prop}

end InTransit

end Computational.Proofs.WordRAM.Session.ChallSimDFExprFits
