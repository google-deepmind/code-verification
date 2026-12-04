/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import pureAux_of_noOps, pureAux_op, and liftReE combinators appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import Engine, DeliverForge, and DeliverForgeShifted types/exprs appear in exported signatures

/-!
# Shared `DeliverForge` pure-expression `exprFitsW` & `SessOK` kit (`OuterDFEnginePureSOK`)

**Not trusted.** Generic, fast-to-elaborate `PureAuxBundle`-parametric `exprFitsW` /
`ExprOps (fun _ => False)` / `GsOK` / `SessOK` kit for **every** `DeliverForge` engine expression
used across `#54` (`B_cka2`/`B_cka3`), `#55` (`B_prng`), `#56` (`B_fs`), `#57` (`B_cka_u`),
`#58` (`B_prng_u`), and `#59` (`B_fs_u`):

* **§1. Generic op-free sugar (`Sugar`)**: `exprFitsW` & `eval` for `orE`, `boolEq`, `leN`,
  `maxN`, `minN`, `isSomeE`, `otherE`, `sendsInE`, `pGet`, `pSet`, `maxAccGet`, `maxAccSet`,
  `posEq`, `healedByE`, `maxOptE`, `receiverOfE`, `ltOptE`, `optNatLit`, `optNatEqE`,
  `validGuessE` (over an **abstract** `{S : Sig} {O : Ops S}`!).
* **§2. `GsOK` invariant** on mapped `cGsTy vpT` tuples + `gs_valFitsW` + `gsOK_init` +
  `EngineWordFit`.
* **§3. Abstract `compilePureAuxExpr` equations & `ExprOps (fun _ => False)` + `exprFitsW` +
  `GsOK` preservation** (over an **abstract** `{S₂ : Sig} {O₂ : Ops S₂}` so kernel unification
  never unfolds `atomicFig8Ops`!).
* **§4. Lifted `0`-work `SessOK` (`authOutE_sessOK`)** and **`qFree`-agnostic `optTEqE`, `hdrEqE`,
  `hdrCtEqE`, `cInTransitE` `SessOK` lemmas**, parametric over caller-supplied `eqT`/`eqE` certs.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaOps ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN ltOptE maxAccGet maxAccSet maxN maxOptE
  minN optNatEqE orE otherE pGet pSet posEq posEpoch posIdx posSender posTy receiverOfE
  sendsInE validGuessE)
open CryptoGames.SM.Engine (Policy authOutE cAcceptE cAfterCorrE cAfterCorrShiftedE cAuthOKE
  cCanonE cChallContainsE cCompContainsE cCompDeleteE cCompInsertE cCompSetE cCorrAllowedE
  cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx
  cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin
  cInTransitE cLeakE cMustBeCorrectE cRecCt cRecMsg cRecPos cRecTy cRecordE cSafeChE
  cSafeInjE cTrivialB1E cTrivialE corrDoomE esAbort esG esH esMk esTy hdrCtEqE hdrEqE
  leakDoomE optNatLit optTEqE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps
  atomicSig)

namespace Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_eqN liftReE_findB liftReE_fst liftReE_ite liftReE_letE liftReE_not
  liftReE_pair liftReE_snd liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Arithmetic & sugar `exprFitsW` / `eval` helpers -/

section Sugar

variable {S : Sig} {O : Ops S} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}

private theorem fits_mono {a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

theorem exprFitsW_orE {Γ} {a b : Expr O Γ .bool} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (orE a b) ρ := by
  dsimp only [orE, exprFitsW]
  refine ⟨ha, ?_⟩
  cases a.eval ρ <;> [exact hb; exact trivial]

theorem exprFitsW_boolEq {Γ} {a b : Expr O Γ .bool} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (boolEq a b) ρ := by
  dsimp only [boolEq, exprFitsW]
  refine ⟨ha, ?_⟩
  cases a.eval ρ <;> exact hb

theorem exprFitsW_leN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ} (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) :
    exprFitsW w enc (leN a b) ρ :=
  ⟨hb, ha⟩

theorem exprFitsW_maxN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (maxN a b) ρ := by
  refine ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, ?_⟩
  split_ifs <;> trivial

theorem exprFitsW_minN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (minN a b) ρ := by
  refine ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, ?_⟩
  split_ifs <;> trivial

theorem exprFitsW_isSomeE {Γ t} {e : Expr O Γ (.opt t)} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) : exprFitsW w enc (isSomeE e) ρ := by
  refine ⟨he, ?_⟩
  cases e.eval ρ <;> trivial

theorem exprFitsW_otherE {Γ} {p : Expr O Γ .bool} {ρ : Env Γ}
    (hp : exprFitsW w enc p ρ) : exprFitsW w enc (otherE p) ρ := hp

theorem exprFitsW_sendsInE {Γ} {p : Expr O Γ .bool} {t : Expr O Γ .nat} {ρ : Env Γ}
    (h2 : Fits w 2) (hp : exprFitsW w enc p ρ) (ht : exprFitsW w enc t ρ) : exprFitsW w enc (sendsInE p t) ρ := by
  have h0 : Fits w 0 := fits_mono (by omega) h2
  have h1 : Fits w 1 := fits_mono (by omega) h2
  refine ⟨⟨hp, ht⟩, trivial, ?_⟩
  split_ifs
  · exact ⟨⟨h2, trivial⟩, h0⟩
  · exact ⟨⟨h2, trivial⟩, h1⟩

theorem exprFitsW_pGet {Γ t} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool} {ρ : Env Γ}
    (hm : exprFitsW w enc m ρ) (hp : exprFitsW w enc p ρ) : exprFitsW w enc (pGet m p) ρ := by
  refine ⟨⟨hm, hp⟩, trivial, ?_⟩
  split_ifs <;> trivial

theorem exprFitsW_pSet {Γ t} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool} {v : Expr O Γ t}
    {ρ : Env Γ} (hm : exprFitsW w enc m ρ) (hp : exprFitsW w enc p ρ) (hv : exprFitsW w enc v ρ) :
    exprFitsW w enc (pSet m p v) ρ := by
  refine ⟨⟨hm, hp, hv⟩, trivial, ?_⟩
  split_ifs <;> exact ⟨trivial, trivial⟩

theorem exprFitsW_maxAccGet {Γ} {ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O Γ .bool} {ep : Expr O Γ .nat} {ρ : Env Γ}
    (hma : exprFitsW w enc ma ρ) (hp : exprFitsW w enc p ρ) (hep : exprFitsW w enc ep ρ) :
    exprFitsW w enc (maxAccGet ma p ep) ρ :=
  ⟨exprFitsW_pGet hma hp, hep⟩

theorem exprFitsW_maxAccSet {Γ} {ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O Γ .bool} {ep val : Expr O Γ .nat} {ρ : Env Γ}
    (hma : exprFitsW w enc ma ρ) (hp : exprFitsW w enc p ρ) (hep : exprFitsW w enc ep ρ)
    (hval : exprFitsW w enc val ρ) : exprFitsW w enc (maxAccSet ma p ep val) ρ :=
  ⟨⟨hma, hp, hep, hval⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial, trivial⟩⟩

theorem exprFitsW_posEq {Γ} {p₁ p₂ : Expr O Γ posTy} {ρ : Env Γ}
    (h₁ : exprFitsW w enc p₁ ρ) (h₂ : exprFitsW w enc p₂ ρ) : exprFitsW w enc (posEq p₁ p₂) ρ :=
  ⟨⟨h₁, h₂⟩, exprFitsW_boolEq trivial trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem exprFitsW_receiverOfE {Γ} {t : Expr O Γ .nat} {ρ : Env Γ} (h2 : Fits w 2) (ht : exprFitsW w enc t ρ) :
    exprFitsW w enc (receiverOfE t) ρ :=
  ⟨⟨h2, ht⟩, fits_mono (by omega) h2⟩

theorem exprFitsW_optNatLit {Γ} {o : Option ℕ} {ρ : Env Γ} (ho : ∀ x, o = some x → Fits w x) :
    exprFitsW w enc (optNatLit (O' := O) o) ρ := by
  cases o with
  | none => trivial
  | some x => exact ho x rfl

theorem exprFitsW_optNatEqE {Γ} {a b : Expr O Γ (.opt .nat)} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (optNatEqE a b) ρ := by
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases a.eval ρ with
  | none =>
      refine ⟨trivial, ?_⟩
      cases b.eval ρ <;> exact trivial
  | some _ =>
      refine ⟨trivial, ?_⟩
      simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]
      cases b.eval ρ <;> [exact trivial; exact ⟨trivial, trivial⟩]

theorem exprFitsW_ltOptE {Γ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat} {ρ : Env Γ}
    (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ) : exprFitsW w enc (ltOptE tL t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ <;> [exact trivial; exact ⟨trivial, trivial⟩]

theorem exprFitsW_maxOptE {Γ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat} {ρ : Env Γ}
    (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ) : exprFitsW w enc (maxOptE tL t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ with
  | none => exact trivial
  | some _ => exact exprFitsW_maxN trivial trivial

theorem exprFitsW_healedByE {Γ} {tL : Expr O Γ (.opt .nat)} {Δ : ℕ} {t : Expr O Γ .nat}
    {ρ : Env Γ} (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ)
    (hfit : ∀ x, tL.eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) : exprFitsW w enc (healedByE tL Δ t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : tL.eval ρ with
  | none => exact trivial
  | some x =>
      have ⟨hΔ, hsum⟩ := hfit x h
      exact ⟨trivial, trivial, hΔ, hsum⟩

theorem exprFitsW_validGuessE {Γ} {Δ : ℕ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat}
    {ρ : Env Γ} (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ)
    (hfit : ∀ x, tL.eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) : exprFitsW w enc (validGuessE Δ tL t) ρ :=
  exprFitsW_healedByE hL ht hfit

theorem foldr_filter_length_le {α : Type} (p : α → List α → Bool) :
    ∀ (xs : List α), (xs.foldr (fun x acc => if p x acc then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: tl => by
      dsimp only [List.foldr]
      split_ifs <;> simp only [List.length_cons]
      · exact Nat.succ_le_succ (foldr_filter_length_le p tl)
      · exact Nat.le_succ_of_le (foldr_filter_length_le p tl)

theorem foldr_filter_mem {α : Type} (p : α → List α → Bool) : ∀ (xs : List α) {y : α},
      y ∈ xs.foldr (fun x acc => if p x acc then x :: acc else acc) [] → y ∈ xs
  | [], _, hy => hy
  | x :: tl, y, hy => by
      dsimp only [List.foldr] at hy
      split_ifs at hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (foldr_filter_mem p tl hy')
      · exact List.mem_cons_of_mem x (foldr_filter_mem p tl hy)

@[simp] theorem eval_orE {Γ} (a b : Expr O Γ .bool) (ρ : Env Γ) :
    (orE a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  dsimp only [orE, Expr.eval]; cases a.eval ρ <;> rfl

@[simp] theorem eval_maxN {Γ} (a b : Expr O Γ .nat) (ρ : Env Γ) :
    (maxN a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  change (if !decide (b.eval ρ < a.eval ρ) then b.eval ρ else a.eval ρ) = max (a.eval ρ) (b.eval ρ)
  by_cases h : (a.eval ρ : ℕ) ≤ b.eval ρ
  · have hn : ¬((b.eval ρ : ℕ) < a.eval ρ) := Nat.not_lt.2 h
    simp only [decide_eq_false hn, Bool.not_false, ↓reduceIte, Nat.max_eq_right h]
  · have hlt : (b.eval ρ : ℕ) < a.eval ρ := Nat.lt_of_not_ge h
    simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.max_eq_left (Nat.le_of_lt hlt)]

@[simp] theorem eval_pGet {Γ t} (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool) (ρ : Env Γ) :
    (pGet m p).eval ρ = if p.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

@[simp] theorem eval_pSet {Γ t} (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool)
    (v : Expr O Γ t) (ρ : Env Γ) : (pSet m p v).eval ρ =
      if p.eval ρ then ((m.eval ρ).1, v.eval ρ) else (v.eval ρ, (m.eval ρ).2) := rfl

@[simp] theorem eval_maxOptE {Γ} (tL : Expr O Γ (.opt .nat)) (t : Expr O Γ .nat) (ρ : Env Γ) :
    (maxOptE tL t).eval ρ =
      match tL.eval ρ with | none => t.eval ρ | some x => max x (t.eval ρ) := by
  dsimp only [maxOptE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ with
  | none => rfl
  | some x => exact eval_maxN .v0 (.snd .v1) _

@[simp] theorem eval_maxAccGet {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep : Expr O Γ .nat) (ρ : Env Γ) : (maxAccGet ma p ep).eval ρ =
      (if p.eval ρ then (ma.eval ρ).2 else (ma.eval ρ).1) (ep.eval ρ) := rfl

theorem eval_maxAccSet_fst {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep val : Expr O Γ .nat) (ρ : Env Γ) (t : ℕ) : ((maxAccSet ma p ep val).eval ρ).1 t =
      if !p.eval ρ ∧ t = ep.eval ρ then val.eval ρ else (ma.eval ρ).1 t := by
  dsimp only [maxAccSet, pSet, pGet, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases Bool.eq_false_or_eq_true (p.eval ρ) with hp | hp
  · simp [hp]
  · simp [hp]

theorem eval_maxAccSet_snd {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep val : Expr O Γ .nat) (ρ : Env Γ) (t : ℕ) : ((maxAccSet ma p ep val).eval ρ).2 t =
      if p.eval ρ ∧ t = ep.eval ρ then val.eval ρ else (ma.eval ρ).2 t := by
  dsimp only [maxAccSet, pSet, pGet, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases Bool.eq_false_or_eq_true (p.eval ρ) with hp | hp
  · simp [hp]
  · simp [hp]

end Sugar

/-! ## §2. `GsOK` invariant on mapped `cGsTy vpT` tuples -/

section EngineState

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

/-- Mapped `cGsTy` representation bounds: parametric in `fSort`, `VpOK`, `RecOK`,
the epoch/idx/maxAcc nat caps, and the list length cap `used`. -/
structure GsOK {S₂ : Sig} (fSort : CKASort → Ty S₂)
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} (epCap idxCap maxAccCap used : ℕ)
    (VpOK : (mapTy fSort vpT).denote → Prop)
    (RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop)
    (s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote) : Prop where
  vpA : VpOK s.1.1
  vpB : VpOK s.1.2
  epA : s.2.2.2.1.1 ≤ epCap
  epB : s.2.2.2.1.2 ≤ epCap
  idxA : s.2.2.2.2.1.1 ≤ idxCap
  idxB : s.2.2.2.2.1.2 ≤ idxCap
  tL_le : ∀ x, s.2.2.2.2.2.1 = some x → x ≤ epCap
  trans_len : s.2.2.2.2.2.2.1.length ≤ used
  trans_pos : ∀ r ∈ s.2.2.2.2.2.2.1, r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap
  trans_rec : ∀ r ∈ s.2.2.2.2.2.2.1, RecOK r
  chall_len : s.2.2.2.2.2.2.2.1.length ≤ used
  chall_pos : ∀ pos ∈ s.2.2.2.2.2.2.2.1, pos.2.1 ≤ epCap ∧ pos.2.2 ≤ maxAccCap
  maxAccA : ∀ t, s.2.2.2.2.2.2.2.2.2.1.1 t ≤ maxAccCap
  maxAccB : ∀ t, s.2.2.2.2.2.2.2.2.2.1.2 t ≤ maxAccCap
  leaks_len : s.2.2.2.2.2.2.2.2.2.2.1.length ≤ used
  leaks_le : ∀ lk ∈ s.2.2.2.2.2.2.2.2.2.2.1, lk ≤ epCap
  corrs_len : s.2.2.2.2.2.2.2.2.2.2.2.length ≤ used
  corrs_le : ∀ pe ∈ s.2.2.2.2.2.2.2.2.2.2.2, pe.2 ≤ epCap

theorem GsOK.mono {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {epCap idxCap maxAccCap used epCap' idxCap' maxAccCap' used' : ℕ}
    {VpOK VpOK' : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (hep : epCap ≤ epCap') (hidx : idxCap ≤ idxCap') (hma : maxAccCap ≤ maxAccCap')
    (hu : used ≤ used') (hvp : ∀ v, VpOK v → VpOK' v) :
    GsOK fSort epCap' idxCap' maxAccCap' used' VpOK' RecOK s where
  vpA := hvp _ hs.vpA
  vpB := hvp _ hs.vpB
  epA := hs.epA.trans hep
  epB := hs.epB.trans hep
  idxA := hs.idxA.trans hidx
  idxB := hs.idxB.trans hidx
  tL_le x hx := (hs.tL_le x hx).trans hep
  trans_len := hs.trans_len.trans hu
  trans_pos r hr := ⟨(hs.trans_pos r hr).1.trans hep, (hs.trans_pos r hr).2.trans hma⟩
  trans_rec := hs.trans_rec
  chall_len := hs.chall_len.trans hu
  chall_pos p hp := ⟨(hs.chall_pos p hp).1.trans hep, (hs.chall_pos p hp).2.trans hma⟩
  maxAccA t := (hs.maxAccA t).trans hma
  maxAccB t := (hs.maxAccB t).trans hma
  leaks_len := hs.leaks_len.trans hu
  leaks_le lk hlk := (hs.leaks_le lk hlk).trans hep
  corrs_len := hs.corrs_len.trans hu
  corrs_le pe hpe := (hs.corrs_le pe hpe).trans hep

theorem GsOK.epP {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) :
    (if p then s.2.2.2.1.2 else s.2.2.2.1.1) ≤ epCap := by
  cases p; exact hs.epA; exact hs.epB

theorem GsOK.idxP {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) :
    (if p then s.2.2.2.2.1.2 else s.2.2.2.2.1.1) ≤ idxCap := by
  cases p; exact hs.idxA; exact hs.idxB

theorem GsOK.vpP {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) : VpOK (if p then s.1.2 else s.1.1) := by
  cases p; exact hs.vpA; exact hs.vpB

theorem GsOK.setWin {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (win' : Bool) :
    GsOK fSort epCap idxCap maxAccCap used VpOK RecOK (s.1, s.2.1, win', s.2.2.2) where
  vpA := hs.vpA
  vpB := hs.vpB
  epA := hs.epA
  epB := hs.epB
  idxA := hs.idxA
  idxB := hs.idxB
  tL_le := hs.tL_le
  trans_len := hs.trans_len
  trans_pos := hs.trans_pos
  trans_rec := hs.trans_rec
  chall_len := hs.chall_len
  chall_pos := hs.chall_pos
  maxAccA := hs.maxAccA
  maxAccB := hs.maxAccB
  leaks_len := hs.leaks_len
  leaks_le := hs.leaks_le
  corrs_len := hs.corrs_len
  corrs_le := hs.corrs_le

theorem GsOK.setStP {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (p : Bool) (vp' : (mapTy fSort vpT).denote) (hvp' : VpOK vp') :
    GsOK fSort epCap idxCap maxAccCap used VpOK RecOK
      (if p then (s.1.1, vp') else (vp', s.1.2), s.2) := by
  cases p
  · exact
      { vpA := hvp', vpB := hs.vpB, epA := hs.epA, epB := hs.epB,
        idxA := hs.idxA, idxB := hs.idxB, tL_le := hs.tL_le,
        trans_len := hs.trans_len, trans_pos := hs.trans_pos, trans_rec := hs.trans_rec,
        chall_len := hs.chall_len, chall_pos := hs.chall_pos,
        maxAccA := hs.maxAccA, maxAccB := hs.maxAccB,
        leaks_len := hs.leaks_len, leaks_le := hs.leaks_le,
        corrs_len := hs.corrs_len, corrs_le := hs.corrs_le }
  · exact
      { vpA := hs.vpA, vpB := hvp', epA := hs.epA, epB := hs.epB,
        idxA := hs.idxA, idxB := hs.idxB, tL_le := hs.tL_le,
        trans_len := hs.trans_len, trans_pos := hs.trans_pos, trans_rec := hs.trans_rec,
        chall_len := hs.chall_len, chall_pos := hs.chall_pos,
        maxAccA := hs.maxAccA, maxAccB := hs.maxAccB,
        leaks_len := hs.leaks_len, leaks_le := hs.leaks_le,
        corrs_len := hs.corrs_len, corrs_le := hs.corrs_le }

/-- Initial state `cGsInitE vA vB b` satisfies `GsOK` at `used = 0`. -/
theorem gsOK_init {S₂ : Sig} {fSort : CKASort → Ty S₂}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (vA vB : (mapTy fSort vpT).denote) (b : Bool) (hA : VpOK vA) (hB : VpOK vB) :
    GsOK fSort epCap idxCap maxAccCap 0 VpOK RecOK
      ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
        (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) where
  vpA := hA
  vpB := hB
  epA := Nat.zero_le _
  epB := Nat.zero_le _
  idxA := Nat.zero_le _
  idxB := Nat.zero_le _
  tL_le _ h := nomatch h
  trans_len := le_rfl
  trans_pos _ h := nomatch h
  trans_rec _ h := nomatch h
  chall_len := le_rfl
  chall_pos _ h := nomatch h
  maxAccA _ := Nat.zero_le _
  maxAccB _ := Nat.zero_le _
  leaks_len := le_rfl
  leaks_le _ h := nomatch h
  corrs_len := le_rfl
  corrs_le _ h := nomatch h

/-- `ValFitsW` derivation for mapped `cGsTy` from `GsOK`. -/
theorem gs_valFitsW {S₂ : Sig} {fSort : CKASort → Ty S₂} {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy fSort vpT).denote → Prop}
    {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety) vpT)).denote}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (hEp : Fits w epCap) (hIdx : Fits w idxCap) (hMa : Fits w maxAccCap) (hU : Fits w used)
    (hVpF : ∀ v, VpOK v → ValFitsW w enc (mapTy fSort vpT) v) (hRecF : ∀ r, RecOK r → ValFitsW w enc
      (mapTy fSort (.prod (.base CKASort.msg) (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))) r.2) :
    ValFitsW w enc (mapTy fSort (cGsTy vpT)) s := by
  refine ⟨⟨hVpF _ hs.vpA, hVpF _ hs.vpB⟩, trivial, trivial, ⟨fits_mono hs.epA hEp, fits_mono hs.epB hEp⟩,
    ⟨fits_mono hs.idxA hIdx, fits_mono hs.idxB hIdx⟩, ?_,
    ⟨fits_mono hs.trans_len hU, fun r hr =>
      ⟨⟨trivial, fits_mono (hs.trans_pos r hr).1 hEp, fits_mono (hs.trans_pos r hr).2 hMa⟩,
        hRecF r (hs.trans_rec r hr)⟩⟩,
    ⟨fits_mono hs.chall_len hU, fun p hp =>
      ⟨trivial, fits_mono (hs.chall_pos p hp).1 hEp, fits_mono (hs.chall_pos p hp).2 hMa⟩⟩,
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
    ⟨fun t _ => fits_mono (hs.maxAccA t) hMa, fun t _ => fits_mono (hs.maxAccB t) hMa⟩,
    ⟨fits_mono hs.leaks_len hU, fun lk hlk => fits_mono (hs.leaks_le lk hlk) hEp⟩,
    ⟨fits_mono hs.corrs_len hU, fun pe hpe => ⟨trivial, fits_mono (hs.corrs_le pe hpe) hEp⟩⟩⟩
  cases ht : s.2.2.2.2.2.1 with
  | none => trivial
  | some x => exact fits_mono (hs.tL_le x ht) hEp

/-- Combined `Nat` arithmetic word-fit bundle for the `DeliverForge` engine expressions. -/
structure EngineWordFit (w L Δ qep maxSkip l tStar epCap idxCap maxAccCap usedCap : ℕ) : Prop where
  fit2 : Fits w 2
  fitL1 : Fits w (L + 1)
  fitEpDelta : Fits w (epCap + Δ + 2)
  fitQep1 : Fits w (qep + 2)
  fitMaxAccSkip : Fits w (maxAccCap + maxSkip + 2)
  fitIdx1 : Fits w (idxCap + 2)
  fitUsed1 : Fits w (usedCap + 2)
  fitLShift : Fits w (l + 2)
  fitTStar : Fits w (tStar + Δ + 2)

end EngineState

/-! ## §3. Abstract `O₂`-polymorphic `ExprOps` / `exprFitsW` / `GsOK` preservation -/

section PureEngine

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

private theorem exprOps_false_optNatLit {O₁ : Ops SrcS} {Γ : List (Ty SrcS)} (o : Option ℕ) :
    ExprOps (fun _ => False) (optNatLit (O' := O₁) (Γ' := Γ) o) := by
  cases o <;> trivial

theorem exprOps_false_cAuthOKE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L Δ : ℕ)
    {tL : Expr O₁ Γ (.opt .nat)} {tStar : Expr O₁ Γ .nat} {s : Expr O₁ Γ (cGsTy vpT)}
    (hL : ExprOps (fun _ => False) tL) (ht : ExprOps (fun _ => False) tStar) (hs : ExprOps (fun _ => False) s) :
    ExprOps (fun _ => False) (cAuthOKE L Δ tL tStar s) := by
  simp [cAuthOKE, cCanonE, validGuessE, healedByE, optNatEqE, ltOptE, boolEq,
    receiverOfE, maxN, leN, cGsLeaks, cGsCorrs, ExprOps, Expr.v0, Expr.v1, Expr.v2, hL, ht, hs]

theorem exprOps_false_authOutE {O₁ : Ops SrcS} {vpT hsT : Ty SrcS} {Γ} (L Δ : ℕ)
    (π : Policy) {es : Expr O₁ Γ (esTy vpT hsT)} (hes : ExprOps (fun _ => False) es) :
    ExprOps (fun _ => False) (authOutE L Δ π es) :=
  ⟨hes, ⟨trivial, trivial⟩, exprOps_false_cAuthOKE L Δ (exprOps_false_optNatLit π.tL) trivial trivial⟩

theorem exprOps_false_cCompContainsE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cCompContainsE L s pos) := by
  simp [cCompContainsE, pGet, cGsComp, posSender, posEpoch, posIdx, ExprOps, Expr.v0, hs, hp]

theorem exprOps_false_cDeleteE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cDeleteE L s pos) := by
  simp [cDeleteE, cCompDeleteE, cCompSetE, pSet, pGet, posEq, boolEq,
    posSender, posEpoch, posIdx, cRecPos, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
    cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, Expr.v2, hs, hp]

theorem exprOps_false_cAcceptE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool} {st' : Expr O₁ Γ vpT} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p)
    (hst : ExprOps (fun _ => False) st') (hpos : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cAcceptE L s p st' pos) := by
  have hd := exprOps_false_cDeleteE L hs hpos
  simp [cAcceptE, pSet, pGet, maxN, leN, maxAccSet, maxAccGet, posEpoch, posIdx,
    cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs, ExprOps, Expr.v0, hd, hp, hst, hpos]

theorem exprOps_false_cEpMgmtE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (Δ qep : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p bad : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) (hb : ExprOps (fun _ => False) bad) :
    ExprOps (fun _ => False) (cEpMgmtE Δ qep s p bad) := by
  simp [cEpMgmtE, sendsInE, cSafeChE, healedByE, leN, cLeakE, maxOptE, maxN,
    pSet, pGet, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, hs, hp, hb]

theorem exprOps_false_cRecordE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L Δ : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool} {st' : Expr O₁ Γ vpT}
    {r : Expr O₁ Γ cRecTy} {isCh : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p)
    (hst : ExprOps (fun _ => False) st') (hr : ExprOps (fun _ => False) r) (hc : ExprOps (fun _ => False) isCh) :
    ExprOps (fun _ => False) (cRecordE L Δ s p st' r isCh) := by
  simp [cRecordE, cSafeChE, healedByE, leN, cCompInsertE, cCompSetE, pSet, pGet,
    cRecPos, posSender, posEpoch, posIdx,
    cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, hs, hp, hst, hr, hc]

theorem exprOps_false_cChallContainsE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cChallContainsE L s pos) := by
  simp [cChallContainsE, cGsChall, posEq, boolEq, posSender, posEpoch, posIdx, ExprOps, Expr.v0, Expr.v1, hs, hp]

theorem exprOps_false_cMustBeCorrectE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L maxSkip : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool} {r : Expr O₁ Γ cRecTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) (hr : ExprOps (fun _ => False) r) :
    ExprOps (fun _ => False) (cMustBeCorrectE L maxSkip s p r) := by
  simp [cMustBeCorrectE, cCompContainsE, cGsComp, cGsMaxAcc, cRecPos, maxAccGet, pGet,
    posSender, posEpoch, posIdx, leN, ExprOps, Expr.v0, hs, hp, hr]

theorem exprOps_false_cTrivialE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L Δ : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cTrivialE L Δ s pos) := by
  simp [cTrivialE, orE, cCompContainsE, cGsComp, cGsTrans, cGsTL, cRecPos,
    healedByE, leN, pGet, posEq, boolEq, posSender, posEpoch, posIdx,
    ExprOps, Expr.v0, Expr.v1, hs, hp]

theorem exprOps_false_cTrivialB1E {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L tStar : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cTrivialB1E L tStar s pos) := by
  have ht := exprOps_false_cTrivialE L 2 hs hp
  simp [cTrivialB1E, orE, cGsEpoch, leN, posEpoch, ExprOps, hs, hp, ht]

theorem exprOps_false_cCorrAllowedPaperE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cCorrAllowedPaperE L s p) := by
  simp [cCorrAllowedPaperE, cGsChall, boolEq, otherE, posSender, ExprOps, Expr.v0, Expr.v1, hs, hp]

theorem exprOps_false_cAfterCorrShiftedE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L l : ℕ)
    {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cAfterCorrShiftedE L l s p) := by
  simp [cAfterCorrShiftedE, cCompInsertE, cCompSetE, cLeakE, maxOptE, maxN, leN,
    boolEq, otherE, pSet, pGet, cRecPos, posSender, posEpoch, posIdx,
    cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, Expr.v2, hs, hp]

theorem exprOps_false_leakDoomE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (L : ℕ) (π : Policy)
    {g g' : Expr O₁ Γ (cGsTy vpT)} (hg : ExprOps (fun _ => False) g) (hg' : ExprOps (fun _ => False) g') :
    ExprOps (fun _ => False) (leakDoomE L π g g') := by
  cases h : π.tL <;>
    simp [leakDoomE, optNatLit, h, orE, ltOptE, leN, pGet, cGsLeaks, cGsEpoch, ExprOps, Expr.v0, Expr.v1, hg, hg']

theorem exprOps_false_corrDoomE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ} (π : Policy)
    {g : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hg : ExprOps (fun _ => False) g) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (corrDoomE π g p) := by
  cases ha : π.auth <;> cases ht : π.tL <;>
    simp [corrDoomE, ha, optNatLit, ht, boolEq, ltOptE, leN, maxN, pGet, cGsEpoch,
      ExprOps, Expr.v0, Expr.v1, hg, hp]

end PureEngine

section AbstractCompile

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {O₂ : Ops S₂} {ι : Type} {Tspec : OracleSpec ι}
  {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) Tspec}
  {I₂ : Iface S₂ Tspec} {auxT : Ty S₂}
  {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

theorem exprFitsW_cCanonE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L)
    (tStar : Expr O₁ Γ .nat) (s : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxT Γ))
    (ht : exprFitsW w enc (compilePureAuxExpr M tStar) ρ) (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cCanonE L tStar s)) ρ := by
  refine ⟨⟨ht, hs⟩, hL, trivial, trivial, fun j _ _ => ?_⟩
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  split_ifs
  · refine ⟨trivial, ?_⟩
    cases _ : (compilePureAuxExpr M (Expr.v1 : Expr O₁ (.nat :: .opt .nat :: .prod .nat (cGsTy vpT) :: Γ) (.opt .nat))).eval _ with
    | none => exact trivial
    | some _ => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by split_ifs <;> trivial⟩
  · exact trivial

theorem exprFitsW_cAuthOKE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L Δ : ℕ) (h2 : Fits w 2) (hL : Fits w L)
    (tL : Expr O₁ Γ (.opt .nat)) (tStar : Expr O₁ Γ .nat) (s : Expr O₁ Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hLt : exprFitsW w enc (compilePureAuxExpr M tL) ρ)
    (ht : exprFitsW w enc (compilePureAuxExpr M tStar) ρ) (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ)
    (hsum : ∀ x, (compilePureAuxExpr M tL).eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) :
    exprFitsW w enc (compilePureAuxExpr M (cAuthOKE L Δ tL tStar s)) ρ := by
  dsimp only [cAuthOKE, compilePureAuxExpr, cGsLeaks, cGsCorrs, exprFitsW]
  refine ⟨⟨hLt, ht, hs⟩, ⟨⟨⟨exprFitsW_validGuessE trivial trivial hsum,
    exprFitsW_optNatEqE (exprFitsW_cCanonE M L hL (.fst (.snd .v0)) (.snd (.snd .v0)) _
      trivial trivial) trivial⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE trivial trivial, trivial, trivial⟩⟩⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial (exprFitsW_receiverOfE h2 trivial),
      exprFitsW_ltOptE trivial trivial⟩⟩⟩⟩

theorem exprFitsW_leakDoomE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (π : Policy)
    (g g' : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hL : Fits w L) (htStar : Fits w π.tStar) (htL : ∀ x, π.tL = some x → Fits w x)
    (hg : exprFitsW w enc (compilePureAuxExpr M g) ρ) (hg' : exprFitsW w enc (compilePureAuxExpr M g') ρ) :
    exprFitsW w enc (compilePureAuxExpr M (leakDoomE L π g g')) ρ := by
  refine ⟨⟨hg, hg'⟩, exprFitsW_orE ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE
      (by cases h : π.tL with | none => exact trivial | some v => exact htL v h)
      trivial, trivial, htStar⟩⟩
    ⟨⟨hL, trivial, fun _ _ => exprFitsW_leN htStar trivial⟩, exprFitsW_pGet trivial trivial, htStar⟩⟩

theorem exprFitsW_corrDoomE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (π : Policy)
    (g : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (htStar : Fits w π.tStar) (htL : ∀ x, π.tL = some x → Fits w x)
    (hg : exprFitsW w enc (compilePureAuxExpr M g) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M p) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (corrDoomE π g p)) ρ := by
  dsimp only [corrDoomE]
  cases h : π.auth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hg, hp⟩, exprFitsW_boolEq trivial trivial, ⟨⟨exprFitsW_pGet trivial trivial, htStar⟩,
        exprFitsW_leN htStar (exprFitsW_maxN trivial trivial)⟩⟩
  · simp only [↓reduceIte]
    exact ⟨⟨hg, hp⟩, exprFitsW_boolEq trivial trivial, exprFitsW_ltOptE
        (by cases hl : π.tL with | none => exact trivial | some v => exact htL v hl)
        (exprFitsW_pGet trivial trivial)⟩

theorem exprFitsW_cCompSetE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty SrcS)}
    (m : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (pos : Expr O₁ Γ posTy) (val : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hm : exprFitsW w enc (compilePureAuxExpr M m) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M pos) ρ)
    (hv : exprFitsW w enc (compilePureAuxExpr M val) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cCompSetE m pos val)) ρ :=
  ⟨⟨hm, hp, hv⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial,
        ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩

theorem exprFitsW_cCompContainsE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ)
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cCompContainsE L s pos)) ρ :=
  ⟨⟨hs, hp⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩

theorem exprFitsW_cChallContainsE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L)
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cChallContainsE L s pos)) ρ :=
  ⟨⟨hs, hp⟩, hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩

theorem exprFitsW_cCorrAllowedPaperE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L)
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M p) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cCorrAllowedPaperE L s p)) ρ :=
  ⟨⟨hs, hp⟩, hL, trivial, fun _ _ => exprFitsW_boolEq trivial trivial⟩

theorem exprFitsW_cMustBeCorrectE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L maxSkip : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (r : Expr O₁ Γ cRecTy)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ)
    (hrF : exprFitsW w enc (compilePureAuxExpr M r) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cMustBeCorrectE L maxSkip s p r)) ρ := by
  have hms : Fits w maxSkip := fits_mono (by omega) hSkipFit
  have h1 : Fits w 1 := fits_mono (by omega) hSkipFit
  have hma_le : (if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.2
        else ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
        ((compilePureAuxExpr M r).eval ρ).1.2.1 ≤ maxAccCap := by
    cases (compilePureAuxExpr M p).eval ρ
    · exact hs.maxAccA _
    · exact hs.maxAccB _
  exact ⟨⟨hsF, hpF, hrF⟩, ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩,
    exprFitsW_leN trivial
      ⟨⟨exprFitsW_maxAccGet trivial trivial trivial, hms,
          fits_mono (by
            change (if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.2
              else ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
              ((compilePureAuxExpr M r).eval ρ).1.2.1 + maxSkip ≤ maxAccCap + maxSkip + 1
            exact Nat.le_succ_of_le (Nat.add_le_add_right hma_le maxSkip)) hSkipFit⟩,
        h1, fits_mono (by
          change (if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.2
            else ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
            ((compilePureAuxExpr M r).eval ρ).1.2.1 + maxSkip + 1 ≤ maxAccCap + maxSkip + 1
          exact Nat.succ_le_succ (Nat.add_le_add_right hma_le maxSkip)) hSkipFit⟩⟩

theorem exprFitsW_cTrivialE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L Δ : ℕ) (hL : Fits w L) (hEpD : Fits w (epCap + Δ))
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cTrivialE L Δ s pos)) ρ :=
  ⟨⟨hsF, hpF⟩, exprFitsW_orE ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩
    ⟨⟨hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩,
      exprFitsW_healedByE trivial trivial fun x hx =>
        ⟨fits_mono (by omega) hEpD, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpD⟩⟩⟩

theorem exprFitsW_cTrivialB1E (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L tStar : ℕ) (hL : Fits w L) (hEp2 : Fits w (epCap + 2)) (htStar : Fits w tStar)
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cTrivialB1E L tStar s pos)) ρ :=
  exprFitsW_orE (exprFitsW_cTrivialE M L 2 hL hEp2 s pos ρ hs hsF hpF)
    ⟨⟨hpF, htStar⟩, ⟨hpF, exprFitsW_leN hsF hsF, by split_ifs <;> exact hsF⟩⟩

theorem exprFitsW_cLeakE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (s : Expr O₁ Γ (cGsTy vpT)) (l : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hl : exprFitsW w enc (compilePureAuxExpr M l) ρ)
    (hlen : Fits w (((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.2.2.2.1.length + 1)) :
    exprFitsW w enc (compilePureAuxExpr M (cLeakE s l)) ρ :=
  ⟨⟨hs, hl⟩, trivial, trivial, trivial, trivial, trivial, exprFitsW_maxOptE trivial trivial,
    trivial, trivial, trivial, trivial, ⟨exprFitsW_maxOptE trivial trivial, trivial, hlen⟩, trivial⟩

set_option maxHeartbeats 1000000 in
theorem gsOK_cLeakE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (s : Expr O₁ Γ (cGsTy vpT)) (l : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hl : (compilePureAuxExpr M l).eval ρ ≤ epCap) : GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((compilePureAuxExpr M (cLeakE s l)).eval ρ) := by
  have hm : (maxOptE (O' := O₂) (.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))
      (.snd (.var .zero))).eval
      (Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .nat))
        ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M l).eval ρ) ρ) ≤ epCap := by
    rw [eval_maxOptE]
    have hlt : (Expr.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))) :
        Expr O₂ (mapTy M.fSort (.prod (cGsTy vpT) .nat) :: mapCtx M.fSort auxT Γ) (.opt .nat)).eval
        (Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .nat))
          ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M l).eval ρ) ρ) =
        ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.1 := rfl
    have hlv : (Expr.snd (.var .zero) :
        Expr O₂ (mapTy M.fSort (.prod (cGsTy vpT) .nat) :: mapCtx M.fSort auxT Γ) .nat).eval
        (Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .nat))
          ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M l).eval ρ) ρ) =
        (compilePureAuxExpr M l).eval ρ := rfl
    simp only [hlt, hlv]
    cases ht : ((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.1 with
    | none => exact hl
    | some x => exact max_le (hs.tL_le x ht) hl
  exact
    { vpA := hs.vpA, vpB := hs.vpB, epA := hs.epA, epB := hs.epB,
      idxA := hs.idxA, idxB := hs.idxB,
      tL_le := fun x hx => by
        change some _ = some x at hx
        injection hx with h; subst h; exact hm
      trans_len := Nat.le_succ_of_le hs.trans_len,
      trans_pos := hs.trans_pos, trans_rec := hs.trans_rec,
      chall_len := Nat.le_succ_of_le hs.chall_len, chall_pos := hs.chall_pos,
      maxAccA := hs.maxAccA, maxAccB := hs.maxAccB,
      leaks_len := Nat.succ_le_succ hs.leaks_len,
      leaks_le := fun lk hlk => by
        rcases List.mem_cons.1 hlk with rfl | hmem
        · exact hm
        · exact hs.leaks_le lk hmem
      corrs_len := Nat.le_succ_of_le hs.corrs_len, corrs_le := hs.corrs_le }

theorem exprFitsW_cDeleteE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hp : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cDeleteE L s pos)) ρ := by
  refine ⟨⟨hs, hp⟩, trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_,
    ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial
      ⟨exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_pGet trivial trivial, trivial⟩,
        trivial, trivial⟩⟩,
    trivial, trivial, trivial⟩
  · refine ⟨hL, trivial, trivial, fun j _ _ => ?_⟩
    refine ⟨exprFitsW_posEq trivial trivial, ?_⟩
    split_ifs
    · refine ⟨trivial, trivial, fits_mono ?_ hL1⟩
      have hlen : (List.drop (j + 1) (((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.1.take L)).length ≤ L := by
        simp only [List.length_drop, List.length_take]; omega
      exact Nat.succ_le_succ ((foldr_filter_length_le _ _).trans hlen)
    · exact trivial
  · refine ⟨hL, trivial, trivial, fun j _ _ => ?_⟩
    refine ⟨exprFitsW_posEq trivial trivial, ?_⟩
    split_ifs
    · refine ⟨trivial, trivial, fits_mono ?_ hL1⟩
      have hlen : (List.drop (j + 1) (((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.1.take L)).length ≤ L := by
        simp only [List.length_drop, List.length_take]; omega
      exact Nat.succ_le_succ ((foldr_filter_length_le _ _).trans hlen)
    · exact trivial

set_option maxHeartbeats 1000000 in
theorem gsOK_cDeleteE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := by
  let pt : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote →
      List (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
        (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
        (M := Mty) (E := Ety))).denote → Bool := fun x acc =>
    (compilePureAuxExpr M (.not (posEq (cRecPos .v0) (.snd .v2)) :
      Expr O₁ (cRecTy :: .list cRecTy :: .prod (cGsTy vpT) posTy :: Γ) .bool)).eval
      (.cons x (.cons acc (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M pos).eval ρ) ρ)))
  let pc : (Bool × ℕ × ℕ) → List (Bool × ℕ × ℕ) → Bool := fun x acc =>
    (compilePureAuxExpr M (.not (posEq .v0 (.snd .v2)) :
      Expr O₁ (posTy :: .list posTy :: .prod (cGsTy vpT) posTy :: Γ) .bool)).eval
      (.cons x (.cons acc (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M pos).eval ρ) ρ)))
  have htrans_take_le : (((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.1.take L).length ≤ used := by
    rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs.trans_len
  have hchall_take_le : (((compilePureAuxExpr M s).eval ρ).2.2.2.2.2.2.2.1.take L).length ≤ used := by
    rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs.chall_len
  exact
    { vpA := hs.vpA, vpB := hs.vpB, epA := hs.epA, epB := hs.epB,
      idxA := hs.idxA, idxB := hs.idxB, tL_le := hs.tL_le,
      trans_len := (foldr_filter_length_le pt _).trans htrans_take_le,
      trans_pos := fun r hr => hs.trans_pos r (List.mem_of_mem_take (foldr_filter_mem pt _ hr)),
      trans_rec := fun r hr => hs.trans_rec r (List.mem_of_mem_take (foldr_filter_mem pt _ hr)),
      chall_len := (foldr_filter_length_le pc _).trans hchall_take_le,
      chall_pos := fun p hp => hs.chall_pos p (List.mem_of_mem_take (foldr_filter_mem pc _ hp)),
      maxAccA := hs.maxAccA, maxAccB := hs.maxAccB,
      leaks_len := hs.leaks_len, leaks_le := hs.leaks_le,
      corrs_len := hs.corrs_len, corrs_le := hs.corrs_le }

theorem exprFitsW_cAcceptE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ)) (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ)
    (hp : exprFitsW w enc (compilePureAuxExpr M p) ρ) (hst : exprFitsW w enc (compilePureAuxExpr M st') ρ)
    (hpos : exprFitsW w enc (compilePureAuxExpr M pos) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cAcceptE L s p st' pos)) ρ :=
  ⟨⟨exprFitsW_cDeleteE M L hL hL1 s pos ρ hs hpos, hp, hst, hpos⟩,
    exprFitsW_pSet trivial trivial trivial, trivial, trivial,
    exprFitsW_pSet trivial trivial (exprFitsW_maxN (exprFitsW_pGet trivial trivial) trivial),
    trivial, trivial, trivial, trivial, trivial,
    exprFitsW_maxAccSet trivial trivial trivial
      (exprFitsW_maxN (exprFitsW_maxAccGet trivial trivial trivial) trivial),
    trivial, trivial⟩

private theorem compile_pSet_eval {Γ : List (Ty SrcS)} {t : Ty SrcS} (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (v : Expr O₁ Γ t) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (pSet m p v)).eval ρ =
      if (compilePureAuxExpr M p).eval ρ then
        (((compilePureAuxExpr M m).eval ρ).1, (compilePureAuxExpr M v).eval ρ)
      else ((compilePureAuxExpr M v).eval ρ, ((compilePureAuxExpr M m).eval ρ).2) := rfl

private theorem compile_maxN_eval {Γ : List (Ty SrcS)} (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    (a b : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) : (compilePureAuxExpr M (maxN a b)).eval ρ =
      max ((compilePureAuxExpr M a).eval ρ) ((compilePureAuxExpr M b).eval ρ) :=
  eval_maxN (compilePureAuxExpr M a) (compilePureAuxExpr M b) ρ

private theorem compile_maxAccSet_eval_fst {Γ : List (Ty SrcS)} (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O₁ Γ .bool) (ep val : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) (t : ℕ) :
    ((compilePureAuxExpr M (maxAccSet ma p ep val)).eval ρ).1 t =
      if !(compilePureAuxExpr M p).eval ρ ∧ t = (compilePureAuxExpr M ep).eval ρ then
        (compilePureAuxExpr M val).eval ρ
      else ((compilePureAuxExpr M ma).eval ρ).1 t :=
  eval_maxAccSet_fst (compilePureAuxExpr M ma) (compilePureAuxExpr M p)
    (compilePureAuxExpr M ep) (compilePureAuxExpr M val) ρ t

private theorem compile_maxAccSet_eval_snd {Γ : List (Ty SrcS)} (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O₁ Γ .bool) (ep val : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) (t : ℕ) :
    ((compilePureAuxExpr M (maxAccSet ma p ep val)).eval ρ).2 t =
      if (compilePureAuxExpr M p).eval ρ ∧ t = (compilePureAuxExpr M ep).eval ρ then
        (compilePureAuxExpr M val).eval ρ
      else ((compilePureAuxExpr M ma).eval ρ).2 t :=
  eval_maxAccSet_snd (compilePureAuxExpr M ma) (compilePureAuxExpr M p)
    (compilePureAuxExpr M ep) (compilePureAuxExpr M val) ρ t

private theorem gsOK_cAcceptE_vpA (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hvp' : VpOK ((compilePureAuxExpr M st').eval ρ)) :
    VpOK ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).1.1 := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  show VpOK ((compilePureAuxExpr M (pSet (cGsSt s1) p0 st0)).eval ρ₁).1
  rw [compile_pSet_eval]
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M p).eval ρ) with hp | hp
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = true := hp
    simp only [hp', ↓reduceIte]; exact hd.vpA
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = false := hp
    simp only [hp', Bool.false_eq_true, ↓reduceIte]; exact hvp'

private theorem gsOK_cAcceptE_vpB (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hvp' : VpOK ((compilePureAuxExpr M st').eval ρ)) :
    VpOK ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).1.2 := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  show VpOK ((compilePureAuxExpr M (pSet (cGsSt s1) p0 st0)).eval ρ₁).2
  rw [compile_pSet_eval]
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M p).eval ρ) with hp | hp
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = true := hp
    simp only [hp', ↓reduceIte]; exact hvp'
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = false := hp
    simp only [hp', Bool.false_eq_true, ↓reduceIte]; exact hd.vpB

private theorem gsOK_cAcceptE_epA (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hposEp : ((compilePureAuxExpr M pos).eval ρ).2.1 ≤ epCap) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.1.1 ≤ epCap := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  show ((compilePureAuxExpr M (pSet (cGsEpoch s1) p0
    (maxN (pGet (cGsEpoch s1) p0) (posEpoch pos0)))).eval ρ₁).1 ≤ epCap
  rw [compile_pSet_eval]
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M p).eval ρ) with hp | hp
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = true := hp
    simp only [hp', ↓reduceIte]; exact hd.epA
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = false := hp
    simp only [hp', Bool.false_eq_true, ↓reduceIte]
    rw [compile_maxN_eval]
    refine max_le ?_ hposEp
    have hpg : (compilePureAuxExpr M (pGet (cGsEpoch s1) p0)).eval ρ₁ =
        if (compilePureAuxExpr M p0).eval ρ₁ then
          ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.1.2
        else ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.1.1 := rfl
    rw [hpg, hp']; simp only [Bool.false_eq_true, ↓reduceIte]; exact hd.epA

private theorem gsOK_cAcceptE_epB (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hposEp : ((compilePureAuxExpr M pos).eval ρ).2.1 ≤ epCap) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.1.2 ≤ epCap := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  show ((compilePureAuxExpr M (pSet (cGsEpoch s1) p0
    (maxN (pGet (cGsEpoch s1) p0) (posEpoch pos0)))).eval ρ₁).2 ≤ epCap
  rw [compile_pSet_eval]
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M p).eval ρ) with hp | hp
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = true := hp
    simp only [hp', ↓reduceIte]
    rw [compile_maxN_eval]
    refine max_le ?_ hposEp
    have hpg : (compilePureAuxExpr M (pGet (cGsEpoch s1) p0)).eval ρ₁ =
        if (compilePureAuxExpr M p0).eval ρ₁ then
          ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.1.2
        else ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.1.1 := rfl
    rw [hpg, hp']; simp only [↓reduceIte]; exact hd.epB
  · have hp' : (compilePureAuxExpr M p0).eval ρ₁ = false := hp
    simp only [hp', Bool.false_eq_true, ↓reduceIte]; exact hd.epB

private theorem gsOK_cAcceptE_maxAccA (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hposIdx : ((compilePureAuxExpr M pos).eval ρ).2.2 ≤ maxAccCap) :
    ∀ t, ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.1 t ≤ maxAccCap := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  intro t
  show ((compilePureAuxExpr M (maxAccSet (cGsMaxAcc s1) p0 (posEpoch pos0)
    (maxN (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0)) (posIdx pos0)))).eval ρ₁).1 t ≤ maxAccCap
  rw [compile_maxAccSet_eval_fst]
  split_ifs
  · rw [compile_maxN_eval]
    refine max_le ?_ hposIdx
    have hmg : (compilePureAuxExpr M (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0))).eval ρ₁ =
        (if (compilePureAuxExpr M p0).eval ρ₁ then
          ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.2
        else ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
          ((compilePureAuxExpr M pos0).eval ρ₁).2.1 := rfl
    rw [hmg]
    split_ifs <;> [exact hd.maxAccB _; exact hd.maxAccA _]
  · exact hd.maxAccA t

private theorem gsOK_cAcceptE_maxAccB (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hposIdx : ((compilePureAuxExpr M pos).eval ρ).2.2 ≤ maxAccCap) :
    ∀ t, ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.2 t ≤ maxAccCap := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
  let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy))))
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ,
        (compilePureAuxExpr M p).eval ρ, (compilePureAuxExpr M st').eval ρ,
        (compilePureAuxExpr M pos).eval ρ) ρ
  let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
  let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
  let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0))
  let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
  intro t
  show ((compilePureAuxExpr M (maxAccSet (cGsMaxAcc s1) p0 (posEpoch pos0)
    (maxN (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0)) (posIdx pos0)))).eval ρ₁).2 t ≤ maxAccCap
  rw [compile_maxAccSet_eval_snd]
  split_ifs
  · rw [compile_maxN_eval]
    refine max_le ?_ hposIdx
    have hmg : (compilePureAuxExpr M (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0))).eval ρ₁ =
        (if (compilePureAuxExpr M p0).eval ρ₁ then
          ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.2
        else ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
          ((compilePureAuxExpr M pos0).eval ρ₁).2.1 := rfl
    rw [hmg]
    split_ifs <;> [exact hd.maxAccB _; exact hd.maxAccA _]
  · exact hd.maxAccB t

private theorem gsOK_cAcceptE_restA (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.1.1 ≤ idxCap ∧
      ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.1.2 ≤ idxCap ∧
      (∀ x, ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.1 = some x → x ≤ epCap) ∧
      ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.1.length ≤ used ∧
      (∀ r ∈ ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.1,
        r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap) ∧
      ∀ r ∈ ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.1, RecOK r := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  exact ⟨hd.idxA, hd.idxB, hd.tL_le, hd.trans_len, hd.trans_pos, hd.trans_rec⟩

private theorem gsOK_cAcceptE_restB (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.1.length ≤ used ∧
      (∀ ps ∈ ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.1,
        ps.2.1 ≤ epCap ∧ ps.2.2 ≤ maxAccCap) ∧
      ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.2.1.length ≤ used ∧
      (∀ lk ∈ ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.2.1, lk ≤ epCap) ∧
      ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.2.2.length ≤ used ∧
      ∀ pe ∈ ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).2.2.2.2.2.2.2.2.2.2.2, pe.2 ≤ epCap := by
  have hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cDeleteE L s pos)).eval ρ) := gsOK_cDeleteE M L s pos ρ hs
  exact ⟨hd.chall_len, hd.chall_pos, hd.leaks_len, hd.leaks_le, hd.corrs_len, hd.corrs_le⟩

theorem gsOK_cAcceptE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hvp' : VpOK ((compilePureAuxExpr M st').eval ρ)) (hposEp : ((compilePureAuxExpr M pos).eval ρ).2.1 ≤ epCap)
    (hposIdx : ((compilePureAuxExpr M pos).eval ρ).2.2 ≤ maxAccCap) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ) := by
  obtain ⟨hiA, hiB, htL, htl, htp, htr⟩ := gsOK_cAcceptE_restA M L s p st' pos ρ hs
  obtain ⟨hcl, hcp, hll, hle, hcol, hcoe⟩ := gsOK_cAcceptE_restB M L s p st' pos ρ hs
  exact
    { vpA := gsOK_cAcceptE_vpA M L s p st' pos ρ hs hvp',
      vpB := gsOK_cAcceptE_vpB M L s p st' pos ρ hs hvp',
      epA := gsOK_cAcceptE_epA M L s p st' pos ρ hs hposEp,
      epB := gsOK_cAcceptE_epB M L s p st' pos ρ hs hposEp,
      idxA := hiA, idxB := hiB, tL_le := htL,
      trans_len := htl, trans_pos := htp, trans_rec := htr,
      chall_len := hcl, chall_pos := hcp,
      maxAccA := gsOK_cAcceptE_maxAccA M L s p st' pos ρ hs hposIdx,
      maxAccB := gsOK_cAcceptE_maxAccB M L s p st' pos ρ hs hposIdx,
      leaks_len := hll, leaks_le := hle,
      corrs_len := hcol, corrs_le := hcoe }

set_option maxHeartbeats 1000000 in
theorem exprFitsW_cEpMgmtE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (Δ qep : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ)
    (hbF : exprFitsW w enc (compilePureAuxExpr M bad) ρ)
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (h2 : Fits w 2) (hQep : Fits w qep) (hEp1 : Fits w (epCap + 1))
    (hEpDelta : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) :
    exprFitsW w enc (compilePureAuxExpr M (cEpMgmtE Δ qep s p bad)) ρ := by
  have h1 : Fits w 1 := fits_mono (by omega) h2
  have h0 : Fits w 0 := fits_mono (by omega) h2
  have hΔ : Fits w Δ := fits_mono (by omega) hEpDelta
  have hEpFit : Fits w ((if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M s).eval ρ).2.2.2.1.2
      else ((compilePureAuxExpr M s).eval ρ).2.2.2.1.1) + 1) :=
    fits_mono (Nat.succ_le_succ (hs.epP _)) hEp1
  refine ⟨⟨hsF, hpF, hbF⟩, exprFitsW_sendsInE h2 trivial ⟨exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
  split_ifs with hsend
  · refine ⟨⟨hQep, exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
    split_ifs
    · exact trivial
    · refine ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
          fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpDelta⟩⟩⟩, ?_⟩,
        trivial, trivial, trivial,
        exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, h1, ?_⟩,
        exprFitsW_pSet trivial trivial h0,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · split_ifs
        · exact ⟨⟨trivial, exprFitsW_pGet trivial trivial, h1, hEpFit⟩,
            trivial, trivial, trivial, trivial, trivial, exprFitsW_maxOptE trivial trivial,
            trivial, trivial, trivial, trivial,
            ⟨exprFitsW_maxOptE trivial trivial, trivial, fits_mono (Nat.succ_le_succ hs.leaks_len) hU1⟩, trivial⟩
        · exact trivial
      · have heqS1 : ((compilePureAuxExpr M
            (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))
              (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
              (.fst .v0) :
              Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT))).eval
            (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ,
              (compilePureAuxExpr M bad).eval ρ) ρ)).2.2.2.1 =
            ((compilePureAuxExpr M s).eval ρ).2.2.2.1 := by
          let ρe : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ)) :=
            Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool .bool)))
              ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ,
                (compilePureAuxExpr M bad).eval ρ) ρ
          have hif : ((if ((compilePureAuxExpr M (.and (.snd (.snd .v0))
                (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))) :
                Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) .bool)).eval ρe) = true then
              (compilePureAuxExpr M (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)) :
                Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT))).eval ρe
            else ((compilePureAuxExpr M s).eval ρ)).2.2.2.1) = ((compilePureAuxExpr M s).eval ρ).2.2.2.1 := by
            split_ifs <;> rfl
          exact hif
        have hpEp : Fits w ((if (compilePureAuxExpr M p).eval ρ then (((compilePureAuxExpr M
              (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))
                (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
                (.fst .v0) :
                Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT))).eval
              (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ,
                (compilePureAuxExpr M bad).eval ρ) ρ)).2.2.2.1).2
            else (((compilePureAuxExpr M
              (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))
                (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
                (.fst .v0) :
                Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT))).eval
              (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ,
                (compilePureAuxExpr M bad).eval ρ) ρ)).2.2.2.1).1) + 1) := by
          rw [heqS1]; exact hEpFit
        exact hpEp
  · refine ⟨⟨hQep, exprFitsW_pGet trivial trivial⟩, ?_⟩
    split_ifs <;> exact trivial

theorem exprFitsW_cRecordE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L Δ : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (r : Expr O₁ Γ cRecTy) (isCh : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ)
    (hstF : exprFitsW w enc (compilePureAuxExpr M st') ρ) (hrF : exprFitsW w enc (compilePureAuxExpr M r) ρ)
    (hcF : exprFitsW w enc (compilePureAuxExpr M isCh) ρ)
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hEpDelta : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) :
    exprFitsW w enc (compilePureAuxExpr M (cRecordE L Δ s p st' r isCh)) ρ := by
  have hΔ : Fits w Δ := fits_mono (by omega) hEpDelta
  refine ⟨⟨hsF, hpF, hstF, hrF, hcF⟩, exprFitsW_pSet trivial trivial trivial, trivial, trivial, trivial,
    exprFitsW_pSet trivial trivial trivial, trivial,
    ⟨trivial, trivial, fits_mono (Nat.succ_le_succ hs.trans_len) hU1⟩,
    ⟨trivial, ?_⟩,
    ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
      fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpDelta⟩⟩, ?_⟩,
    trivial, trivial, trivial⟩
  · split_ifs
    · exact ⟨trivial, trivial, fits_mono (Nat.succ_le_succ hs.chall_len) hU1⟩
    · exact trivial
  · split_ifs
    · exact trivial
    · exact ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial
        ⟨exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_pGet trivial trivial, trivial⟩,
          trivial, trivial⟩⟩

theorem exprFitsW_cAfterCorrShiftedE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L l : ℕ) (hL : Fits w L) (hlFit : Fits w l) (hEp1 : Fits w (epCap + 1)) (hU1 : Fits w (used + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cAfterCorrShiftedE L l s p)) ρ := by
  have h1 : Fits w 1 := fits_mono (by omega) hEp1
  have hl1 : Fits w (l - 1) := fits_mono (by omega) hlFit
  have hcompF : exprFitsW w enc (compilePureAuxExpr M (.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1) :
        Expr O₁ (.prod (cGsTy vpT) .bool :: Γ)
          (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))))
      (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ) ρ) := by
    refine ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq trivial trivial, ?_⟩⟩
    split_ifs
    · exact ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial,
          ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩
    · exact trivial
  have hLeakL : exprFitsW w enc (compilePureAuxExpr M (cLeakE
        (cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
          (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
          (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
          (.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
            (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1))
          (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))
        (.ite (.and (.eqN (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) (.nat l))
            (leN (.add (pGet (cGsEpoch (.fst .v0)) (.snd .v0)) (.nat 1)) (.nat l)))
          (.nat (l - 1))
          (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))))))
      (.cons ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ) ρ) :=
    exprFitsW_cLeakE M _ _ _
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcompF, trivial, trivial, trivial⟩
      ⟨⟨⟨exprFitsW_maxN trivial trivial, hlFit⟩, exprFitsW_leN ⟨exprFitsW_pGet trivial trivial, h1,
          fits_mono (Nat.succ_le_succ (hs.epP _)) hEp1⟩ hlFit⟩,
        by split_ifs; exact hl1; exact exprFitsW_maxN trivial trivial⟩
      (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
  exact ⟨⟨hsF, hpF⟩, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL,
    hLeakL, hLeakL, ⟨⟨trivial, exprFitsW_pGet trivial trivial⟩, hLeakL,
      fits_mono (Nat.succ_le_succ hs.corrs_len) hU1⟩⟩

end AbstractCompile

/-! ## §4. Lifted `0`-work `authOutE` & `qFree`-agnostic `optTEqE` / `hdrEqE` / `hdrCtEqE` / `cInTransitE` -/

section LiftedHelpers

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
  {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

/-- **`authOutE` (`finish` of `#54`..`#59`!) is `SessOK` with **`0` dynamic work**!** -/
theorem authOutE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) O₁ (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {vpT hsT : Ty SrcS} {Γ : List (Ty SrcS)} (L Δ : ℕ) (π : Policy)
    (es : Expr O₁ Γ (esTy vpT hsT)) (P : Env (mapCtx M.fSort auxT Γ) → Prop)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w π.tStar)
    (htL : ∀ x, π.tL = some x → Fits w x ∧ Fits w Δ ∧ Fits w (x + Δ)) (hesNo : ExprOps (fun _ => False) es)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ) : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (authOutE L Δ π es)))
      (fun _ _ => True) 0 := by
  refine pureAux_of_noOps M (authOutE L Δ π es) (exprOps_false_authOutE L Δ π hesNo)
    (fun ρ hp hρ => ?_) (fun _ _ _ => trivial)
  refine ⟨hesFit ρ hp hρ, ⟨trivial, trivial⟩, ?_⟩
  refine exprFitsW_cAuthOKE M L Δ h2 hL (optNatLit π.tL) (.nat π.tStar) (esG .v0) _
    (by cases h : π.tL with | none => exact trivial | some x => exact (htL x h).1) htStar trivial fun x hx => ?_
  have hmem : π.tL = some x := by
    cases h : π.tL with
    | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hx
    | some y =>
        rw [h] at hx
        have hxy : y = x := Option.some.inj (by simpa [optNatLit, compilePureAuxExpr, Expr.eval] using hx)
        exact congrArg some hxy
  exact (htL x hmem).2

section InTransit

variable
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → Mty → SS × Ety}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamB : Ibase} {defaultE : Ety}

local notation "SrcOO" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE

private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

private theorem env_get_one {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) :
    ρ.get (.succ .zero) = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

/-- `SessOK` for `optTEqE a b`, parametric in a lifted `M.opMacro .eqT` cert (`B_eqT`). -/
theorem optTEqE_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {a b : Expr SrcOO Γ (.opt (.base .t))}
    {Qa Qb : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort (.base .t)).denote → Prop} {Ba Bb B_eqT : ℕ}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M a)) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M b)) Qb Bb)
    (hpre : ∀ ρ x y, P ρ → Qa ρ (some x) → Qb ρ (some y) → EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqT))
      (fun _ _ => True) B_eqT) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (optTEqE a b)))
      (fun _ _ => True) ((Ba + Bb) + B_eqT) := by
  let tT := mapTy M.fSort (Ty.base CKASort.t)
  let Γ₁ : List (Ty (sSig)) := (.prod (.opt tT) (.opt tT)) :: mapCtx M.fSort auxT Γ
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (Qa (envTl ρ') (envHd ρ').1 ∧ Qb (envTl ρ') (envHd ρ').2)
  have hNone : SessOK w enc A Wd (fun ρ' : Env Γ₁ => P₁ ρ' ∧ ∃ p, p = ρ'.get .zero ∧ none = p.1)
      (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt (.snd (.var .zero)) (.bool true) (.bool false)))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ .zero)) (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ true).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)) <~T (Nat.zero_le B_eqT)
  have hOp : SessOK w enc A Wd
      (fun ρ''' : Env (tT :: tT :: Γ₁) =>
        EqTPre (envHd (envTl ρ''')) (envHd ρ''')
          ((envTl (envTl (envTl ρ'''))).get (auxVar M.fSort auxT Γ)))
      (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr M (Expr.op (O := SrcOO) CKAOp.eqT (.pair .v1 .v0) :
          Expr SrcOO (.base .t :: .base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .bool)))
      (fun _ _ => True) B_eqT := by
    let P3 : Env (tT :: tT :: Γ₁) → Prop := fun ρ''' =>
      EqTPre (envHd (envTl ρ''')) (envHd ρ''') ((envTl (envTl (envTl ρ'''))).get (auxVar M.fSort auxT Γ))
    have hpair : SessOK w enc A Wd P3
        (liftReE C K Dh encPt encT decT lam I hw0 (.pair (.var (.succ .zero)) (.var .zero)))
        (fun ρ''' p => p.1 = ρ'''.get (.succ .zero) ∧ p.2 = ρ'''.get .zero) 0 :=
      liftReE_pair (liftReE_var P3 (.succ .zero)) (liftReE_var P3 .zero)
    refine (pureAux_op M CKAOp.eqT (a := Expr.pair (O := SrcOO) (Γ := .base .t :: .base .t ::
        .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .v1 .v0)
      hpair
      (fun ρ''' p h hp => by
        rcases ρ''' with _ | ⟨yv, _ | ⟨xv, _ | ⟨ab, ρ⟩⟩⟩
        have hp1 : p.1 = xv := hp.1
        have hp2 : p.2 = yv := hp.2
        change EqTPre p.1 p.2 (ρ.get (auxVar M.fSort auxT Γ))
        rw [hp1, hp2]
        exact h)
      heqT) <~T (Nat.zero_add B_eqT).le
  have hSome : SessOK w enc A Wd
      (fun ρ'' : Env (tT :: Γ₁) =>
        P₁ (envTl ρ'') ∧ Qa (envTl (envTl ρ'')) (some (envHd ρ'')))
      (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
          (compilePureAuxExpr M (Expr.op (O := SrcOO) CKAOp.eqT (.pair .v1 .v0) :
            Expr SrcOO (.base .t :: .base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .bool))))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ (.succ .zero))) (Qa := fun ρ'' y => EqTPre (envHd ρ'') y
        ((envTl (envTl ρ'')).get (auxVar M.fSort auxT Γ)))
      (fun ρ'' y h hsnd => by
        rcases hsnd with ⟨p, hp, hpy⟩
        rw [env_get_one] at hp; subst hp
        exact hpre _ (envHd ρ'') y h.1.1 h.2 (hpy ▸ h.1.2.2))
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le B_eqT))
      (hOp.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)) <~T (Nat.zero_add B_eqT).le
  exact liftReE_letE (liftReE_pair ha hb)
    ((liftReE_caseOpt (P := P₁) (liftReE_fst (liftReE_var _ .zero)) (Qa := fun ρ' x => Qa (envTl ρ') (some x))
      (fun ρ' x h hfst => by
        rcases hfst with ⟨p, hp, hpx⟩
        rw [env_get_zero] at hp; subst hp
        exact hpx ▸ h.2.1)
      hNone hSome) <~T (Nat.zero_add B_eqT).le)

/-- `SessOK` for `hdrEqE c₁ c₂` (`≤ B₁ + B₂ + B_eqT`). -/
theorem hdrEqE_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {c₁ c₂ : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Q₁ Q₂ : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {B₁ B₂ B_eqT : ℕ} {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote →
      auxT.denote → Prop}
    (h₁ : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c₁)) Q₁ B₁)
    (h₂ : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c₂)) Q₂ B₂)
    (hpre : ∀ ρ a b x y, P ρ → Q₁ ρ a → Q₂ ρ b → a.1.2 = some x → b.1.2 = some y →
      EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqT))
      (fun _ _ => True) B_eqT) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (hdrEqE c₁ c₂)))
      (fun _ _ => True) ((B₁ + B₂) + B_eqT) := by
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let P₁ : Env (mapCtx M.fSort auxT (.prod hct hct :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ (Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2)
  refine liftReE_letE (liftReE_pair h₁ h₂) ?_
  have hEq : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0
        (.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero))))))
      (fun _ _ => True) 0 :=
    (liftReE_eqN (liftReE_fst (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero))))
      (liftReE_fst (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero))))) <~T le_rfl
  have h1s : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.fst (.fst (.var .zero)))))
      (fun ρ' y => y = (envHd ρ').1.1.2) 0 :=
    (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero)))).conseq (fun _ h => h) (fun ρ' y _ h => by
        rcases ρ' with _ | ⟨hd, tl⟩
        rcases h with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl) le_rfl
  have h2s : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.fst (.snd (.var .zero)))))
      (fun ρ' y => y = (envHd ρ').2.1.2) 0 :=
    (liftReE_snd (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero)))).conseq (fun _ h => h) (fun ρ' y _ h => by
        rcases ρ' with _ | ⟨hd, tl⟩
        rcases h with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl) le_rfl
  have hOpt := optTEqE_sessOK M (P := P₁)
    (a := (.snd (.fst (.fst .v0)) : Expr SrcOO (.prod hct hct :: Γ) (.opt (.base .t))))
    (b := (.snd (.fst (.snd .v0)) : Expr SrcOO (.prod hct hct :: Γ) (.opt (.base .t))))
    h1s h2s
    (fun ρ' x y hp ha hb => by
      rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩
      exact hpre ρ a b x y hp.1 hp.2.1 hp.2.2 ha.symm hb.symm)
    heqT
  exact (liftReE_and hEq hOpt) <~T (by omega)

/-- `SessOK` for `hdrCtEqE c₁ c₂` (`≤ B₁ + B₂ + (B_eqT + B_eqE)`). -/
theorem hdrCtEqE_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {c₁ c₂ : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Q₁ Q₂ : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {B₁ B₂ B_eqT B_eqE : ℕ} {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote →
      auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    (h₁ : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c₁)) Q₁ B₁)
    (h₂ : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c₂)) Q₂ B₂)
    (hpreT : ∀ ρ a b x y, P ρ → Q₁ ρ a → Q₂ ρ b → a.1.2 = some x → b.1.2 = some y →
      EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (hpreE : ∀ ρ a b, P ρ → Q₁ ρ a → Q₂ ρ b → EqEPre a.2 b.2 (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqT))
      (fun _ _ => True) B_eqT)
    (heqE : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
        EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqE))
      (fun _ _ => True) B_eqE) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (hdrCtEqE c₁ c₂)))
      (fun _ _ => True) ((B₁ + B₂) + (B_eqT + B_eqE)) := by
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let P₁ : Env (mapCtx M.fSort auxT (.prod hct hct :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ (Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2)
  refine liftReE_letE (liftReE_pair h₁ h₂) ?_
  have hEq : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0
        (.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero))))))
      (fun _ _ => True) 0 :=
    (liftReE_eqN (liftReE_fst (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero))))
      (liftReE_fst (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero))))) <~T le_rfl
  have h1s : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.fst (.fst (.var .zero)))))
      (fun ρ' y => y = (envHd ρ').1.1.2) 0 :=
    (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero)))).conseq (fun _ h => h) (fun ρ' y _ h => by
        rcases ρ' with _ | ⟨hd, tl⟩
        rcases h with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl) le_rfl
  have h2s : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.fst (.snd (.var .zero)))))
      (fun ρ' y => y = (envHd ρ').2.1.2) 0 :=
    (liftReE_snd (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero)))).conseq (fun _ h => h) (fun ρ' y _ h => by
        rcases ρ' with _ | ⟨hd, tl⟩
        rcases h with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl) le_rfl
  have hOpt := optTEqE_sessOK M (P := P₁)
    (a := (.snd (.fst (.fst .v0)) : Expr SrcOO (.prod hct hct :: Γ) (.opt (.base .t))))
    (b := (.snd (.fst (.snd .v0)) : Expr SrcOO (.prod hct hct :: Γ) (.opt (.base .t))))
    h1s h2s
    (fun ρ' x y hp ha hb => by
      rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩
      exact hpreT ρ a b x y hp.1 hp.2.1 hp.2.2 ha.symm hb.symm)
    heqT
  have hEp : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0
        (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (fun ρ' p => p = ((envHd ρ').1.2, (envHd ρ').2.2)) 0 :=
    (liftReE_pair (liftReE_snd (liftReE_fst (liftReE_var P₁ .zero)))
      (liftReE_snd (liftReE_snd (liftReE_var P₁ .zero)))).conseq
      (fun _ h => h)
      (fun ρ' p _ h => by
        rcases ρ' with _ | ⟨hd, tl⟩
        rcases h with ⟨⟨_, ⟨_, rfl, rfl⟩, h1⟩, ⟨_, ⟨_, rfl, rfl⟩, h2⟩⟩
        exact Prod.ext h1 h2) le_rfl
  have hE := pureAux_op M CKAOp.eqE (P := P₁)
    (a := (.pair (.snd (.fst .v0)) (.snd (.snd .v0)) :
      Expr SrcOO (.prod hct hct :: Γ) (.prod (.base .ct) (.base .ct))))
    hEp
    (fun ρ' p hp hpe => by
      rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩
      rw [hpe]
      exact hpreE ρ a b hp.1 hp.2.1 hp.2.2)
    heqE
  exact (liftReE_and (liftReE_and hEq hOpt) hE) <~T (by omega)

/-- **`cInTransitE` `SessOK` certificate**: scans at most `used` entries of `trans`, charging
**`used * (B_eqT + B_eqE)`** and returning `r` satisfying **`RecOK r ∧ r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap`**. -/
theorem cInTransitE_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} (L : ℕ) (hL : Fits w L)
    {s : Expr SrcOO Γ (cGsTy vpT)} {qp : Expr SrcOO Γ .bool}
    {c : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Qc : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {Bs Bp Bc B_eqT B_eqE : ℕ} {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote →
      auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    (hs : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s))
      (fun _ st => GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK st) Bs)
    (hp : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M qp)) (fun _ _ => True) Bp)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c)) Qc Bc)
    (hpreT : ∀ ρ r cval x y, P ρ → RecOK r → Qc ρ cval →
      r.2.2.1.2 = some x → cval.1.2 = some y → EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (hpreE : ∀ ρ r cval, P ρ → RecOK r → Qc ρ cval → EqEPre r.2.2.2 cval.2 (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqT))
      (fun _ _ => True) B_eqT)
    (heqE : SessOK w enc A Wd (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
        EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro .eqE))
      (fun _ _ => True) B_eqE) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (cInTransitE L s qp c)))
      (fun _ y => ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r)
      ((Bs + (Bp + Bc)) + used * (B_eqT + B_eqE)) := by
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let recT := cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
    (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
  let Γ₁ := mapCtx M.fSort auxT (.prod (cGsTy vpT) (.prod .bool hct) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ (GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK (envHd ρ').1 ∧
      (True ∧ Qc (envTl ρ') (envHd ρ').2.2))
  let Elem : Env Γ₁ → (mapTy M.fSort recT).denote → Prop :=
    fun _ r => r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r
  have hTrans : SessOK w enc A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))))
      (fun ρ' l => (l.take L).length ≤ used ∧ ∀ r ∈ l.take L, Elem ρ' r) 0 :=
    (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
      (liftReE_fst (liftReE_var P₁ .zero))))))))).conseq
      (fun _ h => h)
      (fun ρ' l h hl => by
        rcases hl with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hp0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have hzero : ρ'.get .zero = envHd ρ' := env_get_zero ρ'
        rw [hzero] at hp0
        rw [hp0]
        exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.1.trans_len,
          fun r hr =>
          have hmem := List.mem_of_mem_take hr
          ⟨(h.2.1.trans_pos r hmem).1, (h.2.1.trans_pos r hmem).2, h.2.1.trans_rec r hmem⟩⟩)
      le_rfl
  let P₂ : Env (mapCtx M.fSort auxT (recT :: .prod (cGsTy vpT) (.prod .bool hct) :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envTl ρ'') (envHd ρ'')
  have hBool : SessOK w enc A Wd P₂ (liftReE C K Dh encPt encT decT lam I hw0
        (.ite (.fst (.fst (.var .zero))) (.fst (.snd (.var (.succ .zero))))
          (.not (.fst (.snd (.var (.succ .zero)))))))
      (fun _ _ => True) 0 :=
    (liftReE_ite (liftReE_fst (liftReE_fst (liftReE_var P₂ .zero)))
      ((liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero)))) <~T le_rfl)
      ((liftReE_not (liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero))))) <~T le_rfl)) <~T le_rfl
  have hc1 : SessOK w enc A Wd P₂ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.var .zero))))
      (fun ρ'' y => y = (envHd ρ'').2.2) 0 :=
    (liftReE_snd (liftReE_snd (liftReE_var P₂ .zero))).conseq (fun _ h => h) (fun ρ'' y _ h => by
        rcases h with ⟨_, ⟨_, h0, rfl⟩, rfl⟩
        rw [env_get_zero] at h0; rw [h0]) le_rfl
  have hc2 : SessOK w enc A Wd P₂ (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.var (.succ .zero)))))
      (fun ρ'' y => y = (envHd (envTl ρ'')).2.2) 0 :=
    (liftReE_snd (liftReE_snd (liftReE_var P₂ (.succ .zero)))).conseq (fun _ h => h) (fun ρ'' y _ h => by
        rcases h with ⟨_, ⟨_, h0, rfl⟩, rfl⟩
        rw [env_get_one] at h0; rw [h0]) le_rfl
  have hCt := hdrCtEqE_sessOK M (Γ := recT :: .prod (cGsTy vpT) (.prod .bool hct) :: Γ) (P := P₂)
    (c₁ := (cRecCt .v0 : Expr SrcOO (recT :: .prod (cGsTy vpT) (.prod .bool hct) :: Γ) hct))
    (c₂ := (.snd (.snd .v1) : Expr SrcOO (recT :: .prod (cGsTy vpT) (.prod .bool hct) :: Γ) hct))
    hc1 hc2
    (fun ρ'' a b x y hp ha hb hax hby => by
      subst ha; subst hb
      rcases ρ'' with _ | ⟨r, _ | ⟨⟨st, ⟨p0, c0⟩⟩, ρ⟩⟩
      exact hpreT ρ r c0 x y hp.1.1 hp.2.2.2 hp.1.2.2.2 hax hby)
    (fun ρ'' a b hp ha hb => by
      subst ha; subst hb
      rcases ρ'' with _ | ⟨r, _ | ⟨⟨st, ⟨p0, c0⟩⟩, ρ⟩⟩
      exact hpreE ρ r c0 hp.1.1 hp.2.2.2 hp.1.2.2.2)
    heqT heqE
  have hPred := (liftReE_and hBool hCt) <~T (by simp only [Nat.zero_add]; exact le_rfl)
  exact liftReE_letE (liftReE_pair hs (liftReE_pair hp hc))
    ((liftReE_findB L used hL hTrans hPred) <~ (Nat.zero_add _).le)

end InTransit

end LiftedHelpers

end Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
