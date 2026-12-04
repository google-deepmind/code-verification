/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0GsFit, e0Blob, e2eInTransitE, liftExpr, CtxOK appear in public SessOK statements here
public import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend  -- proof-setup: allow-public-import ok_checkRatchetKeyOnCurve is the curve-check certificate used by the refuse condition
public import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg  -- proof-setup: allow-public-import epoch0IjArmC's refuse condition appears in public SessOK statements here
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.E2E.Dsl.TablesHonest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0InjRefuse`

**Not trusted.** S4 inject-arm helper for ledger leaf #25 (`epoch0Red`), refuse side:

* `fw_inTransitScan`: fit + work of the lifted in-transit scan `e2eInTransitE q gs p c` (a
  `findB q` over the gs transcript with a `bytesEq 32 32` per entry). The per-entry work is
  charged via `wf_le_nonPtEq` / `compSz` at `min` length, so it is `n`-free: the record side is
  `≤ e0Blob ℓ` bits (`E0RecFit`). Total `≤ q * (2^8 * ℓ + 2^28)`.
* `ok_e0IjRefuseCond`: `CtxOK` of the lifted refuse condition of `epoch0IjArmC` (win flag, the
  in-transit scan, `e2eSafeInjE Δ`, and the tabled `checkRatchetKeyOnCurve` query) within
  `e0IjRefuseB ℓ n q = q * (2^8 * ℓ + 2^28) + 97 * n + 2^21 + 1`.
* `ok_e0IjRefuseRet`: the refuse branch `(smRRecvE none, gs0)` returns a fitting response and
  leaves the gs unchanged (`E0GsFit (e+1) (N+e0Grow)` by monotonicity), at zero work.
* `ok_e0IjIte`: the join of the two with any accept-branch certificate via `ok_ite`.

Purely structural (fits + work); no caps beyond the leaf's side conditions.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (B)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicPureOps
  atomicSessionOps atomicSig coinOnlyIface)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noSamp_liftE_local
  smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK fitsW_of_lt64 ok_ite
  ok_iteE ok_monoB ok_noOpE ok_postQ ok_pureE exprNoOp exprWork_le_zero_of_noOp)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_checkRatchetKeyOnCurve)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftExpr liftTy liftCtx
  sessPureOp sessCurveOp zeroPqxdhPrims)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eRecTy e2eInTransitE
  e2eSafeInjE ratchetKeyAdmissibleE smRRecvE bytesEqE e2eRecCt e2eRecPos e2eGsTrans e2eGsWin
  e2eGsTL e2eGsEpoch)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0RecFit E0RespFit e0Blob
  e0Grow)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoGames.SM (orE boolEq otherE posSender isSomeE healedByE minN leN)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse

/-! ## Generic shape lemma: op/add/mulK/cons-free expressions fit given their constants fit -/

section Shape

variable {S : Sig} {O : Ops S}

/-- Op-, `add`-, `mulK`- and `cons`-free expressions with symbolic loop bounds allowed. -/
@[expose] def exprShapeOK : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat _ => true
  | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprShapeOK a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprShapeOK a && exprShapeOK b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => (exprShapeOK a && exprShapeOK b) && exprShapeOK c
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false

/-- Maximum static constant (literal, `divK`/`modK` factor, loop bound) of an expression. -/
@[expose] def exprConstMax : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .divK k a | _, _, .modK k a | _, _, .mulK k a => max k (exprConstMax a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprConstMax a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b | _, _, .cons a b =>
      max (exprConstMax a) (exprConstMax b)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      max K (max (exprConstMax a) (exprConstMax b))
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      max (max (exprConstMax a) (exprConstMax b)) (exprConstMax c)
  | _, _, .foldrB K a b c => max K (max (max (exprConstMax a) (exprConstMax b)) (exprConstMax c))
  | _, _, .op _ a => exprConstMax a

theorem exprNoOp_of_shapeOK :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprShapeOK e = true → exprNoOp e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _
  | _, _, .nat _, _ => rfl
  | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprNoOp_of_shapeOK a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨exprNoOp_of_shapeOK a ha, exprNoOp_of_shapeOK b hb⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .tset a b c, h | _, _, .foldrB _ a b c, h => by
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨exprNoOp_of_shapeOK a ha, exprNoOp_of_shapeOK b hb⟩,
         exprNoOp_of_shapeOK c hc⟩
  | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .cons _ _, h | _, _, .op _ _, h =>
      Bool.noConfusion h

private theorem fits_of_le {w a b : ℕ} (h : Fits w a) (hle : b ≤ a) : Fits w b :=
  lt_of_le_of_lt hle h

theorem exprFitsW_of_shapeOK {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprShapeOK e = true → Fits w (exprConstMax e) → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => by simp only [exprFitsW]
  | _, _, .nat n, _, hc, _ => by simp only [exprFitsW]; exact hc
  | _, _, .divK k a, h, hc, ρ | _, _, .modK k a, h, hc, ρ => by
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc a h (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .not a, h, hc, ρ | _, _, .fst a, h, hc, ρ | _, _, .snd a, h, hc, ρ
  | _, _, .inl a, h, hc, ρ | _, _, .inr a, h, hc, ρ | _, _, .some a, h, hc, ρ
  | _, _, .len a, h, hc, ρ | _, _, .tconst a, h, hc, ρ => by
      simp only [exprFitsW]; exact exprFitsW_of_shapeOK enc a h hc ρ
  | _, _, .sub a b, h, hc, ρ | _, _, .lt a b, h, hc, ρ | _, _, .eqN a b, h, hc, ρ
  | _, _, .and a b, h, hc, ρ | _, _, .pair a b, h, hc, ρ | _, _, .take a b, h, hc, ρ
  | _, _, .tget a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .letE a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) _⟩
  | _, _, .appendL K a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ⟩
  | _, _, .findB K l p, h, hc, ρ | _, _, .anyB K l p, h, hc, ρ | _, _, .mapB K l p, h, hc, ρ => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        fun x _ => exprFitsW_of_shapeOK enc p hp (fits_of_le hc (by omega)) _⟩
  | _, _, .ite a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ
      · exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ
      · exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ
  | _, _, .caseOpt a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | none => exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ
      | some x => exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .caseSum a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | inl x => exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) _
      | inr y => exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .tset a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ⟩
  | _, _, .foldrB K l z f, h, hc, ρ => by
      obtain ⟨hlz, hf⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl, hz⟩ := Bool.and_eq_true_iff.mp hlz
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc z hz (fits_of_le hc (by omega)) ρ,
        fun _ _ _ => exprFitsW_of_shapeOK enc f hf (fits_of_le hc (by omega)) _⟩
  | _, _, .add _ _, h, _, _ | _, _, .mulK _ _, h, _, _ | _, _, .cons _ _, h, _, _
  | _, _, .op _ _, h, _, _ => Bool.noConfusion h

end Shape

/-- `loopX` bound from a bound on the scanned prefix only. -/
theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x hx)
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := List.length_take_le K xs
  calc ((xs.take K).map f).sum ≤ (xs.take K).length * c := h1.trans h2.le
    _ ≤ K * c := Nat.mul_le_mul_right c h3

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

/-! ## `ok_notE`: `.not` over a possibly-tabled boolean expression -/

section NotE

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem noSamp_of_eq_loc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem liftRe_congr_loc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

private theorem liftReE_congr_loc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂) :
    ctx.liftReE e =
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂
          (noSamp_of_eq_loc ctx heq
            (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e))) :=
  liftRe_congr_loc ctx heq _ _

private theorem unwrap_ok_ret_qFree_loc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : qFree ctx.tbl e = true)
    (he : ctx.OK P (.ret e) Q B) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret e) Q B := by
  have h := he
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ret e)) Q B at h
  rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree e hq] at h

/-- Compositional `ctx.OK` for `ctx.liftReE (.not ea)` regardless of `qFree`. -/
theorem ok_notE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun ρ b => Q ρ (!b)) Ba) :
    CtxOK ctx P (.ret (.not ea)) Q Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.not ea)) Q Ba
  by_cases hq : qFree ctx.tbl (.not ea) = true
  · rw [ctx.liftReE_of_qFree (.not ea) hq]
    have ha' := unwrap_ok_ret_qFree_loc ctx ea hq ha
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ha'.fits ρ hp hρ)
      (fun ρ hp hρ => ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.not ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.not (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rw [liftReE_congr_loc ctx (.not ea) hl]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .not (.var .zero)) (B := 0)
      (fun _ _ _ => trivial)
      (fun ρ' ⟨_, hq0⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact hq0)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end NotE

/-! ## The in-transit scan and the refuse condition -/

section Refuse

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "L" e => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) e

/-- In-transit scan budget (per step): `q` entries, each one `bytesEq 32 32` charged at the
record side's `min` length (`≤ e0Blob ℓ` bits). `n`-free. -/
abbrev e0IjScanB (q : ℕ) : ℕ := q * (2 ^ 8 * ℓ + 2 ^ 28)

/-- Refuse-condition budget: the scan plus one `checkRatchetKeyOnCurve` on the `≤ n`-bit
injected ciphertext (`97 n + 2^21`, `ok_checkRatchetKeyOnCurve`). -/
abbrev e0IjRefuseB (n q : ℕ) : ℕ := e0IjScanB ℓ q + (97 * n + 2 ^ 21)

theorem e0IjScanB_le {q : ℕ} (hℓ : ℓ < 10 ^ 6) : e0IjScanB ℓ q ≤ 2 ^ 29 * q := by
  unfold e0IjScanB
  have : 2 ^ 8 * ℓ + 2 ^ 28 ≤ 2 ^ 29 := by omega
  calc q * (2 ^ 8 * ℓ + 2 ^ 28) ≤ q * 2 ^ 29 := Nat.mul_le_mul_left q this
    _ = 2 ^ 29 * q := Nat.mul_comm _ _

variable {ℓ w Pt C K Dh encPt encT decT lam} in
/-- **In-transit scan** (fit + work) of the lifted `e2eInTransitE q gs p c`, for any context:
given fit/work of the three argument expressions, a record-ciphertext bound `≤ e0Blob ℓ` on
the gs transcript (from `E0RecFit`), and a `≤ n`-bit query ciphertext (only for the `ioW` word
fit, through the leaf's `hnW`), the work is `Bg + Bp + Bc + q * (2^8 ℓ + 2^28)` (`n`-free). -/
theorem fw_inTransitScan (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) (cE : Expr EOps Γ (B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {Bg Bp Bc : ℕ}
    (hg : exprFitsW w (aEnc ℓ Pt) (L gsE) ρ ∧ exprWork ctx.W.f (L gsE) ρ ≤ Bg)
    (hp : exprFitsW w (aEnc ℓ Pt) (L pE) ρ ∧ exprWork ctx.W.f (L pE) ρ ≤ Bp)
    (hc : exprFitsW w (aEnc ℓ Pt) (L cE) ρ ∧ exprWork ctx.W.f (L cE) ρ ≤ Bc)
    (hrec : ∀ r ∈ ((L gsE).eval ρ).2.2.2.2.2.2.1,
      (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ e0Blob ℓ)
    (hcl : (aEnc ℓ Pt (.bytes 32) ((L cE).eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt) (L (e2eInTransitE q gsE pE cE)) ρ ∧
      exprWork ctx.W.f (L (e2eInTransitE q gsE pE cE)) ρ ≤ Bg + Bp + Bc + e0IjScanB ℓ q := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  -- per-entry facts for a record `x` of the transcript
  have hent : ∀ x ∈ ((L gsE).eval ρ).2.2.2.2.2.2.1,
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32)
        (x.2.2.1, (L cE).eval ρ) + 1)) ∧
      ctx.W.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (x.2.2.1, (L cE).eval ρ) ≤
        2 ^ 8 * ℓ + 2 ^ 28 := by
    intro x hx
    have hxl := hrec x hx
    rw [aEnc_bytes_length] at hxl hcl
    have hcl' := hcl
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x.2.2.1, (L cE).eval ρ) + 1 ≤
        n + 2 ^ 20 := by
      change (1 + ((x.2.2.1.length + 31) / 32 + 1) +
        ((((L cE).eval ρ).length + 31) / 32 + 1)) + 1 + 1 ≤ _
      simp only [e0Blob] at hxl
      omega
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hio) hnW
    · have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))
        (by intro h; nomatch h) (x.2.2.1, (L cE).eval ρ)
      have hcost : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
          (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
      have hsz : Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) w (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (x.2.2.1, (L cE).eval ρ) =
          min x.2.2.1.length ((L cE).eval ρ).length / w + 1 := rfl
      rw [hcost, hsz] at h1
      have hm : min x.2.2.1.length ((L cE).eval ρ).length / w ≤ x.2.2.1.length / 64 :=
        (Nat.div_le_div_left hw64 (by norm_num)).trans' (Nat.div_le_div_right (min_le_left _ _))
      simp only [e0Blob] at hxl
      generalize min x.2.2.1.length ((L cE).eval ρ).length / w = b at h1 hm
      generalize x.2.2.1.length = a at hm hxl
      have ha : a ≤ 8 * ℓ + 2 ^ 22 := by omega
      have hb : b ≤ ℓ / 8 + 2 ^ 16 := by omega
      have h2 : 1600 * b ≤ 200 * ℓ + 1600 * 2 ^ 16 := by omega
      exact h1.trans (by omega)
  refine ⟨⟨⟨hg.1, hp.1, hc.1⟩, fits_le40 hw64 hq.le, ?_, fun x hx => ?_⟩, ?_⟩
  · simp only [e2eGsTrans, liftExpr, exprFitsW, Expr.v0]
  · have hx' := List.mem_of_mem_take hx
    obtain ⟨hfio, _⟩ := hent x hx'
    simp only [bytesEqE, e2eRecCt, e2eRecPos, boolEq, posSender, liftExpr, exprFitsW]
    refine ⟨⟨trivial, ?_⟩, ⟨trivial, trivial⟩, trivial, hfio⟩
    split <;> trivial
  · simp only [e2eInTransitE, e2eGsTrans, bytesEqE, e2eRecCt, e2eRecPos, boolEq, posSender,
      liftExpr, exprWork, Expr.v0, Expr.v1, zero_add, add_zero, max_self]
    refine le_trans (Nat.add_le_add (Nat.add_le_add hg.2 (Nat.add_le_add hp.2 hc.2))
      (loopX_le_mul_mem q (2 ^ 8 * ℓ + 2 ^ 28) _ fun x hx => ?_))
      (by simp only [e0IjScanB]; omega)
    calc _ ≤ 0 + (2 ^ 8 * ℓ + 2 ^ 28) :=
          Nat.add_le_add (exprWork_le_zero_of_noOp _ _ rfl _)
            (hent x (List.mem_of_mem_take hx)).2
      _ = _ := zero_add _

/-- Fit + work of `isSomeE a` from that of `a`. -/
theorem fw_isSome {S : Sig} {O : Ops S} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {τ : Ty S}
    (a : Expr O Γ (.opt τ)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w enc a ρ ∧ exprWork opX a ρ ≤ Ba) :
    exprFitsW w enc (.caseOpt a (.bool false) (.bool true)) ρ ∧
      exprWork opX (.caseOpt a (.bool false) (.bool true)) ρ ≤ Ba := by
  refine ⟨⟨ha.1, ?_⟩, ?_⟩
  · split <;> trivial
  · have := ha.2
    simp only [exprWork]
    cases a.eval ρ <;> simp only [Option.elim] <;> omega

/-- Closes `exprConstMax (liftExpr e) ≤ 2^40` for the op-free pieces of the inject arm. -/
local macro "e0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, e2eGsWin, e2eGsEpoch,
    e2eGsTrans, e2eGsTL, boolEq, posSender, otherE, e2eRecPos, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- Arm environment head type `(gs, (party, ct))` of the inject arm. -/
abbrev e0IjXT : Ty ESig := ReductionDsl.Ty.prod (e2eGsTy ℓ) (ReductionDsl.Ty.prod .bool (B 32))

local notation "XT" => e0IjXT ℓ

/-- The refuse condition of `epoch0IjArmC` (in the arm's environment after its top
`.bind (.ret (.pair gsE ijArg))`). -/
abbrev e0IjRefuseCondE (q Δ : ℕ) (Γ : List (Ty ESig)) : Expr EOps (XT :: Γ) .bool :=
  orE (e2eGsWin (.fst .v0))
    (orE (isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
      (orE (.not (e2eSafeInjE Δ (.fst .v0))) (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))

variable {ℓ w Pt C K Dh encPt encT decT lam} in
/-- **Refuse condition** of the lifted inject arm: fits, and its work is the in-transit scan
plus one `checkRatchetKeyOnCurve` on the `≤ n`-bit injected ciphertext. -/
theorem e0IjRefuse_ok (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q Δ e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hN : N < 2 ^ 40) (hΔ : Δ < 2 ^ 40) {Γ : List (Ty ESig)}
    {P : Env (liftTy (Pt := Pt) XT :: liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n) :
    CtxOK ctx P
      (.ret (L (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        (q := q) (Δ := Δ) (Γ := Γ))))
      (fun _ _ => True) (e0IjRefuseB ℓ n q) := by
  have hw64 := ctx.hw64
  refine ok_monoB ctx (B := 0 + (e0IjScanB ℓ q + (0 + (0 + (97 * n + 2 ^ 21))))) ?_
    (by simp only [e0IjRefuseB]; omega)
  refine ok_iteE ctx _ _ _ ?_ ?_ ?_
  · -- win flag
    exact ok_noOpE ctx _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, trivial⟩
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  refine ok_iteE ctx _ _ _ ?_ ?_ ?_
  · -- in-transit scan
    refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    obtain ⟨hG, hcl⟩ := hP ρ hp
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have hs := fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := XT :: Γ) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (Env.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl
    have hs' := fw_isSome _ _ hs
    exact ⟨hs'.1, hs'.2.trans (by omega), trivial⟩
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  refine ok_iteE ctx _ _ _ ?_ ?_ ?_
  · -- `¬ safeInj Δ`: op-free, one `tL + Δ` addition
    refine ok_noOpE ctx _ rfl fun ρ hp _ => ⟨?_, trivial⟩
    obtain ⟨hG, -⟩ := hP ρ hp
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have htL := hG.2.2.2.2.2.2.1
    simp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, liftExpr, exprFitsW,
      Expr.v0, Expr.v1, true_and, and_true]
    refine ⟨by split <;> trivial, ?_⟩
    split
    · trivial
    · rename_i x hx
      have hxN : x ≤ N := htL x hx
      exact ⟨fitsW_of_lt64 hw64 (show Δ < 2 ^ 64 by omega), fitsW_of_lt64 hw64 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hxN Δ) (by omega))⟩
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  · -- `¬ ratchetKeyAdmissible c0`: the tabled curve check
    refine ok_notE ctx _ (Q := fun _ _ => True) ?_
    refine ok_monoB ctx (ok_checkRatchetKeyOnCurve ctx (W_c := n) (Ba := 0) _ ?_) (by omega)
    refine ok_noOpE ctx _ rfl fun ρ hp _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, ?_⟩
    have h := (hP ρ hp).2
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    exact h

variable {ℓ w Pt C K Dh encPt encT decT lam} in
/-- **Refuse branch** of the lifted inject arm: `(smRRecvE none, gs0)` is a fitting response and
the gs is unchanged, so it fits `E0GsFit (e+1) (N+e0Grow)`; op-free (zero work). -/
theorem e0IjRefuseBranch_ok (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {e N : ℕ} {Γ : List (Ty ESig)}
    {P : Env (liftTy (Pt := Pt) XT :: liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1) :
    CtxOK ctx P
      (.ret (L (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0) :
        Expr EOps (XT :: Γ) _)))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) 0 := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  refine ok_noOpE ctx _ rfl fun ρ hp _ => ⟨?_, ?_⟩
  · exact exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _
  refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
    (by intro _ h; cases h) (by intro _ h; cases h), ?_⟩
  have h := hP ρ hp
  rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
  exact h.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)

end Refuse

end Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse
