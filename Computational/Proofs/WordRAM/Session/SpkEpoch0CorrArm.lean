/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0GsArmCert, E0GsFit, e0Ctx appear in public SessOK statements here
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.TablesHonest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0CorrArm`

**Not trusted.** S4 corrupt-arm certificate for ledger leaf #25 (`epoch0Red`): the lifted
`epoch0CrArmC` payload of `liftGsArmTrackC` inside `epoch0OracleStepTrackC` satisfies the
`E0GsArmCert` contract of `Session/SpkEpoch0SimReach` with budget `e0CrB = 2^34`.

The proof is purely structural (fits + work). The refusal condition contains one
`ghostStateSplit` op (inside `epoch0CorrOKE`), bounded by `ghostSnapWFW_ioW_split`; every other
piece is op-free and handled by the generic shape lemma `exprFitsW_of_shapeOK` below.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicPureOps atomicSessionOps
  atomicSig coinOnlyIface ghostPartsT ghostSplitEval)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  ghostSnapWFW_ioW_split ghostSnapWFW_valFitsW_parts)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW
  envHd_cons envTl_cons exprWork_sessPureOp_le fitsW_of_lt64 ok_bind ok_ite ok_noOpE ok_pureE
  ok_trivE ok_pairE ok_postQ exprNoOp exprWork_le_zero_of_noOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface liftCompCoins
  liftExpr liftTy liftCtx sessPureOp)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0CrArmC)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsArmCert E0GsFit E0RespFit
  e0Ctx e0Grow)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims liftVar)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift ok_lift_bind ok_lift_ite
  ok_lift_ret)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (smRBits_length_le_spkSessRespCap)
open CryptoGames.SM (orE boolEq leN maxN otherE sendsInE pGet maxOptE posSender)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRCorrE e2eAfterCorrAllowedE e2eLeakE
  e2eGsMk e2eGsSt e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx e2eGsTL e2eGsTrans e2eGsChall e2eGsComp
  e2eGsMaxAcc e2eGsLeaks e2eGsCorrs e2eCorrAllowedE e2eInWindowE e2eRecPos e2eRecComp)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0CorrOKE)
open Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg (noAliceBelow10E)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm

/-! ## Generic shape lemma: op/add/mulK/cons-free expressions fit given their constants fit -/

section Shape

variable {S : Sig} {O : Ops S}

/-- Op-, `add`-, `mulK`- and `cons`-free expressions (like `exprTrivFits` but without the
`< 2^64` decision on constants, so symbolic loop bounds such as `q` are allowed). -/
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

/-! ## Fit + work helpers for boolean combinators -/

section FW

variable {S : Sig} {O : Ops S} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
  (opX : (o : O.Op) → (O.dom o).denote → ℕ)

theorem fw_iteTrue {Γ : List (Ty S)} (a b : Expr O Γ .bool) (ρ : Env Γ) {Ba Bb : ℕ}
    (ha : exprFitsW w enc a ρ ∧ exprWork opX a ρ ≤ Ba)
    (hb : exprFitsW w enc b ρ ∧ exprWork opX b ρ ≤ Bb) :
    exprFitsW w enc (.ite a (.bool true) b) ρ ∧
      exprWork opX (.ite a (.bool true) b) ρ ≤ Ba + Bb := by
  refine ⟨⟨ha.1, ?_⟩, ?_⟩
  · cases a.eval ρ
    · exact hb.1
    · trivial
  · simp only [exprWork]
    have := ha.2; have := hb.2
    omega

theorem fw_not {Γ : List (Ty S)} (a : Expr O Γ .bool) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w enc a ρ ∧ exprWork opX a ρ ≤ Ba) :
    exprFitsW w enc (.not a) ρ ∧ exprWork opX (.not a) ρ ≤ Ba := ha

theorem fw_and {Γ : List (Ty S)} (a b : Expr O Γ .bool) (ρ : Env Γ) {Ba Bb : ℕ}
    (ha : exprFitsW w enc a ρ ∧ exprWork opX a ρ ≤ Ba)
    (hb : exprFitsW w enc b ρ ∧ exprWork opX b ρ ≤ Bb) :
    exprFitsW w enc (.and a b) ρ ∧ exprWork opX (.and a b) ρ ≤ Ba + Bb :=
  ⟨⟨ha.1, hb.1⟩, Nat.add_le_add ha.2 hb.2⟩

theorem fw_shape {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprShapeOK e = true)
    (hc : Fits w (exprConstMax e)) (ρ : Env Γ) :
    exprFitsW w enc e ρ ∧ exprWork opX e ρ ≤ 0 :=
  ⟨exprFitsW_of_shapeOK enc e h hc ρ,
    exprWork_le_zero_of_noOp opX e (exprNoOp_of_shapeOK e h) ρ⟩

end FW

/-! ## The corrupt-arm certificate -/

section CorrArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Corrupt-arm budget: one `ghostStateSplit` (`≤ 2^33`) plus slack; everything else is op-free. -/
abbrev e0CrB : ℕ := 2 ^ 34

variable {ℓ w Pt C K Dh encPt encT decT lam} in
/-- The only op of the refusal condition: `anyB 5 (chainEpochs (ghostStateSplit stA)) (· = 0)`. -/
theorem fw_corrSplitAnyB (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (gE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      CryptoVerification.E2E.Costed.GhostStT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hg : exprFitsW w (aEnc ℓ Pt) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) gE) ρ ∧
      exprWork ctx.W.f (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) gE) ρ ≤ 0)
    (hgwf : GhostSnapWFW epMax ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) gE).eval ρ)) :
    let e := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)
      (.anyB 5 (gpCEps (e2ePureOp .ghostStateSplit gE)) (.eqN .v0 (.nat 0)))
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ 2 ^ 33 := by
  intro e
  obtain ⟨hio, hfio⟩ := ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 hep144 hgwf
  have hval := ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) ctx.hw64 hepFit hgwf
  have hwk := exprWork_sessPureOp_le ctx .ghostStateSplit
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) gE) ρ
  have hcost : AtomicPureOp.cost ℓ .ghostStateSplit = 16 := rfl
  have hloop : ∀ (xs : List ℕ) (f : ℕ → ℕ), (∀ x, f x ≤ 0) → loopX 5 xs f ≤ 0 := fun xs f hf =>
    (Computational.Proofs.ReductionDsl.CostAlg.Work.loopX_le_mul 5 0 xs hf).trans (by omega)
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf5 := fitsW_of_lt64 ctx.hw64 (by decide : 5 < 2 ^ 64)
  refine ⟨⟨hf5, ⟨hg.1, hval, hfio⟩, fun _ _ => ⟨trivial, hf0⟩⟩, ?_⟩
  change exprWork ctx.W.f (sessPureOp .ghostStateSplit _) ρ + loopX 5 _ _ ≤ 2 ^ 33
  refine le_trans (Nat.add_le_add hwk (hloop _ _ fun x => ?_)) ?_
  · exact exprWork_le_zero_of_noOp _ _ rfl _
  · rw [hcost]
    have := hg.2
    omega

/-- Monotonicity of the fit + work pair in the work budget. -/
theorem fw_mono {S : Sig} {O : Ops S} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    {ρ : Env Γ} {B B' : ℕ} (h : exprFitsW w enc e ρ ∧ exprWork opX e ρ ≤ B) (hB : B ≤ B') :
    exprFitsW w enc e ρ ∧ exprWork opX e ρ ≤ B' :=
  ⟨h.1, h.2.trans hB⟩

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

variable (q : ℕ)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- The lifted corrupt arm `cCrA` of `epoch0OracleStepTrackC`. -/
noncomputable abbrev e0CrArmA :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
      (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
      (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

/-! ### Lifting commutes with the generic bookkeeping macros -/

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem liftExpr_maxN {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (maxN a b) =
    maxN (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem liftExpr_maxOptE {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.opt .nat))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (maxOptE a b) =
    maxOptE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem liftExpr_pGet {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (m : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pGet m b) =
    pGet (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) m)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

theorem pGet_evalB {S' : Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet m b).eval ρ = if b.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Evaluation of the lifted `afterCorr` (accept branch) on a gs/party pair. -/
theorem eval_afterCorrA
    (ρ0 : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool]))
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)
      (e2eAfterCorrAllowedE (ℓ := ℓ)
        (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool)))
        (.snd .v0))).eval (Env.cons (g, p) ρ0) =
    (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1,
      some (CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2)),
      g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1,
      CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2) ::
        g.2.2.2.2.2.2.2.2.2.2.1,
      (p, if p then g.2.2.2.1.2 else g.2.2.2.1.1) :: g.2.2.2.2.2.2.2.2.2.2.2) := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, liftExpr, liftExpr_maxN, liftExpr_maxOptE, liftExpr_pGet, Expr.v0, Expr.v1,
    liftVar]
  simp only [Expr.eval, CryptoGames.SM.maxOptE_eval, CryptoGames.SM.maxN_eval, pGet_evalB]
  rfl

theorem fw_maxN {S' : Sig} {O' : Ops S'} {w : ℕ} {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxN a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxN, leN, exprFitsW, Expr.v0, and_true, ite_self]

theorem fw_maxOptE {S' : Sig} {O' : Ops S'} {w : ℕ}
    {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a : Expr O' Γ (.opt .nat)) (b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxOptE a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxOptE, exprFitsW, fw_maxN, Expr.v0, Expr.v1, and_true, true_and]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    split <;> trivial

theorem fw_pGet {S' : Sig} {O' : Ops S'} {w : ℕ} {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} {t : Ty S'} (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool)
    (ρ : Env Γ) :
    exprFitsW w enc (pGet m b) ρ ↔ exprFitsW w enc m ρ ∧ exprFitsW w enc b ρ := by
  simp only [pGet, exprFitsW, Expr.v0, and_true, ite_self]

theorem maxOpt_le {tL : Option ℕ} {x N : ℕ} (htL : ∀ t, tL = some t → t ≤ N) (hx : x ≤ N) :
    CryptoGames.SM.maxOpt tL x ≤ N := by
  cases tL with
  | none => exact hx
  | some l => exact max_le (htL l rfl) hx

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Word fit of the lifted `afterCorr`: only the two `cons` lengths are non-trivial. -/
theorem fw_afterCorrA {w : ℕ}
    (ρ0 : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool]))
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool)
    (hlk : Fits w (g.2.2.2.2.2.2.2.2.2.2.1.length + 1))
    (hcr : Fits w (g.2.2.2.2.2.2.2.2.2.2.2.length + 1)) :
    exprFitsW w (aEnc ℓ Pt) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (e2eAfterCorrAllowedE (ℓ := ℓ)
        (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool)))
        (.snd .v0))) (Env.cons (g, p) ρ0) := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, liftExpr, liftExpr_maxN, liftExpr_maxOptE, liftExpr_pGet, Expr.v0, Expr.v1,
    liftVar, exprFitsW, fw_maxN, fw_maxOptE, fw_pGet, and_true, true_and]
  exact ⟨hlk, hcr⟩

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Evaluation of the lifted corrupt response `(none, none, some st_p)`. -/
theorem eval_corrRespA
    (ρ0 : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool]))
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)
      (smRCorrE (ℓ := ℓ) (.some (pGet (e2eGsSt
        (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool))))
        (.snd .v0))))).eval (Env.cons (g, p) ρ0) =
    (none, none, some (if p then g.1.2 else g.1.1)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem eval_liftExpr_pair {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t u : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (a : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ u)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.pair a b)).eval ρ =
    ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a).eval ρ,
     (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b).eval ρ) := rfl

/-- Closes `exprConstMax (liftExpr e) ≤ 2^40` for the op-free pieces of the corrupt arm. -/
local macro "e0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRCorrE, e2eGsWin, e2eGsEpoch,
    e2eGsChall, e2eGsTrans, e2eGsSt, e2eCorrAllowedE, e2eInWindowE, noAliceBelow10E, sendsInE,
    pGet, boolEq, posSender, otherE, e2eRecPos, e2eRecComp, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- **S4 corrupt-arm certificate** for leaf #25: the lifted `epoch0CrArmC` payload satisfies the
`E0GsArmCert` contract with budget `e0CrB = 2^34`, given `q < 2^40` (the loop bound of the
`corrAllowed` scans). -/
theorem e0CrArm_cert (hq : q < 2 ^ 40) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0CrArmA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) e0CrB := by
  intro e N hN he
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  have hw192 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw192
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam with hctx
  dsimp only [e0CrArmA, epoch0CrArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) =>
      E0GsFit ℓ Pt e N v.1) (Bc := 0) (Bk := 2 ^ 33) ?_ ?_ (by norm_num [e0CrB])
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    exact hP.1
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 33) (Bbody := 0) ?_ ?_ ?_ (by norm_num)
  · -- refusal condition: one `ghostStateSplit`, everything else op-free
    refine ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    have hA := hP.2.1
    have hsplit := fw_corrSplitAnyB ctx (epMax := e)
      (fits_le40 hw64 (by omega)) (by omega)
      (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
      (.fst (e2eGsSt (.fst .v0))) (.cons (g, p) ρ0)
      (fw_shape _ _ _ rfl (fits_le40 hw64 (Nat.le_of_ble_eq_true rfl)) _) hA.1
    refine and_assoc.mp ⟨fw_mono (fw_iteTrue _ _ _ _ _ (fw_shape _ _ _ ?_ ?_ _)
      (fw_iteTrue _ _ _ _ _ (fw_shape _ _ _ ?_ ?_ _)
        (fw_iteTrue _ _ _ _ _ (fw_shape _ _ _ ?_ ?_ _)
          (fw_not _ _ _ _ (fw_and _ _ _ _ _ (fw_shape _ _ _ ?_ ?_ _)
            (fw_not _ _ _ _ (fw_and _ _ _ _ _ (fw_shape _ _ _ ?_ ?_ _) hsplit))))))) ?_, ?_⟩
    all_goals first
      | rfl
      | (split <;> trivial)
      | (refine fits_le40 hw64 ?_; e0_cmax)
  · -- refuse: `(none, none, none)` response, state unchanged
    refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, ?_⟩
    · exact exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), ?_⟩
    exact hP.1.2.mono (by omega) (by omega)
  · -- accept: `(none, none, some st_p)` response, `afterCorr` state
    refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.2
    obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17⟩ := hG
    refine ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
      fw_afterCorrA ρ0 g p (fits_le40 hw64 (by omega)) (fits_le40 hw64 (by omega))⟩, ?_⟩
    rw [eval_liftExpr_pair, eval_corrRespA, eval_afterCorrA]
    refine ⟨?_, ?_⟩
    · -- response: the corrupted party's ghost state
      intro t
      refine smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, ?_⟩
        (by intro _ h; cases h) ?_
      · cases p
        · exact hEnv.1.1.1.1
        · exact hEnv.1.1.1.2
      · intro g' hg'
        cases hg'
        cases p
        · exact hA.1.2.2.2.2
        · exact hB.1.2.2.2.2
    · have hmx : CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2) ≤ N :=
        maxOpt_le h5 (max_le h1 h2)
      dsimp only [E0GsFit, e0Grow]
      refine ⟨hA.mono (by omega), hB.mono (by omega),
        Nat.le_trans h1 (by omega), Nat.le_trans h2 (by omega), Nat.le_trans h3 (by omega),
        Nat.le_trans h4 (by omega),
        fun t ht => ?_, by omega, fun r hr => ?_, by omega,
        fun p' hp' => ⟨Nat.le_trans (h9 p' hp').1 (by omega),
          Nat.le_trans (h9 p' hp').2 (by omega)⟩,
        by omega, fun p' hp' => ⟨Nat.le_trans (h11 p' hp').1 (by omega),
          Nat.le_trans (h11 p' hp').2 (by omega)⟩,
        fun i => Nat.le_trans (h12 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        fun i => Nat.le_trans (h13 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        by simp only [List.length_cons]; omega, fun n hn => ?_,
        by simp only [List.length_cons]; omega, fun pe hpe => ?_⟩
      · cases ht; exact Nat.le_trans hmx (by omega)
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r hr
        exact ⟨Nat.le_trans r1 (by omega), Nat.le_trans r2 (by omega), r3, r4⟩
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact Nat.le_trans hmx (by omega)
        · exact Nat.le_trans (h15 n hn) (by omega)
      · rcases List.mem_cons.mp hpe with rfl | hpe
        · cases p
          · exact Nat.le_trans h1 (by omega)
          · exact Nat.le_trans h2 (by omega)
        · exact Nat.le_trans (h17 pe hpe) (by omega)

end CorrArm

end Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm
