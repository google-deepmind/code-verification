/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0GsArmCert, E0GsFit, e0Ctx appear in public SessOK statements here
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse  -- proof-setup: allow-public-import e0IjRefuseB is the refuse-condition budget in the public inject-arm cert
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.TablesHonest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0InjArm`

**Not trusted.** S4 inject-arm certificate for ledger leaf #25 (`epoch0Red`): the lifted
`epoch0IjArmC` payload of `liftGsArmTrackC` inside `epoch0OracleStepTrackC` satisfies the
`E0GsArmCert` contract of `Session/SpkEpoch0SimReach`.

The refusal condition (the `findB` scan of `e2eInTransitE`, `e2eSafeInjE`,
`ratchetKeyAdmissibleE`) is taken as the hypothesis `hRef` of `e0IjArm_cert_of_refuse`; it is
discharged by the scan lemma of `Session/SpkEpoch0InjScan`. Everything else is proved here:
the accept/decrypt branch is one `draw256` (`ok_draw256`), one `drReceiveC` (`ok_drReceiveC` with
ghost-epoch cap `e`, ciphertext cap `n`), and op-free bookkeeping (`fw_e2eAcceptE` of
`Session/SpkEpoch0GsBookkeeping`, `e2eTrivialE`, `e2eGsSetWin`).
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
  atomicSig coinOnlyIface)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW
  envHd_cons envTl_cons fitsW_of_lt64 ok_bind ok_ite ok_caseOpt ok_noOpE ok_pureE ok_postQ
  ok_monoB exprNoOp exprWork_le_zero_of_noOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftExpr liftTy liftCtx zeroPqxdhPrims liftVar)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsWin e2eGsSt
  e2eInTransitE e2eSafeInjE ratchetKeyAdmissibleE smRRecvE recvResultRejE recvResultAccE
  e2eAcceptE e2eTrivialE e2eGsSetWin e2eCompContainsE e2eGsTrans e2eGsComp e2eGsTL e2eRecPos
  e2eGsMk e2eGsB e2eGsEpoch e2eGsIdx e2eGsChall e2eGsMaxAcc e2eGsLeaks e2eGsCorrs)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0IjArmC)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsArmCert E0GsFit E0RespFit
  e0Ctx e0Grow)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuse_ok e0IjRefuseB)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open CryptoGames.SM (orE isSomeE otherE pGet posTy posEq posEpoch leN healedByE)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm

/-! ## Generic shape lemma (op/add/mulK/cons-free expressions fit given their constants fit) -/

section Shape

variable {S : Sig} {O : Ops S}

/-- Op-, `add`-, `mulK`- and `cons`-free expressions (symbolic loop bounds allowed). -/
@[expose] def ijShapeOK : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat _ => true
  | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => ijShapeOK a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      ijShapeOK a && ijShapeOK b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => (ijShapeOK a && ijShapeOK b) && ijShapeOK c
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false

/-- Maximum static constant (literal, `divK`/`modK` factor, loop bound) of an expression. -/
@[expose] def ijConstMax : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .divK k a | _, _, .modK k a | _, _, .mulK k a => max k (ijConstMax a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => ijConstMax a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b | _, _, .cons a b =>
      max (ijConstMax a) (ijConstMax b)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      max K (max (ijConstMax a) (ijConstMax b))
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      max (max (ijConstMax a) (ijConstMax b)) (ijConstMax c)
  | _, _, .foldrB K a b c => max K (max (max (ijConstMax a) (ijConstMax b)) (ijConstMax c))
  | _, _, .op _ a => ijConstMax a

private theorem fits_of_le {w a b : ℕ} (h : Fits w a) (hle : b ≤ a) : Fits w b :=
  lt_of_le_of_lt hle h

theorem ijFitsW_of_shapeOK {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ijShapeOK e = true → Fits w (ijConstMax e) → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => by simp only [exprFitsW]
  | _, _, .nat n, _, hc, _ => by simp only [exprFitsW]; exact hc
  | _, _, .divK k a, h, hc, ρ | _, _, .modK k a, h, hc, ρ => by
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        ijFitsW_of_shapeOK enc a h (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .not a, h, hc, ρ | _, _, .fst a, h, hc, ρ | _, _, .snd a, h, hc, ρ
  | _, _, .inl a, h, hc, ρ | _, _, .inr a, h, hc, ρ | _, _, .some a, h, hc, ρ
  | _, _, .len a, h, hc, ρ | _, _, .tconst a, h, hc, ρ => by
      simp only [exprFitsW]; exact ijFitsW_of_shapeOK enc a h hc ρ
  | _, _, .sub a b, h, hc, ρ | _, _, .lt a b, h, hc, ρ | _, _, .eqN a b, h, hc, ρ
  | _, _, .and a b, h, hc, ρ | _, _, .pair a b, h, hc, ρ | _, _, .take a b, h, hc, ρ
  | _, _, .tget a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        ijFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .letE a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        ijFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) _⟩
  | _, _, .appendL K a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        ijFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        ijFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ⟩
  | _, _, .findB K l p, h, hc, ρ | _, _, .anyB K l p, h, hc, ρ | _, _, .mapB K l p, h, hc, ρ => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        ijFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        fun x _ => ijFitsW_of_shapeOK enc p hp (fits_of_le hc (by omega)) _⟩
  | _, _, .ite a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, ijConstMax] at hc ⊢
      refine ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ
      · exact ijFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ
      · exact ijFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ
  | _, _, .caseOpt a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, ijConstMax] at hc ⊢
      refine ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | none => exact ijFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ
      | some x => exact ijFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .caseSum a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, ijConstMax] at hc ⊢
      refine ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | inl x => exact ijFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) _
      | inr y => exact ijFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .tset a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨ijFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        ijFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ,
        ijFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ⟩
  | _, _, .foldrB K l z f, h, hc, ρ => by
      obtain ⟨hlz, hf⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl, hz⟩ := Bool.and_eq_true_iff.mp hlz
      simp only [exprFitsW, ijConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        ijFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        ijFitsW_of_shapeOK enc z hz (fits_of_le hc (by omega)) ρ,
        fun _ _ _ => ijFitsW_of_shapeOK enc f hf (fits_of_le hc (by omega)) _⟩
  | _, _, .add _ _, h, _, _ | _, _, .mulK _ _, h, _, _ | _, _, .cons _ _, h, _, _
  | _, _, .op _ _, h, _, _ => Bool.noConfusion h

end Shape

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

/-! ## The inject-arm certificate -/

section InjArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- Argument row of the inject arm: `(gs, (party, ciphertext))`. -/
abbrev e0IjT : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

variable (q qep : ℕ)

/-- The lifted inject arm `cIjA` of `epoch0OracleStepTrackC` (`Δ = 2 + 1`). -/
noncomputable abbrev e0IjArmA :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
        (liftTy (Pt := Pt) (.prod .bool (CryptoVerification.E2E.Costed.B 32)))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0IjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      q (2 + 1) qep (Γ := [e0IjT ℓ]) (.fst .v0) (.snd .v0))

/-- The refusal condition of the inject arm, over `[(gs, (p, c)), (gs, (p, c))]`. -/
abbrev e0IjRefuseE : Expr EOps [e0IjT ℓ, e0IjT ℓ] .bool :=
  orE (e2eGsWin (.fst .v0))
    (orE (isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
      (orE (.not (e2eSafeInjE (2 + 1) (.fst .v0))) (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))

/-- Budget of the decrypt (non-refused) branch: `draw256` (`6`) plus `drReceiveC` at `W_c = n`. -/
abbrev e0IjElseB (n : ℕ) : ℕ := 6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36)

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem ij_eval_liftExpr_pair {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t u : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (a : Expr EOps Γ t) (b : Expr EOps Γ u) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (.pair a b)).eval ρ = ((LE a).eval ρ, (LE b).eval ρ) := rfl

/-- Closes `ijConstMax (liftExpr e) ≤ 2^40` for the op-free pieces of the inject arm. -/
local macro "ij_cmax" : tactic => `(tactic| (
  simp only [ijConstMax, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, smRRecvE, recvResultRejE,
    recvResultAccE, e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    e2eCompContainsE, e2eRecPos, posEq, posEpoch, pGet, orE, otherE, CryptoGames.SM.boolEq,
    CryptoGames.SM.posSender, CryptoGames.SM.posIdx, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Word fit of the lifted `e2eTrivialE`: everything is shape-OK except the `healedByE`
addition `tL + Δ`, which fits since `tL ≤ 2^40`. -/
theorem fw_e2eTrivialA {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (q Δ : ℕ) (hq : q ≤ 2 ^ 39) (hΔ : Δ ≤ 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    (htL : ∀ t, ((LE s).eval ρ).2.2.2.2.2.1 = some t → t ≤ 2 ^ 40) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eTrivialE q Δ s pos)) ρ := by
  unfold e2eTrivialE orE healedByE leN
  refine ⟨⟨hs, hpos⟩, ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
  split
  · trivial
  refine ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
  refine ⟨⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _⟩, trivial, ?_⟩
  split
  · trivial
  · rename_i x hx
    have hx' : x ≤ 2 ^ 40 := htL x hx
    exact ⟨trivial, trivial, fits_le41 hw64 (show Δ ≤ 2 ^ 41 by omega),
      fits_le41 hw64 (show x + Δ ≤ 2 ^ 41 from
        le_trans (Nat.add_le_add hx' hΔ) (by norm_num))⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
variable {ℓ Pt} in
/-- `E0GsFit` only reads the party states and the tail after the win flag (it is win-blind), so
it transfers along any gs agreeing on those components. Used to avoid unfolding `E0GsFit` against
the lifted `e2eGsSetWin` evaluation. -/
private theorem e0GsFit_of_rest {e N : ℕ} {g g' : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h1 : g'.1 = g.1) (h2 : g'.2.2.2 = g.2.2.2) (h : E0GsFit ℓ Pt e N g) :
    E0GsFit ℓ Pt e N g' := by
  unfold E0GsFit at h ⊢
  rw [h1, h2]
  exact h

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- The lifted "set win on epoch 0" update leaves the party states and the post-win tail of the
gs unchanged (stated over an abstract gs expression, so it is checked by structure eta). -/
theorem ij_setWin_rest {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (t : Expr EOps Γ .nat) (s : Expr EOps Γ (e2eGsTy ℓ)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (.ite (.eqN t (.nat 0)) (e2eGsSetWin s (.bool true)) s)).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (.ite (.eqN t (.nat 0)) (e2eGsSetWin s (.bool true)) s)).eval ρ).2.2.2 =
      ((LE s).eval ρ).2.2.2 := by
  simp only [liftExpr, Expr.eval]
  by_cases h : (LE t).eval ρ = 0
  · simp only [h, decide_true, ite_true]
    exact ⟨rfl, rfl⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, and_self]

/-- Context of the accepted `drReceiveC` continuation: `[(st', t', i', m'), result, coins, arg, arg]`. -/
abbrev e0IjAccG : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))),
    .opt (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ))))),
    CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ), e0IjT ℓ, e0IjT ℓ]

/-- Refusal-condition obligation of the inject arm (the `findB` scan of `e2eInTransitE`,
`e2eSafeInjE`, `ratchetKeyAdmissibleE`), at budget `Bref`, from any gs fitting `E0GsFit e N`
and a ciphertext of `aEnc` length `≤ n`. Discharged by `Session/SpkEpoch0InjScan`. -/
@[expose] def E0IjRefOK (n Bref : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N →
    ∀ P : Env (liftCtx (Pt := Pt) [e0IjT ℓ, e0IjT ℓ]) → Prop,
      (∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n) →
      CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
        (.ret (LE (e0IjRefuseE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
          (q := q) ..))) (fun _ _ => True) Bref

local notation "ctx0" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- **S4 inject-arm certificate** for leaf #25, given the refusal-condition obligation `hRef`:
the lifted `epoch0IjArmC` payload satisfies `E0GsArmCert` with `ArgOK` = ciphertext `aEnc` length
`≤ n` and budget `Bref + e0IjElseB ℓ n`. -/
theorem e0IjArm_cert_of_ref (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) {n Bref : ℕ}
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hRef : E0IjRefOK ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q n Bref) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjArmA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (Bref + e0IjElseB ℓ n) := by
  intro e N hN he
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  have hw192 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw192
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [e0IjArmA, epoch0IjArmC, liftCompCoins]
  refine ok_bind ctx0
    (Qa := fun _ (v : (liftTy (Pt := Pt) (e0IjT ℓ)).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := Bref + e0IjElseB ℓ n) ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    exact hP
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := Bref) (Bbody := e0IjElseB ℓ n) ?_ ?_ ?_ (by omega)
  · -- refusal condition: delegated to `hRef`
    refine ok_postQ ctx0 (hRef e N hN he _ fun ρ hP => hP.2) (fun _ y _ _ => ?_) le_rfl
    cases y <;> trivial
  · -- refuse: `(none, none, none)` response, state unchanged
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), ?_⟩
    exact hP.1.2.1.mono (by omega) (by omega)
  -- decrypt: `draw256`, then `drReceiveC`, then case on the result
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6)
    (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) ?_ ?_ (by simp only [e0IjElseB]; omega)
  · exact Computational.Proofs.WordRAM.Session.SpkSessOKLib.SpkLiftCtx.ok_draw256 ctx0
  refine ok_bind ctx0
    (Qa := fun _ y => ∀ v, y = some v →
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_drReceiveC ctx0 (epMax := e) (W_c := n) (fits_le40 hw64 (by omega)) (by omega)
      hWFit (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ), e0IjT ℓ, e0IjT ℓ])
      ((pGet (e2eGsSt Expr.v1.fst) Expr.v1.snd.fst).pair (Expr.v1.snd.snd.pair Expr.v0)) ?_
    · refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
        ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
      rcases ρ with _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩
      have hG : E0GsFit ℓ Pt e N g := hP.1.1.2.1
      have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := hP.1.1.2.2
      refine ⟨?_, hc⟩
      cases p
      · exact hG.1
      · exact hG.2.1
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))))).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨y, ρ'⟩
    cases y with
    | none => trivial
    | some v => exact hP.2 v rfl
  · -- `drReceiveC` rejected: reject response, state unchanged
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.2.1
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hG.mono (by omega) (by omega)⟩
  -- `drReceiveC` accepted `(st', t', i', m')`
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ _ _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
    split <;> trivial
  · -- epoch beyond `qep + 1`: reject, state unchanged
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.2.1
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hG.mono (by omega) (by omega)⟩
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · -- `e2eTrivialE`: op-free; the only addition is `tL + Δ`
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨?_, by split <;> trivial⟩
    rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.2.1
    exact fw_e2eTrivialA (Γ := e0IjAccG ℓ) hw64 q (2 + 1) (by omega) (by norm_num) (.fst .v3)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons v (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial
      (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _)
      (fun t ht => (hG.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
  · -- accept: plaintext response, `e2eAcceptE` state
    refine ok_noOpE ctx0 _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.1.2.1
    have hst : GhostSnapTightW ℓ Pt (e + 1) st' := hP.1.1.2.1
    have ht' : t' ≤ e + 1 := hP.1.1.2.2.1
    have hi' : i' ≤ 2 ^ 32 := hP.1.1.2.2.2
    have hG1 : E0GsFit ℓ Pt e (N + 1) g := hG.mono le_rfl (by omega)
    have hAcc := fw_e2eAcceptE ctx0 (Γ := e0IjAccG ℓ) q (by omega)
      (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons (st', t', i', m') (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial trivial trivial
      (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _) (Nat.le_succ e) hG1 hst
      (le_trans ht' (Nat.add_le_add_right he 1)) (le_trans hi' (Nat.le_add_left _ _))
    refine ⟨⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, hAcc.1⟩, ?_⟩
    rw [ij_eval_liftExpr_pair]
    refine ⟨?_, ?_⟩
    · intro t
      refine smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h)
    · exact E0GsFit.mono (Pt := Pt) le_rfl (by simp only [e0Grow]; omega) hAcc.2
  · -- not trivial: reject; the win flag is set on epoch 0 (op-free, `E0GsFit` is win-blind)
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.1.2.1
    have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) g := hG.mono (by omega) (by omega)
    rw [ij_eval_liftExpr_pair]
    have hW := ij_setWin_rest (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := e0IjAccG ℓ) (.fst (.snd .v0)) (.fst .v3)
      (.cons (st', t', i', m') (.cons y (.cons r (.cons (g, p, c) ρ0))))
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), e0GsFit_of_rest hW.1 hW.2 hG'⟩

/-- **S4 inject-arm certificate** for leaf #25: the lifted `epoch0IjArmC` payload satisfies
`E0GsArmCert` with `ArgOK` = ciphertext `aEnc` length `≤ n` and budget
`e0IjRefuseB ℓ n q + e0IjElseB ℓ n` (refusal condition from `SpkEpoch0InjRefuse.e0IjRefuse_ok`). -/
theorem e0IjArm_cert (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6) {n : ℕ}
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjArmA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0IjRefuseB ℓ n q + e0IjElseB ℓ n) :=
  e0IjArm_cert_of_ref ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q qep hq hqep hnW
    (fun e N hN _ _ hP => e0IjRefuse_ok ctx0 (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N)
      (Γ := [e0IjT ℓ]) (by omega) hℓ hnW hN (by norm_num) hP)

end InjArm

end Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm
