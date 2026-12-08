/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0GsFit, e0Ctx, e0Grow appear in public SessOK statements here
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0SendGs`

**Not trusted.** gs-bookkeeping half of the S4 send-arm certificate for ledger leaf #25
(`epoch0Red`): the lifted `preSendE2EC` (refusal guard, `e2eSamIfNec512C`, `e2eEpMgmtE`,
challenge-safety guard) and the lifted `postSendE2EC` (`drSendC`, then `e2eRecordE`) preserve
the shared `E0GsFit` gs-value fit of `Session/SpkEpoch0SimReach`:

* `ok_preSendE2EA`: `E0GsFit e N ↦ E0GsFit e (N + 1)` at budget `6` (one `draw512`);
* `ok_postSendE2EA`: `E0GsFit e (N + 1) ↦ E0GsFit (e + 1) (N + e0Grow)` and ciphertext `aEnc`
  length `≤ 18 ℓ + 2^20`, at budget `16384 ℓ + 5 · 2^36` (one `drSendC`).

All bookkeeping is op-free; the only `add`/`cons` nodes are the epoch bump (`≤ N + 1`), the
`healedByE` sum `tL + Δ`, the leak/record conses (lengths `≤ N + 2`) and the index bump.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicSessionOps atomicSig coinOnlyIface)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW
  ok_bind ok_ite ok_caseOpt ok_noOpE ok_postQ ok_monoB exprNoOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftExpr liftTy liftCtx zeroPqxdhPrims liftVar)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsWin e2eGsSt e2eGsTrans
  e2eGsComp e2eGsTL e2eRecPos e2eRecMsg e2eRecCt e2eRecComp e2eRecMk e2eGsMk e2eGsB e2eGsEpoch
  e2eGsIdx e2eGsChall e2eGsMaxAcc e2eGsLeaks e2eGsCorrs e2eSendOKE e2eEpMgmtE e2eLeakE
  e2eSafeChE e2eRecordE e2eCompContainsE)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (preSendE2EC postSendE2EC
  preSendInTy postSendInTy)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0RecFit e0Ctx e0Grow
  e0Blob)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_drSendC)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (exprConstMax exprFitsW_of_shapeOK)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open CryptoGames.SM (orE pGet pSet posTy posEq posIdx posEpoch leN maxN maxOptE healedByE
  sendsInE)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SendGs

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

section SendGs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- Closes `ijConstMax (liftExpr e) ≤ 2^41` for the op-free pieces of the send arm. -/
local macro "sg_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, e2eGsWin, e2eGsSt,
    e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eSendOKE,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    e2eCompContainsE, e2eRecPos, posEq, posEpoch, pGet, orE, CryptoGames.SM.boolEq,
    CryptoGames.SM.posSender, CryptoGames.SM.posIdx, pSet, e2eRecMk, e2eRecMsg, e2eRecCt,
    e2eRecComp, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- Argument row of `e2eEpMgmtE`'s `letE`: `(gs, (party, bad))`. -/
abbrev e0EpX : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool .bool)

/-- Body of `e2eEpMgmtE` (verbatim), over its `letE` row. -/
@[expose] def e0EpBody (Δ qep : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} :
    Expr EOps (e0EpX ℓ :: Γ) (.opt (e2eGsTy ℓ)) :=
  let s0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
  let p0 : Expr EOps _ .bool := .fst (.snd .v0)
  let bad0 : Expr EOps _ .bool := .snd (.snd .v0)
  let epP : Expr EOps _ .nat := pGet (e2eGsEpoch s0) p0
  let epNext : Expr EOps _ .nat := .add epP (.nat 1)
  .ite (sendsInE p0 epNext)
    (.ite (.lt (.nat qep) epNext)
      .none
      (.letE (.ite (.and bad0 (.not (e2eSafeChE Δ s0 p0))) (e2eLeakE s0 epNext) s0)
        (let s1 : Expr EOps _ (e2eGsTy ℓ) := .v0
         let p1 : Expr EOps _ .bool := .fst (.snd .v1)
         let ep1 : Expr EOps _ .nat := .add (pGet (e2eGsEpoch s1) p1) (.nat 1)
         .some (e2eGsMk (e2eGsSt s1) (e2eGsB s1) (e2eGsWin s1)
           (pSet (e2eGsEpoch s1) p1 ep1)
           (pSet (e2eGsIdx s1) p1 (.nat 0))
           (e2eGsTL s1) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1)
           (e2eGsMaxAcc s1) (e2eGsLeaks s1) (e2eGsCorrs s1)))))
    (.ite (.lt (.nat qep) epP)
      .none
      (.some s0))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem e2eEpMgmtE_eq (Δ qep : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p bad : Expr EOps Γ .bool) :
    e2eEpMgmtE Δ qep s p bad = .letE (.pair s (.pair p bad)) (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep) :=
  rfl

set_option hygiene false in
/-- Shared opening of the `e0EpBody` obligations: destructure the row and `E0GsFit`. -/
local macro "ep_open" : tactic => `(tactic| (
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  have hg1 : E0GsFit ℓ Pt e (N + 1) x.1 := hg.mono le_rfl (Nat.le_succ N)
  rcases x with ⟨⟨⟨sA, sB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, tr, ch, cm, ma, lk, cr⟩, pv, bv⟩
  dsimp only at hpv
  subst hpv
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, h7', -, h9', -, h11', h12', h13', -, -, -, h17'⟩ := hg1
  have h1n : @LE.le ℕ _ eA N := h1
  have h2n : @LE.le ℕ _ eB N := h2
  have h3n : @LE.le ℕ _ iA N := h3
  have h4n : @LE.le ℕ _ iB N := h4
  cases bv <;> rcases tL with _ | x
  all_goals
    dsimp only at hA hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    dsimp only at h7' h9' h11' h12' h13' h17'
    try have hx : @LE.le ℕ _ x N := h5 x rfl
    simp only [e0EpBody, liftExpr, exprFitsW, Expr.eval, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
      e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
      e2eGsCorrs, e2eSafeChE, e2eLeakE, pGet, pSet, sendsInE, healedByE, leN, maxOptE, maxN,
      Expr.v0, Expr.v1, liftVar, Env.get, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq, Bool.false_and, Bool.not_true, true_and, and_true]))

set_option hygiene false in
local macro "ep_fits" : tactic => `(tactic| (
  all_goals
    repeat' (first | exact True.intro | (refine And.intro ?_ ?_) |
      (apply hF; (try dsimp only); omega) | split)))

set_option hygiene false in
local macro "ep_eval" : tactic => `(tactic| (
  all_goals
    intro v hv
    repeat' (first | (split_ifs at hv) | split at hv)
  all_goals
    (try (exact Option.noConfusion hv))
  all_goals
    obtain rfl := Option.some.inj hv
    refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | omega
      | ((try dsimp only); show @LE.le ℕ _ _ _; omega)
      | assumption
      | exact h7' | exact h9' | exact h11' | exact h12' | exact h13' | exact h17'
      | exact fun n hn => (h15 n hn).trans (Nat.le_succ N)
      | (intro t ht; cases ht; done)
      | (intro t ht; simp only [Option.some.injEq] at ht; subst ht
         (try split_ifs) <;> (show @LE.le ℕ _ _ _; omega))
      | (simp only [List.length_cons]; omega)
      | (intro n hn; simp only [List.mem_cons] at hn
         rcases hn with rfl | hn <;>
           first
           | exact (h15 n hn).trans (Nat.le_succ N)
           | ((try split_ifs) <;> (show @LE.le ℕ _ _ _; omega)))))

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem fw_e0EpBody_fT {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (e0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = true) :
    exprFitsW w (aEnc ℓ Pt) (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))) (.cons x ρ) := by
  ep_open
  ep_fits

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem fw_e0EpBody_fF {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (e0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = false) :
    exprFitsW w (aEnc ℓ Pt) (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))) (.cons x ρ) := by
  ep_open
  ep_fits

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem fw_e0EpBody_eT {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (_hΔ : Δ ≤ 2 ^ 39) (_hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (e0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = true) :
    ∀ v, (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))).eval (.cons x ρ) = some v →
      E0GsFit ℓ Pt e (N + 1) v := by
  ep_open
  ep_eval

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem fw_e0EpBody_eF {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (_hΔ : Δ ≤ 2 ^ 39) (_hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (e0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = false) :
    ∀ v, (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))).eval (.cons x ρ) = some v →
      E0GsFit ℓ Pt e (N + 1) v := by
  ep_open
  ep_eval

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Fits + `E0GsFit` for the lifted body of `e2eEpMgmtE`. -/
theorem fw_e0EpBody {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (e0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) :
    exprFitsW w (aEnc ℓ Pt) (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))) (.cons x ρ) ∧
      ∀ v, (LE (e0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep (Γ := Γ))).eval (.cons x ρ) = some v →
        E0GsFit ℓ Pt e (N + 1) v := by
  cases hpv : x.2.1
  · exact ⟨fw_e0EpBody_fF hw64 Δ qep hΔ hqep x ρ hN hg hpv,
      fw_e0EpBody_eF hw64 Δ qep hΔ hqep x ρ hN hg hpv⟩
  · exact ⟨fw_e0EpBody_fT hw64 Δ qep hΔ hqep x ρ hN hg hpv,
      fw_e0EpBody_eT hw64 Δ qep hΔ hqep x ρ hN hg hpv⟩

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Fits + `E0GsFit` for the lifted `e2eEpMgmtE`. -/
theorem fw_e2eEpMgmtE {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p bad : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hbad : exprFitsW w (aEnc ℓ Pt) (LE bad) ρ)
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eEpMgmtE Δ qep s p bad)) ρ ∧
      ∀ v, (LE (e2eEpMgmtE Δ qep s p bad)).eval ρ = some v → E0GsFit ℓ Pt e (N + 1) v := by
  rw [e2eEpMgmtE_eq (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)]
  have H := fw_e0EpBody (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
    (encPt := encPt) (lam := lam) hw64 (Γ := Γ) Δ qep hΔ hqep
    ((LE (Expr.pair s (Expr.pair p bad))).eval ρ) ρ hN hg
  exact ⟨⟨⟨hs, hp, hbad⟩, H.1⟩, H.2⟩

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Word fit of the lifted `e2eSafeChE`: shape-OK except the `healedByE` sum `tL + Δ`. -/
theorem fw_e2eSafeChE {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ : ℕ) (hΔ : Δ ≤ 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (htL : ∀ t, ((LE s).eval ρ).2.2.2.2.2.1 = some t → t ≤ 2 ^ 40) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eSafeChE Δ s p)) ρ := by
  unfold e2eSafeChE healedByE leN
  refine ⟨⟨hs, hp⟩, ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _⟩, trivial, ?_⟩
  split
  · trivial
  · rename_i x hx
    have hx' : x ≤ 2 ^ 40 := htL x hx
    exact ⟨trivial, trivial, fits_le41 hw64 (show Δ ≤ 2 ^ 41 by omega),
      fits_le41 hw64 (show x + Δ ≤ 2 ^ 41 from
        le_trans (Nat.add_le_add hx' hΔ) (by norm_num))⟩

/-- The lifted `preSendE2EC` (`Δ = 2 + 1`) over the one-row argument context. -/
noncomputable abbrev e0PreSendA (qep : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [liftTy (Pt := Pt) (preSendInTy ℓ)]
      (liftTy (Pt := Pt) (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.preSendOutTy ℓ)) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (preSendE2EC (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
      (coinOnlyIface ℓ Pt)) (2 + 1) qep (Γ := [preSendInTy ℓ]) .v0)

local notation "ctx0" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- **Pre-send gs half** of the #25 send arm: the lifted `preSendE2EC` preserves `E0GsFit`
(size cap `N ↦ N + 1`) at budget `6` (one `draw512`). -/
theorem ok_preSendE2EA {qep e N : ℕ} (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (Γ := [liftTy (Pt := Pt) (preSendInTy ℓ)])
      (fun ρ => E0GsFit ℓ Pt e N (envHd ρ).1)
      (e0PreSendA ℓ Pt C K Dh encPt encT decT lam qep)
      (fun _ out => ∀ v, out = some v → E0GsFit ℓ Pt e (N + 1) v.1) 6 := by
  have _hu := he
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  dsimp only [e0PreSendA, preSendE2EC, liftCompCoins]
  refine ok_bind ctx0
    (Qa := fun _ (v : (liftTy (Pt := Pt) (preSendInTy ℓ)).denote) => E0GsFit ℓ Pt e N v.1)
    (Bc := 0) (Bk := 6) ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨a, ρ0⟩
    exact hP
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 6) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
    split <;> trivial
  · refine ok_noOpE ctx0 _ rfl fun ρ _ _ => ⟨trivial, ?_⟩
    intro v hv
    cases hv
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
      (Be := 0) (Bbody := 6) ?_ ?_ ?_ (by omega)
    · refine ok_noOpE ctx0 _ rfl fun ρ _ _ =>
        ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
      split <;> trivial
    · refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) ?_ ?_ (by omega)
      · exact Computational.Proofs.WordRAM.Session.SpkSessOKLib.SpkLiftCtx.ok_draw512 ctx0
      · exact ok_noOpE ctx0 _ rfl fun ρ _ _ =>
          ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, trivial⟩
    · exact ok_noOpE ctx0 _ rfl fun ρ _ _ =>
        ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, trivial⟩
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) g)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨r, _ | ⟨a, ρ0⟩⟩
    have hG : E0GsFit ℓ Pt e N a.1 := hP.1.1.2
    obtain ⟨hF, hE⟩ := fw_e2eEpMgmtE (C := C) (K := K) (encT := encT) (decT := decT)
      (Dh := Dh) (encPt := encPt) (lam := lam) hw64
      (Γ := [(.prod CryptoVerification.E2E.Costed.BV512 .bool), preSendInTy ℓ, preSendInTy ℓ]) (2 + 1) qep
      (by norm_num) hqep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) (.cons r (.cons a ρ0))
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _) hN hG
    refine ⟨hF, ?_⟩
    split
    · trivial
    · rename_i x hx
      exact hE x hx
  · refine ok_noOpE ctx0 _ rfl fun ρ _ _ => ⟨trivial, ?_⟩
    intro v hv
    cases hv
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨?_, by split <;> trivial⟩
    rcases ρ with _ | ⟨g, _ | ⟨r, _ | ⟨a, ρ0⟩⟩⟩
    have hG1 : E0GsFit ℓ Pt e (N + 1) g := hP.2
    refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
      fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT)
        (Dh := Dh) (encPt := encPt) (lam := lam) hw64
        (Γ := [e2eGsTy ℓ, (.prod CryptoVerification.E2E.Costed.BV512 .bool), preSendInTy ℓ, preSendInTy ℓ]) (2 + 1) (by norm_num)
        .v0 (.fst (.snd .v2)) (.cons g (.cons r (.cons a ρ0)))
        trivial (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _) ?_⟩
    intro t ht
    exact (hG1.2.2.2.2.2.2.1 t ht).trans (Nat.succ_le_of_lt hN)
  · refine ok_noOpE ctx0 _ rfl fun ρ _ _ => ⟨trivial, ?_⟩
    intro v hv
    cases hv
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨g, _ | ⟨r, _ | ⟨a, ρ0⟩⟩⟩
    intro v hv
    cases hv
    exact hP.1.2

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Word fit of the lifted `e2eRecordE` (op-free; the `cons` lengths are `≤ N + 1`, the only
addition is the `healedByE` sum inside `e2eSafeChE`). -/
theorem fits_e2eRecordE {w : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (q Δ : ℕ) (hq : q < 2 ^ 39)
    (hΔ : Δ ≤ 2 ^ 39) (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hst : exprFitsW w (aEnc ℓ Pt) (LE st') ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    (hmsg : exprFitsW w (aEnc ℓ Pt) (LE msg) ρ) (hct : exprFitsW w (aEnc ℓ Pt) (LE ct) ρ)
    (hch : exprFitsW w (aEnc ℓ Pt) (LE ch) ρ)
    {e N : ℕ} (hN : N ≤ 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eRecordE q Δ s p st' pos msg ct ch)) ρ := by
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  have h6 := hg.2.2.2.2.2.2.2.1
  have h8 := hg.2.2.2.2.2.2.2.2.2.1
  have h10 := hg.2.2.2.2.2.2.2.2.2.2.2.1
  have htL := hg.2.2.2.2.2.2.1
  unfold e2eRecordE
  refine ⟨⟨hs, hp, hst, hpos, hmsg, hct, hch⟩,
    ⟨fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
       (encPt := encPt) (lam := lam) hw64 (Γ := _ :: Γ) Δ hΔ (.fst .v0) (.fst (.snd .v0))
       (.cons ((LE (.pair s (.pair p (.pair st' (.pair pos (.pair msg (.pair ct ch))))))).eval ρ) ρ)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (fun t ht => (htL t ht).trans hN),
     exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _⟩,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
     exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩, ?_, ?_,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _⟩
  · apply hF
    simp only [liftExpr, Expr.eval, e2eGsTrans, Expr.v1, liftVar, Env.get, List.length_map,
      List.length_take]
    omega
  · refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
    split
    · exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
        exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
        hF _ (Nat.le_trans (Nat.add_le_add_right h8 1) (by omega))⟩
    · exact exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _
  · refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
    split
    · exact exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _
    · exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
        exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
        hF _ (Nat.le_trans (Nat.add_le_add_right h10 1) (by omega))⟩

omit [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- `E0GsFit` growth through the lifted `e2eRecordE`: size cap `N ↦ N + 1`. -/
theorem e0Fit_e2eRecordE {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hstv : GhostSnapTightW ℓ Pt e ((LE st').eval ρ))
    (hpe : ((LE pos).eval ρ).2.1 ≤ N + 1) (hpi : ((LE pos).eval ρ).2.2 ≤ N + 1)
    (hm : (aEnc ℓ Pt .plain ((LE msg).eval ρ)).length ≤ e0Blob ℓ)
    (hc : (aEnc ℓ Pt (.bytes 32) ((LE ct).eval ρ)).length ≤ e0Blob ℓ) :
    E0GsFit ℓ Pt e (N + 1) ((LE (e2eRecordE q Δ s p st' pos msg ct ch)).eval ρ) := by
  unfold e2eRecordE
  simp only [liftExpr, Expr.eval, pSet, posIdx, orE, e2eRecMk, e2eRecPos, e2eRecMsg,
    e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1,
    Expr.v2, liftVar, Env.get]
  generalize (LE s).eval ρ = sv at hg ⊢
  generalize (LE st').eval ρ = stv at hstv ⊢
  generalize (LE pos).eval ρ = posv at hpe hpi ⊢
  generalize (LE msg).eval ρ = mv at hm ⊢
  generalize (LE ct).eval ρ = cv at hc ⊢
  generalize (LE p).eval ρ = pv
  generalize (LE ch).eval ρ = chv
  rcases sv with ⟨⟨sA, sB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, tr, chl, cm, ma, lk, cr⟩
  rcases posv with ⟨ps, pe, pi⟩
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  dsimp only at hA hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hpe hpi
  have h1n : @LE.le ℕ _ eA N := h1
  have h2n : @LE.le ℕ _ eB N := h2
  have h3n : @LE.le ℕ _ iA N := h3
  have h4n : @LE.le ℕ _ iB N := h4
  have hpen : @LE.le ℕ _ pe (N + 1) := hpe
  have hpin : @LE.le ℕ _ pi (N + 1) := hpi
  cases pv <;> cases chv
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?_, Nat.le_succ_of_le h1n, Nat.le_succ_of_le h2n, ?_, ?_,
      fun t ht => Nat.le_succ_of_le (h5 t ht), ?_, ?_, ?_, ?_, ?_, ?_,
      fun i => (h12 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      fun i => (h13 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      Nat.le_succ_of_le h14, fun n hn => Nat.le_succ_of_le (h15 n hn),
      Nat.le_succ_of_le h16, fun pe hpe => Nat.le_succ_of_le (h17 pe hpe)⟩
    · first | exact hstv | exact hA
    · first | exact hstv | exact hB
    · first | exact hpin | exact Nat.le_succ_of_le h3n
    · first | exact hpin | exact Nat.le_succ_of_le h4n
    · dsimp only
      simp only [List.length_cons, List.length_map, List.length_take]
      omega
    · dsimp only
      intro r hr
      simp only [List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r0, hr0, rfl⟩
      · exact ⟨hpen, hpin, hm, hc⟩
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r0 (List.mem_of_mem_take hr0)
        exact ⟨r1.trans (Nat.le_succ N), r2.trans (Nat.le_succ N), r3, r4⟩
    · first | exact Nat.le_succ_of_le h8 | exact Nat.succ_le_succ h8
    · first
      | exact fun x hx => ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩
      | (dsimp only
         intro x hx
         simp only [List.mem_cons] at hx
         rcases hx with rfl | hx
         · exact ⟨hpen, hpin⟩
         · exact ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩)
    · dsimp only
      repeat' split
      all_goals first | exact Nat.le_succ_of_le h10 | exact Nat.succ_le_succ h10
    · dsimp only
      repeat' split
      all_goals first
        | exact fun x hx => ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩
        | (intro x hx
           simp only [List.mem_cons] at hx
           rcases hx with rfl | hx
           · exact ⟨hpen, hpin⟩
           · exact ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩)

/-- The lifted `postSendE2EC` (`Δ = 2 + 1`) over the one-row argument context. -/
noncomputable abbrev e0PostSendA (q : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [liftTy (Pt := Pt) (postSendInTy ℓ)]
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (postSendE2EC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2EIface (coinOnlyIface ℓ Pt)) q (2 + 1) (Γ := [postSendInTy ℓ]) .v0)

/-- **Post-send gs half** of the #25 send arm: the lifted `postSendE2EC` (`drSendC`, then
`e2eRecordE`) maps `E0GsFit e (N + 1)` to `E0GsFit (e + 1) (N + e0Grow)` with a ciphertext of
`aEnc` length `≤ 18 ℓ + 2^20`, at budget `16384 ℓ + 5 · 2^36`. -/
theorem ok_postSendE2EA {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (Γ := [liftTy (Pt := Pt) (postSendInTy ℓ)])
      (fun ρ => E0GsFit ℓ Pt e (N + 1) (envHd ρ).1)
      (e0PostSendA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
      (16384 * ℓ + 5 * 2 ^ 36) := by
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  dsimp only [e0PostSendA, postSendE2EC, liftCompCoins]
  refine ok_bind ctx0
    (Qa := fun _ (v : (liftTy (Pt := Pt) (postSendInTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) v.1)
    (Bc := 0) (Bk := 16384 * ℓ + 5 * 2 ^ 36) ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨a, ρ0⟩
    exact hP
  refine ok_bind ctx0
    (Qa := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (CryptoVerification.E2E.Costed.B 32))).denote) => GhostSnapTightW ℓ Pt (e + 1) y.1 ∧
      (aEnc ℓ Pt (.bytes 32) y.2).length ≤ 18 * ℓ + 2 ^ 20)
    (Bc := 0 + 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_drSendC ctx0 (epMax := e) (fits_le41 hw64 (by omega)) (by omega)
      (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl) (Γ := [postSendInTy ℓ, postSendInTy ℓ])
      ((pGet (e2eGsSt Expr.v0.fst) Expr.v0.snd.fst).pair
        (Expr.v0.snd.snd.fst.pair Expr.v0.snd.snd.snd.fst)) ?_
    refine ok_noOpE ctx0 _ rfl fun ρ hP _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, m, r, ic⟩, ρ0⟩
    have hG : E0GsFit ℓ Pt e (N + 1) g := hP.2
    cases p
    · exact hG.1
    · exact hG.2.1
  refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ?_
  rcases ρ with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨g, p, m, r, ic⟩, ρ0⟩⟩
  have hG : E0GsFit ℓ Pt e (N + 1) g := hP.1.2
  have hst : GhostSnapTightW ℓ Pt (e + 1) st' := hP.2.1
  have hct : (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 := hP.2.2
  have hG1 : E0GsFit ℓ Pt (e + 1) (N + 1) g := hG.mono (Nat.le_succ e) le_rfl
  have hc : (aEnc ℓ Pt (.bytes 32) ct').length ≤ e0Blob ℓ :=
    le_trans hct (by simp only [e0Blob]; omega)
  have hm : (aEnc ℓ Pt .plain m).length ≤ e0Blob ℓ := by
    rw [Computational.Proofs.WordRAM.Session.OuterDFPrngOps.aEnc_plain_len]; simp only [e0Blob]; omega
  have h3 : @LE.le ℕ _ g.2.2.2.2.1.1 (N + 1) := hG.2.2.2.2.1
  have h4 : @LE.le ℕ _ g.2.2.2.2.1.2 (N + 1) := hG.2.2.2.2.2.1
  have h1 : @LE.le ℕ _ g.2.2.2.1.1 (N + 1) := hG.2.2.1
  have h2 : @LE.le ℕ _ g.2.2.2.1.2 (N + 1) := hG.2.2.2.1
  refine ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
    fits_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
      (encPt := encPt) (lam := lam) hw64
      (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
        postSendInTy ℓ, postSendInTy ℓ]) q (2 + 1) hq (by norm_num)
      (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
      (.pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1))))
      (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1))))
      (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0))
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
       exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
       exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
       exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _,
       by
         cases p
         · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h3 1) (by omega))
         · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h4 1) (by omega))⟩
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sg_cmax)) _)
      (N := N + 1) (by omega) hG1⟩, hct, ?_⟩
  refine E0GsFit.mono (Pt := Pt) le_rfl (show N + 1 + 1 ≤ N + e0Grow by simp only [e0Grow]; omega)
    (e0Fit_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
      (encPt := encPt) (lam := lam)
      (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
        postSendInTy ℓ, postSendInTy ℓ]) q (2 + 1)
      (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
      (.pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1))))
      (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1))))
      (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0))
      (N := N + 1) hG1 hst
      (by cases p; exacts [Nat.le_succ_of_le h1, Nat.le_succ_of_le h2])
      (by cases p; exacts [Nat.succ_le_succ h3, Nat.succ_le_succ h4]) hm hc)

end SendGs

end Computational.Proofs.WordRAM.Session.SpkEpoch0SendGs
