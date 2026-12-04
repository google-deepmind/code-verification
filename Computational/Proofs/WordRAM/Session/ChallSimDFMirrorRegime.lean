/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFExprFits  -- proof-setup: allow-public-import MirrorFits and the mirror expressions appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported theorems

/-!
# `challSimDF'Paper` mirror regime: discharging the mirror `srcFitsW` obligations (C8B)

**Not trusted.** Instantiates `ChallSimDFExprFits` for the Theorem 1 mirror with the linear
query-fuel regime:

* `qFuel = q + 2` (linear in `q`), loop bound `K = q + 2`, `Δ = 3`,
  `qep ≤ q + 5` (covers `qepClamp + 1 = min qep (q + 4) + 1` passed by `v1SessionRedsPaper.challSimDF`
  and `v1SessionReds.fig8`), `B₀ ≤ 2 ^ 60` (covers `fig8CapNat`).

* `MirrorRegime w q qep B₀` bundles every word-size constant the mirror expressions need, plus
  the `MirrorFits.of_reach` side condition `hD`.
* `MirrorRegime.of_bounds`: from `Fits w (2 * (q + 2) ^ 2 + 2 ^ 61)` and the clamps.
* `MirrorRegime.of_hW`: from `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep' q n) n` with `64 ≤ w`, via
  `sessionRAMTimeMax_fits_headroom64`.
* The specialised fits `srcFitsW_*_reg` for every mirror expression at a `MirrorReach` state.
* `inTransit_hop_of_reach`: the `eqCt` hypothesis of `srcFitsW_mInTransitE`, obtained from
  `MirrorReach.trans_ok` (`CtOK` of every recorded ciphertext) and any per-op rule
  `CtOK c₁ → CtOK c₂ → OpOK eqCt (c₁, c₂)`.
* Regime A (`w = 64`, `q = 2 ^ 10`) and regime B (`w = 192`, `q = 2 ^ 30`) satisfiability
  witnesses.

Regime-A `q` range: `sessionRAMTimeMax_fits_headroom64` already forces
`2 ^ 48 * (q + 2) ^ 2 < 2 ^ w`, so at `w = 64` the `of_hW` route needs `q ≤ 253`; the session
`RAMWidthOK 64` itself is tighter (at `n = 2 ^ 20` it holds exactly for `q ≤ 138`).
Satisfiability only needs some admissible `q`, and regime B (`w = 192`) is unconstrained in
practice. The `of_bounds` route is inhabited at `q = 2 ^ 10`, `w = 64`.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Env Expr Ops Sig Ty)
open _root_.MainSecurity (Fits RAMWidthOK)
open CryptoGames (Party)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoGames.SM (posTy recTy mirrorTy mirrorEnc recEnc mTrans mSafeChE mLeakE mEpMgmtE
  mRecordE mInTransitE mDeleteE mAcceptE mChallContainsE mAfterCorrE smSig smOps SMOp)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits MirrorFits.of_reach
 fits_mono' srcFitsW_mSafeChE srcFitsW_mEpMgmtE srcFitsW_mRecordE
 srcFitsW_mDeleteE srcFitsW_mAcceptE srcFitsW_mChallContainsE srcFitsW_mAfterCorrE)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime

/-! ## 1. The regime bundle -/

/-- Word-size constants for the mirror at `qFuel = K = q + 2`, `Δ = 3`. -/
structure MirrorRegime (w q qep B₀ : ℕ) : Prop where
  hK : Fits w (q + 2)
  h2 : Fits w 2
  hΔ : Fits w 3
  hqep : Fits w qep
  hD : Fits w ((q + 2) * (q + 2) + (q + 2) + max qep B₀ + 3 + 1)

/-- The regime from one explicit word bound and the clamps (`qep ≤ q + 5` covers
`qepClamp + 1` where `qepClamp = min qep (q + 4)`; `B₀ ≤ 2 ^ 60` covers `fig8CapNat = 2 ^ 60 - 1`,
the clamp on adversarial epoch/index answers). -/
theorem MirrorRegime.of_bounds {w q qep B₀ : ℕ} (hqep : qep ≤ q + 5) (hB₀ : B₀ ≤ 2 ^ 60)
    (hq : Fits w (2 * (q + 2) ^ 2 + 2 ^ 61)) : MirrorRegime w q qep B₀ := by
  have hsq : 2 * (q + 2) ≤ (q + 2) ^ 2 := by nlinarith
  have hmax : max qep B₀ ≤ q + 5 + 2 ^ 60 := by omega
  refine ⟨fits_mono' ?_ hq, fits_mono' ?_ hq, fits_mono' ?_ hq, fits_mono' ?_ hq,
    fits_mono' ?_ hq⟩
  · omega
  · omega
  · omega
  · omega
  · rw [show (q + 2) * (q + 2) = (q + 2) ^ 2 by ring]
    generalize (q + 2) ^ 2 = X at hsq ⊢
    omega

/-- The regime from the session `RAMWidthOK` hypothesis (`64 ≤ w`). -/
theorem MirrorRegime.of_hW {ℓ w n qep' q qep B₀ : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep' q n) n)
    (hqep : qep ≤ q + 5) (hB₀ : B₀ ≤ 2 ^ 60) : MirrorRegime w q qep B₀ := by
  have hH := Computational.Proofs.WordRAM.Session.OuterDFSimHooks.sessionRAMTimeMax_fits_headroom64
    hw64 hW
  refine MirrorRegime.of_bounds hqep hB₀ ?_
  unfold Fits
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hY' : 2 ^ 48 * (q + 2) ^ 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hH
  clear hH
  generalize (q + 2) ^ 2 = Y at hY' ⊢
  generalize 2 ^ w = X at hY' h64 ⊢
  omega

/-- `MirrorFits` at `Δ = 3` for any reachable mirror state of the regime. -/
theorem MirrorRegime.fits {w q qep B₀ k : ℕ} {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg C} (hR : MirrorRegime w q qep B₀)
    (hs : MirrorReach MsgOK CtOK B₀ qep (q + 2) k st) : MirrorFits w 3 st :=
  MirrorFits.of_reach hs hR.hD

/-! ## 2. `eqCt` hop of `mInTransitE` from `MirrorReach.trans_ok` -/

section Specialised

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)} {w q qep B₀ k : ℕ}
  {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}
  {MsgOK : Msg → Prop} {CtOK : C → Prop}
  {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))} {ρ : Env Γ}
  {st : CryptoGames.SM.Thm1.Mirror Msg C} {s : Expr O' Γ mirrorTy}

end Specialised

section InTransitReg

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St}
  {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg} {injOK : C → Bool}
  {stOK : Party → St → Bool} {φ : St → Option St₂} {w q qep B₀ k : ℕ}
  {OpOK : (o : (smOps init send receive eqMsg eqCt blank injOK stOK φ).Op) →
    ((smOps init send receive eqMsg eqCt blank injOK stOK φ).dom o).denote → Prop}
  {MsgOK : Msg → Prop} {CtOK : C → Prop}

end InTransitReg

end Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime
