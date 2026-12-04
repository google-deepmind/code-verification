/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmKCOK`, `trArmB`, `finB` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
-- proof-setup: allow-public-import (`postKemB`, `SpqrQryOK`, `compKindQueryCode17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK
-- proof-setup: allow-public-import (`sendArmHandleBudget`, `drSendBds` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
-- proof-setup: allow-public-import (`nextCandB`, `bFixK`, `hxEqW`, `honestExch_kcok_xq17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindTrAux
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Closed transmit arm (`HaltedKindTrArmClose`, #67 Tr, P3b-2)

Untrusted, proofs only.

Closes `TrArmKCOK` from the three producer slots (`DrSendKCOK`, `NextCandKCOK`, `PostKemKEOK`)
via `trArmKCOK_of_slots`, and gives closed (no `Prop` binder) Regime A / Regime B witnesses for
the remaining numeric premises: `hPt` at `X25519Pt`, `ℓ = 999999 < 10 ^ 6`, and the arm's
`Fits w (q + qep + k + 2 ^ 34)` / `cap ≤ 2 ^ 17` / `k + 1 ≤ 2 ^ 144` premises at
`w = 64, n = 2 ^ 20` and `w = 192, n = 2 ^ 130`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK (postKemB postKem_keok
  xq17_spqrBraidSend_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof (trArmB trArmKCOK_of_slots)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindTrAux (bFixK bqKem768Decaps17
  bqKem768Encaps1_17 bqKem768Encaps2_17 bqKem768FromSeed17 bqKem768ValidPk17 encRandC errInitE
  finalE fix1275KCOK_of_hPt honestExch_kcok_xq17 hxEqW initSwapE nextCandB nextCandCondC
  nextCandKCOK_of)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed)
open _root_.ReductionDsl (Expr AtomicPureOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose (sendArmHandleBudget
  candBound17 trArmKCOK_close_of_slots)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof (drSendKCOK_17_true)

/-! ## Witnesses -/

/-- `hPt` at `Pt := X25519Pt`. -/
theorem trArm_hPt_x25519 :
    ∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768 := by
  obtain ⟨k, hk, h⟩ :=
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.x25519Pt_fixed_width_le_512
  intro p
  rw [h p]
  omega

/-- **Regime A witness** (`w = 64`, `n = 2 ^ 20`, `ℓ = 999999`, `cap = 2 ^ 17`):
`hPt` at `X25519Pt`, `hℓ`, and the `TrArmKCOK` premises at `q, qep, k ≤ 2 ^ 20`. -/
theorem trArm_regimeA_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 20 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 34) :=
  ⟨trArm_hPt_x25519, by decide, le_refl _, by decide, by unfold Fits; decide⟩

/-- **Regime B witness** (`w = 192`, `n = 2 ^ 130`, `k + 1 ≤ 2 ^ 144`, `ℓ = 999999`,
`cap = 2 ^ 17`): `hPt` at `X25519Pt`, `hℓ`, and the `TrArmKCOK` premises. -/
theorem trArm_regimeB_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 144 - 1 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 192 (2 ^ 130 + 2 ^ 130 + (2 ^ 144 - 1) + 2 ^ 34) :=
  ⟨trArm_hPt_x25519, by decide, le_refl _, by decide, by unfold Fits; decide⟩

/-! ## `PostKem` slot at the concrete query code -/

/-- Closed `.spqrBraidSend` query premise at `qc := compKindQueryCode17`, `Q_dom := fun _ _ => True`
(SC3's `xq17_spqrBraidSend_le`). -/
theorem trArm_hBraid17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrBraidSend (18 * ℓ + 2 ^ 22) (321 * (18 * ℓ + 2 ^ 22) + 12000000000) :=
  fun x hx => ⟨xq17_spqrBraidSend_le S ℓ w Pt MP hWin x hx, trivial⟩

/-- **Transmit arm from `DrSend` + `NextCand`** at `qc := compKindQueryCode17`,
`Q_dom := fun _ _ => True`, with the `PostKem` slot closed (`postKem_keok` + `trArm_hBraid17`). -/
theorem trArmKCOK_of_drSend_cand (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Bds Wct)
    {BCand : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) BCand) :
    TrArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ)
        (finB BCand (postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000)))) :=
  trArmKCOK_of_slots hℓ hPt hSend hCand
    (postKem_keok S ℓ Pt MP w hWin cap _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin))

/-! ## `NextCand` slot at the concrete query code -/

/-- `HonestExch` budget at `qc := compKindQueryCode17` (H3-helper's `honestExch_kcok_xq17` at
H-A's `bFixK`). -/
@[expose] def trArmBHon (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) : ℕ :=
  bqKem768FromSeed17 + bqKem768Encaps1_17 + bqKem768ValidPk17 + bFixK ℓ Pt MP +
    (bqKem768Encaps2_17 + bqKem768Decaps17 + hxEqW)

/-- **Closed `NextCandKCOK` at `qc17`** (H-A's `fix1275KCOK_of_hPt`, H3-helper's
`honestExch_kcok_xq17`, P4b's `nextCandKCOK_of`). -/
theorem trArm_nextCand17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    NextCandKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (nextCandB (trArmBHon ℓ Pt MP)) :=
  nextCandKCOK_of S ℓ Pt MP w hWin cap _ _ _
    (honestExch_kcok_xq17 S ℓ Pt MP w hWin cap (fix1275KCOK_of_hPt hPt))

/-- **Transmit arm from `DrSend` alone** at `qc := compKindQueryCode17`, `Q_dom := fun _ _ => True`
(`PostKem` and `NextCand` slots closed). -/
theorem trArmKCOK_of_drSend (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Bds Wct) :
    TrArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ)
        (finB (nextCandB (trArmBHon ℓ Pt MP))
          (postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000)))) :=
  trArmKCOK_of_drSend_cand S ℓ Pt MP w hWin cap hℓ hPt hSend
    (trArm_nextCand17 S ℓ Pt MP w hWin cap hPt)

/-- `bFixK` envelope (`≈ 31,152,595,200 ≤ 31,200,000,000 = bFixKMax`). -/
theorem trArm_bFixK_le (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    bFixK ℓ Pt MP ≤ 31200000000 := by
  unfold bFixK
  simp only [errInitE, initSwapE, finalE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  dsimp only [ReductionDsl.atomicE2EOps, ReductionDsl.atomicAdapterOps, ReductionDsl.Ops.sum,
    ReductionDsl.atomicPureOps, Sum.elim, AtomicPureOp.cost]
  decide

/-- Closed `NextCand` budget at `qc17`: `nextCandB (trArmBHon ℓ Pt MP) ℓ q ≤ 4000 * ℓ + 35e9`
(HLAY's `candBound17`). -/
theorem trArm_candB_le (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ) :
    nextCandB (trArmBHon ℓ Pt MP) ℓ q ≤ 4000 * ℓ + 35000000000 := by
  have h := trArm_bFixK_le ℓ Pt MP
  unfold nextCandB nextCandCondC encRandC trArmBHon bqKem768FromSeed17 bqKem768Encaps1_17
    bqKem768ValidPk17 bqKem768Encaps2_17 bqKem768Decaps17 hxEqW
  omega

/-- **Transmit arm at the frozen per-handle budget** `51000 * (346 * q + 4275000)` from `DrSend`
alone (`NextCand`, `PostKem` closed; HLAY's `trArmKCOK_close_of_slots`). -/
theorem trArmKCOK_close_of_drSend (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Bds Wct)
    (hBds : Bds ℓ ≤ HaltedKindSendArmClose.drSendBds ℓ) :
    TrArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget :=
  trArmKCOK_close_of_slots hℓ hPt hSend (trArm_nextCand17 S ℓ Pt MP w hWin cap hPt)
    (postKem_keok S ℓ Pt MP w hWin cap _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin)) hBds
    (fun q => by unfold candBound17; exact trArm_candB_le ℓ Pt MP q) (fun _ => le_rfl)

/-! ## Unconditional transmit arm (`DrSend` M2 plugged) -/

/-- **Unconditional `TrArmKCOK`** at `qc := compKindQueryCode17`, `Q_dom := fun _ _ => True`, at the
frozen per-handle budget `51000 * (346 * q + 4275000)` (C7C-PF's `drSendKCOK_17_true`). -/
theorem trArmKCOK_17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    TrArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget :=
  trArmKCOK_close_of_drSend S ℓ Pt MP w hWin cap hℓ hPt
    (drSendKCOK_17_true hWin (by omega) hcap hPt) le_rfl

/-- **Closed `TrArmKCOK`** (no `Prop` binders) at `Pt := X25519Pt`, `ℓ = 999999`, `cap = 2 ^ 17`. -/
theorem trArmKCOK_17_x25519 (S : Setup) [DecidableEq CryptoGames.RFC7748.X25519Pt]
    [Zero CryptoGames.RFC7748.X25519Pt] [Inhabited CryptoGames.RFC7748.X25519Pt]
    (MP : ModelPrimArgs 999999 CryptoGames.RFC7748.X25519Pt) (w : ℕ) (hWin : RAMWordWindow w) :
    TrArmKCOK S 999999 CryptoGames.RFC7748.X25519Pt MP w hWin (2 ^ 17)
      (compKindQueryCode17 S 999999 CryptoGames.RFC7748.X25519Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) sendArmHandleBudget :=
  trArmKCOK_17 S 999999 _ MP w hWin (2 ^ 17) le_rfl (by decide) trArm_hPt_x25519

/-- **Closed Regime A `TrArmKCOK`** (`w = 64`, no `Prop` binders). -/
theorem trArmKCOK_17_regimeA (S : Setup) [DecidableEq CryptoGames.RFC7748.X25519Pt]
    [Zero CryptoGames.RFC7748.X25519Pt] [Inhabited CryptoGames.RFC7748.X25519Pt]
    (MP : ModelPrimArgs 999999 CryptoGames.RFC7748.X25519Pt) :
    TrArmKCOK S 999999 CryptoGames.RFC7748.X25519Pt MP 64 ⟨by decide, by decide⟩ (2 ^ 17)
      (compKindQueryCode17 S 999999 CryptoGames.RFC7748.X25519Pt MP 64
        (hwPos ⟨by decide, by decide⟩) (hwFour ⟨by decide, by decide⟩))
      (fun _ _ => True) sendArmHandleBudget :=
  trArmKCOK_17_x25519 S MP 64 ⟨by decide, by decide⟩

/-- **Closed Regime B `TrArmKCOK`** (`w = 192`, no `Prop` binders). -/
theorem trArmKCOK_17_regimeB (S : Setup) [DecidableEq CryptoGames.RFC7748.X25519Pt]
    [Zero CryptoGames.RFC7748.X25519Pt] [Inhabited CryptoGames.RFC7748.X25519Pt]
    (MP : ModelPrimArgs 999999 CryptoGames.RFC7748.X25519Pt) :
    TrArmKCOK S 999999 CryptoGames.RFC7748.X25519Pt MP 192 ⟨by decide, by decide⟩ (2 ^ 17)
      (compKindQueryCode17 S 999999 CryptoGames.RFC7748.X25519Pt MP 192
        (hwPos ⟨by decide, by decide⟩) (hwFour ⟨by decide, by decide⟩))
      (fun _ _ => True) sendArmHandleBudget :=
  trArmKCOK_17_x25519 S MP 192 ⟨by decide, by decide⟩

/-! ## `hAsm` feed (`BTr = BCh = sendArmHandleBudget`) -/

/-- `hTr` / `hCh` for A1p's `hAsm`: with `BTr = BCh := sendArmHandleBudget` (the budget at which
`trArmKCOK_17` / `ChArmKCOK` close), the arm term is exactly the frozen per-handle envelope. -/
theorem sendArmHandleBudget_asm_le (ℓ q qep : ℕ) :
    sendArmHandleBudget ℓ q qep ≤ 51000 * (346 * q + 4275000) :=
  le_rfl

/-- `TrArmKCOK` at A1p's `cap = 2 ^ 17`, `Q_dom := True`, from `hPtW`-style `Pt` width (`≤ 768`). -/
theorem trArmKCOK_17_cap17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    TrArmKCOK S ℓ Pt MP w hWin (2 ^ 17)
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget :=
  trArmKCOK_17 S ℓ Pt MP w hWin (2 ^ 17) (by omega) (by decide) hPt

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
