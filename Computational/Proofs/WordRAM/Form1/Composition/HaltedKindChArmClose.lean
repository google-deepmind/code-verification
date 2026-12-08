/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ChArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`finB`, `nextCandB`, `trArmBHon`, `postKemB` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
-- proof-setup: allow-public-import (`finB` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
-- proof-setup: allow-public-import (`drSendBds`, `sendArmHandleBudget` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr

/-!
# Closed challenge arm (`HaltedKindChArmClose`, #67 Ch, P3b-3)

Untrusted, proofs only.

Closes the shared finish tail of `ChArmKCOK` at `qc := compKindQueryCode17`,
`Q_dom := fun _ _ => True`: `finishSend_kcok` fed with P3b-2's closed `trArm_nextCand17`
(`NextCandKCOK`) and `postKem_keok` + `trArm_hBraid17` (`PostKemKEOK`), then
`chArmKCOK_of_drSend`. Only `DrSendKCOK` stays open. Closed (no `Prop` binder) Regime A / B
witnesses discharge the remaining numeric premises (`hPt` at `X25519Pt`, `hℓ`, and the
`ChArmKCOK` premises `cap ≤ 2 ^ 17`, `k + 1 ≤ 2 ^ 144`, `Fits w (q + qep + k + 2 ^ 34)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB
  finishSend_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK (postKemB postKem_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Tr (bFixK nextCandB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose (trArmBHon
  trArm_bFixK_le trArm_candB_le trArm_nextCand17 trArm_hBraid17 trArm_hPt_x25519)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr (chArmKCOK_of_drSend)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose (drSendBds candBound17
  postKemB17 bqBraidSend17 sendArmHandleBudget chArmKCOK_close_of_slots)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof (drSendKCOK_17_true)

/-! ## Witnesses -/

/-- **Regime A witness** (`w = 64`, `n = 2 ^ 20`, `ℓ = 999999`, `cap = 2 ^ 17`):
`hPt` at `X25519Pt`, `hℓ`, and the `ChArmKCOK` premises at `q, qep, k ≤ 2 ^ 20`. -/
theorem chArm_regimeA_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 20 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 34) :=
  ⟨trArm_hPt_x25519, by decide, le_refl _, by decide, by unfold Fits; decide⟩

/-- **Regime B witness** (`w = 192`, `n = 2 ^ 130`, `k + 1 ≤ 2 ^ 144`, `ℓ = 999999`,
`cap = 2 ^ 17`): `hPt` at `X25519Pt`, `hℓ`, and the `ChArmKCOK` premises. -/
theorem chArm_regimeB_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 144 - 1 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 192 (2 ^ 130 + 2 ^ 130 + (2 ^ 144 - 1) + 2 ^ 34) :=
  ⟨trArm_hPt_x25519, by decide, le_refl _, by decide, by unfold Fits; decide⟩

/-! ## Finish tail at the concrete query code -/

/-- **Closed `FinishSendKCOK` at `qc17`** (`finishSend_kcok` with `trArm_nextCand17` and
`postKem_keok` + `trArm_hBraid17`), for any ct cap `Wct`. -/
theorem chArm_finishSend17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (Wct : ℕ → ℕ) :
    FinishSendKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Wct
      (finB (nextCandB (trArmBHon ℓ Pt MP))
        (postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000))) :=
  finishSend_kcok S ℓ Pt MP w hWin cap _ _ hℓ (trArm_nextCand17 S ℓ Pt MP w hWin cap hPt)
    (postKem_keok S ℓ Pt MP w hWin cap _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin)) Wct

/-- **Challenge arm from `DrSend` alone** at `qc := compKindQueryCode17`,
`Q_dom := fun _ _ => True` (finish tail closed). -/
theorem chArmKCOK_of_drSend17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Bds Wct) :
    ChArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (fun ℓ' q _ => (6 + 0 + Bds ℓ') +
        finB (nextCandB (trArmBHon ℓ Pt MP))
          (postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000)) ℓ' q (Wct ℓ')) :=
  chArmKCOK_of_drSend hSend (chArm_finishSend17 S ℓ Pt MP w hWin cap hℓ hPt Wct) hPt

/-! ## Closed budget at the frozen per-handle target -/

/-- H-A's `bFixK` is at most HLAY's envelope `31.2e9` (`= 31,152,595,200`). -/
theorem bFixK_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) :
    bFixK ℓ Pt MP ≤ 31200000000 :=
  trArm_bFixK_le ℓ Pt MP

/-- The closed `NextCand` budget `nextCandB (trArmBHon ℓ Pt MP)` fits `candBound17`. -/
theorem nextCand17_le_candBound17 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (q : ℕ) : nextCandB (trArmBHon ℓ Pt MP) ℓ q ≤ candBound17 ℓ :=
  trArm_candB_le ℓ Pt MP q

/-- The closed `PostKem` budget fits `postKemB17`. -/
theorem postKem17_le_postKemB17 (ℓ q : ℕ) :
    postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000) ℓ q ≤ postKemB17 ℓ q :=
  le_of_eq rfl

/-- **Closed `ChArmKCOK` at the frozen per-handle budget `51000 * (346 * q + 4275000)`** at
`qc := compKindQueryCode17`, `Q_dom := fun _ _ => True`, from `DrSendKCOK` at budget
`Bds ℓ ≤ drSendBds ℓ` (HLAY's `chArmKCOK_close_of_slots` with the closed `NextCand` / `PostKem`
slots). -/
theorem chArmKCOK17_close_of_drSend (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) Bds Wct)
    (hBds : Bds ℓ ≤ drSendBds ℓ) :
    ChArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget :=
  chArmKCOK_close_of_slots hℓ hPt hSend (trArm_nextCand17 S ℓ Pt MP w hWin cap hPt)
    (postKem_keok S ℓ Pt MP w hWin cap _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin)) hBds
    (nextCand17_le_candBound17 ℓ Pt MP) (postKem17_le_postKemB17 ℓ)

/-- **Fully closed `ChArmKCOK`** at `qc := compKindQueryCode17`, `Q_dom := fun _ _ => True`, and
the frozen per-handle budget `51000 * (346 * q + 4275000)`: `chArmKCOK17_close_of_drSend` fed with
the closed `DrSendKCOK` M2 (`drSendKCOK_17_true`, budget `drSendBds`). The numeric premises are
discharged at Regime A / B by `chArm_regimeA_witness` / `chArm_regimeB_witness`. -/
theorem chArmKCOK17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ChArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget :=
  chArmKCOK17_close_of_drSend S ℓ Pt MP w hWin cap hℓ hPt
    (drSendKCOK_17_true hWin (by omega) hcap hPt) (le_of_eq rfl)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose
