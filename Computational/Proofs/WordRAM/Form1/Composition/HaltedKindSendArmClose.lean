/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmKCOK`, `ChArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`NextCandKCOK`, `PostKemKEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr
import Computational.Proofs.WordRAM.Form1.Composition.Inst1

/-!
# Transmit (`Tr`) & Challenge (`Ch`) Arm Handle-Fuel Closers (`HaltedKindSendArmClose`, #67)

Untrusted, proofs only. Closes `TrArmKCOK` and `ChArmKCOK` against the frozen per-handle budget
`sendArmHandleBudget _ q _ = 51000 * (346 * q + 4275000)` under `ℓ ≤ 999999`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB
  finishSend_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK
  PostKemKEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof (trArmB
  trArmKCOK_of_slots)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr (chArmKCOK_of_drSend)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

/-- Closed `DrSendKCOK` budget at `compKindQueryCode17`. -/
@[expose] def drSendBds (ℓ : ℕ) : ℕ := 9000 * ℓ + 43000000000

/-- Upper envelope for `bFixK`. -/
@[expose] def bFixKMax : ℕ := 31200000000

/-- Closed `NextCandKCOK` budget envelope at `compKindQueryCode17`. -/
@[expose] def candBound17 (ℓ : ℕ) : ℕ := 4000 * ℓ + 35000000000

/-- Generic `compKindQueryCode17` `.spqrBraidSend` query budget at `18 * ℓ + 2 ^ 22`. -/
@[expose] def bqBraidSend17 (ℓ : ℕ) : ℕ := 321 * (18 * ℓ + 2 ^ 22) + 12000000000

/-- Closed `PostKemKEOK` budget at `compKindQueryCode17`. -/
@[expose] def postKemB17 (ℓ _q : ℕ) : ℕ := bqBraidSend17 ℓ + (4000 * ℓ + 600000000)

/-- Frozen per-handle budget target for the `Tr` and `Ch` arms. -/
@[expose] def sendArmHandleBudget (_ℓ q _qep : ℕ) : ℕ := 51000 * (346 * q + 4275000)

private theorem sendArmBudget17_close_of_le {Bds : ℕ → ℕ} {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999) (hBds : Bds ℓ ≤ drSendBds ℓ) (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + Bds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) := by
  unfold drSendBds at hBds; unfold candBound17 at hCand; unfold postKemB17 bqBraidSend17 at hPost
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by decide
  rw [h22] at hPost; omega

/-- **Challenge-arm handle-fuel closer (`chArmBudget17_close_le`)**. -/
theorem chArmBudget17_close_le {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999) (hCand : BCand ℓ q ≤ candBound17 ℓ) (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) :=
  sendArmBudget17_close_of_le hℓ le_rfl hCand hPost

section ArmClose

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **Closed `TrArmKCOK` at `51000 * (346 * q + 4275000)`**. -/
theorem trArmKCOK_close_of_slots (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ} (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBds : Bds ℓ ≤ drSendBds ℓ) (hCandB : ∀ q, BCand ℓ q ≤ candBound17 ℓ)
    (hPostB : ∀ q, BPost ℓ q ≤ postKemB17 ℓ q) :
    TrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom sendArmHandleBudget := by
  have h0 := trArmKCOK_of_slots (by omega) hPt hSend hCand hPost
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hle := sendArmBudget17_close_of_le hℓ hBds (hCandB q) (hPostB q)
  exact KCOK.conseq (h0 k q qep hcap hk hFq Γ P gsE shE argE Bin hin)
    (fun _ h _ => h) (fun _ _ _ _ h => h)
    (by dsimp only [trArmB, finB, sendArmHandleBudget]; omega)

/-- **Closed `ChArmKCOK` at `51000 * (346 * q + 4275000)`**. -/
theorem chArmKCOK_close_of_slots (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ} (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBds : Bds ℓ ≤ drSendBds ℓ) (hCandB : ∀ q, BCand ℓ q ≤ candBound17 ℓ)
    (hPostB : ∀ q, BPost ℓ q ≤ postKemB17 ℓ q) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom sendArmHandleBudget := by
  have h0 := chArmKCOK_of_drSend hSend
    (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom (by omega) hCand hPost Wct) hPt
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hle := sendArmBudget17_close_of_le hℓ hBds (hCandB q) (hPostB q)
  exact KCOK.conseq (h0 k q qep hcap hk hFq Γ P gsE shE argE Bin hin)
    (fun _ h _ => h) (fun _ _ _ _ h => h)
    (by dsimp only [finB, sendArmHandleBudget]; omega)

end ArmClose

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
