/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmKCOK`, `ChArmKCOK`, `Fits` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`NextCandKCOK`, `PostKemKEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
-- proof-setup: allow-public-import (`finB` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
-- proof-setup: allow-public-import (`trArmB` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
-- proof-setup: allow-public-import (`X25519Pt` in exported Regime A/B witnesses)
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst1

/-!
# Transmit (`Tr`) & Challenge (`Ch`) Arm Handle-Fuel Closers (`HaltedKindSendArmClose`, #67)

Untrusted, proofs only (`std3` axioms, zero heartbeat or recursion-depth raises).

Pre-built handle-fuel budget closers and slot-to-handle `KCOK` upgrades for the halted Double
Ratchet transmit (`Tr`) and challenge (`Ch`) arms against the frozen per-handle budget
`51000 * (346 * q + 4275000)` (`= 17,646,000 * q + 218,025,000,000`) under `ℓ ≤ 999999`:

1. **Closed producer budget bounds at `compKindQueryCode17`:**
   * `drSendBds ℓ := 9000 * ℓ + 43,000,000,000` (`DrSendKCOK` stage call, `≤ 52.00B` at `ℓ = 999999`);
   * `candBound17 ℓ := 4000 * ℓ + 35,000,000,000` (`NextCandKCOK`, covering P4b's `nextCandB` +
     P3b-3/H3-helper's `honB` + H-A's `bFixK ≈ 31.15B` + `HaltedKindKem768ToQ`'s `375M`,
     `≤ 39.00B` at `ℓ = 999999`);
   * `bqBraidSend17 ℓ := 321 * (18 * ℓ + 2 ^ 22) + 12,000,000,000` and
     `postKemB17 ℓ q := bqBraidSend17 ℓ + (4000 * ℓ + 600,000,000)` (`PostKemKEOK`, matching SC3's
     `postKemB`, `≤ 23.72B` at `ℓ = 999999`).
   * Worst-case sum at `ℓ = 999999`: `114,724,348,812` (`52.62%` of the `218,025,000,000` constant
     room, leaving `103,300,651,188` constant slack + the full `17,646,000 * q` linear room).
2. **Budget closers (`trArmBudget17_close_le`, `chArmBudget17_close_le`, and `trArmB`/`finB` forms):**
   `6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000)` (and generalized over
   any `Bds ℓ ≤ drSendBds ℓ`).
3. **One-step `TrArmKCOK` / `ChArmKCOK` closers from producer slots (`trArmKCOK_close_of_slots`,
   `chArmKCOK_of_slots`, `chArmKCOK_close_of_slots`)** plus **Regime A (`w = 64`, `n = 2 ^ 20`,
   `ℓ ≤ 999999`) & Regime B (`w = 192`, `n = 2 ^ 130`, `ℓ = 999999`) witnesses**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmKCOK (chArmKCOK_of_drSend)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB
  finishSend_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK
  PostKemKEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof (trArmB
  trArmKCOK_of_slots)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

/-! ## §1. Closed `compKindQueryCode17` Producer Budget Envelopes -/

/-- Closed `DrSendKCOK` budget at `compKindQueryCode17` (`HaltedKindDrSendKCOKProof.drSendBds`). -/
@[expose] def drSendBds (ℓ : ℕ) : ℕ := 9000 * ℓ + 43000000000

/-- Upper envelope for `H-A`'s `bFixK ℓ Pt MP` (`≈ 31,152,595,200 ≤ 31,200,000,000`). -/
@[expose] def bFixKMax : ℕ := 31200000000

/-- Closed `NextCandKCOK` budget envelope at `compKindQueryCode17` (agreed with P4b: covers
`nextCandCondC ℓ + 2 * encRandC + honB` with `bFixK ≤ 31.2B` and sharp `kem768*` queries `375M`). -/
@[expose] def candBound17 (ℓ : ℕ) : ℕ := 4000 * ℓ + 35000000000

/-- Generic `compKindQueryCode17` `.spqrBraidSend` query budget at wire threshold `18 * ℓ + 2 ^ 22`
(`SC3`'s `xq17_spqrBraidSend_le`). -/
@[expose] def bqBraidSend17 (ℓ : ℕ) : ℕ := 321 * (18 * ℓ + 2 ^ 22) + 12000000000

/-- Closed `PostKemKEOK` budget at `compKindQueryCode17`, definitionally equal to `SC3`'s
`postKemB (bqBraidSend17 ℓ) ℓ q`. -/
@[expose] def postKemB17 (ℓ _q : ℕ) : ℕ := bqBraidSend17 ℓ + (4000 * ℓ + 600000000)

/-- Frozen per-handle budget target for the `Tr` and `Ch` arms (`51000 * (346 * q + 4275000)`). -/
@[expose] def sendArmHandleBudget (_ℓ q _qep : ℕ) : ℕ := 51000 * (346 * q + 4275000)

/-- Helper discharging `BCand ℓ q ≤ candBound17 ℓ` from `nextCandB` / `honB` / `bFixK` bounds. -/
theorem candB_le_candBound17 {ℓ Bcond BFix BqFS BqE1 BqV BqE2 BqD : ℕ}
    (hCond : Bcond ≤ 4000 * ℓ + 3400000000)
    (hFix : BFix ≤ bFixKMax)
    (hFS : BqFS ≤ 32000000) (hE1 : BqE1 ≤ 76000000) (hV : BqV ≤ 85000000)
    (hE2 : BqE2 ≤ 97000000) (hD : BqD ≤ 85000000) :
    Bcond + (BqFS + BqE1 + BqV + BFix + BqE2 + BqD + 2 ^ 20) ≤ candBound17 ℓ := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by decide
  rw [h20]
  unfold bFixKMax at hFix
  unfold candBound17
  omega

/-! ## §2. `Tr` and `Ch` Arm Handle-Fuel Closers (`trArmBudget17_close_le`, `chArmBudget17_close_le`) -/

/-- Parametric `Tr` / `Ch` arm budget closer over arbitrary `Bds`, `BCand`, `BPost` bounded by
their `compKindQueryCode17` closed envelopes. -/
theorem sendArmBudget17_close_of_le {Bds : ℕ → ℕ} {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hBds : Bds ℓ ≤ drSendBds ℓ)
    (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + Bds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) := by
  unfold drSendBds at hBds
  unfold candBound17 at hCand
  unfold postKemB17 bqBraidSend17 at hPost
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by decide
  rw [h22] at hPost
  omega

/-- **Transmit-arm handle-fuel closer (`trArmBudget17_close_le`)**: at `ℓ ≤ 999999`,
`6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000)`. -/
theorem trArmBudget17_close_le {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) :=
  sendArmBudget17_close_of_le hℓ le_rfl hCand hPost

/-- **Challenge-arm handle-fuel closer (`chArmBudget17_close_le`)**: at `ℓ ≤ 999999`,
`6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000)`. -/
theorem chArmBudget17_close_le {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) :=
  sendArmBudget17_close_of_le hℓ le_rfl hCand hPost

/-- `trArmB` wrapper form matching `HaltedKindTrArmKCOKProof.trArmKCOK_of_slots` directly. -/
theorem trArmB_close_le {Bds Wct : ℕ → ℕ} {BCand BPost : ℕ → ℕ → ℕ} {ℓ q qep : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hBds : Bds ℓ ≤ drSendBds ℓ)
    (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ) (finB BCand BPost) ℓ q qep ≤
      51000 * (346 * q + 4275000) := by
  have h := sendArmBudget17_close_of_le hℓ hBds hCand hPost
  dsimp only [trArmB, finB]
  omega

/-- `chArmKCOK_of_drSend` wrapper form matching `(6 + 0 + Bds ℓ) + finB BCand BPost ℓ q (Wct ℓ)`. -/
theorem chArmB_close_le {Bds Wct : ℕ → ℕ} {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hBds : Bds ℓ ≤ drSendBds ℓ)
    (hCand : BCand ℓ q ≤ candBound17 ℓ)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    (6 + 0 + Bds ℓ) + finB BCand BPost ℓ q (Wct ℓ) ≤
      51000 * (346 * q + 4275000) := by
  have h := sendArmBudget17_close_of_le hℓ hBds hCand hPost
  unfold finB
  omega

/-! ## §3. Slot-to-Handle `KCOK` Upgrades (`chArmKCOK_of_slots`, `trArmKCOK_close_of_slots`, `chArmKCOK_close_of_slots`) -/

section ArmClose

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **Challenge arm from the three producer slots** (exact `Ch`-arm twin of
`HaltedKindTrArmKCOKProof.trArmKCOK_of_slots`). -/
theorem chArmKCOK_of_slots (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ q _ => 6 + Bds ℓ + BCand ℓ q + BPost ℓ q) := by
  have h0 := chArmKCOK_of_drSend hSend
    (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom hℓ hCand hPost Wct) hPt
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  refine KCOK.conseq (h0 k q qep hcap hk hFq Γ P gsE shE argE Bin hin)
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?_
  dsimp only [finB]
  omega

/-- **Closed `TrArmKCOK` at `51000 * (346 * q + 4275000)`** from the three producer slots and their
closed budget bounds. -/
theorem trArmKCOK_close_of_slots (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBds : Bds ℓ ≤ drSendBds ℓ)
    (hCandB : ∀ q, BCand ℓ q ≤ candBound17 ℓ)
    (hPostB : ∀ q, BPost ℓ q ≤ postKemB17 ℓ q) :
    TrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom sendArmHandleBudget := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  have h0 := trArmKCOK_of_slots hℓ6 hPt hSend hCand hPost
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  exact KCOK.conseq (h0 k q qep hcap hk hFq Γ P gsE shE argE Bin hin)
    (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.add_le_add_left (trArmB_close_le hℓ hBds (hCandB q) (hPostB q)) Bin)

/-- **Closed `ChArmKCOK` at `51000 * (346 * q + 4275000)`** from the three producer slots and their
closed budget bounds. -/
theorem chArmKCOK_close_of_slots (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBds : Bds ℓ ≤ drSendBds ℓ)
    (hCandB : ∀ q, BCand ℓ q ≤ candBound17 ℓ)
    (hPostB : ∀ q, BPost ℓ q ≤ postKemB17 ℓ q) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom sendArmHandleBudget := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  have h0 := chArmKCOK_of_drSend hSend
    (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom hℓ6 hCand hPost Wct) hPt
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  exact KCOK.conseq (h0 k q qep hcap hk hFq Γ P gsE shE argE Bin hin)
    (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.add_le_add_left (chArmB_close_le hℓ hBds (hCandB q) (hPostB q)) Bin)

end ArmClose

/-! ## §4. Numeric Slack Audit & Regime A (`w = 64`) / Regime B (`w = 192`, `ℓ = 999999`) Witnesses -/

private theorem sendClose_x25519_hPt :
    ∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768 := by
  obtain ⟨k, hk, h⟩ := x25519Pt_fixed_width_le_512
  intro p
  rw [h p]
  omega

/-- Exact constant slack identity at `ℓ = 999999`, `q = 0`:
total envelope `114,724,348,812` + slack `103,300,651,188` = `218,025,000,000` (`51000 * 4275000`),
plus the untouched `17,646,000 * q` linear budget. -/
theorem sendArmClose_slack_lmax :
    6 + drSendBds 999999 + candBound17 999999 + postKemB17 999999 0 = 114724348812 ∧
    114724348812 + 103300651188 = 51000 * 4275000 := by
  decide

/-- **Regime A witness** (`w = 64`, `n = 2 ^ 20`, `ℓ ≤ 999999`, incl. `ℓ = 999999`). -/
theorem sendArmClose_regimeA_witness (ℓ : ℕ) (hℓ : ℓ ≤ 999999) :
    RAMWordWindow 64 ∧
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 20 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 34) ∧
    6 + drSendBds ℓ + candBound17 ℓ + postKemB17 ℓ (2 ^ 20) ≤
      51000 * (346 * 2 ^ 20 + 4275000) :=
  ⟨⟨by decide, by decide⟩, sendClose_x25519_hPt, le_rfl, by decide, by unfold Fits; decide,
    trArmBudget17_close_le (BCand := fun ℓ _ => candBound17 ℓ) (BPost := postKemB17) hℓ le_rfl
      le_rfl⟩

/-- **Regime B witness** (`w = 192`, `n = 2 ^ 130`, `k + 1 ≤ 2 ^ 144`, `ℓ = 999999`, zero wire-max
clamp). -/
theorem sendArmClose_regimeB_witness :
    RAMWordWindow 192 ∧
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 144 : ℕ) ≤ 2 ^ 144 ∧
    Fits 192 (2 ^ 130 + 2 ^ 130 + (2 ^ 144 - 1) + 2 ^ 34) ∧
    6 + drSendBds 999999 + candBound17 999999 + postKemB17 999999 (2 ^ 130) ≤
      51000 * (346 * 2 ^ 130 + 4275000) :=
  ⟨⟨by decide, by decide⟩, sendClose_x25519_hPt, le_rfl, le_rfl, by unfold Fits; decide,
    trArmBudget17_close_le (BCand := fun ℓ _ => candBound17 ℓ) (BPost := postKemB17) (by decide)
      le_rfl le_rfl⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
