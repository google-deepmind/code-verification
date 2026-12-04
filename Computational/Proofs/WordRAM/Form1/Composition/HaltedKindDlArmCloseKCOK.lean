/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DlArmKCOK`, `DrReceiveKCOK`, `SpqrQryOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK -- proof-setup: allow-public-import (`dlBraidW`, `dlPostB` in exported statements)

/-!
# Deliver arm `KCOK`, closed bound (`HaltedKindDlArmCloseKCOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only. Wires `dlArmKCOK_of` to the post-tracker leaf `kemOnDeliverPost_keok`
(`Bpost q = dlPostB ℓ q Bq`, braid premise at width `dlBraidW ℓ + 2^21`), and gives the closed
arithmetic witness against P7's `346 * qInst + 4275000` handle-cost lower bound (`× 51000`), with the
`DrReceiveKCOK` per-bit term `201 * Wc` kept separate.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (DlArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (dlCBw)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK (DlPostOK dlArmB
  dlArmB_eq dlArmKCOK_of dlArm_perq_regimeA_l6)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK (dlRebC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK (dlArgC dlBraidW dlPostB
  kemOnDeliverPost_keok)

section Wire

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- `DlPostOK` at `Bpost q = dlPostB ℓ q Bq`, from the braid-receive query premise. -/
theorem dlPostOK_of (Bq : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq) :
    DlPostOK S ℓ Pt MP w hWin cap qc Q_dom (fun q => dlPostB ℓ q Bq) :=
  fun k q hcap _ hFq Γ P qBE jOptE rrOptE trE Bin hin =>
    kemOnDeliverPost_keok Bq hPt hℓ hQry k q hcap hFq Γ P qBE jOptE rrOptE trE Bin hin

/-- **Deliver arm `KCOK`** at `dlArmB w Bdr (dlPostB ℓ · Bq)`, from `DrReceiveKCOK Bdr` and the
braid-receive query premise at width `dlBraidW ℓ + 2^21`. -/
theorem dlArmKCOK_close (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6)
    (Bdr : ℕ → ℕ) (Bq : ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq) :
    DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (dlArmB w Bdr (fun q => dlPostB ℓ q Bq)) :=
  dlArmKCOK_of hPt Bdr _ hDr (dlPostOK_of Bq hPt hℓ hQry)

end Wire

/-! ### Closed arithmetic witness

At `ℓ ≤ 999999`, `64 ≤ w`, with `Bdr Wc ≤ 201 * Wc + 146433155060` (`drReceiveBudget17`'s constant
part at `ℓ = 999999`) and `Bq ≤ 14974213015` (`BqBraid17 ℓ (dlBraidW ℓ)` at `ℓ = 999999`):
`dlArmB ≤ 51000 * (346 * q + 4275000) + 201 * Wc`. Per-`q`: `≤ 7787950 ≤ 17646000`; constant:
`≤ 169065652881 ≤ 218025000000`. -/

/-- `dlPostB`'s constant part at `ℓ ≤ 999999`. -/
theorem dlPostB_le {ℓ q Bq : ℕ} (hℓ : ℓ ≤ 999999) :
    dlPostB ℓ q Bq ≤ 7658284800 + Bq := by
  unfold dlPostB dlArgC dlRebC
  omega

/-- **Closed Deliver-arm bound** (abstract `Bdr`/`Bq` constants, discharged from KIT-R's
`drReceiveBudget17` / `BqBraid17` at assembly). -/
theorem dlArmB_close_le {w ℓ q Wc Bq : ℕ} (Bdr : ℕ → ℕ) (hw : 64 ≤ w) (hℓ : ℓ ≤ 999999)
    (hBdr : Bdr Wc ≤ 201 * Wc + 146433155060) (hBq : Bq ≤ 14974213015) :
    dlArmB w Bdr (fun q => dlPostB ℓ q Bq) ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc := by
  rw [dlArmB_eq]
  have h1 := dlArm_perq_regimeA_l6 hw hℓ
  have h2 : q * (2 * dlCBw w (2 * ℓ + 130000) + 100) ≤ q * 7787950 := Nat.mul_le_mul_left q h1
  have h3 := dlPostB_le (q := q) (Bq := Bq) hℓ
  omega

/-- **Witness, Regime A** (`w = 64`, `Wc = n = 2^20`, `ℓ = 999999`): closed instance of
`dlArmB_close_le`. -/
theorem dlArmB_close_regimeA {q : ℕ} :
    dlArmB 64 (fun Wc => 201 * Wc + 146433155060) (fun q => dlPostB 999999 q 14974213015) 999999
        q (2 ^ 20) ≤
      51000 * (346 * q + 4275000) + 201 * 2 ^ 20 :=
  dlArmB_close_le (fun Wc => 201 * Wc + 146433155060) (by decide) (le_refl _) (le_refl _)
    (le_refl _)

/-- **Witness, Regime B** (`w = 192`, `Wc = n = 2^130`, `ℓ = 999999`): closed instance of
`dlArmB_close_le`. -/
theorem dlArmB_close_regimeB {q : ℕ} :
    dlArmB 192 (fun Wc => 201 * Wc + 146433155060) (fun q => dlPostB 999999 q 14974213015) 999999
        q (2 ^ 130) ≤
      51000 * (346 * q + 4275000) + 201 * 2 ^ 130 :=
  dlArmB_close_le (fun Wc => 201 * Wc + 146433155060) (by decide) (le_refl _) (le_refl _)
    (le_refl _)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK
