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

/-! # Deliver arm `KCOK`, closed bound (`HaltedKindDlArmCloseKCOK`) -/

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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK (dlArmB dlArmKCOK_of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK (dlRebC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK (dlArgC dlBraidW dlPostB
  kemOnDeliverPost_keok)

theorem dlArmKCOK_close {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6)
    (Bdr : ℕ → ℕ) (Bq : ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq) :
    DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (dlArmB w Bdr (fun q => dlPostB ℓ q Bq)) :=
  dlArmKCOK_of hPt Bdr _ hDr fun k q hcap _ hFq Γ P qBE jOptE rrOptE trE Bin hin =>
    kemOnDeliverPost_keok Bq hPt hℓ hQry k q hcap hFq Γ P qBE jOptE rrOptE trE Bin hin

theorem dlPostB_le {ℓ q Bq : ℕ} (hℓ : ℓ ≤ 999999) :
    dlPostB ℓ q Bq ≤ 7658284800 + Bq := by
  unfold dlPostB dlArgC dlRebC; omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK
