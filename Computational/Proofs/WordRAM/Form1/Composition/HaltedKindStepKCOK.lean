/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsTransWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef

/-!
# Per-arm `KCOK` statements of the halted DR step (`HaltedKindStepKCOK`, #66 GENERIC-KOK)

Untrusted, statements only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC
  haltedDrIjArmC haltedDrCrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy chArgAtomicTy)

theorem gsTransWF_cost_regimeA (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    35 + 13 * ((9 * (2 * ℓ + 130000) + 1) / 64) ≤ 51000 * 82 := by omega

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

set_option hygiene false in
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

@[expose] def TrArmKCOK (BTr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (trArgAtomicTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True) (Bin + BTr ℓ q qep)

@[expose] def ChArmKCOK (BCh : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (chArgAtomicTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True) (Bin + BCh ℓ q qep)

@[expose] def DlArmKCOK (BDl : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
        GsTransWF ℓ x.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True) (Bin + BDl ℓ q Wc)

@[expose] def IjArmKCOK (BIj : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
        GsTransWF ℓ x.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ _ => True) (Bin + BIj ℓ q qep Wc)

@[expose] def CrArmKCOK (BCr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ .bool) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ArmShpIn ℓ k x.1 x.2.1) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True) (Bin + BCr ℓ q)

end Stmts

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
