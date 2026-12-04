/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedStepCert` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
-- proof-setup: allow-public-import (`TrArmKCOK`, `ChArmKCOK`, `ArmShpIn`, `GsTransWF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK

/-!
# H7 assembly: the DR-arm `HaltedStepCert` from the arm `KCOK`s (`HaltedKindH7AsmStep`, #67)

Untrusted, proofs only. This is the pre-wired DR side of the #67 H7 assembly, for A1p's
`HaltedKindHandleKCOK.drArm_kcok`. It produces `HaltedStepCert` with every arm certificate as a
named premise, so each landing arm needs only one discharge by application.

* `RecvTailKCOK` (KIT-R's lane): the receive-tail `KCOK` (`haltedDrRecvTailC`, dispatching the
  deliver / inject / corr arms), in the generic-context style of `HaltedKindStepKCOK`. Its pre
  carries `ArmShpIn`, `GsTransWF` and the ciphertext bound `RecvTailCtLe Wc` of the tail argument
  (the Dl / Ij amendment, lifted to the tail).
* `HaltedStepGlueStmt` (H-B's lane): `TrArmKCOK` / `ChArmKCOK` (P3b-2 / P3b-3) and `RecvTailKCOK`
  give `HaltedStepCert` at `Bglue` plus the max of the three arms at the call-site parameters
  `q := qInst`, `qep := min qep (qInst + 4)` and ciphertext width `Wc := nIO`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (HaltedStepCert)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK ChArmKCOK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy smRecvTailTy
  haltedDrRecvTailC)

/-- Loop bound `qep` as clamped at the `haltedStepLocalSmGenC` arm call sites. -/
@[expose] def stepQepC (qInst qep : ℕ) : ℕ := min qep (qInst + 4)

/-- Ciphertext bound of a receive-tail argument: the `B 32` ciphertext of the deliver / inject
payload has `aEnc` length `≤ Wc` (no constraint on the corr payload). -/
@[expose] def RecvTailCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (smRecvTailTy ℓ Pt).denote → Prop
  | .inl x => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inl x) => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inr _) => True

/-- DR step budget: glue overhead `Bglue` plus the max of the three dispatch arms at
`q := qInst`, `qep := stepQepC qInst qep`, `Wc := nIO`. -/
@[expose] def stepB (BTr BCh : ℕ → ℕ → ℕ → ℕ) (BRt : ℕ → ℕ → ℕ → ℕ → ℕ)
    (Bglue ℓ nIO qInst qep : ℕ) : ℕ :=
  Bglue + max (BTr ℓ qInst (stepQepC qInst qep))
    (max (BCh ℓ qInst (stepQepC qInst qep)) (BRt ℓ qInst (stepQepC qInst qep) nIO))

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

set_option hygiene false in
/-- Local abbreviation for the E2E op set. -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- **Receive-tail** `KCOK` (KIT-R; `recvTailC` of the step ops is `haltedDrRecvTailC … q qep`). -/
@[expose] def RecvTailKCOK (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (tailE : Expr KO Γ (smRecvTailTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (Bin + BRt ℓ q qep Wc)

/-- **Step glue statement** (H-B). From the transmit / challenge / receive-tail `KCOK`s (any
bounds), `HaltedStepCert` holds at `stepB … Bglue`. -/
@[expose] def HaltedStepGlueStmt (b : QueryBudget) (nIO qStart qInst qep qTot Bglue : ℕ) : Prop :=
  ∀ (BTr BCh : ℕ → ℕ → ℕ → ℕ) (BRt : ℕ → ℕ → ℕ → ℕ → ℕ),
    TrArmKCOK S ℓ Pt MP w hWin (2 ^ 17) qc Q_dom BTr →
    ChArmKCOK S ℓ Pt MP w hWin (2 ^ 17) qc Q_dom BCh →
    RecvTailKCOK S ℓ Pt MP w hWin (2 ^ 17) qc Q_dom BRt →
    HaltedStepCert S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qInst qep qTot
      (stepB BTr BCh BRt Bglue ℓ nIO qInst qep)

end Stmts

/-! ## Step-budget closer -/

/-- **DR-arm numeric closer**: `stepB … + 0 ≤ X` (the `Bd + 0` total of `drArm_kcok`) from
per-arm fits against `X` (each arm paid separately, since arms compose by `max`). -/
theorem stepB_add_zero_le {BTr BCh : ℕ → ℕ → ℕ → ℕ} {BRt : ℕ → ℕ → ℕ → ℕ → ℕ}
    {Bglue ℓ nIO qInst qep X : ℕ}
    (hTr : Bglue + BTr ℓ qInst (stepQepC qInst qep) ≤ X)
    (hCh : Bglue + BCh ℓ qInst (stepQepC qInst qep) ≤ X)
    (hRt : Bglue + BRt ℓ qInst (stepQepC qInst qep) nIO ≤ X) :
    stepB BTr BCh BRt Bglue ℓ nIO qInst qep + 0 ≤ X := by
  unfold stepB
  omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
