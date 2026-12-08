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

/-! # H7 assembly: DR-arm `RecvTailKCOK` and `stepB` (`HaltedKindH7AsmStep`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy smRecvTailTy
  haltedDrRecvTailC)

@[expose] def stepQepC (qInst qep : ℕ) : ℕ := min qep (qInst + 4)

@[expose] def RecvTailCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (smRecvTailTy ℓ Pt).denote → Prop
  | .inl x => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inl x) => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inr _) => True

@[expose] def stepB (BTr BCh : ℕ → ℕ → ℕ → ℕ) (BRt : ℕ → ℕ → ℕ → ℕ → ℕ)
    (Bglue ℓ nIO qInst qep : ℕ) : ℕ :=
  Bglue + max (BTr ℓ qInst (stepQepC qInst qep))
    (max (BCh ℓ qInst (stepQepC qInst qep)) (BRt ℓ qInst (stepQepC qInst qep) nIO))

@[expose] def RecvTailKCOK (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (sessHTy ℓ Pt))
    (tailE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (smRecvTailTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (Bin + BRt ℓ q qep Wc)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
