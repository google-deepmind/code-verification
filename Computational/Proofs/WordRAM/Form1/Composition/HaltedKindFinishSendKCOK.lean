/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp

/-!
# `KCOK` statement for the shared send tail (`HaltedKindFinishSendKCOK`, #67 Tr / Ch)

Untrusted, statements only.

The transmit and challenge arms `haltedDrTrArmC` / `haltedDrChArmC` differ only in their send
stage (`drTrSendStageC` / `drChSendStageC`); both end in the same post-send tracker tail
`finishHaltedSendBodyC I q` on the joined tuple `(stageOut, (gs, (sh, qB)))`.
`FinishSendKCOK Wct BFin` is the fits + cost (`KCOK`) statement of that tail at bound
`BFin ℓ q (Wct ℓ)`, consumed as a premise by both the `Tr` and the `Ch` arm proofs.

Pre (`FinishPre k W`): `ArmShpIn k` on the input `(gs, sh)`, and on a `some (rCoins, (ct, gsRec))`
stage output the honest wire `ct` has at most `W` encoded bits. The ct cap `W` is a parameter
(instantiated at the provable `DrSendKCOK` cap `Wct ℓ`); the bound `BFin ℓ q W` may depend on it.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy finishHaltedSendBodyC)

/-- Pre of the send tail at step bound `k` and ct cap `W` (encoded bits), on the joined tuple
`(stageOut, (gs, (sh, qB)))`. -/
@[expose] def FinishPre (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k W : ℕ)
    (x : (sendJoinedTy ℓ Pt).denote) : Prop :=
  ArmShpIn ℓ k x.2.1 x.2.2.1 ∧
    ∀ v, x.1 = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ W

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **FinishSendKCOK.** The shared post-send tail `finishHaltedSendBodyC _ q` has `KindOK` with
bound `BFin ℓ q (Wct ℓ)` in any frame `Δ` whose head satisfies `FinishPre k (Wct ℓ)`. -/
@[expose] def FinishSendKCOK (Wct : ℕ → ℕ) (BFin : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Δ : List (Ty (atomicSig ℓ Pt))) (P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop),
    (∀ ρ, P ρ → FinishPre ℓ k (Wct ℓ) (envHd ρ)) →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δ))
      (fun _ _ => True) (BFin ℓ q (Wct ℓ))

end Stmts

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK
