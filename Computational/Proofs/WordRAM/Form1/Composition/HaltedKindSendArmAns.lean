/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `stOps` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`finishHaltedSendBodyC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

/-!
# Answer shape of the halted DR send arms (`HaltedKindSendArmAns`, #66 Track B)

Untrusted, proofs only. Every support point of the halted `transmit` / `chall` arms
(`(stOps ℓ MP).trArmC` / `.chArmC`, i.e. `haltedDrTrArmC` / `haltedDrChArmC` at `Δ = 2 + 1`)
has state-machine response tail `y.1.2 = (none, none)`: every `ret` of
`finishHaltedSendBodyC` is `.pair (smRWireAtomicE _) _` with
`smRWireAtomicE wE = .pair wE (.pair .none .none)`. The prefix and
`stepKemFailSendAtomicC` carry only the trivial post.

* `finishHaltedSendBodyC_ans_none`: the shared send tail.
* `trArmC_ans_none` / `chArmC_ans_none`: the two arms, generic in `A`, `P`, `Γ`, `q`, `qep`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicSig e2eKeyIndTargetIface BV512 PlainT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF KSuppNF.bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps KO)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- **Send tail.** Every support point of `finishHaltedSendBodyC` has `y.1.2 = (none, none)`. -/
theorem finishHaltedSendBodyC_ans_none {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop} (q : ℕ) :
    KSuppNF S ℓ MP w hw A P
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δ))
      (fun _ y => y.1.2 = (none, none)) := by
  unfold finishHaltedSendBodyC
  refine HaltedKindKSuppMono.KSuppNF.caseOpt_gen _ ?_ ?_
  · exact HaltedKindKSuppCong.KSuppNF.ret (HaltedKindKSuppCong.KESuppNF.pair
      (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl (R := by exact fun _ v => v.2 = (none, none))
        fun _ _ => rfl)
      (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSuppMono.KSuppNF.ite_gen _ ?_ ?_
  · exact HaltedKindKSuppCong.KSuppNF.ret (HaltedKindKSuppCong.KESuppNF.pair
      (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl (R := by exact fun _ v => v.2 = (none, none))
        fun _ _ => rfl)
      (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)
  · exact HaltedKindKSuppCong.KSuppNF.ret (HaltedKindKSuppCong.KESuppNF.pair
      (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl (R := by exact fun _ v => v.2 = (none, none))
        fun _ _ => rfl)
      (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)

/-- **`transmit` arm.** -/
theorem trArmC_ans_none {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q qep : ℕ)
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => y.1.2 = (none, none)) := by
  show KSuppNF S ℓ MP w hw A P
    (haltedDrTrArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrTrArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  exact finishHaltedSendBodyC_ans_none q

/-- **`chall` arm.** -/
theorem chArmC_ans_none {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q qep : ℕ)
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => y.1.2 = (none, none)) := by
  show KSuppNF S ℓ MP w hw A P
    (haltedDrChArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrChArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  exact finishHaltedSendBodyC_ans_none q

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns
