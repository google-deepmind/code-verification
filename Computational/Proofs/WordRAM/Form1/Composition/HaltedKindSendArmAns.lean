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
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-! # Answer shape of the halted DR send arms (`HaltedKindSendArmAns`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicSig e2eKeyIndTargetIface BV512 PlainT)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KSuppNF.bind
  KSuppNF.caseOpt_nq KSuppNF.caseOpt_pure KSuppNF.ite_nq KSuppNF.ite_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps KO)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envTl)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem ksupp_ite_gen {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr (KO ℓ MP) Γ .bool) {c d : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop} (hc : KSuppNF S ℓ MP w hw A P c R) (hd : KSuppNF S ℓ MP w hw A P d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b
  · exact KSuppNF.ite_nq b hq (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

private theorem ksupp_caseOpt_gen {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {n : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {s : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KSuppNF S ℓ MP w hw A P n R)
    (hs : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  · exact KSuppNF.caseOpt_nq e hq (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

private theorem finishHaltedSendBodyC_ans_none {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop} (q : ℕ) :
    KSuppNF S ℓ MP w hw A P
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δ))
      (fun _ y => y.1.2 = (none, none)) := by
  unfold finishHaltedSendBodyC
  refine ksupp_caseOpt_gen _ ?_ ?_
  · exact HaltedKindKSuppCong.KSuppNF.ret (HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl (R := by exact fun _ v => v.2 = (none, none))
        fun _ _ => rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) (ksupp_ite_gen _ ?_ ?_)
  all_goals exact HaltedKindKSuppCong.KSuppNF.ret (HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl (R := by exact fun _ v => v.2 = (none, none))
      fun _ _ => rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)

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
  iterate 3 refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  exact finishHaltedSendBodyC_ans_none q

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
  iterate 3 refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  exact finishHaltedSendBodyC_ans_none q

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns
