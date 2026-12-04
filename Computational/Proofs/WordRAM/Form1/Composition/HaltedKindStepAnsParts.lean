/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`stepGenC` walk vocabulary `inlRetE` / `finRetE` / `prepE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`RecvAnsWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`p6SmStep` / `KindStepSem` / `KindStepAnsSem` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem

/-!
# Answer-side parts of the halted DR step (`HaltedKindStepAnsParts`, #66 P6 `KindStepAnsSem`)

Untrusted, proofs only. These are the `KindAnsSemSm` pieces of the P6 residuals `KindStepSem`
and `KindStepAnsSem`. One walk (`HaltedKindStepWalk.stepGenC_KSuppNF_of_arms`) proves the
conjunctive post `KindStepAnsReachSem`, and both P6 fields are projections of it.

* `p6SmStep_stepC_eq`: `p6SmStep.stepC` is the walk's `haltedStepLocalSmGenC (stOps …)` (`rfl`).
* `stepAns_inl`: the `prep = inl` early-return answer satisfies `KindAnsSemSm`.
* `finRetE_eval_fst`: the final `ret` answer is the arm answer.
* `kindAnsSemSm_of_recvAnsWF`: the receive-tail answer `RecvAnsWF k` gives `KindAnsSemSm` when
  `k ≤ qTot - m`.
* `kindAnsSemSm_of_none`: the send-arm answers `(wire, (none, none))` satisfy `KindAnsSemSm`.
* `KindStepAnsReachSem` and its projections `kindStepSem_of_ansReach` / `kindStepAnsSem_of_ansReach`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open _root_.ReductionDsl (Env Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KSuppNF.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (RecvAnsWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (appLiftPrep_inl_ansSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps stepCtx topT
  prepOutAT stepOutT outT armCtx topE prepE inlRetE finRetE)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (stCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (p6SmStep KindStepSem
  KindStepAnsSem kindQh)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)

/-! ### Answer predicates on concrete answers -/

section Ans

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- The receive-tail answer semantics `RecvAnsWF k` gives `KindAnsSemSm qTot m` once
`k ≤ qTot - m`. -/
theorem kindAnsSemSm_of_recvAnsWF {k qTot m : ℕ} (hk : k ≤ qTot - m)
    {a : (atomicSmRT ℓ Pt).denote} (h : RecvAnsWF (ℓ := ℓ) (Pt := Pt) k a) :
    KindAnsSemSm ℓ qTot m a := by
  refine ⟨fun t i mm ht => ?_, fun g hg => ghostSnapWFW_mono hk (h.2 g hg)⟩
  obtain ⟨h1, h2⟩ := h.1 t i mm ht
  exact ⟨Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_trans hk (Nat.sub_le _ _)) 1), h2⟩

omit [BitCodec Pt] in
/-- An answer with empty receive-result and ghost slots satisfies `KindAnsSemSm`. -/
theorem kindAnsSemSm_of_none {qTot m : ℕ} {a : (atomicSmRT ℓ Pt).denote}
    (h : a.2 = (none, none)) : KindAnsSemSm ℓ qTot m a := by
  obtain ⟨wi, r, g⟩ := a
  cases h
  exact ⟨fun _ _ _ ht => (by cases ht), fun _ hg => (by cases hg)⟩

end Ans

/-! ### Step-walk glue (answer side) -/

section Walk

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
/-- **`hInl` (answer side).** The `prep = inl` early-return answer satisfies `KindAnsSemSm`. -/
theorem stepAns_inl {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt qTot m : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop) :
    ∀ ans po top (ρ : Env (stepCtx S ℓ Pt Γ')), P ρ → top = (topE (MP := MP) Γ').eval ρ →
      po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) → po = .inl ans →
      KindAnsSemSm ℓ qTot m ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).1 := by
  intro ans po top ρ _ _ hpo hinl
  rw [hinl] at hpo
  exact appLiftPrep_inl_ansSem (stOps ℓ MP) _ _ _ _ _ ans hpo.symm qTot m

omit [BitCodec Pt] in
/-- The final `ret` answer is the arm answer. -/
theorem finRetE_eval_fst {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ')) :
    ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).1 = y.1 :=
  rfl

end Walk

/-! ### The P6 instance: unfolding and the conjunctive residual -/

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- `p6SmStep.stepC` is the concrete step of the shared walk (`stepGenC_KSuppNF_of_arms`). -/
theorem p6SmStep_stepC_eq (bH : QueryBudget) (qSt qI qe : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE idxE sqE) :
    (p6SmStep S ℓ MP).stepC bH qSt qI qe (Γ := Γ) σE idxE sqE =
      haltedStepLocalSmGenC (stOps ℓ (mpArgsOfBundle MP)) (e2eKeyIndTargetIface S ℓ Pt) rfl bH qSt
        qI qe σE idxE sqE :=
  rfl

/-- **Conjunctive H2-sem-sm residual**: `KindStepSem` and `KindStepAnsSem` in one triple (the
target of the single step walk; both P6 fields are projections). -/
@[expose] def KindStepAnsReachSem : Prop :=
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindAnsSemSm ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `KindStepSem` is the reach projection of `KindStepAnsReachSem`. -/
theorem kindStepSem_of_ansReach (h : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepSem S ℓ MP qep w n hWin b qStart qs :=
  fun m Γ' => (h m Γ').conseq (fun _ hp => hp) fun _ _ _ hy => hy.2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `KindStepAnsSem` is the answer projection of `KindStepAnsReachSem`. -/
theorem kindStepAnsSem_of_ansReach (h : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepAnsSem S ℓ MP qep w n hWin b qStart qs :=
  fun m Γ' => (h m Γ').conseq (fun _ hp => hp) fun _ _ _ hy => hy.1

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
