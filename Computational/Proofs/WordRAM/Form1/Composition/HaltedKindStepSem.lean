/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindStepAnsReachSem`, `KindStepSem`, `KindStepAnsSem`, `DrReceiveSemNF`, `RAMWidthOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux

/-!
# Conjunctive semantic walk of the halted DR step (`HaltedKindStepSem`, #66 P6)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, no option raises).
Closes `KindStepAnsReachSem` (and hence both P6 obligations `KindStepSem` and `KindStepAnsSem`)
from the outer width hypothesis `RAMWidthOK` and `DrReceiveSemNF` at `compKindAnsPred … (2 ^ 17)`
via `HaltedKindStepWalk.stepGenC_KSuppNF_of_arms`:

* `stepReach_inl`: `prepLocalSmE2EE = inl` preserves `KindReachSem` (`insts` and `sess` unchanged;
  `metas` either unchanged or updated via `listSetE nInst`).
* `stepReach_fin`: `finRetE` advances `KindReachSem (m + 1)` to `KindReachSem m` given
  `GsWFW (qTot - (m + 1) + 1) y.2.1` and `ShTrackWF ℓ y.2.2`.
* `kindStepAnsReachSem`: chains `stepAns_inl` + `stepReach_inl`, `trackE_shTrackWF`,
  `trArmC_ans_none` + `haltedDrTrStep_gs_cl5`, `chArmC_ans_none` + `haltedDrChStep_gs_cl5`,
  `drRecvTailReachNF`, and `finRetE_eval_fst` + `stepReach_fin`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem

open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.Costed (GhostStT e2eOps e2eSig smQT smRT)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (appLiftPrep_inr_ghostWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF
  drRecvTailReachNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmAns (chArmC_ans_none
  trArmC_ans_none)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach (haltedDrChStep_gs_cl5
  haltedDrTrStep_gs_cl5)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF (trackE_shTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx
  finRetE inlRetE nInstOf outT prepE prepOutAT stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms
  stepOutT tagE topE topT trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepAnsSem
  KindStepSem kindQh p6SmStep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (KindStepAnsReachSem
  finRetE_eval_fst kindAnsSemSm_of_none kindAnsSemSm_of_recvAnsWF kindStepAnsSem_of_ansReach
  kindStepSem_of_ansReach p6SmStep_stepC_eq stepAns_inl)

/-! ### §1. Bounded list-set length and membership (no length premise) -/

private theorem foldr_set_len {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × List α) => (acc.1 + 1, (if p acc.1 then val else x) :: acc.2))
        (0, [])).2.length = xs.length
  | [] => rfl
  | _ :: xs => by simp only [List.foldr_cons, List.length_cons, foldr_set_len p val xs]

private theorem foldr_set_mem {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) => (acc.1 + 1, (if p acc.1 then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
    simp only [List.foldr_cons, List.mem_cons] at h
    rcases h with h | h
    · by_cases hp : p (xs.foldr (fun x (acc : ℕ × List α) =>
          (acc.1 + 1, (if p acc.1 then val else x) :: acc.2)) (0, [])).1
      · simp only [hp, ↓reduceIte] at h
        exact Or.inl h
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        subst h
        exact Or.inr List.mem_cons_self
    · rcases foldr_set_mem p val xs h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {τ : Ty S₀}
    (x : τ.denote) (ρ : Env Γ) : Env.get (.cons x ρ) .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {σ τ : Ty S₀}
    (x : σ.denote) (ρ : Env Γ) (i : Var Γ τ) : Env.get (.cons x ρ) (.succ i) = Env.get ρ i := rfl

private theorem localListSetE_eval_len_le {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) :
    ((listSetE K lE iE valE).eval ρ).length ≤ K := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero, env_get_succ]
  exact (foldr_set_len (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (valE.eval ρ)
    ((lE.eval ρ).take K)).trans_le (List.length_take_le K (lE.eval ρ))

private theorem localListSetE_eval_mem {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ (listSetE K lE iE valE).eval ρ) :
    y = valE.eval ρ ∨ y ∈ lE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero,
    env_get_succ] at hy
  rcases foldr_set_mem (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (valE.eval ρ)
      ((lE.eval ρ).take K) hy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take h)

private theorem atomicListSetE_eval_len_le {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) (ρ : Env Γ) :
    ((atomicListSetE K lE iE xE).eval ρ).length ≤ K := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero,
    env_get_succ]
  exact (foldr_set_len (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (xE.eval ρ)
    ((lE.eval ρ).take K)).trans_le (List.length_take_le K (lE.eval ρ))

private theorem atomicListSetE_eval_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) (ρ : Env Γ)
    {y : t.denote} (hy : y ∈ (atomicListSetE K lE iE xE).eval ρ) :
    y = xE.eval ρ ∨ y ∈ lE.eval ρ := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero,
    env_get_succ] at hy
  rcases foldr_set_mem (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (xE.eval ρ)
      ((lE.eval ρ).take K) hy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take h)

/-! ### §2. Pure `prepLocalSmE2EE` (`inl`) and `finishLocalSmE2EE` reach facts -/

section PrepFin

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

/-- An `inl` output of `prepLocalSmE2EE` leaves `insts` unchanged and either leaves `instMeta`
unchanged or updates it with `listSetE qStart` (hence length `≤ qStart`). -/
private theorem prepLocalSmE2EE_eval_inl_drv (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.2.2.2.2.1 = x.1.2.2.2.1 ∧
      (p.2.2.2.2.2.1 = x.1.2.2.2.2.1 ∨ p.2.2.2.2.2.1.length ≤ qStart) := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; exact ⟨rfl, Or.inl rfl⟩
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact ⟨rfl, Or.inl rfl⟩
  rcases caseOpt_inv h with h | ⟨mt, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact ⟨rfl, Or.inl rfl⟩
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h
    exact ⟨rfl, Or.inr (localListSetE_eval_len_le qStart _ _ _ _)⟩
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact ⟨rfl, Or.inl rfl⟩
  rcases caseOpt_inv h with h | ⟨fq, -, h⟩
  · obtain rfl := Sum.inl.inj h; exact ⟨rfl, Or.inl rfl⟩
  exact (Sum.inr_ne_inl h).elim

/-- Lifted `prepLocalSmE2EE = inl` driver-state facts. -/
private theorem appLiftPrep_inl_drv (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.1 = (argE.eval ρ).1.2.2.2.1 ∧
      (pa.2.2.2.2.2.1.length = (argE.eval ρ).1.2.2.2.2.1.length ∨
        pa.2.2.2.2.2.1.length ≤ qStart) := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr p => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h
    have hp : liftVal (Pt := Pt) p = pa := Sum.inl.inj h
    subst hp
    obtain ⟨hinsts, hmetas⟩ := prepLocalSmE2EE_eval_inl_drv qStart nCorr nPrins x p hr
    obtain ⟨a, b0, cp, adv, insts, metas, rest⟩ := p
    obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix⟩ := x
    dsimp only at hinsts hmetas
    refine ⟨congrArg (List.map (liftVal (Pt := Pt))) hinsts, ?_⟩
    change (List.map (liftVal (Pt := Pt)) metas).length =
        (List.map (liftVal (Pt := Pt)) metas').length ∨
      (List.map (liftVal (Pt := Pt)) metas).length ≤ qStart
    simp only [List.length_map]
    exact hmetas |>.imp (congrArg List.length) id

/-- Pure `finishLocalSmE2EE` driver-state facts: both `insts` and `instMeta` have length
`≤ qStart`, and every instance in `insts` either carries `some x.2.2.2.2.2` (`gs'`) or was in the
input `insts`. -/
private theorem finishLocalSmE2EE_eval_drv (qStart : ℕ) (x : (finishLocalSmInTy S ℓ).denote) :
    let s' := (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart).eval (.cons x .nil)
    s'.2.2.2.1.length ≤ qStart ∧ s'.2.2.2.2.1.length ≤ qStart ∧
      ∀ d' ∈ s'.2.2.2.1, d'.2.2.2.2.2 = some x.2.2.2.2.2 ∨ d' ∈ x.1.2.2.2.1 := by
  unfold finishLocalSmE2EE
  dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  refine ⟨localListSetE_eval_len_le qStart _ _ _ _, localListSetE_eval_len_le qStart _ _ _ _,
    fun d' hd' => ?_⟩
  rcases localListSetE_eval_mem qStart _ _ _ _ hd' with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr hmem

/-- Lifted `finishLocalSmE2EE` driver-state facts. -/
private theorem appLiftFinish_drv (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)))
    (ρ : Env Γ) :
    ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.1.length ≤ qStart ∧
      ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.2.1.length ≤ qStart ∧
      ∀ da ∈ ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.1,
        da.2.2.2.2.2 = some (argE.eval ρ).2.2.2.2.2 ∨ da ∈ (argE.eval ρ).1.2.2.2.1 := by
  have hx : argE.eval ρ = liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ)) :=
    (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hf := finishLocalSmE2EE_eval_drv (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    qStart x
  dsimp only at hf
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) qStart).eval (.cons x .nil) = s' at hf ⊢
  obtain ⟨hi, hm, hmem⟩ := hf
  obtain ⟨b0, cp, adv, insts, metas, rest⟩ := s'
  obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix0, ctx0, qf0, r0, gs'0⟩ := x
  dsimp only at hi hm hmem
  refine ⟨by change (List.map (liftVal (Pt := Pt)) insts).length ≤ qStart; rw [List.length_map]; exact hi,
    by change (List.map (liftVal (Pt := Pt)) metas).length ≤ qStart; rw [List.length_map]; exact hm,
    fun da hda => ?_⟩
  change da ∈ List.map (liftVal (Pt := Pt)) insts at hda
  rcases List.mem_map.1 hda with ⟨d', hd', rfl⟩
  rcases hmem d' hd' with hgs | hin
  · left
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d'
    dsimp only at hgs
    subst hgs
    rfl
  · right
    exact List.mem_map_of_mem hin

end PrepFin

/-! ### §3. Reach side of `hInl`, `StepArmPre`, and `hFin` -/

section Walk

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
/-- **`hInl` (reach side).** On `prep = inl ans`, `inlRetE` preserves `KindReachSem` (`m + 1 → m`)
when `bOn := onlineClampedBudget b`. -/
theorem stepReach_inl {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart qTot m : ℕ)
    (ans : (liftTy (Pt := Pt) (.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (po : (prepOutAT S ℓ Pt).denote) (top : (topT S ℓ Pt).denote)
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hm : m < qTot) (hR : KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (.cons top ρ))
    (hinl : po = .inl ans) :
    KindReachSem S ℓ b qStart qTot m
      ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  rw [hinl] at hpo
  have hdr := appLiftPrep_inl_drv (stOps ℓ MP) (nInstOf S (onlineClampedBudget b) qStart) _ _ _
    (.cons top ρ) ans hpo.symm
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by
    change top.1.1 = _; rw [htop1]
  rw [harg] at hdr
  obtain ⟨-, hgs, ⟨hIl, hMl, hSl⟩, htr⟩ := hR
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  change KindReachSem S ℓ b qStart qTot m (ans.2, top.1.2)
  rw [htop1]
  refine ⟨Nat.le_of_lt hm, ?_, ⟨?_, ?_, hSl⟩, htr⟩
  · intro d hd gs hgs_mem
    rw [hdr.1] at hd
    obtain ⟨hA, hB⟩ := hgs d hd gs hgs_mem
    exact ⟨ghostSnapWFW_mono hk hA, ghostSnapWFW_mono hk hB⟩
  · rw [hdr.1]; exact hIl
  · rcases hdr.2 with hlen | hlen
    · rw [hlen]; exact hMl
    · exact Nat.le_trans hlen (Nat.le_succ _)

/-- Extracts `m < qTot`, `GsWFW (qTot - (m + 1))` on the active game state, and `ShTrackWF ℓ` on
the looked-up session tracker from `StepArmPre`. -/
private theorem stepArmPre_gs_sh {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget)
    (qStart qTot m : ℕ) {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart ρ4) :
    m < qTot ∧ GsWFW (qTot - (m + 1)) (envHd (envTl ρ4)).1 ∧ ShTrackWF ℓ (envHd ρ4) := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, hsh⟩ :=
    (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart sh act po top
      ρ).1 h4
  obtain ⟨hm, hR⟩ := hP ρ hPρ
  rw [hinr] at hpo
  have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by
    change top.1.1 = _; rw [htop]; rfl
  exact ⟨hm,
    appLiftPrep_inr_ghostWFW (stOps ℓ MP) _ _ _ _ (.cons top ρ) act hpo.symm b qStart qTot (m + 1)
      (ρ.get (.succ .zero)) hs hR,
    hsh⟩

/-- **`hFin` (reach side).** `finRetE` advances `KindReachSem (m + 1)` to `KindReachSem m` given
`GsWFW (qTot - (m + 1) + 1) y.2.1` and `ShTrackWF ℓ y.2.2`. -/
theorem stepReach_fin {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart qTot m : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)))
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart ρ4)
    (hgs' : GsWFW (qTot - (m + 1) + 1) y.2.1) (hsh' : ShTrackWF ℓ y.2.2) :
    KindReachSem S ℓ b qStart qTot m
      ((finRetE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (.cons y ρ4)).2 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, -, -, -⟩ :=
    (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart sh act po top
      ρ).1 h4
  obtain ⟨hm, -, hgs, -, htr⟩ := hP ρ hPρ
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  have hk_eq : qTot - (m + 1) + 1 = qTot - m := by omega
  have hk_le : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  set nInst := nInstOf S (onlineClampedBudget b) qStart
  have hdr := appLiftFinish_drv (stOps ℓ MP) nInst
    (.pair (.fst (.fst .v4))
      (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2))
          (.pair (.fst (.snd .v2))
            (.pair (.fst .v0) (.fst (.snd .v0)))))))
    (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
  have hsl := atomicListSetE_eval_len_le (O := KO ℓ MP) nInst (.snd (.fst .v4)) (.fst (.snd .v4))
    (.snd (.snd .v0)) (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
  refine ⟨Nat.le_of_lt hm, ?_, ⟨Nat.le_trans hdr.1 (Nat.le_succ _),
      Nat.le_trans hdr.2.1 (Nat.le_succ _), Nat.le_trans hsl (Nat.le_succ _)⟩, ?_⟩
  · intro da hda gs hgs_mem
    rcases hdr.2.2 da hda with hnew | hold
    · change da.2.2.2.2.2 = some y.2.1 at hnew
      rw [hnew] at hgs_mem
      cases hgs_mem
      rw [← hk_eq]
      exact hgs'
    · change da ∈ top.1.1.2.2.2.1 at hold
      rw [htop1] at hold
      obtain ⟨hA, hB⟩ := hgs da hold gs hgs_mem
      exact ⟨ghostSnapWFW_mono hk_le hA, ghostSnapWFW_mono hk_le hB⟩
  · intro sh0 hsh0
    rcases atomicListSetE_eval_mem (O := KO ℓ MP) nInst (.snd (.fst .v4)) (.fst (.snd .v4))
        (.snd (.snd .v0)) (.cons y (.cons sh (.cons act (.cons po (.cons top ρ))))) hsh0 with
      rfl | hold
    · exact hsh'
    · change sh0 ∈ top.1.2 at hold
      rw [htop1] at hold
      exact htr sh0 hold

end Walk

/-! ### §4. `kindQTot < 2 ^ 144` from `RAMWidthOK` and P6 assembly -/

private theorem qTot_arith144 {Q N C M K s w : ℕ} (hN : 2 ^ 28 ≤ N) (hC : 2 ^ 10 * Q * 25001 ≤ C)
    (hM : 2 ^ 16 * C + 1024 * (Q * N) ≤ M) (hK : 1024 * (Q * N) ≤ K)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    Q < 2 ^ 144 := by
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  have e192 : (2 : ℕ) ^ 192 =
      6277101735386680763835789423207666416102355444464034512896 := by norm_num
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN
  have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hp : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by norm_num) hw192
  rw [e28] at hQN
  rw [e10] at hC
  rw [e16] at hM
  rw [e192] at hp
  rw [e144]
  omega

theorem kindQTot_lt144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    kindQTot b qStart qs < 2 ^ 144 := by
  unfold kindQTot
  have hN28 : 2 ^ 28 ≤ sessionIOBound ℓ qep n + 1 := by
    simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
    omega
  have hcost : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega))
        (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]
    exact Nat.le_add_right _ _
  have hK : 1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTimeByKind, ramTime, ramQueryIOK]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hlog := Nat.lt_of_succ_le hW
  have hne : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have := qTot_arith144 hN28 hcost hM hK hlt hWin.1 hWin.2
  omega

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **Conjunctive H2-sem-sm step walk**: closes `KindStepAnsReachSem` from `RAMWidthOK` and
`DrReceiveSemNF` at `compKindAnsPred … (2 ^ 17)`. -/
theorem kindStepAnsReachSem
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))) :
    KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs := by
  intro m Γ'
  set qInst := Finset.sup (Finset.range qStart) qs
  set qTot := kindQTot b qStart qs
  set MPa := mpArgsOfBundle MP
  set bOn := onlineClampedBudget b
  set k := qTot - (m + 1)
  have hq144 : qTot < 2 ^ 144 := kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW
  have hk144 : k + 1 ≤ 2 ^ 144 := by
    have e144 : 1 ≤ (2 : ℕ) ^ 144 := Nat.one_le_pow _ 2 (by decide)
    omega
  let P : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρ =>
    m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
      kindQh S ℓ qep w n (.inr (ρ.get .zero))
  have hP_proj : ∀ ρ, P ρ → m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) :=
    fun _ h => ⟨h.1, h.2.1⟩
  rw [p6SmStep_stepC_eq]
  refine stepGenC_KSuppNF_of_arms (MP := MPa) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
    bOn qStart qInst qep P
    (fun _ y => KindAnsSemSm ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2)
    (fun _ sh => ShTrackWF ℓ sh)
    (fun _ y => KindAnsSemSm ℓ qTot m y.1 ∧ GsWFW (k + 1) y.2.1 ∧ ShTrackWF ℓ y.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro ans po top ρ hP htop hpo hinl
    exact ⟨stepAns_inl bOn qStart qTot m P ans po top ρ hP htop hpo hinl,
      stepReach_inl b qStart qTot m ans po top ρ hP.1 hP.2.1 htop hpo hinl⟩
  · refine trackE_shTrackWF S ℓ MPa w hWin (2 ^ 17) bOn qStart Γ' _ fun act po top ρ h => ?_
    simp only [envHd_cons, envTl_cons] at h
    obtain ⟨⟨⟨hP, htop⟩, -⟩, -⟩ := h
    have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
    rw [htop1]
    exact hP.2.1.2.2.2
  · refine (KSuppNF.and
      (trArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
      (haltedDrTrStep_gs_cl5 hWin hk144 qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0
        (KESuppNF.of_qFree rfl fun ρ5 h => ?_)
        (KESuppNF.of_qFree rfl fun ρ5 h => ?_))).conseq (fun _ h => h) fun _ y _ hy =>
      ⟨kindAnsSemSm_of_none hy.1, ⟨hy.2.1.1, hy.2.1.2⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩
    · rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
      obtain ⟨h1, h2⟩ := (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1).2.1
      exact ⟨h1, h2⟩
    · rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
      obtain ⟨h1, h2⟩ := (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1).2.2
      exact ⟨h1, h2⟩
  · refine (KSuppNF.and
      (chArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
      (haltedDrChStep_gs_cl5 hWin hk144 qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0
        (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
        (KESuppNF.of_qFree rfl fun ρ6 h => ?_))).conseq (fun _ h => h) fun _ y _ hy =>
      ⟨kindAnsSemSm_of_none hy.1, ⟨hy.2.1.1, hy.2.1.2⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
      obtain ⟨h1, h2⟩ := (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1.1).2.1
      exact ⟨h1, h2⟩
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
      obtain ⟨h1, h2⟩ := (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1.1).2.2
      exact ⟨h1, h2⟩
  · refine (drRecvTailReachNF (hWin := hWin) hRecv k qInst (min qep (qInst + 4)) hk144 _ _
      (.fst .v3) .v2 .v0
      (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
      (KESuppNF.of_qFree rfl fun ρ6 h => ?_)).conseq (fun _ h => h) fun ρ6 y h hy => ?_
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
      exact (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1.1).2.1
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
      exact (stepArmPre_gs_sh b qStart qTot m hP_proj _ h.1.1).2.2
    · rcases ρ6 with _ | ⟨_, _ | ⟨_, ρ4⟩⟩
      have hm : m < qTot := (stepArmPre_gs_sh b qStart qTot m hP_proj ρ4 h.1.1).1
      exact ⟨kindAnsSemSm_of_recvAnsWF (by omega : k ≤ qTot - m) hy.1, hy.2.1, hy.2.2⟩
  · intro y ρ4 h4 hQA
    exact ⟨by rw [finRetE_eval_fst]; exact hQA.1,
      stepReach_fin b qStart qTot m hP_proj y ρ4 h4 hQA.2.1 hQA.2.2⟩

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **P6 `KindStepSem`** from `RAMWidthOK` and `DrReceiveSemNF`. -/
theorem kindStepSem
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))) :
    KindStepSem S ℓ MP qep w n hWin b qStart qs :=
  kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW hRecv)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **P6 `KindStepAnsSem`** from `RAMWidthOK` and `DrReceiveSemNF`. -/
theorem kindStepAnsSem
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))) :
    KindStepAnsSem S ℓ MP qep w n hWin b qStart qs :=
  kindStepAnsSem_of_ansReach S ℓ MP qep w n hWin b qStart qs
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW hRecv)

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
