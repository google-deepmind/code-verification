/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.M4ReductionsIface  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Closed Stage-1 Semantic & Answer Package (`init`, `resume`, `handlePre`) for `#67` (`HaltedPrefixPreClosed`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations, zero option
raises). Instantiates `HaltedPrefixPreSem` at `R_st := PrefixKiRespLenInv` using
`HaltedPrefixKiSem` (`prefixKiStepHaltedC_prefixSem_anyA`, `localStartHaltedClampedC_pres_kiRespLen`,
`prefixKiRespLenInv_emptyDrvStateHaltedE_eval`) and `HaltedPrefixStartSem`
(`handlePre_ctl_prefixSem`, `promoteSlotKC_clamped_prefixSem`) to close Stage-1 of
`Rp' := haltedPurePrefixRed2Guarded` with zero arm hypotheses:

1. **Closed `Rp'.init` & `Rp'.resume` (§1):**
   * `init_closed_full_sem`: establishes `PrefixInitFullOK ... PrefixKiRespLenInv` unconditionally
     in `A : AnsPred`.
   * `resume_closed_full_sem` & `resume_closed_bhAns` (plus `_qTot` corollaries discharging
     `qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1)` automatically): establishes
     `PrefixResumeFullOK ... PrefixKiRespLenInv` and `PrefixResumeBhAnsOK`.
2. **Closed `.ki` & `.ctl` Arm Dischargers (§2):**
   * `prefixKiPreHyp_kiRespLen`: discharges `PrefixKiPreHyp ... PrefixKiRespLenInv` unconditionally
     for every `A : AnsPred`.
   * `prefixCtlPreSubtreeC_pres_kiRespLen` & `prefixCtlPreHyp_kiRespLen`: proves `PSuppNF`
     preservation of `PrefixKiRespLenInv` across `prefixCtlPreSubtreeC` and combines it with
     `HaltedPrefixStartSem.handlePre_ctl_prefixSem` under `MPrimGuardOn A`.
3. **Closed `Rp'.handlePre` & Stage-1 `ShortAnsAt ∧ BhAnsWordWFSat` (§3):**
   * `handlePre_closed_sem_and_ansPost`: proves `PrefixHandlePreSemOK ... PrefixKiRespLenInv` with
     zero arm hypotheses under `MPrimGuardOn A` and `qTot ≤ 2 ^ 144`.
   * `handlePre_inl_and_resume_closed_bhAns` (and `_qTot`): proves
     `PrefixHandlePreAndResumeBhAnsOK ... PrefixKiRespLenInv` with zero arm hypotheses.
4. **Bundled Closed Stage-1 Package & Four Zero-Hypothesis `X25519Pt` Witnesses (§4):**
   * `PrefixPreClosedBundle` / `prefixPreClosedBundle`, plus
     `haltedPrefixPreClosed_witness_regimeA_w64` (`w = 64, n = 2 ^ 20, ℓ = 1024`),
     `haltedPrefixPreClosed_witness_regimeA_lmax` (`w = 64, n = 2 ^ 20, ℓ = 999999`),
     `haltedPrefixPreClosed_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130, ℓ = 2 ^ 20`),
     `haltedPrefixPreClosed_witness_regimeB_lmax` (`w = 192, n = 2 ^ 130, ℓ = 999999`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed

section PreSemPart

open scoped BigOperators
open _root_ (OracleSpec)
open _root_.MainSecurity (BitCodec RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget SessionId Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHDRCtlQuery bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT sidT sidV smQT smQenc
  smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy localStartHaltedClampedC sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (bhCtlUnStart)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixHandleAnsPost_guard_dflt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (Bundle32OkProp
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_liftPureRed2_handlePre lowerPrefixOpC lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach1 PrefixReach1Sem PrefixReachPSem prefixReach1_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (caseOpt_inv
  env_get_succ env_get_zero ite_inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (liftVal_unliftVal unliftVal
  MPrimGuardOn haltedStepLocalSm_prefixSmSem)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

/-! ## §1. `PrefixPreInstLen` & Local DR Step `insts.length` Monotonicity -/

section PreInstLen

/-- **Stage-1 pre-pause `insts` length invariant**: while `k < nInst`, at most `k` session
instances have been allocated (`s.1.2.2.2.1.length ≤ k`). -/
@[expose] def PrefixPreInstLen {S : Setup} {ℓ : ℕ} {Pt : Type} (k nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  k < nInst → s.1.2.2.2.1.length ≤ k

private theorem foldr_set_len {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × List α) => (acc.1 + 1, (if p acc.1 then val else x) :: acc.2))
        (0, [])).2.length = xs.length
  | [] => rfl
  | _ :: xs => by simp only [List.foldr_cons, List.length_cons, foldr_set_len p val xs]

private theorem localListSetE_eval_len_eq {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) :
    ((listSetE K lE iE valE).eval ρ).length = ((lE.eval ρ).take K).length := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero, env_get_succ]
  exact foldr_set_len (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (valE.eval ρ)
    ((lE.eval ρ).take K)

private theorem prepLocalSmE2EE_eval_inl_insts {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod
      (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.2.2.2.2.1 = x.1.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  exact (Sum.inr_ne_inl h).elim

private theorem appLiftPrep_inl_insts_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt)
      (Ty.prod
        (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.1 = (argE.eval ρ).1.2.2.2.1 := by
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
    have hinsts := prepLocalSmE2EE_eval_inl_insts qStart nCorr nPrins x p hr
    obtain ⟨a, b0, cp, adv, insts, metas, rest⟩ := p
    obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix⟩ := x
    dsimp only at hinsts
    exact congrArg (List.map (liftVal (Pt := Pt))) hinsts

private theorem finishLocalSmE2EE_eval_insts_len_le {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart : ℕ) (x : (finishLocalSmInTy S ℓ).denote) :
    ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) qStart).eval (.cons x .nil)).2.2.2.1.length ≤
      x.1.2.2.2.1.length := by
  unfold finishLocalSmE2EE
  dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  exact (localListSetE_eval_len_eq qStart _ _ _ _).trans_le (List.length_take_le' qStart _)

private theorem appLiftFinish_insts_len_le {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)))
    (ρ : Env Γ) :
    ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.1.length ≤
      (argE.eval ρ).1.2.2.2.1.length := by
  have hx : argE.eval ρ = liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ)) :=
    (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hf := finishLocalSmE2EE_eval_insts_len_le (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) qStart x
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) qStart).eval (.cons x .nil) = s' at hf ⊢
  obtain ⟨b0, cp, adv, insts, metas, rest⟩ := s'
  obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix0, ctx0, qf0, r0, gs'0⟩ := x
  dsimp only at hf
  change (List.map (liftVal (Pt := Pt)) insts).length ≤
    (List.map (liftVal (Pt := Pt)) insts').length
  simp only [List.length_map]
  exact hf

private theorem qFree_of_isPure {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with (opPure | _) | _
      · dsimp only [qFree, modelRawTbl, e2eRawTbl]
        exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

private theorem exprOps_renExpr {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr f e) ↔ ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))

private def inlB {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private theorem isInl_of_inlB {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : exprOpsB (inlB (MP := MP)) e = true) : ExprOps IsInlE2EOp e :=
  ExprOps.mono (fun o ho => by rcases o with o | o <;> simp_all [inlB, IsInlE2EOp]) e
    (exprOps_of_exprOpsB _ e h)

private theorem isInl_prepLocalSmE2EE {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (nInst q1 q2 : ℕ) :
    ExprOps IsInlE2EOp
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst q1 q2) :=
  isInl_of_inlB _ rfl

private theorem isPure_appLiftE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {a b' : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b')
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (hf : ExprOps IsInlE2EOp f) (ha : ExprOps IsPureE2EOp argE) :
    ExprOps IsPureE2EOp ((stOps ℓ MP).appLiftE f argE) :=
  ⟨ha, (exprOps_renExpr _ _).2 (isPure_liftE2E _ hf)⟩

private theorem psuppNF_true {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t) :
    PSuppNF ℓ Pt MP w hw0 A P c (fun _ _ => True) :=
  fun _ _ _ _ => trivial

theorem psuppNF_ret {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (KO ℓ MP) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P (.ret e) R := by
  unfold PSuppNF
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 e hq]
  exact CSuppNF.ret e h

theorem psuppNF_bind {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c Ra)
    (hk : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.bind c k) R :=
  CSuppNF.bind hc hk

theorem psuppNF_caseSum {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {R : Env Γ → t.denote → Prop}
    (e : Expr (KO ℓ MP) Γ (.sum a b))
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    {l : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {r : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (b :: Γ) t}
    (hl : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseSum e l r) R := by
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 e l r hq]
  exact CSuppNF.caseSum hl hr

/-- **`haltedStepLocalSmGenC` never increases `insts.length`**: for any `A : AnsPred`, every output
`y` in `PSuppNF` satisfies `y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length`. -/
theorem haltedStepLocalSmGenC_insts_len_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    (P : Env Γ → Prop) :
    PSuppNF ℓ Pt MP w hw0 A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        b qStart qInst qep σHE idxE sqE)
      (fun ρ y => y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length) := by
  unfold haltedStepLocalSmGenC
  set nInst := min qStart (min b.q_total S.N_send_tot)
  have hqTop : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE (.pair idxE sqE)) = true := by
    simp only [qFree, hqfS, hqfI, hqfQ, Bool.and_self]
  refine psuppNF_bind
    (psuppNF_ret (.pair σHE (.pair idxE sqE)) hqTop
      (R := fun ρ top => top.1 = σHE.eval ρ) fun _ _ => rfl) ?_
  refine psuppNF_bind
    (psuppNF_ret
      ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
        (.pair (.fst (.fst .v0)) (.snd .v0)))
      (qFree_of_isPure (SessG ℓ) _
        (isPure_appLiftE _ _ (isInl_prepLocalSmE2EE nInst b.q_total b.q_total)
          (by constructor <;> trivial)))
      (R := fun ρ1 po =>
        po = ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
          (.pair (.fst (.fst .v0)) (.snd .v0))).eval ρ1)
      fun _ _ => rfl) ?_
  refine psuppNF_caseSum .v0 rfl ?_ ?_
  · refine psuppNF_ret _ rfl fun ρ3 h => ?_
    rcases ρ3 with _ | ⟨ans, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩
    obtain ⟨⟨⟨_, htop⟩, hpo⟩, hinl⟩ := h
    simp only [envHd_cons, envTl_cons] at htop hpo hinl ⊢
    change po = .inl ans at hinl
    rw [hinl] at hpo
    have hinsts := appLiftPrep_inl_insts_eq (stOps ℓ MP) nInst b.q_total b.q_total
      (.pair (.fst (.fst .v0)) (.snd .v0)) (.cons top ρ) ans hpo.symm
    have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) _ _).eval (.cons top ρ))).1 = (σHE.eval ρ).1 := by
      change top.1.1 = _; rw [htop]
    dsimp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
    rw [hinsts, harg]
  · refine psuppNF_bind (psuppNF_true _ _) ?_
    refine psuppNF_bind (psuppNF_true _ _) ?_
    refine psuppNF_ret _ rfl fun ρ5 h => ?_
    rcases ρ5 with _ | ⟨y, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩⟩
    have htop : top.1 = σHE.eval ρ := h.1.1.1.1.2
    simp only [envTl_cons] at htop ⊢
    have hlen := appLiftFinish_insts_len_le (stOps ℓ MP) nInst
      (.pair (.fst (.fst .v4))
        (.pair (.fst (.snd .v4))
          (.pair (.snd (.snd .v2))
            (.pair (.fst (.snd .v2))
              (.pair (.fst .v0) (.fst (.snd .v0)))))))
      (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
    have harg : (((Expr.pair (.fst (.fst .v4))
        (.pair (.fst (.snd .v4))
          (.pair (.snd (.snd .v2))
            (.pair (.fst (.snd .v2))
              (.pair (.fst .v0) (.fst (.snd .v0))))))) :
        Expr (KO ℓ MP) _ _).eval
        (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))).1 = (σHE.eval ρ).1 := by
      change top.1.1 = _; rw [htop]
    rw [harg] at hlen
    exact hlen

/-- Corollary: `haltedStepLocalSmGenC` preserves `PrefixPreInstLen k nInst'`. -/
theorem haltedStepLocalSmGenC_pres_preInstLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qInst qep k nInst' : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ → PrefixPreInstLen k nInst' (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        b qStart qInst qep σHE idxE sqE)
      (fun _ y => PrefixPreInstLen k nInst' y.2) :=
  (haltedStepLocalSmGenC_insts_len_le S ℓ MP w hw0 A b qStart qInst qep σHE idxE sqE
    hqfS hqfI hqfQ P).conseq (fun _ h => h)
    (fun ρ _ hp hlen hk => hlen.trans (hPre ρ hp hk))

end PreInstLen

/-! ## §3. `handlePre_sem_and_ansPost_of_arms` & Stage-1 `ShortAnsAt ∧ BhAnsWordWFSat` Corollaries -/

section HandlePre

/-- Exact `.ctl` `.bind` subtree of `prefixHandlePreHalted` in `(redsHalted ...).prefixRed k`. -/
@[expose] def prefixCtlPreSubtreeC {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S)) :
    Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ
      (.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))) :=
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  .bind (localStartHaltedClampedC b_on qStart true σHE sidE)
    (.bind (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
      (.caseSum .v0
        (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
        (.ret (.inr (.pair (.fst .v0)
          (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))

/-- Arm-level `.ki` `PSuppNF` hypothesis for Stage-1 `prefixKiStepHaltedC subs0 b_on`. -/
@[expose] def PrefixKiPreHyp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  ∀ (m : ℕ), m < qTot → ∀ (kq : KeyIndQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kqE = true →
    Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) →
    (BitCodec.encode (Sum.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO →
    ∀ {P : Env Γ → Prop},
      (∀ ρ, P ρ → kqE.eval ρ = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) →
      (∀ ρ, P ρ → PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) →
      (∀ ρ, P ρ → PrefixPreInstLen k nInst (σHE.eval ρ)) →
      (∀ ρ, P ρ → R_st (σHE.eval ρ).1.2.2.2.2.2.1) →
      PSuppNF ℓ Pt MP w hw0 A P
        (prefixKiStepHaltedC subs0 b_on σHE kqE)
        (fun _ rs =>
          PrefixReach1Sem S ℓ b qStart qTot m rs.2 ∧
          KindGsInv S ℓ rs.2 ∧
          PrefixPreInstLen k nInst rs.2 ∧
          R_st rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (qTot - m) rs.1)

/-- Arm-level `.ctl` `PSuppNF` hypothesis for Stage-1 `prefixCtlPreSubtreeC`. -/
@[expose] def PrefixCtlPreHyp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  let nInst := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
  ∀ (m : ℕ), m < qTot → ∀ (sid : BHDRCtlQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true →
    (BitCodec.encode (Sum.inl (.inr sid) : (BhG S ℓ).Domain)).length ≤ nIO →
    ∀ {P : Env Γ → Prop},
      (∀ ρ, P ρ → sidE.eval ρ = sidV (ℓ := ℓ) (Pt := Pt) (bhCtlUnStart sid)) →
      (∀ ρ, P ρ → PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) →
      (∀ ρ, P ρ → PrefixPreInstLen k nInst (σHE.eval ρ)) →
      (∀ ρ, P ρ → R_st (σHE.eval ρ).1.2.2.2.2.2.1) →
      PSuppNF ℓ Pt MP w hw0 A P
        (prefixCtlPreSubtreeC S ℓ MP b qStart k σHE sidE)
        (fun _ res =>
          match res with
          | .inl (r, s') =>
            PrefixReach1Sem S ℓ b qStart qTot m s' ∧
            KindGsInv S ℓ s' ∧
            PrefixPreInstLen k nInst s' ∧
            R_st s'.1.2.2.2.2.2.1 ∧
            PrefixHandleAnsPost ℓ (qTot - m) r
          | .inr (_, (pv, s')) =>
            PrefixReachPSem S ℓ b qStart qTot (.inl (.inr sid)) pv s' ∧
            KindGsInv S ℓ s' ∧
            R_st s'.1.2.2.2.2.2.1)

/-- Generic Stage-1 `handlePre` semantic & answer postcondition parameterized over `cPre`. -/
@[expose] def PrefixHandlePreSemOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt))
          (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))) : Prop :=
  let nInst := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  ∀ (m : ℕ), m < qTot →
    ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach1 S ℓ nIO b qStart qTot (m + 1) s →
      KindGsInv S ℓ s →
      PrefixPreInstLen k nInst s →
      R_st s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ res ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
        match res with
        | .inl (r, s') =>
          PrefixReach1Sem S ℓ b qStart qTot m s' ∧
          KindGsInv S ℓ s' ∧
          PrefixPreInstLen k nInst s' ∧
          R_st s'.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (qTot - m) r
        | .inr (_, (pv, s')) =>
          PrefixReachPSem S ℓ b qStart qTot t pv s' ∧
          KindGsInv S ℓ s' ∧
          R_st s'.1.2.2.2.2.2.1

/-- Full Stage-1 `Rp'.handlePre` semantic & answer postcondition across `.inl` (continue) and
`.inr` (pause). -/
@[expose] def PrefixHandlePreSemOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  PrefixHandlePreSemOKFor S ℓ MP w nIO hw0 A b qStart k qTot R_st
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre

private theorem liftC_withCodec2Sat_reSampR2_handlePre {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).handlePre) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.handlePre) ρ) := rfl

theorem handlePre_sem_and_ansPost_of_arms_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (gE : Expr (atomicPureOps ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool)
    (cPre0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt))
          (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)))
    (cCtl : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt))
          (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cSm : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT)
        (PrefixExecSigmaTy S ℓ Pt)))
    (hgE : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        decide (Bundle32OkProp t))
    (hgs0 : ∀ (ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]),
      gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPre0 ρ) =
        gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (.caseSum .v1
              (.caseSum .v0 (.bind cKi (.ret (.inl .v0))) cCtl)
              (.bind cSm (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKiArm : ∀ (m : ℕ), m < qTot →
      ∀ (kq : KeyIndQuery S) (s : (PrefixExecSigmaTy S ℓ Pt).denote),
        Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) →
        (BitCodec.encode (Sum.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO →
        PrefixReach1 S ℓ nIO b qStart qTot (m + 1) s →
        KindGsInv S ℓ s →
        PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) s →
        R_st s.1.2.2.2.2.2.1 →
        PSuppNF ℓ Pt MP w (hwPos hWin) A
          (fun ρ =>
            Env.get ρ .zero = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq ∧
            Env.get ρ (.succ (.succ .zero)) = s)
          cKi
          (fun _ rs0 =>
            PrefixReach1Sem S ℓ b qStart qTot m rs0.2 ∧
            KindGsInv S ℓ rs0.2 ∧
            PrefixPreInstLen k
              (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) rs0.2 ∧
            R_st rs0.2.1.2.2.2.2.2.1 ∧
            PrefixHandleAnsPost ℓ (qTot - m) rs0.1))
    (hCtlArm : ∀ (m : ℕ), m < qTot →
      ∀ (sid0 : SessionId S) (s : (PrefixExecSigmaTy S ℓ Pt).denote),
        (BitCodec.encode (Sum.inl (.inr (.startDR sid0)) : (BhG S ℓ).Domain)).length ≤ nIO →
        PrefixReach1 S ℓ nIO b qStart qTot (m + 1) s →
        KindGsInv S ℓ s →
        PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) s →
        R_st s.1.2.2.2.2.2.1 →
        PSuppNF ℓ Pt MP w (hwPos hWin) A
          (fun ρ =>
            Env.get ρ .zero = sidV (ℓ := ℓ) (Pt := Pt) sid0 ∧
            Env.get ρ (.succ (.succ .zero)) = s)
          cCtl
          (fun _ res =>
            match res with
            | .inl (r, s') =>
              PrefixReach1Sem S ℓ b qStart qTot m s' ∧
              KindGsInv S ℓ s' ∧
              PrefixPreInstLen k
                (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) s' ∧
              R_st s'.1.2.2.2.2.2.1 ∧
              PrefixHandleAnsPost ℓ (qTot - m) r
            | .inr (_, (pv, s')) =>
              PrefixReachPSem S ℓ b qStart qTot (.inl (.inr (.startDR sid0))) pv s' ∧
              KindGsInv S ℓ s' ∧
              R_st s'.1.2.2.2.2.2.1))
    (hSmArm : ∀ (m : ℕ), m < qTot →
      ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote),
        PrefixReach1Sem S ℓ b qStart qTot (m + 1) s →
        KindGsInv S ℓ s →
        PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) s →
        R_st s.1.2.2.2.2.2.1 →
        PSuppNF ℓ Pt MP w (hwPos hWin) A
          (fun ρ => Env.get ρ (.succ .zero) = s)
          cSm
          (fun _ y =>
            PrefixReach1Sem S ℓ b qStart qTot m y.2 ∧
            KindGsInv S ℓ y.2 ∧
            PrefixPreInstLen k
              (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) y.2 ∧
            R_st y.2.1.2.2.2.2.2.1 ∧
            PrefixHandleAnsPost ℓ (qTot - m) (.inr y.1))) :
    PrefixHandlePreSemOKFor S ℓ MP w nIO (hwPos hWin) A b qStart k qTot R_st
      (.ite gE cPre0 (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))) := by
  intro m hm s t hs hGs hPreLen hR ht res hres
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  have hSem1 : PrefixReach1Sem S ℓ b qStart qTot (m + 1) s :=
    ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs).2
  dsimp only [wireEval] at hres
  rw [hgE s t] at hres
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hres
    let ρ0 : Env [PrefixExecSigmaTy S ℓ Pt, Cd.Q] := .cons s (.cons (Cd.qenc t) .nil)
    have hgs := hgs0 ρ0
    let outTy : Ty (atomicSig ℓ Pt) :=
      .sum (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))
    let lBranch : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
        [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] outTy :=
      .caseSum .v0 (.bind cKi (.ret (.inl .v0))) cCtl
    let rBranch : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
        [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] outTy :=
      .bind cSm (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))
    have hStep0 :
        wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) (.caseSum .v1 lBranch rBranch)) ρ0 =
        wireEval (.caseSum .v1 (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch)
          (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) rBranch)) ρ0 :=
      congrArg (fun c => wireEval c ρ0)
        (lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v1 lBranch rBranch rfl)
    rcases t with (kq | cq) | ⟨i, sq⟩
    · let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
            PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (Sum.inl (keyIndQenc kq))
          (.cons s (.cons (Cd.qenc (.inl (.inl kq))) .nil))
      let ρ_ki := Env.cons (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) ρ1
      have h1 :
          wireEval (.caseSum .v1 (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch)
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) rBranch)) ρ0 =
          wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch) ρ1 := rfl
      have h2 :
          wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch) ρ1 =
          wireEval (.caseSum .v0
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) (.bind cKi (.ret (.inl .v0))))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cCtl)) ρ1 :=
        congrArg (fun c => wireEval c ρ1)
          (lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v0 _ _ rfl)
      have h3 :
          wireEval (.caseSum .v0
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) (.bind cKi (.ret (.inl .v0))))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cCtl)) ρ1 =
          wireEval (.bind (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cKi) (.ret (.inl .v0))) ρ_ki := rfl
      have hres' := Eq.mp
        (congrArg (res ∈ ·)
          (hgs.trans (congrArg (gsupp _ (AnsPred.inl A)) ((hStep0.trans h1).trans (h2.trans h3)))))
        hres
      obtain ⟨rs0, hrs0, hret⟩ := mem_gsupp_bind hres'
      have hresEq : res = .inl rs0 := eq_of_mem_gsupp_retW (AnsPred.inl A) hret
      rw [hresEq]
      exact hKiArm m hm kq s hb ht hs hGs hPreLen hR ρ_ki ⟨rfl, rfl⟩ rs0 hrs0
    · rcases cq with ⟨sid0⟩
      let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
            PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (Sum.inr (sidV (ℓ := ℓ) (Pt := Pt) sid0))
          (.cons s (.cons (Cd.qenc (.inl (.inr (.startDR sid0)))) .nil))
      let ρ_ctl := Env.cons (sidV (ℓ := ℓ) (Pt := Pt) sid0) ρ1
      have h1 :
          wireEval (.caseSum .v1 (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch)
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) rBranch)) ρ0 =
          wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch) ρ1 := rfl
      have h2 :
          wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch) ρ1 =
          wireEval (.caseSum .v0
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) (.bind cKi (.ret (.inl .v0))))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cCtl)) ρ1 :=
        congrArg (fun c => wireEval c ρ1)
          (lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v0 _ _ rfl)
      have h3 :
          wireEval (.caseSum .v0
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) (.bind cKi (.ret (.inl .v0))))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cCtl)) ρ1 =
          wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cCtl) ρ_ctl := rfl
      have hres' := Eq.mp
        (congrArg (res ∈ ·)
          (hgs.trans (congrArg (gsupp _ (AnsPred.inl A)) ((hStep0.trans h1).trans (h2.trans h3)))))
        hres
      have hOut := hCtlArm m hm sid0 s ht hs hGs hPreLen hR ρ_ctl ⟨rfl, rfl⟩ res hres'
      rcases res with ⟨r, s'⟩ | ⟨_, pv, s'⟩ <;> exact hOut
    · let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (min i (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq) ρ0
      have h1 :
          wireEval (.caseSum .v1 (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) lBranch)
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) rBranch)) ρ0 =
          wireEval (.bind (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cSm)
            (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) ρ_sm := by
        rcases sq with (((_ | _) | _) | _) | _ <;> rfl
      have hres' := Eq.mp
        (congrArg (res ∈ ·) (hgs.trans (congrArg (gsupp _ (AnsPred.inl A)) (hStep0.trans h1))))
        hres
      obtain ⟨y, hy, hret⟩ := mem_gsupp_bind hres'
      have hresEq : res = .inl (.inr y.1, y.2) := eq_of_mem_gsupp_retW (AnsPred.inl A) hret
      rw [hresEq]
      exact hSmArm m hm s hSem1 hGs hPreLen hR ρ_sm rfl y hy
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hres
    rcases res with ⟨r, s'⟩ | p
    · have hEq := mem_gsupp_pure hres
      injection hEq with hPair
      have hr : r = .inl (.inl (.inl ())) := congrArg Prod.fst hPair
      have hs' : s' = s := congrArg Prod.snd hPair
      rw [hr, hs']
      exact ⟨hSem1.mono (Nat.le_succ m), hGs, hPreLen, hR,
        prefixHandleAnsPost_guard_dflt ℓ (qTot - m)⟩
    · cases mem_gsupp_pure hres

/-- Full Stage-1 `PSuppNF` step for `haltedStepLocalSmGenC`, packaging `PrefixReach1Sem`,
`KindGsInv`, `PrefixPreInstLen`, `R_st`, and `PrefixHandleAnsPost` without unfolding any outer
reduction structure. -/
theorem haltedStepLocalSm_full_stage1 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qInst k qTot : ℕ)
    (hu144 : qTot ≤ 2 ^ 144)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (m : ℕ) (hm : m < qTot)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    (hSem1 : ∀ ρ, P ρ → PrefixReach1Sem S ℓ b qStart qTot (m + 1) (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ))
    (hPreLen : ∀ ρ, P ρ →
      PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
        (σHE.eval ρ))
    (hR : ∀ ρ, P ρ → R_st (σHE.eval ρ).1.2.2.2.2.2.1) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
      (fun _ y =>
        PrefixReach1Sem S ℓ b qStart qTot m y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) y.2 ∧
        R_st y.2.1.2.2.2.2.2.1 ∧
        PrefixHandleAnsPost ℓ (qTot - m) (.inr y.1)) := by
  intro ρ hp y hy
  have hu_add : qTot - (m + 1) + 1 = qTot - m := by omega
  have hu_le : (qTot - (m + 1)) + 1 ≤ 2 ^ 144 := by omega
  obtain ⟨hStateNext, hGsNext, hAnsNext, hTailEq⟩ :=
    haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst (qTot - (m + 1))
      hu_le σHE idxE sqE hqfS hqfI hqfQ
      (fun ρ' h' => (hSem1 ρ' h').2) hGs ρ hp y hy
  have hLenNext :=
    haltedStepLocalSmGenC_pres_preInstLen S ℓ MP w (hwPos hWin) A (onlineClampedBudget b)
      qStart qInst qep k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
      σHE idxE sqE hqfS hqfI hqfQ hPreLen ρ hp y hy
  rw [hu_add] at hStateNext hAnsNext
  have hStEq : y.2.1.2.2.2.2.2.1 = (σHE.eval ρ).1.2.2.2.2.2.1 := congrArg Prod.fst hTailEq
  exact ⟨⟨Nat.le_of_lt hm, hStateNext⟩, hGsNext, hLenNext, hStEq ▸ hR ρ hp, hAnsNext⟩

/-- **`handlePre_sem_and_ansPost_of_arms`** on `Rp'.handlePre` (requiring only `MPrimGuardOn A`):
combines the `qEncBundle32OkPureE` guard split, `hKiPre`, `hCtlPre`, and the concrete `.sm` arm
(`HaltedPrefixSmSem.haltedStepLocalSm_prefixSmSem` + `haltedStepLocalSmGenC_insts_len_le`). -/
theorem handlePre_sem_and_ansPost_of_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : qTot ≤ 2 ^ 144)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (hKiPre : PrefixKiPreHyp S ℓ MP w nIO (hwPos hWin) A b qStart k qTot R_st)
    (hCtlPre : PrefixCtlPreHyp S ℓ MP w nIO (hwPos hWin) A b qStart k qTot R_st) :
    PrefixHandlePreSemOK S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot R_st := by
  let b_on := onlineClampedBudget b
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
    MP.sp.decT MP.sp.encT qStart
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R_orig)
  let cKi0 := prefixKiStepHaltedC subs0 b_on
    (Γ := [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
      .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cCtl0 := prefixCtlPreSubtreeC S ℓ MP b qStart k
    (Γ := [sidT (ℓ := ℓ) (Pt := Pt) S,
      .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cSm0 : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT)
        (PrefixExecSigmaTy S ℓ Pt)) :=
    haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)
  have hPreEq : R_orig.handlePre =
      .caseSum .v1
        (.caseSum .v0 (.bind cKi0 (.ret (.inl .v0))) cCtl0)
        (.bind cSm0 (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  exact handlePre_sem_and_ansPost_of_arms_for S ℓ MP w nIO hWin A
    b qStart k qTot R_st
    (qEncBundle32OkPureE S ℓ Pt)
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePre
    cKi0 cCtl0 cSm0
    (fun s t => qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w s t)
    (fun ρ =>
      ((gsupp_liftPureRed2_handlePre (W := SessG ℓ) MP R0_sat A ρ).trans
        (liftC_withCodec2Sat_reSampR2_handlePre S ℓ MP w (hwPos hWin) R_orig (AnsPred.inl A) ρ)).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) c) ρ)) hPreEq))
    (fun m hm kq s hb ht hs hGs hPreLen hR =>
      hKiPre m hm kq .v2 .v0 rfl rfl hb ht
        (fun _ h => h.1)
        (fun _ h => Eq.mp (congrArg (PrefixReach1 S ℓ nIO b qStart qTot (m + 1)) h.2.symm) hs)
        (fun _ h => Eq.mp (congrArg (KindGsInv S ℓ) h.2.symm) hGs)
        (fun _ h => Eq.mp (congrArg (PrefixPreInstLen k _) h.2.symm) hPreLen)
        (fun _ h =>
          Eq.mp (congrArg (fun x : (PrefixExecSigmaTy S ℓ Pt).denote => R_st x.1.2.2.2.2.2.1)
            h.2.symm) hR))
    (fun m hm sid0 s ht hs hGs hPreLen hR =>
      hCtlPre m hm (.startDR sid0) .v2 .v0 rfl rfl ht
        (fun _ h => h.1)
        (fun _ h => Eq.mp (congrArg (PrefixReach1 S ℓ nIO b qStart qTot (m + 1)) h.2.symm) hs)
        (fun _ h => Eq.mp (congrArg (KindGsInv S ℓ) h.2.symm) hGs)
        (fun _ h => Eq.mp (congrArg (PrefixPreInstLen k _) h.2.symm) hPreLen)
        (fun _ h =>
          Eq.mp (congrArg (fun x : (PrefixExecSigmaTy S ℓ Pt).denote => R_st x.1.2.2.2.2.2.1)
            h.2.symm) hR))
    (fun m hm s hSem1 hGs hPreLen hR =>
      haltedStepLocalSm_full_stage1 S ℓ MP qep w hWin hMPrim b qStart qInst k qTot hu144 R_st m hm
        .v1 (.fst .v0) (.snd .v0) rfl rfl rfl
        (fun _ h => Eq.mp (congrArg (PrefixReach1Sem S ℓ b qStart qTot (m + 1)) h.symm) hSem1)
        (fun _ h => Eq.mp (congrArg (KindGsInv S ℓ) h.symm) hGs)
        (fun _ h => Eq.mp (congrArg (PrefixPreInstLen k _) h.symm) hPreLen)
        (fun _ h =>
          Eq.mp (congrArg (fun x : (PrefixExecSigmaTy S ℓ Pt).denote => R_st x.1.2.2.2.2.2.1)
            h.symm) hR))

end HandlePre

end PreSemPart

section PreClosedPart

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Env Expr Ty atomicSig sidT)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (PrefixKiRespLenInv
  localStartHaltedClampedC_pres_kiRespLen prefixKiStepHaltedC_prefixSem_anyA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (prefixReach1_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem (handlePre_ctl_prefixSem
  promoteSlotKC_clamped_prefixSem)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd_cons envTl_cons)

/-! ## §1. Closed Stage-1 `Rp'.init` & `Rp'.resume` (`R_st := PrefixKiRespLenInv`) -/

section ClosedInitAndResume

/-- `qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1)` holds unconditionally from the definition of
`prefixQTot b qStart qs = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i`. -/
theorem qStart_le_two_pow_32_add_prefixQTot_succ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1) := by
  change qStart ≤ 2 ^ 32 + ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 1)
  omega

end ClosedInitAndResume

/-! ## §2. Discharging `PrefixKiPreHyp` & `PrefixCtlPreHyp` at `PrefixKiRespLenInv` -/

section ClosedArms

/-- **Unconditional Stage-1 `.ki` arm discharger (`prefixKiPreHyp_kiRespLen`)**: proves
`PrefixKiPreHyp ... PrefixKiRespLenInv` for **every** `A : AnsPred` via
`HaltedPrefixKiSem.prefixKiStepHaltedC_prefixSem_anyA`. -/
theorem prefixKiPreHyp_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ) :
    PrefixKiPreHyp S ℓ MP w nIO hw0 A b qStart k qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro m hm kq Γ σHE kqE hqfS _hqfKq _hb _ht P _hkqEval hR1 hGs hPreLen hKi ρ hp rs hrs
  have hu : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  have hStep :=
    prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w hw0 A
      (b := b) (qStart := qStart) (u := qTot - (m + 1)) (u' := qTot - m) hu
      (onlineClampedBudget b) σHE kqE hqfS
      (fun ρ' hp' =>
        ⟨((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ')).1 (hR1 ρ' hp')).2.2,
         hKi ρ' hp',
         hGs ρ' hp'⟩)
      ρ hp rs hrs
  obtain ⟨⟨hInstEq, -⟩, ⟨hStateSem, hKi', hGs'⟩, hAns⟩ := hStep
  have hPreLen' :
      PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) rs.2 := by
    intro hk
    rw [hInstEq]
    exact hPreLen ρ hp hk
  exact ⟨⟨Nat.le_of_lt hm, hStateSem⟩, hGs', hPreLen', hKi', hAns⟩

/-- **Unconditional `PSuppNF` preservation of `PrefixKiRespLenInv` across `prefixCtlPreSubtreeC`**
(across both `.inl` continue and `.inr` pause outputs, for every `A : AnsPred`). -/
theorem prefixCtlPreSubtreeC_pres_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    {P : Env Γ → Prop}
    (hKi : ∀ ρ, P ρ → PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1) :
    PSuppNF ℓ Pt MP w hw0 A P
      (prefixCtlPreSubtreeC S ℓ MP b qStart k σHE sidE)
      (fun _ res =>
        match res with
        | .inl (_, s') => PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s'.1.2.2.2.2.2.1
        | .inr (_, (_, s')) => PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s'.1.2.2.2.2.2.1) := by
  unfold prefixCtlPreSubtreeC
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  refine psuppNF_bind
    (localStartHaltedClampedC_pres_kiRespLen S ℓ MP w hw0 b_on qStart true A σHE sidE hqfS hKi) ?_
  refine psuppNF_bind
    (promoteSlotKC_clamped_prefixSem S ℓ w hw0 MP A qStart nInst (.nat (min k nInst))
      (.fst .v0) (.fst (.snd .v0)) rfl rfl rfl) ?_
  refine psuppNF_caseSum .v0 rfl ?_ ?_
  · refine psuppNF_ret _ rfl fun ρ₃ h => ?_
    rcases ρ₃ with _ | ⟨⟨idx', d'⟩, _ | ⟨vProm, _ | ⟨yStart, ρ⟩⟩⟩
    obtain ⟨⟨⟨_, hKiStart⟩, hProm⟩, hEqSum⟩ := h
    simp only [envHd_cons, envTl_cons] at hKiStart hProm hEqSum ⊢
    change vProm = .inl (idx', d') at hEqSum
    subst hEqSum
    have hd' : d' = yStart.2.1 := hProm.2.1
    change PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d'.2.2.2.2.2.1
    rw [hd']
    exact hKiStart
  · refine psuppNF_ret _ rfl fun ρ₃ h => ?_
    rcases ρ₃ with _ | ⟨⟨ctx, idx', d'⟩, _ | ⟨vProm, _ | ⟨yStart, ρ⟩⟩⟩
    obtain ⟨⟨⟨_, hKiStart⟩, hProm⟩, hEqSum⟩ := h
    simp only [envHd_cons, envTl_cons] at hKiStart hProm hEqSum ⊢
    change vProm = .inr (ctx, (idx', d')) at hEqSum
    subst hEqSum
    have hStEq : d'.2.2.2.2.2.1 = yStart.2.1.2.2.2.2.2.1 := hProm.2.2.2.1
    change PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d'.2.2.2.2.2.1
    rw [hStEq]
    exact hKiStart

/-- **Stage-1 `.ctl` arm discharger (`prefixCtlPreHyp_kiRespLen`)**: combines
`HaltedPrefixStartSem.handlePre_ctl_prefixSem` with `prefixCtlPreSubtreeC_pres_kiRespLen` under
`hWin : RAMWordWindow w` and `hMPrim : MPrimGuardOn A`. -/
theorem prefixCtlPreHyp_kiRespLen {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart k qTot : ℕ) :
    PrefixCtlPreHyp S ℓ MP w nIO (hwPos hWin) A b qStart k qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro m hm sid Γ σHE sidE hqfS hqfSid _ht P _hsidEval hR1 hGs hPreLen hKi ρ hp res hres
  have h1 := handlePre_ctl_prefixSem S ℓ nIO w MP hWin hMPrim b qStart qTot k m hm sid
    σHE sidE hqfS hqfSid hR1 hGs hPreLen ρ hp res hres
  have h2 := prefixCtlPreSubtreeC_pres_kiRespLen S ℓ MP w (hwPos hWin) A b qStart k
    σHE sidE hqfS hKi ρ hp res hres
  rcases res with ⟨r, s'⟩ | ⟨_, pv, s'⟩
  · exact ⟨h1.1, h1.2.1, h1.2.2.1, h2, h1.2.2.2⟩
  · exact ⟨h1.1, h1.2, h2⟩

end ClosedArms

/-! ## §3. Closed Stage-1 `Rp'.handlePre` & `ShortAnsAt ∧ BhAnsWordWFSat` Corollaries -/

section ClosedHandlePre

/-- **Closed Stage-1 `Rp'.handlePre` semantic & answer closer (`handlePre_closed_sem_and_ansPost`)**
with **zero** arm hypotheses (requiring only `MPrimGuardOn A` and `qTot ≤ 2 ^ 144`). -/
theorem handlePre_closed_sem_and_ansPost {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : qTot ≤ 2 ^ 144) :
    PrefixHandlePreSemOK S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) :=
  handlePre_sem_and_ansPost_of_arms S ℓ MP qep w nIO hWin hMPrim b qStart qDR qInst k qTot hu144
    (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt))
    (prefixKiPreHyp_kiRespLen S ℓ MP w nIO (hwPos hWin) A b qStart k qTot)
    (prefixCtlPreHyp_kiRespLen S ℓ MP w nIO hWin hMPrim b qStart k qTot)

end ClosedHandlePre

end PreClosedPart

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
