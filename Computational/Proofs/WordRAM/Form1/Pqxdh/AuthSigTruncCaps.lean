/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs

/-!
# `AuthSigSideNoWireMax` Width Headroom, `CompCapsLe`, & `compDelta` Bounds (`AuthSigTruncCaps`)

Untrusted proof module (`std3` axioms only, `0` heartbeat/recursion raises). Establishes
`fits_of_linear_ramWidthOK`, `sumCaps_init_finish_le`, `sumCaps_handle_le`, and `compDelta_handle_le`
on `a1s2KindProgH` at all word widths `64 ≤ w ≤ 192` and wire caps `n` (including `n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps

open _root_.MainSecurity (Fits RAMWidthOK ramTime)
open _root_.ReductionDsl (Comp Expr Iface Ops PB Sig Ty Var bits bits_mul pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (AuthSigSideNoWireMax)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32 authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqGapDhIface pqPrimIface pqSig pqSigAndDdhIface
  pqxdhOps)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp mapExpr
  mapSamp tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlHeightCap
  avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlSearchPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE dispatchAuthQ liftExpr1 liftExpr2 wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gHaltGuard2E
  a1gInitPrin2LegC a1s2KindInit a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin
  a1sArm_recv a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery a1sCaseAPa2AtomicE
  a1sDelegateCoreArm a1sIsFrozenE a1sPutSimSigBE a1sSimAtomicE a1sSigBAtomicE a1sWrapNonSendArm
  auxFgCtrE auxFgRoAvlE auxFgRootCtrE auxFgRootRoAvlE auxFgRootSessE auxFgSessE auxRawAvlE
  emptyFgAuthShadowAuxE fgAuxMkE fgCoreArm_roQuery fgCorruptLegC fgGenOpkLegC fgRecvShadowB
  fgRecvShadowC fgSessScanC liftCs1 liftGdh0 liftGdh1 patchWithShadowC roParsedPrePosC
  rootPatchWithShadowC rootSessScanC saFgCtr saFgSess saRootCtr saRootSess sampleRootPair64LegC
  simPrependFgAndLogE simPrependLogE simPrependRawAndLogE simPrependRootE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gGenSpk2CH
  a1gGenSpk2LegCH a1s2KindHandleH a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH
  a1sSendCheckLegCH fgCoreArm_roRootQueryH fgCoreArm_sendH fgGenSpk2CH fgSend2ShadowCH roRootBoth32E
  sendBundleOkB5E)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_handle_nb a1s2H_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (compNB_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (compDelta exprDelta sampIdxCap sumCapsComp sumCapsExpr isNatLit?)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)

/-! ## §2. `AuthSigSideNoWireMax` Width Headroom, `CompCapsLe`/`compDelta`, `canonKiTrunc` Transfer, & `AuSigReach2` -/

/-- Under `AuthSigSideNoWireMax S b w n`, any `C + K_q * b.q_total + K_n * authNIO n` with
`C < 2 ^ 62`, `K_q ≤ 2 ^ 34`, `K_n ≤ 60000` fits in `w` bits. -/
theorem fits_of_linear_ramWidthOK {S : Setup} {b : QueryBudget} {w n C K_q K_n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n)
    (hC : C < 2 ^ 62) (hKq : K_q ≤ 2 ^ 34) (hKn : K_n ≤ 60000) :
    Fits w (C + K_q * b.q_total + K_n * authNIO n) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hW : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n) :=
    hs.2.2.2
  set T := 2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)
  have hTw : (T + authNIO n + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    rcases Nat.eq_zero_or_pos ((T + authNIO n + 1) * (w + 1)) with hz | hp
    · rw [hz]; exact Nat.one_le_two_pow
    · exact (Nat.log_lt_iff_lt_pow (by omega) hp.ne').mp (by omega)
  have hn20 : 2 ^ 20 ≤ authNIO n := by unfold authNIO; exact Nat.le_max_right _ _
  have hMinGe : 1024 * ((b.q_total + 1) * (authNIO n + 1)) ≤
      pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) := by
    unfold pqxdhRAMTimeMin pqxdhRAMTime pqxdhRAMTimeSplit ramTime MainSecurity.ramQueryIOK
    exact le_min (by omega) (by omega)
  have hTge : 2048 * ((b.q_total + 1) * (authNIO n + 1)) ≤ T := by omega
  have hKqB : K_q * b.q_total ≤ 16 * T := by
    have h1 : K_q ≤ 32768 * (authNIO n + 1) := by omega
    calc K_q * b.q_total ≤ 32768 * (authNIO n + 1) * b.q_total := Nat.mul_le_mul_right _ h1
      _ ≤ 16 * (2048 * ((b.q_total + 1) * (authNIO n + 1))) := by nlinarith
      _ ≤ 16 * T := Nat.mul_le_mul_left 16 hTge
  have hKnB : K_n * authNIO n ≤ 30 * T := by
    calc K_n * authNIO n ≤ 60000 * (authNIO n + 1) := by nlinarith
      _ ≤ 30 * (2048 * ((b.q_total + 1) * (authNIO n + 1))) := by nlinarith
      _ ≤ 30 * T := Nat.mul_le_mul_left 30 hTge
  have h65T : 65 * T < 2 ^ w := by nlinarith
  unfold Fits
  by_cases hCT : C ≤ 18 * T
  · omega
  · have h64w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
    omega

theorem authNIO_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) :
    n + 2 ^ 18 ≤ authNIO n ∧ authNIO n < 2 ^ w ∧ authNIO n < 2 ^ 192 := by
  have hn : n + 2 ^ 18 ≤ authNIO n := by unfold authNIO; exact Nat.le_max_left _ _
  have hfit : Fits w (0 + 0 * b.q_total + 1 * authNIO n) :=
    fits_of_linear_ramWidthOK hs (by decide) (by decide) (by decide)
  unfold Fits at hfit
  have hw192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hs.1.2
  exact ⟨hn, by omega, by omega⟩

theorem b_q_total_le_two_pow_192 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : AuthSigSideNoWireMax S b w n) : b.q_total ≤ 2 ^ 192 := by
  have hfit : Fits w (0 + 1 * b.q_total + 0 * authNIO n) :=
    fits_of_linear_ramWidthOK hs (by decide) (by decide) (by decide)
  unfold Fits at hfit
  have hw192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hs.1.2
  omega

/-! ### `ExprCapsLe` / `CompCapsLe` & `compDelta` Bounds on `a1s2KindProgH` -/

private def ExprCapsLe {S₀ : Sig} {O₀ : Ops S₀} (M : ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O₀ Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => n ≤ M
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k ≤ M ∧ ExprCapsLe M a
  | _, _, .not a | _, _, .len a | _, _, .fst a | _, _, .snd a | _, _, .inl a
  | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .tconst a => ExprCapsLe M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b => ExprCapsLe M a ∧ ExprCapsLe M b
  | _, _, .appendL K a b => K ≤ M ∧ ExprCapsLe M a ∧ ExprCapsLe M b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      ExprCapsLe M c ∧ ExprCapsLe M a ∧ ExprCapsLe M b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K ≤ M ∧ ExprCapsLe M l ∧ ExprCapsLe M p
  | _, _, .foldrB K l z f => K ≤ M ∧ ExprCapsLe M l ∧ ExprCapsLe M z ∧ ExprCapsLe M f

private def CompCapsLe (M : ℕ) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => ExprCapsLe M e
  | _, _, .sample s e => sampIdxCap s ≤ M ∧ ExprCapsLe M e
  | _, _, .bind c k => CompCapsLe M c ∧ CompCapsLe M k
  | _, _, .ite b c d => ExprCapsLe M b ∧ CompCapsLe M c ∧ CompCapsLe M d
  | _, _, .caseOpt e n s | _, _, .caseSum e n s => ExprCapsLe M e ∧ CompCapsLe M n ∧ CompCapsLe M s
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ ExprCapsLe M e ∧ CompCapsLe M body
  | _, _, .consumeFirstM K l p mk => K ≤ M ∧ ExprCapsLe M l ∧ CompCapsLe M p ∧ ExprCapsLe M mk
  | _, _, .foldM K l z f => K ≤ M ∧ ExprCapsLe M l ∧ ExprCapsLe M z ∧ CompCapsLe M f

private theorem sumCapsExpr_le_nodes {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (h : ExprCapsLe M e) :
    sumCapsExpr e ≤ M * exprNodes e := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [sumCapsExpr, exprNodes]
  | nat n => simp only [ExprCapsLe, sumCapsExpr, exprNodes, Nat.mul_one] at h ⊢; exact h
  | mulK k a iha | divK k a iha | modK k a iha =>
      have hk := h.1; have ha := iha h.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | not a iha | len a iha | fst a iha | snd a iha | inl a iha | inr a iha
  | some a iha | op _ a iha | tconst a iha =>
      have ha := iha h
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      have ha := iha h.1; have hb := ihb h.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | appendL K a b iha ihb =>
      have hK := h.1; have ha := iha h.2.1; have hb := ihb h.2.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      have hc := ihc h.1; have ha := iha h.2.1; have hb := ihb h.2.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      have hK := h.1; have hl := ihl h.2.1; have hp := ihp h.2.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K l z f ihl ihz ihf =>
      have hK := h.1; have hl := ihl h.2.1; have hz := ihz h.2.2.1; have hf := ihf h.2.2.2
      simp only [sumCapsExpr, exprNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem sumCapsComp_le_nodes {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (h : CompCapsLe M c) :
    sumCapsComp c ≤ M * compNodes c := by
  induction c with
  | ret e | query _ e =>
      have he := sumCapsExpr_le_nodes e h
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
      have he := sumCapsExpr_le_nodes e h.2; have hs := h.1
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | bind c k ihc ihk =>
      have hc := ihc h.1; have hk := ihk h.2
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      have hb := sumCapsExpr_le_nodes b h.1; have hc := ihc h.2.1; have hd := ihd h.2.2
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | iter K e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
      have hK := h.1; have he := sumCapsExpr_le_nodes e h.2.1; have hb := ih h.2.2
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l p mk ih =>
      have hK := h.1; have hl := sumCapsExpr_le_nodes l h.2.1
      have hp := ih h.2.2.1; have hmk := sumCapsExpr_le_nodes mk h.2.2.2
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z f ih =>
      have hK := h.1; have hl := sumCapsExpr_le_nodes l h.2.1
      have hz := sumCapsExpr_le_nodes z h.2.2.1; have hf := ih h.2.2.2
      simp only [sumCapsComp, compNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem exprCapsLe_rename {S₀ : Sig} {O₀ : Ops S₀} {M : ℕ} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O₀ Γ t) :
    ExprCapsLe M (exprRename ξ e) ↔ ExprCapsLe M e := by
  induction e generalizing Δ <;> simp [exprRename, ExprCapsLe, *]

private theorem compCapsLe_rename {M : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    CompCapsLe M (compRename ξ c) ↔ CompCapsLe M c := by
  induction c generalizing Δ <;> simp [compRename, CompCapsLe, exprCapsLe_rename, *]

private def LegSampIdxCap : PSamp → ℕ
  | .index K => K
  | _ => 0

private def LegCompCapsLe {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sCap : I.smp.Samp → ℕ) (M : ℕ) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => ExprCapsLe M e
  | _, _, .sample s e => sCap s ≤ M ∧ ExprCapsLe M e
  | _, _, .bind c k => LegCompCapsLe sCap M c ∧ LegCompCapsLe sCap M k
  | _, _, .ite b c d => ExprCapsLe M b ∧ LegCompCapsLe sCap M c ∧ LegCompCapsLe sCap M d
  | _, _, .caseOpt e n s | _, _, .caseSum e n s =>
      ExprCapsLe M e ∧ LegCompCapsLe sCap M n ∧ LegCompCapsLe sCap M s
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ ExprCapsLe M e ∧ LegCompCapsLe sCap M body
  | _, _, .consumeFirstM K l p mk =>
      K ≤ M ∧ ExprCapsLe M l ∧ LegCompCapsLe sCap M p ∧ ExprCapsLe M mk
  | _, _, .foldM K l z f =>
      K ≤ M ∧ ExprCapsLe M l ∧ ExprCapsLe M z ∧ LegCompCapsLe sCap M f

private theorem exprCapsLe_rename_mpr (M : ℕ) {S₀ : Sig} {O₀ : Ops S₀}
    {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O₀ Γ t) (h : ExprCapsLe M e) :
    ExprCapsLe M (exprRename ξ e) :=
  (exprCapsLe_rename ξ e).mpr h

private theorem compCapsLe_rename_mpr (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (h : CompCapsLe M c) :
    CompCapsLe M (compRename ξ c) :=
  (compCapsLe_rename ξ c).mpr h

private theorem legCompCapsLe_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {sCap : I.smp.Samp → ℕ} {M : ℕ} {Γ Δ : List (Ty pqSig)} {t : Ty pqSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqxdhOps I Γ t) :
    LegCompCapsLe sCap M (compRename ξ c) ↔ LegCompCapsLe sCap M c := by
  induction c generalizing Δ <;> simp [compRename, LegCompCapsLe, exprCapsLe_rename, *]

private theorem legCompCapsLe_rename_mpr (M : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {sCap : I.smp.Samp → ℕ} {Γ Δ : List (Ty pqSig)} {t : Ty pqSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqxdhOps I Γ t) (h : LegCompCapsLe sCap M c) :
    LegCompCapsLe sCap M (compRename ξ c) :=
  (legCompCapsLe_rename ξ c).mpr h

set_option linter.unusedSimpArgs false in
private theorem exprCapsLe_mapExpr (M : ℕ) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (h : ExprCapsLe M e) : ExprCapsLe M (mapExpr e) := by
  induction e with
  | var _ | unit | bool _ | none | nil => trivial
  | nat _ => exact h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih => exact ⟨h.1, ih h.2⟩
  | not _ ih | len _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | tconst _ ih =>
      exact ih h
  | op o a ih =>
      have ha := ih h
      rcases o with bo | uo
      · cases bo <;> simp [mapExpr, Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
          Computational.Proofs.SignalPqxdh.AtomicLift.aop, ExprCapsLe, ha] <;> try exact ha
      · cases uo <;> simp [mapExpr, Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
          Computational.Proofs.SignalPqxdh.AtomicLift.aop, ExprCapsLe, ha] <;> try exact ha
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | appendL _ _ _ iha ihb => exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      exact ⟨h.1, ihl h.2.1, ihp h.2.2⟩
  | foldrB _ _ _ _ ihl ihz ihf => exact ⟨h.1, ihl h.2.1, ihz h.2.2.1, ihf h.2.2.2⟩

set_option linter.unusedSimpArgs false in
private theorem compCapsLe_mapSamp {M : ℕ} {Γ : List (Ty pqAtomicSig)} (s : PSamp)
    (hs : LegSampIdxCap s ≤ M) :
    CompCapsLe M (mapSamp Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh (Γ := Γ) s) := by
  cases s <;> simp [mapSamp, CompCapsLe, ExprCapsLe, sampIdxCap, LegSampIdxCap,
    Computational.Proofs.SignalPqxdh.AtomicLift.r64W,
    Computational.Proofs.SignalPqxdh.AtomicLift.sampR64W, Expr.v0, Expr.v1, Expr.v2] at hs ⊢
  exact hs

set_option linter.unusedSimpArgs false in
private theorem compCapsLe_mapComp (M : ℕ) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ t) (hc : LegCompCapsLe LegSampIdxCap M c) :
    CompCapsLe M (mapComp tlAuthSigDdh c) := by
  induction c with
  | ret e => exact exprCapsLe_mapExpr M e hc
  | sample s _ => exact compCapsLe_mapSamp s hc.1
  | query g e =>
      have he := exprCapsLe_mapExpr M e hc
      rcases g with pt | (_ | ⟨⟩)
      · cases pt <;> simp [mapComp, tlAuthSigDdh,
          Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
          CompCapsLe, exprCapsLe_rename, he] <;> exact he
      · exact he
      · exact he
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      exact ⟨exprCapsLe_mapExpr M b hc.1, ihc hc.2.1, ihd hc.2.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact ⟨hc.1, exprCapsLe_mapExpr M e hc.2.1, ih hc.2.2⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨hc.1, exprCapsLe_mapExpr M l hc.2.1, ih hc.2.2.1, exprCapsLe_mapExpr M mk hc.2.2.2⟩
  | foldM _ l z _ ih =>
      exact ⟨hc.1, exprCapsLe_mapExpr M l hc.2.1, exprCapsLe_mapExpr M z hc.2.2.1, ih hc.2.2.2⟩

private theorem legCompCapsLe_liftGdhComp (M : ℕ) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (hc : LegCompCapsLe LegSampIdxCap M c) :
    LegCompCapsLe LegSampIdxCap M
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> exact hc
  | _ => simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, LegCompCapsLe]

private theorem legCompCapsLe_liftChal (M : ℕ) (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (hc : LegCompCapsLe LegSampIdxCap M c) :
    LegCompCapsLe LegSampIdxCap M (c.liftChal (C := C)) := by
  induction c with
  | query _ _ => exact hc
  | _ => simp_all [Comp.liftChal, LegCompCapsLe]

private theorem legCompCapsLe_liftBase (M : ℕ) (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (hc : LegCompCapsLe LegSampIdxCap M c) :
    LegCompCapsLe LegSampIdxCap M
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase (C := C) c) := by
  induction c with
  | query _ _ => exact hc
  | _ => simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, LegCompCapsLe]

private theorem le_of_ble_trans (k C M : ℕ) (h : Nat.ble k C = true) (hCM : C ≤ M) : k ≤ M :=
  (Nat.le_of_ble_eq_true h).trans hCM

open Lean Meta Elab Tactic in
private meta structure CapsCtx where
  mExpr  : Lean.Expr
  cBound : Lean.Expr
  hCM    : Lean.Expr
  bounds : Array (Lean.Expr × Lean.Expr)
  leRef  : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)

open Lean Meta Elab Tactic in
private meta def CapsCtx.proveLe (ctx : CapsCtx) (k : Lean.Expr) : MetaM Lean.Expr :=
  withCurrHeartbeats do
    if let some pf := (← ctx.leRef.get)[k]? then return pf
    let mut found : Option Lean.Expr := none
    for (bLhs, bPf) in ctx.bounds do
      if k == bLhs then found := some bPf; break
    if found.isNone then
      for (bLhs, bPf) in ctx.bounds do
        if ← withTransparency .reducible (isDefEq k bLhs) then found := some bPf; break
    if found.isNone then
      let bleExpr ← mkAppM ``Nat.ble #[k, ctx.cBound]
      if (← whnf bleExpr).isConstOf ``Bool.true then
        let pf := Lean.mkApp5 (Lean.mkConst ``le_of_ble_trans) k ctx.cBound ctx.mExpr
          (← mkEqRefl (Lean.mkConst ``Bool.true)) ctx.hCM
        found := some pf
    if found.isNone then
      for (bLhs, bPf) in ctx.bounds do
        if ← isDefEq k bLhs then found := some bPf; break
    match found with
    | some pf =>
        ctx.leRef.modify (·.insert k pf)
        return pf
    | none => throwError "comp_caps_le: no bound for {k} ≤ {ctx.mExpr}"

open Lean Meta Elab Tactic in
private meta def stepOnce (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e1 ← whnfCore e
  if e1 != e then return some e1
  if let some e2 ← unfoldDefinition? e then return some e2
  let e3 ← whnf e
  if e3 != e then return some e3
  return none

open Lean Meta Elab Tactic in
private meta def mkAnd (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``And.intro #[a, b]

open Lean Meta Elab Tactic in
private meta partial def walkExprCaps (ctx : CapsCtx) (e : Lean.Expr) : MetaM Lean.Expr :=
  withCurrHeartbeats do
    let fn := e.getAppFn
    let args := e.getAppArgs
    let n := args.size
    match fn with
    | .const nm _ =>
      if nm == ``Expr.var || nm == ``Expr.unit || nm == ``Expr.bool || nm == ``Expr.none ||
         nm == ``Expr.nil || nm == ``Expr.v0 || nm == ``Expr.v1 || nm == ``Expr.v2 ||
         nm == ``Expr.v3 || nm == ``Expr.v4 || nm == ``Expr.v5 || nm == ``Expr.v6 then
        return Lean.mkConst ``True.intro
      else if nm == ``Expr.nat then
        ctx.proveLe args[n - 1]!
      else if nm == ``Expr.mulK || nm == ``Expr.divK || nm == ``Expr.modK then
        mkAnd (← ctx.proveLe args[n - 2]!) (← walkExprCaps ctx args[n - 1]!)
      else if nm == ``Expr.not || nm == ``Expr.len || nm == ``Expr.fst || nm == ``Expr.snd ||
              nm == ``Expr.inl || nm == ``Expr.inr || nm == ``Expr.some || nm == ``Expr.op ||
              nm == ``Expr.tconst then
        walkExprCaps ctx args[n - 1]!
      else if nm == ``Expr.add || nm == ``Expr.sub || nm == ``_root_.ReductionDsl.Expr.lt || nm == ``Expr.eqN ||
              nm == ``Expr.and || nm == ``Expr.pair || nm == ``Expr.cons || nm == ``Expr.take ||
              nm == ``Expr.tget || nm == ``_root_.ReductionDsl.Expr.letE then
        mkAnd (← walkExprCaps ctx args[n - 2]!) (← walkExprCaps ctx args[n - 1]!)
      else if nm == ``Expr.appendL || nm == ``Expr.findB || nm == ``Expr.anyB || nm == ``Expr.mapB then
        let hK ← ctx.proveLe args[n - 3]!
        let ha ← walkExprCaps ctx args[n - 2]!
        let hb ← walkExprCaps ctx args[n - 1]!
        mkAnd hK (← mkAnd ha hb)
      else if nm == ``Expr.ite || nm == ``Expr.caseOpt || nm == ``Expr.caseSum || nm == ``Expr.tset then
        let hc ← walkExprCaps ctx args[n - 3]!
        let ha ← walkExprCaps ctx args[n - 2]!
        let hb ← walkExprCaps ctx args[n - 1]!
        mkAnd hc (← mkAnd ha hb)
      else if nm == ``Expr.foldrB then
        let hK ← ctx.proveLe args[n - 4]!
        let hl ← walkExprCaps ctx args[n - 3]!
        let hz ← walkExprCaps ctx args[n - 2]!
        let hf ← walkExprCaps ctx args[n - 1]!
        mkAnd hK (← mkAnd hl (← mkAnd hz hf))
      else if nm == ``exprRename then
        let sub ← walkExprCaps ctx args[n - 1]!
        mkAppM ``exprCapsLe_rename_mpr #[ctx.mExpr, args[n - 2]!, args[n - 1]!, sub]
      else if nm == ``mapExpr then
        let sub ← walkExprCaps ctx args[n - 1]!
        mkAppM ``exprCapsLe_mapExpr #[ctx.mExpr, args[n - 1]!, sub]
      else
        match ← stepOnce e with
        | some e' => walkExprCaps ctx e'
        | none => throwError "comp_caps_le: cannot walk Expr {e}"
    | _ =>
      match ← stepOnce e with
      | some e' => walkExprCaps ctx e'
      | none => throwError "comp_caps_le: cannot walk Expr {e}"

open Lean Meta Elab Tactic in
private meta partial def walkCompCaps (ctx : CapsCtx) (isLeg : Bool) (c : Lean.Expr) :
    MetaM Lean.Expr :=
  withCurrHeartbeats do
    let fn := c.getAppFn
    let args := c.getAppArgs
    let n := args.size
    match fn with
    | .const nm _ =>
      if nm == ``Comp.ret || nm == ``Comp.query then
        walkExprCaps ctx args[n - 1]!
      else if nm == ``Comp.sample then
        let capFn := Lean.mkConst (if isLeg then ``LegSampIdxCap else ``sampIdxCap)
        let hs ← ctx.proveLe (Lean.mkApp capFn args[n - 2]!)
        let he ← walkExprCaps ctx args[n - 1]!
        mkAnd hs he
      else if nm == ``Comp.bind then
        mkAnd (← walkCompCaps ctx isLeg args[n - 2]!) (← walkCompCaps ctx isLeg args[n - 1]!)
      else if nm == ``Comp.ite || nm == ``Comp.caseOpt || nm == ``Comp.caseSum then
        let hb ← walkExprCaps ctx args[n - 3]!
        let hc ← walkCompCaps ctx isLeg args[n - 2]!
        let hd ← walkCompCaps ctx isLeg args[n - 1]!
        mkAnd hb (← mkAnd hc hd)
      else if nm == ``Comp.iter || nm == ``Comp.findM || nm == ``Comp.anyM || nm == ``Comp.mapM then
        let hK ← ctx.proveLe args[n - 3]!
        let he ← walkExprCaps ctx args[n - 2]!
        let hb ← walkCompCaps ctx isLeg args[n - 1]!
        mkAnd hK (← mkAnd he hb)
      else if nm == ``Comp.consumeFirstM then
        let hK ← ctx.proveLe args[n - 4]!
        let hl ← walkExprCaps ctx args[n - 3]!
        let hp ← walkCompCaps ctx isLeg args[n - 2]!
        let hmk ← walkExprCaps ctx args[n - 1]!
        mkAnd hK (← mkAnd hl (← mkAnd hp hmk))
      else if nm == ``Comp.foldM then
        let hK ← ctx.proveLe args[n - 4]!
        let hl ← walkExprCaps ctx args[n - 3]!
        let hz ← walkExprCaps ctx args[n - 2]!
        let hf ← walkCompCaps ctx isLeg args[n - 1]!
        mkAnd hK (← mkAnd hl (← mkAnd hz hf))
      else if nm == ``compRename then
        let sub ← walkCompCaps ctx isLeg args[n - 1]!
        let lem := if isLeg then ``legCompCapsLe_rename_mpr else ``compCapsLe_rename_mpr
        mkAppM lem #[ctx.mExpr, args[n - 2]!, args[n - 1]!, sub]
      else if !isLeg && nm == ``mapComp then
        let sub ← walkCompCaps ctx true args[n - 1]!
        mkAppM ``compCapsLe_mapComp #[ctx.mExpr, args[n - 1]!, sub]
      else if isLeg && nm == ``_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp then
        let sub ← walkCompCaps ctx true args[n - 1]!
        mkAppM ``legCompCapsLe_liftGdhComp #[ctx.mExpr, args[n - 1]!, sub]
      else if isLeg && nm == ``Comp.liftChal then
        let sub ← walkCompCaps ctx true args[n - 1]!
        mkAppM ``legCompCapsLe_liftChal #[ctx.mExpr, args[0]!, args[n - 1]!, sub]
      else if isLeg && nm == ``_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase then
        let sub ← walkCompCaps ctx true args[n - 1]!
        mkAppM ``legCompCapsLe_liftBase #[ctx.mExpr, args[0]!, args[n - 1]!, sub]
      else
        match ← stepOnce c with
        | some c' => walkCompCaps ctx isLeg c'
        | none => throwError "comp_caps_le: cannot walk Comp {c}"
    | _ =>
      match ← stepOnce c with
      | some c' => walkCompCaps ctx isLeg c'
      | none => throwError "comp_caps_le: cannot walk Comp {c}"

open Lean Meta Elab Tactic in
local elab "comp_caps_le " hCMStx:term : tactic => withMainContext do
  let tgt ← getMainTarget
  unless tgt.isAppOfArity ``CompCapsLe 4 do
    throwError "comp_caps_le: expected CompCapsLe goal, got {tgt}"
  let args := tgt.getAppArgs
  let mExpr := args[0]!
  let cExpr := args[3]!
  let hCM ← Term.elabTerm hCMStx none
  let hCMTy ← inferType hCM
  let some (_, _, cBound, mBound) := hCMTy.app4? ``LE.le
    | throwError "comp_caps_le: expected C ≤ M hypothesis, got {hCMTy}"
  unless ← isDefEq mBound mExpr do
    throwError "comp_caps_le: upper bound mismatch {mBound} vs {mExpr}"
  let lctx ← getLCtx
  let mut bounds : Array (Lean.Expr × Lean.Expr) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some (_, _, lhs, rhs) := decl.type.app4? ``LE.le then
      if ← isDefEq rhs mExpr then
        bounds := bounds.push (lhs, decl.toExpr)
  let leRef ← IO.mkRef ({} : Std.HashMap Lean.Expr Lean.Expr)
  let ctx : CapsCtx := { mExpr, cBound, hCM, bounds, leRef }
  let fullPf ← walkCompCaps ctx false cExpr
  closeMainGoal `comp_caps_le fullPf

theorem sumCaps_init_finish_le (S : Setup) (b : QueryBudget) (hS : SetupFits32 S) :
    sumCapsComp (clampIn1 (a1s2KindProgH S b)).init ≤ 2 ^ 48 ∧
    sumCapsComp (clampIn1 (a1s2KindProgH S b)).finish ≤ 2 ^ 48 := by
  have h64 : 1073741824 ≤ 2 ^ 33 := by decide
  have hId : S.N_id ≤ 2 ^ 33 := le_trans hS.1 (by decide)
  have hRecv : S.N_recv ≤ 2 ^ 33 := le_trans hS.2.1 (by decide)
  have hMin : min b.q_total (min S.N_spk_tot S.N_recv) ≤ 2 ^ 33 :=
    le_trans (Nat.min_le_right _ _) (le_trans (Nat.min_le_right _ _) hRecv)
  have hcI : CompCapsLe (2 ^ 33) (clampPhase1 (a1s2KindInit S b)) := by comp_caps_le h64
  have hnI := compNodes_le_of_nb (compNB_clampPhase1 (a1s2H_init_nb S b))
  have hsI := sumCapsComp_le_nodes _ hcI
  dsimp only [a1s2KindProgH, PqCanonClampIn.clampExprSize] at hnI
  have hsF : sumCapsComp (clampIn1 (a1s2KindProgH S b)).finish ≤ 2 ^ 48 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  refine ⟨?_, hsF⟩
  change sumCapsComp (clampPhase1 (a1s2KindInit S b)) ≤ 2 ^ 48
  omega

theorem sumCaps_handle_le (S : Setup) (b : QueryBudget) (hS : SetupFits32 S)
    (hq : b.q_total ≤ 2 ^ 192) :
    sumCapsComp (a1s2KindHandleH S b) ≤ 2 ^ 50 + 2 ^ 49 + 300000 * b.q_total := by
  have _ := hS
  let F := AuthKindFuels.ofBudget S b
  let M := 2 ^ 33 + 2 * b.q_total
  have h64 : 1073741824 ≤ M := by omega
  have hKOn : F.K_on ≤ M := by have : F.K_on ≤ b.q_total := Nat.min_le_left _ _; omega
  have hKRo : F.K_ro ≤ M := by have : F.K_ro ≤ b.q_total := Nat.min_le_left _ _; omega
  have hMinOn : min F.K_on S.N_dh ≤ M := le_trans (Nat.min_le_left _ _) hKOn
  have hAvl : avlHeightCap F.K_cap ≤ M := by
    have hm := bits_mul 2 (bits F.K_cap)
    have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
      dsimp only [F, AuthKindFuels.ofBudget]
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
      omega
    have hb : bits F.K_cap ≤ 195 := by
      rcases Nat.eq_zero_or_pos F.K_cap with h0 | hp
      · rw [h0]; decide
      · have hlt : F.K_cap < 2 ^ 194 := by omega
        have hlog := Nat.log_lt_of_lt_pow hp.ne' hlt
        unfold bits; omega
    dsimp only [avlHeightCap]; omega
  have h1 : CompCapsLe M (a1sArm_initPrin F) := by comp_caps_le h64
  have h2 : CompCapsLe M (a1sArm_corrupt F) := by comp_caps_le h64
  have h3 : CompCapsLe M (a1sArm_genSPKH F) := by comp_caps_le h64
  have h4 : CompCapsLe M (a1sArm_genOPK F) := by comp_caps_le h64
  have h5 : CompCapsLe M (a1sArm_sendH S F true) := by comp_caps_le h64
  have h6 : CompCapsLe M (a1sArm_sendH S F false) := by comp_caps_le h64
  have h7 : CompCapsLe M (a1sArm_recv S F true) := by comp_caps_le h64
  have h8 : CompCapsLe M (a1sArm_recv S F false) := by comp_caps_le h64
  have h9 : CompCapsLe M (a1sArm_roQuery F) := by comp_caps_le h64
  have h10 : CompCapsLe M (a1sArm_roRootQueryH F) := by comp_caps_le h64
  have h11 : CompCapsLe M (a1sArm_revealDh F) := by comp_caps_le h64
  have h12 : CompCapsLe M (a1sArm_registerKey F) := by comp_caps_le h64
  have hDisp : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
      (c1 : CompCapsLe M a1) (c2 : CompCapsLe M a2) (c3 : CompCapsLe M a3) (c4 : CompCapsLe M a4)
      (c5 : CompCapsLe M a5) (c6 : CompCapsLe M a6) (c7 : CompCapsLe M a7) (c8 : CompCapsLe M a8)
      (c9 : CompCapsLe M a9) (c10 : CompCapsLe M a10) (c11 : CompCapsLe M a11) (c12 : CompCapsLe M a12),
      CompCapsLe M (dispatchAuthQ (Γ := [a1s2ShadowStTy,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy])
        (out := .prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
          a1s2ShadowStTy) .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    dsimp only [dispatchAuthQ, CompCapsLe, ExprCapsLe]
    exact ⟨trivial, c1, trivial, (compCapsLe_rename (M := M) _ a2).mpr c2,
      trivial, (compCapsLe_rename (M := M) _ a3).mpr c3,
      trivial, (compCapsLe_rename (M := M) _ a4).mpr c4,
      trivial, (compCapsLe_rename (M := M) _ a5).mpr c5,
      trivial, (compCapsLe_rename (M := M) _ a6).mpr c6,
      trivial, (compCapsLe_rename (M := M) _ a7).mpr c7,
      trivial, (compCapsLe_rename (M := M) _ a8).mpr c8,
      trivial, (compCapsLe_rename (M := M) _ a9).mpr c9,
      trivial, (compCapsLe_rename (M := M) _ a10).mpr c10,
      trivial, (compCapsLe_rename (M := M) _ a11).mpr c11,
      (compCapsLe_rename (M := M) _ a12).mpr c12⟩
  have hEq : a1s2KindHandleH S b = dispatchAuthQ .v1 (a1sArm_initPrin F) (a1sArm_corrupt F)
      (a1sArm_genSPKH F) (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false)
      (a1sArm_recv S F true) (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
      (a1sArm_revealDh F) (a1sArm_registerKey F) := rfl
  have hAll : CompCapsLe M (a1s2KindHandleH S b) := by
    rw [hEq]
    exact hDisp (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
      (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true)
      (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
      (a1sArm_revealDh F) (a1sArm_registerKey F)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hn : compNodes (a1s2KindHandleH S b) ≤ 150000 :=
    (compNodes_le_of_nb (a1s2H_handle_nb S b)).trans (by decide)
  have hs := sumCapsComp_le_nodes (M := M) (a1s2KindHandleH S b) hAll
  calc sumCapsComp (a1s2KindHandleH S b)
      ≤ M * compNodes (a1s2KindHandleH S b) := hs
    _ ≤ (2 ^ 33 + 2 * b.q_total) * 150000 := Nat.mul_le_mul le_rfl hn
    _ ≤ 2 ^ 50 + 2 ^ 49 + 300000 * b.q_total := by rw [Nat.add_mul]; omega

set_option linter.unusedSimpArgs false in
theorem exprDelta_rename_eq {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    exprDelta (exprRename ξ e) = exprDelta e := by
  have hlit : ∀ {Γ' Δ' : List (Ty pqAtomicSig)} (ξ' : ∀ {a}, Var Γ' a → Var Δ' a)
      {t' : Ty pqAtomicSig} (e' : Expr pqAtomicOps Γ' t'),
      isNatLit? (exprRename ξ' e') = isNatLit? e' := by
    intro _ _ _ _ e'; cases e' <;> rfl
  induction e generalizing Δ <;> simp [exprRename, exprDelta, hlit, *]

theorem compDelta_rename_eq {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compDelta (compRename ξ c) = compDelta c := by
  induction c generalizing Δ <;> simp [compRename, compDelta, exprDelta_rename_eq, *]

set_option linter.unusedSimpArgs false in
theorem sumCapsExpr_rename_eq {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    sumCapsExpr (exprRename ξ e) = sumCapsExpr e := by
  induction e generalizing Δ <;> simp [exprRename, sumCapsExpr, *]

theorem sumCapsComp_rename_eq {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    sumCapsComp (compRename ξ c) = sumCapsComp c := by
  induction c generalizing Δ <;> simp [compRename, sumCapsComp, sumCapsExpr_rename_eq, *]

private theorem compDelta_avlSearchB192C (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy
        (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) :
    compDelta (avlSearchB192C (I := pqAuthSigAndDdhIface) cap tblE keyE) =
      exprDelta tblE + exprDelta keyE + 2 * avlHeightCap cap := by
  dsimp only [avlSearchB192C, compDelta, exprDelta, isNatLit?, Expr.v0, Expr.v1, Expr.v2]
  ring

private theorem compDelta_avlSearchPair32C (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy
        (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))) :
    compDelta (avlSearchPair32C (I := pqAuthSigAndDdhIface) cap tblE keyE) =
      exprDelta tblE + exprDelta keyE + 2 * avlHeightCap cap := by
  dsimp only [avlSearchPair32C, compDelta, exprDelta, isNatLit?, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.orBoolE]
  ring

private abbrev cRebDelta : ℕ :=
  exprDelta (avlRebalanceStepE
    (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy,
      .prod .nat
        (.tbl Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlShapeTy)])
    .v0 .v1)

private theorem compDelta_avlInsertAtPathC_eq (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V))
    (pathE : Expr pqAtomicOps Γ
      (.list Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    compDelta (avlInsertAtPathC (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE) =
      exprDelta tblE + exprDelta pathE + exprDelta keyE + exprDelta valE + 3 +
        avlHeightCap cap * cRebDelta := by
  dsimp only [avlInsertAtPathC, cRebDelta, avlRebalanceStepE, compDelta, exprDelta, isNatLit?,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlCountE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlKvE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlShapeE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRootE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.nodeHeightE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.maxNatE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  ring

private theorem compDelta_wrapNonSend_le (F : AuthKindFuels) {payTy : Ty pqAtomicSig}
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface
      [payTy, a1s2ShadowStTy,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy) :
    compDelta (a1sWrapNonSendArm F .v1 core) ≤ compDelta core + 50 := by
  let QTy := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy
  have hFr : exprDelta (a1sIsFrozenE (Γ := [payTy, a1s2ShadowStTy, QTy]) (.fst .v1)) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have hHg : exprDelta (a1gHaltGuard2E (Γ := [payTy, a1s2ShadowStTy, QTy]) F.K_on
      (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have hRet1 : exprDelta (Γ := [payTy, a1s2ShadowStTy, QTy])
      (.pair aNoneAtomicE .v1) ≤ 5 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have hRet2 : exprDelta (Γ := [payTy, a1s2ShadowStTy, QTy])
      (.pair .v1 .unit) = 0 := rfl
  have hRet3 : exprDelta
      (Γ := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy ::
        .prod a1s2ShadowStTy .unit :: [payTy, a1s2ShadowStTy, QTy])
      (.pair (.fst .v0) (.pair (a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0)))
        (.snd (.snd .v0)))) ≤ 10 := Nat.le_of_ble_eq_true (by kernel_rfl)
  dsimp only [a1sWrapNonSendArm, a1sDelegateCoreArm, compDelta]
  rw [compDelta_rename_eq]
  omega

private theorem compDelta_roQuery_le (F : AuthKindFuels) (hAvl : avlHeightCap F.K_cap ≤ 400) :
    compDelta (a1sArm_roQuery F) ≤ 100000 := by
  have hReb : cRebDelta ≤ 100 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have hMul : avlHeightCap F.K_cap * cRebDelta ≤ 40000 := Nat.mul_le_mul hAvl hReb
  have dLift1_eq : ∀ {a out : Ty pqSig} (c0 : Comp pqxdhOps pqGapDhIface [a] out)
      {Δ} (argE : Expr pqAtomicOps Δ (embedTy a)),
      compDelta (liftGdh1 c0 argE) =
        exprDelta argE + compDelta (mapComp tlAuthSigDdh
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c0)) := by
    intro a out c0 Δ argE; dsimp only [liftGdh1, liftCs1, compDelta]
    exact congrArg (exprDelta argE + ·) (compDelta_rename_eq wk1 _)
  have c2 : ∀ {Δ}, compDelta (liftGdh0 (Γ := Δ) .sampleDrKey96C) = 0 := by
    intro Δ; dsimp only [liftGdh0, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs0]
    exact (compDelta_rename_eq _ _).trans rfl
  have hSim1 : ∀ {Δ} (a b : Expr pqAtomicOps Δ _),
      exprDelta (simPrependRawAndLogE a b) = exprDelta b + (exprDelta a + 2) := fun a b => by
    dsimp only [simPrependRawAndLogE, liftExpr2, exprDelta]
    rw [exprDelta_rename_eq, exprDelta_rename_eq]; congr 2
  have hSim2 : ∀ {Δ} (a b : Expr pqAtomicOps Δ _),
      exprDelta (simPrependLogE a b) = exprDelta b + (exprDelta a + 1) := fun a b => by
    dsimp only [simPrependLogE, liftExpr2, exprDelta]
    rw [exprDelta_rename_eq, exprDelta_rename_eq]; congr 2
  have hSim3 : ∀ {Δ} (a b : Expr pqAtomicOps Δ _),
      exprDelta (simPrependFgAndLogE a b) = exprDelta b + (exprDelta a + 2) := fun a b => by
    dsimp only [simPrependFgAndLogE, liftExpr2, exprDelta]
    rw [exprDelta_rename_eq, exprDelta_rename_eq]; congr 2
  have hDr : ∀ {Δ} (a : Expr pqAtomicOps Δ _),
      exprDelta (aDrKeyAtomicE a) = exprDelta a + 0 := fun a => by
    dsimp only [aDrKeyAtomicE, liftExpr1, exprDelta]; rw [exprDelta_rename_eq]; congr 1
  have hPair : ∀ {Δ t u} (a : Expr pqAtomicOps Δ t) (b : Expr pqAtomicOps Δ u),
      exprDelta (.pair a b) = exprDelta a + exprDelta b := fun _ _ => rfl
  refine (compDelta_wrapNonSend_le F (payTy := PB 192) (fgCoreArm_roQuery F (a1sSimAtomicE (.fst .v1))
    (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)).trans ?_
  have hc1_0 : compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp roParsedPrePosC)) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have hc3_0 : compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (fgSessScanC F.K_on))) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  dsimp only [fgCoreArm_roQuery, compDelta]
  simp only [dLift1_eq, c2, compDelta_avlSearchB192C, compDelta_avlInsertAtPathC_eq,
    hPair, hSim1, hSim2, hSim3, hDr]
  dsimp only [exprDelta, isNatLit?, a1sSimAtomicE, a1sSigBAtomicE, aop,
    auxRawAvlE, auxFgRoAvlE, auxFgCtrE, auxFgSessE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
    fgAuxMkE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  omega

private theorem compDelta_roRootQuery_le (F : AuthKindFuels) (hAvl : avlHeightCap F.K_cap ≤ 400) :
    compDelta (a1sArm_roRootQueryH F) ≤ 50000 := by
  have hReb : cRebDelta ≤ 100 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have hMul : avlHeightCap F.K_cap * cRebDelta ≤ 40000 := Nat.mul_le_mul hAvl hReb
  have dLift1_eq : ∀ {a out : Ty pqSig} (c0 : Comp pqxdhOps pqGapDhIface [a] out)
      {Δ} (argE : Expr pqAtomicOps Δ (embedTy a)),
      compDelta (liftGdh1 c0 argE) =
        exprDelta argE + compDelta (mapComp tlAuthSigDdh
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c0)) := by
    intro a out c0 Δ argE; dsimp only [liftGdh1, liftCs1, compDelta]
    exact congrArg (exprDelta argE + ·) (compDelta_rename_eq wk1 _)
  have c3 : ∀ {Δ}, compDelta (liftGdh0 (Γ := Δ) sampleRootPair64LegC) = 0 := by
    intro Δ; dsimp only [liftGdh0, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs0]
    exact (compDelta_rename_eq _ _).trans rfl
  have hSimR : ∀ {Δ} (a b : Expr pqAtomicOps Δ _),
      exprDelta (simPrependRootE a b) = exprDelta b + (exprDelta a + 1) := fun a b => by
    dsimp only [simPrependRootE, liftExpr2, exprDelta]
    rw [exprDelta_rename_eq, exprDelta_rename_eq]; congr 2
  have hRoot : ∀ {Δ} (a : Expr pqAtomicOps Δ _),
      exprDelta (aRootKdfAtomicE a) = exprDelta a + 0 := fun a => by
    dsimp only [aRootKdfAtomicE, liftExpr1, exprDelta]; rw [exprDelta_rename_eq]; congr 1
  have hPair : ∀ {Δ t u} (a : Expr pqAtomicOps Δ t) (b : Expr pqAtomicOps Δ u),
      exprDelta (.pair a b) = exprDelta a + exprDelta b := fun _ _ => rfl
  refine (compDelta_wrapNonSend_le F (payTy := .prod (PB 32) (PB 32))
    (fgCoreArm_roRootQueryH F (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)).trans ?_
  have hc1_0 : compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC (.var .vz) :
          Comp pqxdhOps pqGapDhIface [_root_.SignalPqxdh.LegacyCosted.B 32] _))) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have hc2_0 : compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (rootSessScanC F.K_on))) ≤ 10 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  dsimp only [fgCoreArm_roRootQueryH, compDelta]
  simp only [dLift1_eq, c3, compDelta_avlSearchPair32C, compDelta_avlInsertAtPathC_eq,
    hPair, hSimR, hRoot]
  dsimp only [exprDelta, isNatLit?, roRootBoth32E, a1sSimAtomicE, a1sSigBAtomicE, aop,
    auxRawAvlE, auxFgRoAvlE, auxFgCtrE, auxFgSessE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
    fgAuxMkE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  omega

theorem compDelta_handle_le (S : Setup) (b : QueryBudget) (hq : b.q_total ≤ 2 ^ 192) :
    compDelta (a1s2KindHandleH S b) ≤ 200000 := by
  let F := AuthKindFuels.ofBudget S b
  have hAvl : avlHeightCap F.K_cap ≤ 400 := by
    have hm := bits_mul 2 (bits F.K_cap)
    have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
      dsimp only [F, AuthKindFuels.ofBudget]
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
      omega
    have hb : bits F.K_cap ≤ 195 := by
      rcases Nat.eq_zero_or_pos F.K_cap with h0 | hp
      · rw [h0]; decide
      · have hlt : F.K_cap < 2 ^ 194 := by omega
        have hlog := Nat.log_lt_of_lt_pow hp.ne' hlt
        unfold bits; omega
    dsimp only [avlHeightCap]; omega
  have d1 : compDelta (a1sArm_initPrin F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d2 : compDelta (a1sArm_corrupt F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d3 : compDelta (a1sArm_genSPKH F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d4 : compDelta (a1sArm_genOPK F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d5 : compDelta (a1sArm_sendH S F true) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d6 : compDelta (a1sArm_sendH S F false) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d7 : compDelta (a1sArm_recv S F true) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d8 : compDelta (a1sArm_recv S F false) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d9 := compDelta_roQuery_le F hAvl
  have d10 := compDelta_roRootQuery_le F hAvl
  have d11 : compDelta (a1sArm_revealDh F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have d12 : compDelta (a1sArm_registerKey F) ≤ 500 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have hDispD : ∀ {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12},
      compDelta (dispatchAuthQ (Γ := [a1s2ShadowStTy,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy])
        (out := .prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
          a1s2ShadowStTy) .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
      compDelta a1 + (compDelta a2 + (compDelta a3 + (compDelta a4 +
        (compDelta a5 + (compDelta a6 + (compDelta a7 + (compDelta a8 +
          (compDelta a9 + (compDelta a10 + (compDelta a11 + compDelta a12)))))))))) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have ev : ∀ {Δ} {t0 : Ty pqAtomicSig} (v : Var Δ t0),
        exprDelta (Γ := Δ) (.var v) = 0 := fun _ => rfl
    dsimp only [dispatchAuthQ, compDelta]
    simp only [compDelta_rename_eq, Expr.v0, Expr.v1, ev, Nat.zero_add]
  have hEq : a1s2KindHandleH S b = dispatchAuthQ .v1 (a1sArm_initPrin F) (a1sArm_corrupt F)
      (a1sArm_genSPKH F) (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false)
      (a1sArm_recv S F true) (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
      (a1sArm_revealDh F) (a1sArm_registerKey F) := rfl
  rw [hEq, hDispD]
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCaps
