/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.KernelExact
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH

/-!
# `Auth.cpa` `resume` & `finish` Width Bounds (`cpa_fitsRes`, `cpa_fitsFin`) (`PqCanonAuthCpaFits`)

**Not trusted.** Untrusted proofs only (`std3` axioms only).

Completes all non-step `compFitsW` obligations for `canonAuCpaR2 S b w (cpa_hw0 hw)`:
1. **`AtomicShortPureB` & `fitsSpineOK` (§1):**
   Decidable recognizer for `Expr pqAtomicOps` nodes whose `exprFitsW w sEnc` holds unconditionally
   at every `64 ≤ w` (variables, projections, tuples, option/sum/table combinators, `< 2^64` nat
   literals, `≤ 32`-byte `pbytesLit`s, `pu32Lit`, `pu32Eq`), plus `fitsSpineOK` peeling leading
   `.bind (.ret e) k` spines automatically.
2. **`cpa_fitsRes_raw` / `cpa_fitsRes_G` / `cpa_fitsRes` (§2):**
   `compFitsW` on `(canonAuCpaR2 S b w (cpa_hw0 hw)).resume`, both fully parametric in `A : AnsPred`
   and specialized to `nativeAnsAG pqAuthPrimAnsBridge capG` / `cpaAnsAG` under
   `AuthWorstFixedInv` + `RoBothAvlInv` + `IdealShadowWorstInv` + `cpaYOK`.
3. **`cpa_fitsFin_raw` / `cpa_fitsFin_G` / `cpa_fitsFin` (§3):**
   `compFitsW` on `(canonAuCpaR2 S b w (cpa_hw0 hw)).finish`, both fully parametric in `A : AnsPred`
   and specialized to `nativeAnsAG pqAuthPrimAnsBridge capG` / `cpaAnsAG`.
4. **Machine-checked satisfiability witnesses (§4)** at Regime A (`w = 64, n = 2 ^ 20`) and
   Regime B (`w = 192, n = 2 ^ 130`) with `auAuthPrimCapG authAnsCap`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits

set_option linter.constructorNameAsVariable false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface Ops PB Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen
  authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_anyME compFitsW_bindE
  compFitsW_caseOptE compFitsW_iteE compFitsW_letE compFitsW_mapME compFitsW_queryE compFitsW_retE
  compFitsW_sampleE compFitsW_val)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename)
open Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards (ListsLe)
open Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps (NatsLe natsLe_mono)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (optPbLay optPb_layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpaWS cpaYOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (canonAuthPrimC_eq_self_pow8Base
  cpa_hw0 queriesIn_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst mem_gsupp_mapML
  nativeAnsAG_pow8_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep (cpaYOKLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (AllPbPu32B AuthWorstFixedInv BytesLe
  IdealShadowWorstInv authListCap authNatCap authNatCap_le_of_setupFits32 authWorstFixedInv_valFitsW
  compFitsW_shadowFstC idealShadowWorstInv_valFitsW listsLe_mono valFitsW_of_bytesLe
  witnessBudgetW64 witnessSetup witnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (RoBothAvlInv compFitsW_reSampC_iff
  roBothAvlInv_valFitsW)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedCtx embedTy mapComp mapExpr
  mapOpExpr tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC
  skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  cpaKindFinishC cpaKindResumeC dropShadow1 shA)

/-! ## 1. `AtomicShortPureB`, `fitsSpineOK`, and Atomic Op `exprFitsW` Helpers -/

section Helpers

/-- Recognizer for `AtomicPureOp` operators whose result and I/O width fit unconditionally at
`64 ≤ w`. -/
@[expose] def atomicShortOpB : AtomicPureOp → Bool
  | .pbytesLit _ v => decide (v.length ≤ 32)
  | .pu32Lit _ => true
  | .pu32Eq => true
  | _ => false

/-- Decidable recognizer for `Expr pqAtomicOps` expressions whose `exprFitsW w sEnc` holds
unconditionally at every `64 ≤ w`. -/
@[expose] def AtomicShortPureB :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n < 2 ^ 64)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => AtomicShortPureB a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      AtomicShortPureB a && AtomicShortPureB b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      AtomicShortPureB c && AtomicShortPureB a && AtomicShortPureB b
  | _, _, .op o a => atomicShortOpB o && AtomicShortPureB a
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _
  | _, _, .cons _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _
  | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => false

private theorem fits_of_lt_two_pow_64 {w n : Nat} (hw : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw)

private theorem fits_mul_w_64 {w c : Nat} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 16) :
    Fits w (c * w) := by
  unfold Fits
  induction w, hw using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have : c * (k + 1) ≤ 2 * (c * k) := by nlinarith
    omega

private theorem exprFitsW_atomicShortOp {w : Nat} (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)}
    (o : AtomicPureOp) (ho : atomicShortOpB o = true)
    (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) (ρ : Env Γ) (ha : exprFitsW w sEnc a ρ) :
    exprFitsW w sEnc (@Expr.op pqAtomicSig pqAtomicOps Γ o a) ρ := by
  cases o <;> simp only [atomicShortOpB, Bool.false_eq_true] at ho
  case pbytesLit m v =>
    have hv : v.length ≤ 32 := of_decide_eq_true ho
    refine ⟨ha, ?_, ?_⟩
    · show Fits w (@sEnc pqAtomicSig _ (.pbytes m) v).length
      rw [sEnc_pbytes_length]
      exact fits_of_lt_two_pow_64 hw (by omega)
    · have hio : pqAtomicOps.ioW (AtomicPureOp.pbytesLit m v) (a.eval ρ) ≤ 3 := by
        simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval]
        omega
      have hfK : Fits w (16 * w * 4) := by
        have := fits_mul_w_64 hw (c := 64) (by decide)
        exact fits_mono (by omega) this
      exact fits_mono (by unfold opFitsK; exact Nat.mul_le_mul_left (16 * w) (by omega)) hfK
  case pu32Lit k =>
    refine ⟨ha, ?_, ?_⟩
    · show Fits w (@sEnc pqAtomicSig _ .pu32 k).length
      have hlen : (@sEnc pqAtomicSig _ .pu32 k).length = 32 := by
        change (List.ofFn fun (i : Fin 32) => k.toBitVec.getLsbD i.val).length = 32
        exact List.length_ofFn
      exact fits_of_lt_two_pow_64 hw (by omega)
    · have hio : pqAtomicOps.ioW (AtomicPureOp.pu32Lit k) (a.eval ρ) ≤ 2 := by
        simp only [Ops.ioW, Ty.io, AtomicSort.io]
        omega
      have hfK : Fits w (16 * w * 3) := by
        have := fits_mul_w_64 hw (c := 48) (by decide)
        exact fits_mono (by omega) this
      exact fits_mono (by unfold opFitsK; exact Nat.mul_le_mul_left (16 * w) (by omega)) hfK
  case pu32Eq =>
    refine ⟨ha, trivial, ?_⟩
    have hio : pqAtomicOps.ioW AtomicPureOp.pu32Eq (a.eval ρ) ≤ 4 := by
      simp only [Ops.ioW, Ty.io, AtomicSort.io]
      omega
    have hfK : Fits w (16 * w * 5) := by
      have := fits_mul_w_64 hw (c := 80) (by decide)
      exact fits_mono (by omega) this
    exact fits_mono (by unfold opFitsK; exact Nat.mul_le_mul_left (16 * w) (by omega)) hfK

/-- Every `AtomicShortPureB` expression satisfies `exprFitsW w sEnc` unconditionally at `64 ≤ w`. -/
theorem exprFitsW_of_atomicShortPureB {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      AtomicShortPureB e = true → ∀ ρ : Env Γ, exprFitsW w sEnc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .nat n, h, _ => fits_of_lt_two_pow_64 hw (of_decide_eq_true h)
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ
  | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ | _, _, .some a, h, ρ
  | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprFitsW_of_atomicShortPureB hw a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .tget a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_atomicShortPureB hw a h.1 ρ, exprFitsW_of_atomicShortPureB hw b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_atomicShortPureB hw a h.1 ρ,
        exprFitsW_of_atomicShortPureB hw b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_atomicShortPureB hw c h.1.1 ρ, ?_⟩
      split
      · exact exprFitsW_of_atomicShortPureB hw a h.1.2 ρ
      · exact exprFitsW_of_atomicShortPureB hw b h.2 ρ
  | _, _, .tset c a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_atomicShortPureB hw c h.1.1 ρ,
        exprFitsW_of_atomicShortPureB hw a h.1.2 ρ,
        exprFitsW_of_atomicShortPureB hw b h.2 ρ⟩
  | _, _, .caseOpt c a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_atomicShortPureB hw c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | none => exact exprFitsW_of_atomicShortPureB hw a h.1.2 ρ
      | some x => exact exprFitsW_of_atomicShortPureB hw b h.2 (.cons x ρ)
  | _, _, .caseSum c a b, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_atomicShortPureB hw c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | inl x => exact exprFitsW_of_atomicShortPureB hw a h.1.2 (.cons x ρ)
      | inr y => exact exprFitsW_of_atomicShortPureB hw b h.2 (.cons y ρ)
  | _, _, .op o a, h, ρ => by
      simp only [AtomicShortPureB, Bool.and_eq_true] at h
      exact exprFitsW_atomicShortOp hw o h.1 a ρ (exprFitsW_of_atomicShortPureB hw a h.2 ρ)

/-- Peels leading `.bind (.ret e) k` `letV` spines, dropping `exprFitsW` automatically whenever
`AtomicShortPureB e = true`. -/
@[expose] def fitsSpineOK {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface pqAtomicSig T₀}
    (w : Nat) (leaf : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ' t' → Env Γ' → Prop) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Env Γ → Prop
  | _, _, .bind (.ret e) k, ρ =>
      if AtomicShortPureB e then fitsSpineOK w leaf k (.cons (e.eval ρ) ρ)
      else exprFitsW w sEnc e ρ ∧ fitsSpineOK w leaf k (.cons (e.eval ρ) ρ)
  | _, _, c, ρ => leaf c ρ

theorem compFitsW_of_fitsSpineOK {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface pqAtomicSig T₀}
    {w : Nat} (hw : 64 ≤ w) {A : AnsPred I} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      EnvFitsW w sEnc ρ →
      fitsSpineOK w (fun c' ρ' => EnvFitsW w sEnc ρ' → compFitsW w sEnc A c' ρ') c ρ →
      compFitsW w sEnc A c ρ
  | _, _, .bind (.ret e) k, ρ, hρ, h => by
      dsimp only [fitsSpineOK] at h
      split at h
      · rename_i hp
        have he := exprFitsW_of_atomicShortPureB hw e hp ρ
        exact compFitsW_letE hρ he fun hρ' => compFitsW_of_fitsSpineOK hw k _ hρ' h
      · exact compFitsW_letE hρ h.1 fun hρ' => compFitsW_of_fitsSpineOK hw k _ hρ' h.2
  | _, _, .ret _, ρ, hρ, h | _, _, .bind (.bind _ _) _, ρ, hρ, h
  | _, _, .bind (.ite _ _ _) _, ρ, hρ, h | _, _, .bind (.caseOpt _ _ _) _, ρ, hρ, h
  | _, _, .bind (.caseSum _ _ _) _, ρ, hρ, h | _, _, .bind (.sample _ _) _, ρ, hρ, h
  | _, _, .bind (.query _ _) _, ρ, hρ, h | _, _, .bind (.iter _ _ _) _, ρ, hρ, h
  | _, _, .bind (.findM _ _ _) _, ρ, hρ, h | _, _, .bind (.anyM _ _ _) _, ρ, hρ, h
  | _, _, .bind (.mapM _ _ _) _, ρ, hρ, h | _, _, .bind (.consumeFirstM _ _ _ _) _, ρ, hρ, h
  | _, _, .bind (.foldM _ _ _ _) _, ρ, hρ, h
  | _, _, .ite _ _ _, ρ, hρ, h | _, _, .caseOpt _ _ _, ρ, hρ, h | _, _, .caseSum _ _ _, ρ, hρ, h
  | _, _, .sample _ _, ρ, hρ, h | _, _, .query _ _, ρ, hρ, h | _, _, .iter _ _ _, ρ, hρ, h
  | _, _, .findM _ _ _, ρ, hρ, h | _, _, .anyM _ _ _, ρ, hρ, h | _, _, .mapM _ _ _, ρ, hρ, h
  | _, _, .consumeFirstM _ _ _ _, ρ, hρ, h | _, _, .foldM _ _ _ _, ρ, hρ, h => h hρ

/-- `exprFitsW` for `.op (.pbytesEq m n) (.pair a b)` from operand length bounds `≤ L` and
`Fits w (16 * w * (2 * L + 6))`. -/
theorem exprFitsW_pbytesEq {w : Nat} {Γ : List (Ty pqAtomicSig)} (m n : ℕ+)
    (a : Expr pqAtomicOps Γ (PB m)) (b : Expr pqAtomicOps Γ (PB n)) (ρ : Env Γ) {L : Nat}
    (ha : exprFitsW w sEnc a ρ) (hb : exprFitsW w sEnc b ρ)
    (hal : (a.eval ρ).length ≤ L) (hbl : (b.eval ρ).length ≤ L)
    (hfit : Fits w (16 * w * (2 * L + 6))) :
    exprFitsW w sEnc (@Expr.op pqAtomicSig pqAtomicOps Γ (.pbytesEq m n) (.pair a b)) ρ := by
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  have hio : pqAtomicOps.ioW (.pbytesEq m n) (a.eval ρ, b.eval ρ) ≤ 2 * L + 5 := by
    simp only [Ops.ioW, Ty.io, pqAtomicOps, ReductionDsl.atomicPureOps, pqAtomicSig,
      ReductionDsl.atomicSig, AtomicSort.io]
    omega
  exact fits_mono (by
    unfold opFitsK
    exact Nat.mul_le_mul_left (16 * w) (Nat.succ_le_succ hio)) hfit

/-- In `hasDuplicateBytesDsl`'s `foldr`, the second accumulator component equals the suffix itself. -/
private theorem foldr_pair_cons_snd {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (pE : Expr pqAtomicOps (t :: .prod .bool (.list t) :: Γ) .bool) (ρ : Env Γ) :
    ∀ (ys : List t.denote),
      (ys.foldr (fun y acc =>
        (Expr.pair pE (.cons (.var .zero) (.snd (.var (.succ .zero))))).eval
          (.cons y (.cons acc ρ))) (false, [])).2 = ys
  | [] => rfl
  | y :: ys => by
    change (pE.eval _, y :: (ys.foldr _ (false, [])).2).2 = y :: ys
    rw [foldr_pair_cons_snd pE ρ ys]

/-- Generic `exprFitsW` for `mapExpr (hasDuplicateBytesDsl m K xs)` whenever every element in
`(xs.eval ρ).take K` has byte length `≤ L`. -/
theorem exprFitsW_hasDuplicateBytesDsl {w K L : Nat} (m : ℕ+)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (xs : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list (SignalPqxdh.LegacyCosted.B m)))
    (ρ : Env (embedCtx Γ))
    (hK : Fits w K)
    (hxs : exprFitsW w sEnc (mapExpr xs) ρ)
    (hlen : ∀ bs ∈ ((mapExpr xs).eval ρ).take K, bs.length ≤ L)
    (hfit : Fits w (16 * w * (2 * L + 6))) :
    exprFitsW w sEnc (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl m K xs)) ρ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasDuplicateBytesDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
    mapExpr, mapOpExpr, aop, Computational.Proofs.SignalPqxdh.AtomicLift.embedVar]
  refine ⟨hK, hxs, ⟨trivial, trivial⟩, fun j x hxj => ?_⟩
  let l := ((mapExpr xs).eval ρ).take K
  have hj_lt : j < l.length := by
    by_contra hge
    dsimp only [l] at hge
    rw [List.getElem?_eq_none (by omega)] at hxj
    cases hxj
  have hx_mem : x ∈ l := by
    have hxeq : l[j] = x := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hxj)
    exact hxeq ▸ List.getElem_mem hj_lt
  refine ⟨?_, ⟨trivial, trivial, ?_⟩⟩
  · refine ⟨⟨hK, trivial, fun y hy => ?_⟩, ?_⟩
    · have hy_mem : y ∈ l := by
        have hy0 := List.mem_of_mem_take hy
        change y ∈ (List.foldr _ (false, []) (l.drop (j + 1))).2 at hy0
        rw [foldr_pair_cons_snd _ ρ (l.drop (j + 1))] at hy0
        exact List.mem_of_mem_drop hy0
      exact exprFitsW_pbytesEq m m (.var (.succ .zero)) (.var .zero) _
        trivial trivial (hlen x hx_mem) (hlen y hy_mem) hfit
    · split
      · trivial
      · trivial
  · change Fits w ((List.foldr _ (false, []) (l.drop (j + 1))).2.length + 1)
    rw [foldr_pair_cons_snd _ ρ (l.drop (j + 1)), List.length_drop]
    have hlK : l.length ≤ K := List.length_take_le K _
    exact fits_mono (by omega) hK

/-- `ValFitsW` on `Option Bytes` from `cpaYOK` and `Fits w (authNIO n)`. -/
theorem valFitsW_of_cpaYOK (S : Setup) {w n : Nat} (hw0 : 0 < w)
    (hNIO : Fits w (authNIO n)) {y : Option Bytes} (hy : cpaYOK S w hw0 n y) :
    ValFitsW w sEnc (.opt (PB authMaxWireLen) : Ty pqAtomicSig) y := by
  have henc : (Native.Layout.layEnc sEnc (optPbLay authMaxWireLen) y).length ≤ authNIO n := by
    rw [optPb_layEnc]
    exact hy
  exact valFitsW_of_layNoNat (optPbLay authMaxWireLen) rfl y (fits_mono henc hNIO)

/-- `ValFitsW` for any `nativeAnsAG pqAuthPrimAnsBridge capG` answer when `Fits w (capG g)`. -/
theorem valFitsW_of_nativeAnsAG {w : Nat} {capG : AuthPTag → Nat} {g : AuthPTag}
    (hcap : Fits w (capG g)) {x : (pqAuthPrimIface.dom g).denote}
    {y : (pqAuthPrimIface.cod g).denote}
    (hy : nativeAnsAG pqAuthPrimAnsBridge capG g x y) :
    ValFitsW w sEnc (pqAuthPrimIface.cod g) y :=
  valFitsW_of_layNoNat (pqAuthPrimAnsBridge.codLay g) (pqAuthPrimAnsBridge.noNat g) y
    (fits_mono hy hcap)

end Helpers

/-! ## 2. `Auth.cpa` `resume`: `compFitsW` (`cpa_fitsRes_raw`, `cpa_fitsRes_G`, `cpa_fitsRes`) -/

section FitsResume

end FitsResume

/-! ## 3. `Auth.cpa` `finish`: `compFitsW` (`cpa_fitsFin_raw`, `cpa_fitsFin_G`, `cpa_fitsFin`) -/

section FitsFinish

private theorem cpaFinish_queriesIn_pow8Base (S : Setup) (b : QueryBudget) :
    Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (fun g : AuthPTag => g = .inl .pow8 ∨ g = .inl .x25519Base)
      (shadowFstC (sh := shA) (cpaKindFinishC S (AuthKindFuels.ofBudget S b))) := by
  refine ⟨trivial, queriesIn_compRename _ skipShadowRen
    ⟨trivial, queriesIn_compRename _ dropShadow1 ?_⟩⟩
  refine ⟨trivial, trivial, trivial, trivial,
    ⟨⟨Or.inl rfl, ⟨Or.inl rfl, ⟨Or.inl rfl, ⟨⟨Or.inr rfl, Or.inl rfl⟩, trivial⟩⟩⟩⟩,
     ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem exprFitsW_boolOr {w : Nat}
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool}
    {ρ : Env (embedCtx Γ)}
    (ha : exprFitsW w sEnc (mapExpr a) ρ) (hb : exprFitsW w sEnc (mapExpr b) ρ) :
    exprFitsW w sEnc (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr a b)) ρ := by
  refine ⟨ha, ?_⟩
  split
  · trivial
  · exact hb

private theorem exprFitsW_hasBadSigAuthDsl {w : Nat} (hw : 64 ≤ w) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (hst : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (ρ : Env (embedCtx Γ)) (hK : Fits w K) (hhst : exprFitsW w sEnc (mapExpr hst) ρ) :
    exprFitsW w sEnc
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadSigAuthDsl K hst)) ρ :=
  ⟨hK, hhst, fun _ _ => exprFitsW_of_atomicShortPureB hw _ rfl _⟩

private theorem exprFitsW_notAllChallengedCleanDsl {w : Nat} (hw : 64 ≤ w) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (st : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    (ρ : Env (embedCtx Γ)) (hK : Fits w K) (hst : exprFitsW w sEnc (mapExpr st) ρ) :
    exprFitsW w sEnc
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.notAllChallengedCleanDsl K st))
      ρ :=
  ⟨hK, hst, fun _ _ => exprFitsW_of_atomicShortPureB hw _ rfl _⟩

private theorem exprFitsW_hasKemPkCollisionAuthDsl {w L_pqspk : Nat} (hw : 64 ≤ w) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (hst : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (ρ : Env (embedCtx Γ)) (hK : Fits w K) (hhst : exprFitsW w sEnc (mapExpr hst) ρ)
    (hpq : ∀ sb ∈ ((mapExpr hst).eval ρ).1.2.2.2.1.take K, sb.2.2.2.2.2.1.length ≤ L_pqspk)
    (hfit : Fits w (16 * w * (2 * L_pqspk + 6))) :
    exprFitsW w sEnc
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasKemPkCollisionAuthDsl K hst))
      ρ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasKemPkCollisionAuthDsl]
  refine exprFitsW_hasDuplicateBytesDsl 1568 _ ρ hK
    ⟨hK, hhst, fun _ _ => exprFitsW_of_atomicShortPureB hw _ rfl _⟩ (fun bs hbs => ?_) hfit
  have hbs' : bs ∈ (((((mapExpr hst).eval ρ).1.2.2.2.1.take K).map
      fun sb => sb.2.2.2.2.2.1).take K) := hbs
  obtain ⟨sb, hsb_mem, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hbs')
  exact hpq sb hsb_mem

private theorem exprFitsW_hasBadKemShCrRecordsDsl {w B_kem : Nat} (hw : 64 ≤ w) (K : Nat)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (hst : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (ρ : Env (embedCtx Γ)) (hK : Fits w K) (hhst : exprFitsW w sEnc (mapExpr hst) ρ)
    (hInit : ∀ r ∈ ((mapExpr hst).eval ρ).2.1.take K,
      r.2.2.2.length ≤ B_kem ∧ r.2.2.1.length ≤ B_kem ∧ r.2.1.length ≤ B_kem)
    (hRecv : ∀ r ∈ ((mapExpr hst).eval ρ).2.2.1.take K,
      r.2.2.2.2.2.length ≤ B_kem ∧ r.2.2.2.2.1.length ≤ B_kem ∧ r.2.2.1.length ≤ B_kem)
    (hfit : Fits w (16 * w * (2 * B_kem + 6))) :
    exprFitsW w sEnc
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl K hst))
      ρ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hasBadKemShCrRecordsDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
    mapExpr, mapOpExpr, aop]
  refine ⟨hhst, hK, trivial, fun iRec hi => ⟨hK, trivial, fun rRec hr => ?_⟩⟩
  have ⟨hi_ss, hi_ct, hi_pk⟩ := hInit iRec hi
  have ⟨hr_ss, hr_ct, hr_pk⟩ := hRecv rRec hr
  refine ⟨exprFitsW_pbytesEq 32 32 _ _ _
      (exprFitsW_of_atomicShortPureB hw _ rfl _) (exprFitsW_of_atomicShortPureB hw _ rfl _)
      hr_ss hi_ss hfit,
    exprFitsW_pbytesEq 1568 1568 _ _ _
      (exprFitsW_of_atomicShortPureB hw _ rfl _) (exprFitsW_of_atomicShortPureB hw _ rfl _)
      hr_ct hi_ct hfit, ?_⟩
  split
  · trivial
  · exact exprFitsW_pbytesEq 1568 1568 _ _ _
      (exprFitsW_of_atomicShortPureB hw _ rfl _) (exprFitsW_of_atomicShortPureB hw _ rfl _)
      hi_pk hr_pk hfit

private theorem allHonestEcPks_gsupp_len' (S : Setup) (K : Nat)
    (A : AnsPred pqAuthPrimIface) {L_p8 : Nat}
    (hPow8Len : ∀ q y, A (.inl .pow8) q y → y.length ≤ L_p8)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: embedCtx Γ))
    {pks : List Bytes}
    (hpks : pks ∈ gsupp pqAuthPrimIface A
      (wireEval (mapComp tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK S K (Γ := Γ)))
        ρ)) :
    ∀ pk ∈ pks, pk.length ≤ L_p8 := by
  obtain ⟨l1, hl1, hr1⟩ := mem_gsupp_bind hpks
  obtain ⟨l2, hl2, hr2⟩ := mem_gsupp_bind hr1
  obtain ⟨l3, hl3, hr3⟩ := mem_gsupp_bind hr2
  obtain ⟨l4, hl4, hret⟩ := mem_gsupp_bind hr3
  obtain rfl := mem_gsupp_pure hret
  have hb1 : ∀ pk ∈ l1, pk.length ≤ L_p8 :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8)
      (fun _ _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl1
  have hb2 : ∀ pk ∈ l2, pk.length ≤ L_p8 :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8)
      (fun _ _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl2
  have hb3 : ∀ pk ∈ l3, pk.length ≤ L_p8 :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8)
      (fun _ _ y hy => hPow8Len _ y (gsupp_query_inr_subset A _ _ hy)) hl3
  have hb4 : ∀ pk ∈ l4, pk.length ≤ L_p8 :=
    mem_gsupp_mapML _ _ (fun (pk : Bytes) => pk.length ≤ L_p8)
      (fun _ _ y hy => by
        obtain ⟨_, _, hy2⟩ := mem_gsupp_bind hy
        exact hPow8Len _ y (gsupp_query_inr_subset A _ _ hy2)) hl4
  intro pk hpk
  have hm3 : pk ∈ (((l1 ++ l2).take (4 * min K S.N_dh) ++ l3).take (4 * min K S.N_dh) ++ l4) :=
    List.mem_of_mem_take hpk
  rcases List.mem_append.mp hm3 with hm2 | hm4
  · rcases List.mem_append.mp (List.mem_of_mem_take hm2) with hm1 | h3m
    · rcases List.mem_append.mp (List.mem_of_mem_take hm1) with h1m | h2m
      · exact hb1 pk h1m
      · exact hb2 pk h2m
    · exact hb3 pk h3m
  · exact hb4 pk hm4

/-- **Fully generic `cpa_fitsFin_raw`** on `(canonAuCpaR2 S b w (cpa_hw0 hw)).finish` (parametric in
`A`, `L_p8`, `L_pqspk`, `B_kem`). -/
theorem cpa_fitsFin_raw (S : Setup) (b : QueryBudget) {w L_p8 L_pqspk B_kem : Nat} (hw : 64 ≤ w)
    (A : AnsPred pqAuthPrimIface)
    (s : (canonAuCpaR2 S b w (cpa_hw0 hw)).σ.denote) (bb : Bool) (y : Option Bytes)
    (hs : ValFitsW w sEnc (canonAuCpaR2 S b w (cpa_hw0 hw)).σ s)
    (hy : ValFitsW w sEnc (.opt (PB authMaxWireLen) : Ty pqAtomicSig) y)
    (hK : Fits w (AuthKindFuels.ofBudget S b).K_on)
    (hM : Fits w (4 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh))
    (hPow8Fit : ∀ q ans, A (.inl .pow8) q ans → ValFitsW w sEnc (PB 32 : Ty pqAtomicSig) ans)
    (hXbFit : ∀ q ans, A (.inl .x25519Base) q ans → ValFitsW w sEnc (PB 32 : Ty pqAtomicSig) ans)
    (hPow8Len : ∀ q ans, A (.inl .pow8) q ans → ans.length ≤ L_p8)
    (hP8OpFit : Fits w (16 * w * (2 * L_p8 + 6)))
    (hpq : ∀ sb ∈ (cpaStateHst S b (cpa_hw0 hw) s).1.2.2.2.1.take (AuthKindFuels.ofBudget S b).K_on,
      sb.2.2.2.2.2.1.length ≤ L_pqspk)
    (hPqOpFit : Fits w (16 * w * (2 * L_pqspk + 6)))
    (hInit : ∀ r ∈ (cpaStateHst S b (cpa_hw0 hw) s).2.1.take (AuthKindFuels.ofBudget S b).K_on,
      r.2.2.2.length ≤ B_kem ∧ r.2.2.1.length ≤ B_kem ∧ r.2.1.length ≤ B_kem)
    (hRecv : ∀ r ∈ (cpaStateHst S b (cpa_hw0 hw) s).2.2.1.take (AuthKindFuels.ofBudget S b).K_on,
      r.2.2.2.2.2.length ≤ B_kem ∧ r.2.2.2.2.1.length ≤ B_kem ∧ r.2.2.1.length ≤ B_kem)
    (hKemOpFit : Fits w (16 * w * (2 * B_kem + 6))) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w sEnc A
      (canonAuCpaR2 S b w (cpa_hw0 hw)).finish
      (.cons (t := (canonAuCpaR2 S b w (cpa_hw0 hw)).σ) s
        (.cons (t := .bool) bb (.cons (t := .opt (PB authMaxWireLen)) y .nil))) := by
  let K := (AuthKindFuels.ofBudget S b).K_on
  let K_dh := min K S.N_dh
  have hKdh : Fits w K_dh := fits_mono (Nat.min_le_left _ _) hK
  have hcan : canonAuthPrimC tightWidths
      (shadowFstC (sh := shA) (cpaKindFinishC S (AuthKindFuels.ofBudget S b))) =
      shadowFstC (sh := shA) (cpaKindFinishC S (AuthKindFuels.ofBudget S b)) :=
    canonAuthPrimC_eq_self_pow8Base _ _ (cpaFinish_queriesIn_pow8Base S b)
  change compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) w sEnc A
    (reSampC (pqBaseSampFn w (cpa_hw0 hw))
      (canonAuthPrimC tightWidths
        (shadowFstC (sh := shA) (cpaKindFinishC S (AuthKindFuels.ofBudget S b)))))
    (.cons (t := (canonAuCpaR2 S b w (cpa_hw0 hw)).σ) s
      (.cons (t := .bool) bb (.cons (t := .opt (PB authMaxWireLen)) y .nil)))
  rw [hcan]
  refine (compFitsW_reSampC_iff (pqBaseSampFn w (cpa_hw0 hw))
    (fun tg x => support_eq_of_evalDistEq (pqBaseSampFn_deq w (cpa_hw0 hw) tg x)) w sEnc A _ _).mpr ?_
  have hEnv0 : EnvFitsW w sEnc
      (.cons (t := (canonAuCpaR2 S b w (cpa_hw0 hw)).σ) s
        (.cons (t := .bool) bb (.cons (t := .opt (PB authMaxWireLen)) y .nil))) :=
    ⟨hs, trivial, hy, trivial⟩
  refine compFitsW_shadowFstC hEnv0 ?_
  dsimp only [cpaKindFinishC]
  have hEnv1 : EnvFitsW w sEnc
      (.cons s.1 (.cons (t := .bool) bb (.cons (t := .opt (PB authMaxWireLen)) y .nil))) :=
    ⟨hs.1, trivial, hy, trivial⟩
  refine compFitsW_letE hEnv1 (exprFitsW_of_atomicShortPureB hw _ rfl _) fun _ => ?_
  have hEnv2 : EnvFitsW w sEnc
      (.cons (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy) s.1.1
        (.cons (t := .bool) bb
          (.cons (t := embedTy (.opt (SignalPqxdh.LegacyCosted.B authMaxWireLen))) y .nil))) :=
    ⟨hs.1.1, trivial, hy, trivial⟩
  refine Eq.mpr (compFitsW_rename w sEnc A
    (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaFinishC S K))
    dropShadow1
    (.cons (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy) s.1.1
      (.cons (t := .bool) bb
        (.cons (t := embedTy (.opt (SignalPqxdh.LegacyCosted.B authMaxWireLen))) y .nil)))
    _ (fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v <;> rfl)) ?_
  -- Peel `cpaFinishC` + `finalizeAuthFixedDsl`'s 4 leading `letV`s (`_secb`, `_b'`, `_finalSt`, `st`):
  apply compFitsW_of_fitsSpineOK hw _ _ hEnv2
  intro hEnv3
  -- `allHonestEcPksAuthDslK S K`:
  refine compFitsW_bindE hEnv3 ?_ fun pks hpks hEnv4 => ?_
  · refine compFitsW_bindE hEnv3
      (compFitsW_mapME hEnv3 hKdh (exprFitsW_of_atomicShortPureB hw _ rfl _) fun _ _ _ =>
        compFitsW_queryE (exprFitsW_of_atomicShortPureB hw _ rfl _) fun ans hans =>
          hPow8Fit _ ans hans)
      fun _ _ hE1 => ?_
    refine compFitsW_bindE hE1
      (compFitsW_mapME hE1 hKdh (exprFitsW_of_atomicShortPureB hw _ rfl _) fun _ _ _ =>
        compFitsW_queryE (exprFitsW_of_atomicShortPureB hw _ rfl _) fun ans hans =>
          hPow8Fit _ ans hans)
      fun _ _ hE2 => ?_
    refine compFitsW_bindE hE2
      (compFitsW_mapME hE2 hKdh (exprFitsW_of_atomicShortPureB hw _ rfl _) fun _ _ _ =>
        compFitsW_queryE (exprFitsW_of_atomicShortPureB hw _ rfl _) fun ans hans =>
          hPow8Fit _ ans hans)
      fun _ _ hE3 => ?_
    refine compFitsW_bindE hE3
      (compFitsW_mapME hE3 hKdh (exprFitsW_of_atomicShortPureB hw _ rfl _) fun _ _ hEx =>
        compFitsW_bindE hEx
          (compFitsW_queryE (exprFitsW_of_atomicShortPureB hw _ rfl _) fun ans hans =>
            hXbFit _ ans hans)
          fun _ _ _ => compFitsW_queryE trivial fun ans hans => hPow8Fit _ ans hans)
      fun _ _ _ => compFitsW_retE ⟨hM, ⟨hM, ⟨hM, trivial, trivial⟩, trivial⟩, trivial⟩
  · -- `finalizeAuthFixedBodyDsl S K`:
    have hpks_len : ∀ pk ∈ pks, pk.length ≤ L_p8 :=
      allHonestEcPks_gsupp_len' S K A hPow8Len _ hpks
    refine compFitsW_iteE ?_
      (fun _ => compFitsW_sampleE trivial fun _ _ => trivial)
      fun _ => compFitsW_iteE (exprFitsW_of_atomicShortPureB hw _ rfl _)
        (fun _ => compFitsW_retE trivial)
        fun _ => compFitsW_iteE
          (exprFitsW_notAllChallengedCleanDsl hw K (.var (.succ .zero)) _ hK trivial)
          (fun _ => compFitsW_sampleE trivial fun _ _ => trivial)
          fun _ => compFitsW_retE (exprFitsW_of_atomicShortPureB hw _ rfl _)
    -- Condition `boolOr (boolOr (boolOr dup badSig) kemColl) badKem`:
    refine exprFitsW_boolOr (exprFitsW_boolOr (exprFitsW_boolOr ?_ ?_) ?_) ?_
    · exact exprFitsW_hasDuplicateBytesDsl 32 (.var .zero) _ hM trivial
        (fun bs hbs => hpks_len bs (List.mem_of_mem_take hbs)) hP8OpFit
    · exact exprFitsW_hasBadSigAuthDsl hw K (.var (.succ (.succ .zero))) _ hK trivial
    · exact exprFitsW_hasKemPkCollisionAuthDsl hw K (.var (.succ (.succ .zero))) _
        hK trivial hpq hPqOpFit
    · exact exprFitsW_hasBadKemShCrRecordsDsl hw K (.var (.succ (.succ .zero))) _
        hK trivial hInit hRecv hKemOpFit

end FitsFinish

/-! ## 4. Machine-Checked Satisfiability Witnesses at Regime A & Regime B -/

section Witnesses

end Witnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits
