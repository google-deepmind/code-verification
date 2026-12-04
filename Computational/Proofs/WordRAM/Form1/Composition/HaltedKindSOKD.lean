/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMWordWindow`, `BitCodec` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`compKindIface`, `compKindBij`, `hwPos` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD

open OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (Comp CostedReduction Expr Iface Ops Sig Ty Var atomicBaseSamplers
  atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries OpQTbl SampQTbl
  TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount (rOrig)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl_queries)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)

/-! ## §1. Frozen Wide Constants, Universal `blobEq` Cost Bounds, & Regime A/B Witnesses -/

/-- Approved wide `B_orig` multiplier on `R_orig.handle.cost` (`40,000`, `44,520 ≤ 65,536`). -/
@[expose] def rkBOrig : ℕ := 40000

/-- Explicit citation that `MainSecurity.RAMWordWindow w` (`RAMCore.lean:75`) directly entails
`64 ≤ w` and `w ≤ 192` with zero extra hypotheses. -/
theorem ramWordWindow_ge64 {w : ℕ} (hWin : RAMWordWindow w) : 64 ≤ w ∧ w ≤ 192 :=
  ⟨hWin.1, hWin.2⟩

/-! ## §2. IO-Proportional vs SPQR-State vs Fixed-Size Op Classifiers & `rkQueryArgOK` -/

/-- The `6` `atomicE2EOps` operations whose encoded query argument can scale with `nIO` (external
adversary ciphertext/wire or `ℓ`-byte plaintext). -/
@[expose] def isIOOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inl (.inr .checkRatchetKeyOnCurve) => true
  | .inr (.inr (.inl .signalMsgVerifyMac)) => true
  | .inr (.inr (.inl .aes256CbcDec)) => true
  | .inr (.inr (.inl .aes256CbcEnc)) => true
  | .inr (.inr (.inl .signalMsgEncode)) => true
  | .inr (.inr (.inr (.inl .spqrBraidRecv))) => true
  | _ => false

/-- The `2` SPQR state-carrying `MPrimG` operations whose encoded query argument is bounded by
`2 ^ 22` bits (`v1St ≤ 2 ^ 20` / `pqRatchetState ≤ 352,000` bytes). -/
@[expose] def isSpqrStateOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => true
  | .inr (.inr (.inr (.inl .spqrBraidSend))) => true
  | _ => false

/-- `0/1` tag weight on `compKindIface` selecting the `6` `isIOOp` `MPrimG` operations (`0` on
all fixed/clamped `MPrimG` ops and on `.keyInd`). -/
@[expose] def wtIO {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => if isIOOp o then 1 else 0
  | _ => 0

/-- 3-bucket encoded-query bit-length cap on `compKindIface`:
* `nIO + 2 ^ 22` on `isIOOp` ops and `.keyInd`,
* `2 ^ 22` on `isSpqrStateOp` ops (`.spqrChainAddEpoch`, `.spqrBraidSend`),
* `65536` on all remaining fixed/clamped `MPrimG` ops. -/
@[expose] def rkArgCap {S : SignalPqxdh.Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) =>
      if isIOOp o then nIO + 2 ^ 22
      else if isSpqrStateOp o then 2 ^ 22
      else 65536
  | .inl (.inr (.inr _)) => nIO + 2 ^ 22
  | _ => 65536

/-- Encoded challenger-side query bit-length predicate on `compKindIface`. -/
@[expose] def rkQueryArgOK {S : SignalPqxdh.Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) : Prop :=
  (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)).length ≤ rkArgCap ℓ nIO g

/-! ## §3. Static `wtIO` Query-Count Bounds on `Rk := haltedPureKindRedSat` -/

section WtIOQueries

/-- Weighted static op-call upper bound on an `Expr O Γ t`. -/
@[expose] def exprOpCnt {S₀ : Sig} {O : Ops S₀} (w0 : O.Op → ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => w0 o + exprOpCnt w0 a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpCnt w0 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => exprOpCnt w0 a + exprOpCnt w0 b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      exprOpCnt w0 c + max (exprOpCnt w0 a) (exprOpCnt w0 b)
  | _, _, .tset a b c => exprOpCnt w0 a + exprOpCnt w0 b + exprOpCnt w0 c
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      exprOpCnt w0 l + K * exprOpCnt w0 p
  | _, _, .foldrB K l z f => exprOpCnt w0 l + exprOpCnt w0 z + K * exprOpCnt w0 f

/-- Weighted static op-call upper bound on a `Comp O I Γ t`. -/
@[expose] def compOpCnt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (w0 : O.Op → ℕ) : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpCnt w0 e
  | _, _, .bind c k => compOpCnt w0 c + compOpCnt w0 k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpCnt w0 b + max (compOpCnt w0 c) (compOpCnt w0 d)
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      exprOpCnt w0 e + K * compOpCnt w0 body
  | _, _, .consumeFirstM K l p mk => exprOpCnt w0 l + K * (compOpCnt w0 p + exprOpCnt w0 mk)
  | _, _, .foldM K l z f => exprOpCnt w0 l + exprOpCnt w0 z + K * compOpCnt w0 f

private theorem exprOpCnt_renameM {S₀ : Sig} {O : Ops S₀} (w0 : O.Op → ℕ)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpCnt w0 (e.renameM f) = exprOpCnt w0 e := by
  induction e generalizing Γ₂ <;> simp [Expr.renameM, exprOpCnt, *]

private theorem compOpCnt_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w0 : O.Op → ℕ) {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    compOpCnt w0 (c.renameM f) = compOpCnt w0 c := by
  induction c generalizing Γ₂ <;> simp [Comp.renameM, compOpCnt, exprOpCnt_renameM, *]

private theorem exprOpCnt_eq_zero_of_ops {S₀ : Sig} {O : Ops S₀} {w0 : O.Op → ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t}
    (h : ExprOps (fun o => w0 o = 0) e) : exprOpCnt w0 e = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih => simp [exprOpCnt, h.1, ih h.2]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => simp [exprOpCnt, ih1 h.1, ih2 h.2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
    simp [exprOpCnt, ih1 h.1, ih2 h.2.1, ih3 h.2.2]
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    simp [exprOpCnt, ih1 h.1, ih2 h.2]

private theorem compOpCnt_eq_zero_of_ops {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w0 : O.Op → ℕ} {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t}
    (h : CompOps (fun o => w0 o = 0) c) : compOpCnt w0 c = 0 := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOpCnt_eq_zero_of_ops h
  | bind _ _ ih1 ih2 => simp [compOpCnt, ih1 h.1, ih2 h.2]
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp [compOpCnt, exprOpCnt_eq_zero_of_ops h.1, ih1 h.2.1, ih2 h.2.2]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp [compOpCnt, exprOpCnt_eq_zero_of_ops h.1, ih h.2]
  | consumeFirstM _ l _ mk ih =>
    simp [compOpCnt, exprOpCnt_eq_zero_of_ops h.1, ih h.2.1, exprOpCnt_eq_zero_of_ops h.2.2]
  | foldM _ l z _ ih =>
    simp [compOpCnt, exprOpCnt_eq_zero_of_ops h.1, exprOpCnt_eq_zero_of_ops h.2.1, ih h.2.2]

private theorem compOpCnt_reSampC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (fn : SampFn I)
    (w0 : O.Op → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    compOpCnt w0 (reSampC fn c) = compOpCnt w0 c := by
  induction c with
  | ret _ => rfl
  | sample _ _ => rfl
  | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp [reSampC, compOpCnt, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [reSampC, compOpCnt, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    simp [reSampC, compOpCnt, ih]
  | consumeFirstM _ _ _ _ ih => simp [reSampC, compOpCnt, ih]
  | foldM _ _ _ _ ih => simp [reSampC, compOpCnt, ih]

private theorem liftE_queries_le_exprOpCnt {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) (w0 : O.Op → ℕ)
    (hwt : ∀ g, wt (.inl g) ≤ w0 g.1)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries wt (fun _ => 0) ≤ exprOpCnt w0 e := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · have hc : wt (.inl ⟨o, h⟩) ≤ w0 o := hwt ⟨o, h⟩
      simp only [liftE, h, ↓reduceDIte, Comp.queries, exprOpCnt]
      omega
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp only [Comp.queries, exprOpCnt] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    have hm := Nat.mul_le_mul_left K ihp
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, exprOpCnt] <;> omega
  | foldrB K l z f ihl ihz ihf =>
    have hm := Nat.mul_le_mul_left K ihf
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Comp.wk2, Comp.renameM_queries, exprOpCnt] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    have hmx := max_le (iha.trans (le_max_left _ _)) (ihb.trans (le_max_right _ _))
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, exprOpCnt] <;> omega
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, exprOpCnt] at *
    all_goals omega

private theorem liftC_queries_le_compOpCnt {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) (w0 : O.Op → ℕ)
    (hwt : ∀ g, wt (.inl g) ≤ w0 g.1) (hinr : ∀ g, wt (.inr g) = 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries wt (fun _ => 0) ≤ compOpCnt w0 c := by
  have hE := fun {Δ : List (Ty S₀)} {v : Ty S₀} (e : Expr O Δ v) =>
    liftE_queries_le_exprOpCnt I Emb tbl stbl wt w0 hwt e
  induction c with
  | ret e =>
    have he := hE e
    simp only [liftC, compOpCnt]
    omega
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, compOpCnt]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := hE b
    have hmx := max_le (ihc.trans (le_max_left _ _)) (ihd.trans (le_max_right _ _))
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, compOpCnt] <;> omega
  | sample s e =>
    have he := hE e
    simp only [liftC, compOpCnt]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      have h0 := hinr (.inl ⟨s, hs⟩)
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query g e =>
    have he := hE e
    have h0 := hinr (.inr g)
    simp only [liftC, compOpCnt]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | iter n e body ih =>
    have he := hE e
    have hm := Nat.mul_le_mul_left n ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, compOpCnt] <;> omega
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    have hl := hE l
    have hm := Nat.mul_le_mul_left K ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, compOpCnt] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l
    have hmk := hE mk
    have hm : K * ((liftC I Emb tbl stbl p).queries wt (fun _ => 0) +
        (liftE I Emb tbl stbl mk).queries wt (fun _ => 0)) ≤
        K * (compOpCnt w0 p + exprOpCnt w0 mk) :=
      Nat.mul_le_mul_left K (Nat.add_le_add ih hmk)
    rw [Nat.mul_add, Nat.mul_add] at hm
    have hm0 : K * (liftC I Emb tbl stbl p).queries wt (fun _ => 0) ≤
        K * compOpCnt w0 p :=
      Nat.mul_le_mul_left K ih
    clear hE
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.renameM_queries, Nat.add_zero, Nat.zero_add, compOpCnt,
        Nat.mul_add] at * <;>
      omega
  | foldM K l z f ih =>
    have hl := hE l
    have hz := hE z
    have hm := Nat.mul_le_mul_left K ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, compOpCnt] <;> omega

/-- `0/1` weight on `atomicE2EOps` matching `wtIO`. -/
@[expose] def wIOAtom {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ P C K decT encT).Op) : ℕ :=
  if isIOOp o then 1 else 0

/-- `0/1` weight on `e2eOps` matching `wIOAtom ∘ liftE2EOp`. -/
@[expose] def wIOE2E {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → ℕ
  | .inr (.inl .checkRatchetKeyOnCurve) => 1
  | .inr (.inr .signalMsgVerifyMac) => 1
  | .inr (.inr .aes256CbcDec) => 1
  | .inr (.inr .aes256CbcEnc) => 1
  | .inr (.inr .signalMsgEncode) => 1
  | .inr (.inr .spqrBraidRecv) => 1
  | _ => 0

private abbrev noIOAtom {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ P C K decT encT).Op) : Prop :=
  wIOAtom o = 0

private abbrev noIOE2E {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) : Prop :=
  wIOE2E o = 0

@[simp] private theorem exprOps_e2ePureOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {p : (e2eOps ℓ P C K decT encT).Op → Prop}
    {Γ : List (Ty (e2eSig ℓ))} (o : SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ)) :
    ExprOps p (Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp o a) ↔
      p (.inl o) ∧ ExprOps p a := Iff.rfl

@[simp] private theorem noIOE2E_inl {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp) :
    noIOE2E (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl o) := rfl

private theorem wIOAtom_liftE2EOp_start {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    wIOAtom (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EOp (Pt := Pt) o) =
      wIOE2E o := by
  rcases o with o | cc | c
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> rfl

private theorem exprOpCnt_castExprTy_start {S₀ : Sig} {O : Ops S₀} (w0 : O.Op → ℕ)
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    exprOpCnt w0 (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e) =
      exprOpCnt w0 e := by
  cases h; rfl

private theorem exprOpCnt_liftE2EExpr_start {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprOpCnt wIOAtom
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) =
      exprOpCnt wIOE2E e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr,
      exprOpCnt_castExprTy_start, exprOpCnt, wIOAtom_liftE2EOp_start, ih]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, exprOpCnt, ih]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
    simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, exprOpCnt, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, exprOpCnt, ih1, ih2, ih3]

private theorem exprOpCnt_liftLet1E {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) argTy))
    (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) :
    exprOpCnt wIOAtom (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E argE bodyE) =
      exprOpCnt wIOAtom argE + exprOpCnt wIOE2E bodyE := by
  simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E, exprOpCnt,
    exprOpCnt_renameM, exprOpCnt_liftE2EExpr_start]

private theorem inlR_liftC_reSampC_queries_wtIO_le {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    (Comp.inlR (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))))
      (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S))
      (liftC (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (reSampC (I := e2eKeyIndTargetIface S ℓ Pt)
          (atomicSampFn ℓ Pt w (hwPos hWin)) c))).queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) ≤ compOpCnt wIOAtom c := by
  refine (Comp.inlR_queries _ _ _).trans_le ?_
  refine (liftC_queries_le_compOpCnt _ _ _ _ _ wIOAtom (fun _ => le_rfl)
    (fun g => by simp [wtIO]) _).trans ?_
  rw [compOpCnt_reSampC]

private theorem pureKindRedOf_init_queries_wtIO_le {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) ≤ compOpCnt wIOAtom R.init :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtIO_le S ℓ MP w hWin R.init)

private theorem pureKindRedOf_finish_queries_wtIO_le {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) ≤ compOpCnt wIOAtom R.finish :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtIO_le S ℓ MP w hWin R.finish)

/-- `rOrig.init` uses `0` `wtIO` queries. -/
theorem rk_init_queries_wtIO_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  have hle := pureKindRedOf_init_queries_wtIO_le S ℓ MP w hWin
    (rOrig S ℓ MP qep b qStart qDR qInst)
  have h0 : compOpCnt wIOAtom (rOrig S ℓ MP qep b qStart qDR qInst).init = 0 := by
    apply compOpCnt_eq_zero_of_ops (w0 := wIOAtom)
    simp [rOrig, redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.emptyDrvStateAtomicE,
      Expr.v0, CompOps, ExprOps]
  exact Nat.eq_zero_of_le_zero (hle.trans_eq h0)

/-- `rOrig.finish` uses `0` `wtIO` queries. -/
theorem rk_finish_queries_wtIO_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  have hle := pureKindRedOf_finish_queries_wtIO_le S ℓ MP w hWin
    (rOrig S ℓ MP qep b qStart qDR qInst)
  have h0 : compOpCnt wIOAtom (rOrig S ℓ MP qep b qStart qDR qInst).finish = 0 := by
    dsimp only [rOrig, redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindClampedE,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE, compOpCnt]
    rw [exprOpCnt_liftLet1E]
    simp only [Expr.v0, Expr.v1, exprOpCnt, Nat.add_zero, Nat.zero_add]
    apply exprOpCnt_eq_zero_of_ops (w0 := wIOE2E)
    simp [Computational.Proofs.E2E.Dsl.FreshnessSim.finishKindE,
      Computational.Proofs.E2E.Dsl.FreshnessSim.drvWonE,
      Computational.Proofs.E2E.Dsl.FreshnessSim.boolEqE,
      Computational.Proofs.E2E.Dsl.FreshnessSim.gsB,
      Computational.Proofs.E2E.Dsl.FreshnessSim.gsWin,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvB,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.miGs,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      ExprOps]
  exact Nat.eq_zero_of_le_zero (hle.trans_eq h0)

end WtIOQueries

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
