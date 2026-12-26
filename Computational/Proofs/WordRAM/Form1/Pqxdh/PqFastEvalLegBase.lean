/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`QueriesIn` in exported `queriesIn_of_compQPredFast` signature)
public import Computational.Proofs.WordRAM.Compile.CompCompileOn
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTable

/-!
# Shared Kernel-Fast Legacy `pqxdhOps` Evaluator & Static Passes (`PqFastEvalLegBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the single canonical implementation of the direct `pqxdhOps` abstract interpreter and
polymorphic fast static passes shared across the PQXDH `WordRAM/Form1` certification modules:

1. Polymorphic `{S : Sig} {O : Ops S}` `@Expr.rec`/`@Comp.rec` passes (`exprLoopCapsAcc`,
   `exprLitsLeBFast`, `compQPredFast`) usable on both legacy `pqxdhOps` and atomic `pqAtomicOps`;
2. Direct `pqxdhOps` relational abstract interpreter (`evalPqOp`, `evalExprRPq`, `evalSampAtomic`,
   `evalCompRPq`) and `mapExpr`/`mapSamp`/`mapComp`/`liftPrimComp`/`embedPrim` transport theorems;
3. Fast `@Expr.rec`/`@Comp.rec` legacy evaluator (`fLegOpEval`, `evalLegExprFast`, `legSmpEval`,
   `evalLegCompFast`) with soundness against `evalCompRPq` and `evalCompR`;
4. Reusable interface bridges for `pqAuthPrimIface`, `pqPrfMkIface`, and `pqPrfHmacIface`, plus
   fast `compQPred` structural combinators (`dispatchAuthQ`, `shadowArmC`, `shadowBindC`,
   `syncRoBothC`, `authPTagInRangeB`, `prfMkTagInRangeB`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty Var atomicBaseSamplers pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed
  (ChallengerOracle hmacPrfOracle msgKeyPrfOracle pqAuthChalIface pqAuthPrimIface pqPrfHmacIface
   pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted
  (PSamp PTag pqChalIface pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (AtomicIface TagLift aiAuthPrim aiPrfHmac aiPrfMk aop compRename embedTy
   mapAuthPrimQuery mapComp mapExpr mapOpExpr mapSamp tlAuthPrim tlPrfHmac tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authQueryAtomicTy dispatchAuthQ syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBindC)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthExtraOpB pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqLitK pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (authPTagInRangeB compLitsLeBI compQPred embedPrim exprLitsLeB prfMkTagInRangeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
  (RIfHooks compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
  (BaseShp FuelTag LinB NatB REnv RShp WorkP baseIoCap ioCapR pqOpEval pqOpOut pqOpWork)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps popTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (authAtomicSmpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
  (AtT FEnv LShp PT REnvP bAnd bAnd_eq bIf bIf_map_eq_ite fEnvGet fEnvGet_ofREnvP
   fEnvNoI fEnvNoI_ofREnvP fEnvOfREnvP fEnvOfREnvP_cons fEnvOfREnvP_toREnvP fEnvToREnvP
   fLinAdd fLinFitsOk fLinFitsOk_eq fLinPick fLinPick_eq fNatAdd fNatFitsOk fNatFitsOk_eq
   fNatSmul fPbIo fWorkAdd fWorkAdd_eq fWorkJoin fWorkJoin_eq fWorkMulTag fWorkMulTag_eq
   lBot lBot_toR lBumpDiffF lBumpDiffF_toR lBumpI lBumpI_toR lCollapseI lCollapseI_toR
   lJoinF lJoinF_toR lLeF lLeF_toR lLeStepF lLeStepF_toR lOfR lOfR_toR lToR lToR_bool lToR_list
   lToR_prod lToR_sum lToR_tbl match1_eq_ite match2_ite2 match3_eq_ite nat_add_eq nat_div_eq
   nat_mul_eq optB optB_map_eq_bind optMap_id_apply)

/-! ## §1. Polymorphic `@Expr.rec` / `@Comp.rec` Static Passes -/

/-- Accumulator-passing `@Expr.rec` loop-cap collector polymorphic over `{S, O}`. -/
@[expose] noncomputable def exprLoopCapsAcc {S : Sig} {O : Ops S}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : List ℕ → List ℕ :=
  @Expr.rec S O (fun _ _ _ => List ℕ → List ℕ)
    (fun _ acc => acc) (fun acc => acc) (fun _ acc => acc) (fun _ acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ _ fc fa fb acc => fc (fa (fb acc))) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc)
    (fun acc => acc) (fun _ fa acc => fa acc)
    (fun _ _ _ fe fn fs acc => fe (fn (fs acc))) (fun _ _ _ fe fl fr acc => fe (fl (fr acc)))
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa acc => fa acc) (fun acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ _ fl fz ff acc => K :: fl (fz (ff acc)))
    (fun _ fa acc => fa acc) (fun _ _ fm fi acc => fm (fi acc)) (fun _ _ _ fm fi fv acc => fm (fi (fv acc)))
    Γ t e

/-- Fast `@Expr.rec` literal-bound checker polymorphic over `{S, O}`. -/
@[expose] noncomputable def exprLitsLeBFast {S : Sig} {O : Ops S} (B : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Bool :=
  @Expr.rec S O (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => Nat.ble n B)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b)
    (fun k _ a => bAnd (Nat.ble k 1024) a) (fun k _ a => bAnd (Nat.ble k B) a)
    (fun k _ a => bAnd (Nat.ble k B) a)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ a b => bAnd a b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ _ a b => bAnd a b) (fun _ _ a => a) true
    (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ a => a) (fun _ _ a b => bAnd a b) (fun _ _ _ c a b => bAnd c (bAnd a b))
    Γ t e

/-- Fast `@Comp.rec` query-tag predicate checker polymorphic over `{S, O, I}`. -/
@[expose] noncomputable def compQPredFast {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (P : I.Tag → Bool) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : Bool :=
  @Comp.rec S ι T O I (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ fc fk => bAnd fc fk)
    (fun _ _ _ fc fd => bAnd fc fd)
    (fun _ _ _ fn fs => bAnd fn fs)
    (fun _ _ _ fl fr => bAnd fl fr)
    (fun _ _ => true)
    (fun g _ => P g)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ _ fp => fp)
    (fun _ _ _ _ ff => ff)
    Γ t c

theorem compQPred_eq_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {P PF : I.Tag → Bool} (hP : ∀ g, P g = PF g) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compQPred P c = compQPredFast I PF c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => hP g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      change (compQPred P c && compQPred P k) = bAnd (compQPredFast I PF c) (compQPredFast I PF k)
      rw [bAnd_eq, ← compQPred_eq_fast I hP c, ← compQPred_eq_fast I hP k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred_eq_fast I hP b

theorem queriesIn_of_compQPredFast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t)
    (h : compQPredFast I P c = true) : QueriesIn (fun g => P g = true) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact h
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      change bAnd _ _ = true at h
      rw [bAnd_eq, Bool.and_eq_true] at h
      exact ⟨ihc h.1, ihk h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem compQPred_compRename' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ Δ : List AtT} {t : AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    ∀ (c : Comp pqAtomicOps I Γ t), compQPred P (compRename ξ c) = compQPred P c
  | .ret _ | .sample _ _ | .query _ _ => rfl
  | .bind c k => by
      simp only [compRename, compQPred, compQPred_compRename' P _ c, compQPred_compRename' P _ k]
  | .ite _ c k => by
      simp only [compRename, compQPred, compQPred_compRename' P _ c, compQPred_compRename' P _ k]
  | .caseOpt _ c k => by
      simp only [compRename, compQPred, compQPred_compRename' P _ c, compQPred_compRename' P _ k]
  | .caseSum _ c k => by
      simp only [compRename, compQPred, compQPred_compRename' P _ c, compQPred_compRename' P _ k]
  | .iter _ _ b | .findM _ _ b | .anyM _ _ b | .mapM _ _ b | .consumeFirstM _ _ b _ | .foldM _ _ _ b =>
      compQPred_compRename' P _ b

theorem compQPredFast_compRename {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ Δ : List AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : AtT} (c : Comp pqAtomicOps I Γ t) :
    compQPredFast I P (compRename ξ c) = compQPredFast I P c := by
  rw [← compQPred_eq_fast I (fun _ => rfl), compQPred_compRename', compQPred_eq_fast I (fun _ => rfl)]

theorem compQPred_mapSamp' {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (P : A.toIface.Tag → Bool) {Γ : List AtT} (s : PSamp) :
    compQPred P (mapSamp A s (Γ := Γ)) = true := by
  cases s <;> rfl

theorem compQPred_mapComp_fast {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (P : A.toIface.Tag → Bool) (PL : I.Tag → Bool)
    (hS : ∀ {Γ} (s : I.smp.Samp) (e : Expr pqxdhOps Γ (I.smp.sDom s)),
      compQPred P (mapComp tl (.sample s e)) = true)
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compQPred P (tl.mapQuery g (mapExpr e)) = PL g) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compQPred P (mapComp tl c) = compQPredFast I PL c
  | _, _, .ret _ => rfl
  | _, _, .sample s e => hS s e
  | _, _, .query g e => hQ g e
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      change (compQPred P (mapComp tl c) && compQPred P (mapComp tl k)) =
        bAnd (compQPredFast I PL c) (compQPredFast I PL k)
      rw [bAnd_eq, compQPred_mapComp_fast tl P PL hS hQ c, compQPred_mapComp_fast tl P PL hS hQ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred_mapComp_fast tl P PL hS hQ b

theorem compQPredFast_liftPrim (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle)
    (P : (pqChalIface C).Tag → Bool) {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compQPredFast (pqChalIface C) P (liftPrimComp (C := C) c) =
      compQPredFast pqPrimIface (fun g => P (.inl g)) c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      exact congrArg₂ bAnd ihc ihk
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem compQPred_of_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ t} (c : Comp pqAtomicOps I Γ t)
    (h : compQPred (fun _ => false) c = true) : compQPred P c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [compQPred] at h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQPred, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem compQPred_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ : List AtT} {r : AtT} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : compQPred P a1 = true) (h2 : compQPred P a2 = true) (h3 : compQPred P a3 = true)
    (h4 : compQPred P a4 = true) (h5 : compQPred P a5 = true) (h6 : compQPred P a6 = true)
    (h7 : compQPred P a7 = true) (h8 : compQPred P a8 = true) (h9 : compQPred P a9 = true)
    (h10 : compQPred P a10 = true) (h11 : compQPred P a11 = true) (h12 : compQPred P a12 = true) :
    compQPred P (dispatchAuthQ (I := I) (out := r) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp only [dispatchAuthQ, compQPred, compQPred_compRename', h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, Bool.and_self]

theorem compQPred_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {A St Sh R : AtT} {Γ : List AtT}
    {arm : Comp pqAtomicOps I (A :: St :: Γ) (.prod R St)}
    (h : compQPred P arm = true) :
    compQPred P (shadowArmC (sh := Sh) arm) = true := by
  simp only [shadowArmC, compQPred, compQPred_compRename', h, Bool.and_self]

theorem compQPred_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {A St Sh B R : AtT} {Γ : List AtT}
    {cLeg : Comp pqAtomicOps I (A :: St :: Sh :: Γ) (.prod B Sh)}
    {cSync : Comp pqAtomicOps I (B :: A :: St :: Γ) (.prod R St)}
    (h1 : compQPred P cLeg = true) (h2 : compQPred P cSync = true) :
    compQPred P (shadowBindC (sh := Sh) cLeg cSync) = true := by
  simp only [shadowBindC, compQPred, compQPred_compRename', h1, h2, Bool.and_self]

theorem compQPred_syncRoBoth_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List AtT} (roE rtE avlE) :
    compQPred (fun _ => false) (syncRoBothC (I := I) cap (Γ := Γ) roE rtE avlE) = true := by
  rw [compQPred_eq_fast I (fun _ => rfl)]
  krfl

/-! ## §2. Direct Legacy Loop Caps & Literal Bounds (`PqEvalDirect`) -/

/-- Collect all loop caps appearing in a legacy `Expr pqxdhOps` AST without lifting first. -/
@[expose] def exprLoopCapsPq : ∀ {Γ t}, Expr pqxdhOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCapsPq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K :: (exprLoopCapsPq a ++ exprLoopCapsPq b)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f)

theorem exprLoopCaps_mapOpExpr {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLoopCaps (mapOpExpr o e') = exprLoopCaps e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

theorem exprLoopCaps_mapExpr : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLoopCaps (mapExpr e) = exprLoopCapsPq e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprLoopCaps_mapExpr a
  | _, _, .op o a => (exprLoopCaps_mapOpExpr o (mapExpr a)).trans (exprLoopCaps_mapExpr a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr c,
        exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]

/-- Collect all loop caps appearing in a legacy `Comp pqxdhOps` AST without lifting first. -/
@[expose] def compLoopCapsPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    ∀ {Γ t}, Comp pqxdhOps I Γ t → List ℕ
  | _, _, .ret e | _, _, .query _ e => exprLoopCapsPq e
  | _, _, .sample _ _ => []
  | _, _, .bind c k => compLoopCapsPq c ++ compLoopCapsPq k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCapsPq e ++ compLoopCapsPq c ++ compLoopCapsPq d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCapsPq e ++ compLoopCapsPq bd)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsPq l ++ compLoopCapsPq p ++ exprLoopCapsPq mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPq f)

theorem compLoopCaps_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hS : ∀ {Γ} (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      compLoopCaps A.toIface (mapComp tl (.sample s u)) = [])
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compLoopCaps A.toIface (mapComp tl (.query g e)) = exprLoopCapsPq e) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compLoopCaps A.toIface (mapComp tl c) = compLoopCapsPq c
  | _, _, .ret e => exprLoopCaps_mapExpr e
  | _, _, .sample s u => hS s u
  | _, _, .query g e => hQ g e
  | _, _, .bind c k => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq,
        compLoopCaps_mapComp tl hS hQ c, compLoopCaps_mapComp tl hS hQ k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e,
        compLoopCaps_mapComp tl hS hQ c, compLoopCaps_mapComp tl hS hQ d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e,
        compLoopCaps_mapComp tl hS hQ bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l,
        compLoopCaps_mapComp tl hS hQ p, exprLoopCaps_mapExpr mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l,
        exprLoopCaps_mapExpr z, compLoopCaps_mapComp tl hS hQ f]

theorem compLoopCapsPq_liftPrim (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLoopCapsPq (liftPrimComp (C := C) c) = compLoopCapsPq c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim C c, compLoopCapsPq_liftPrim C k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim C c, compLoopCapsPq_liftPrim C d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd
  | _, _, .consumeFirstM _ _ bd _ | _, _, .foldM _ _ _ bd => by
      simp only [liftPrimComp, compLoopCapsPq, compLoopCapsPq_liftPrim C bd]

theorem exprLoopCapsPq_eq_acc : ∀ {Γ t} (e : Expr pqxdhOps Γ t) (acc : List ℕ),
    exprLoopCapsPq e ++ acc = exprLoopCapsAcc e acc
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc | _, _, .not a, acc
  | _, _, .fst a, acc | _, _, .snd a, acc | _, _, .inl a, acc | _, _, .inr a, acc
  | _, _, .some a, acc | _, _, .op _ a, acc | _, _, .len a, acc | _, _, .tconst a, acc =>
      exprLoopCapsPq_eq_acc a acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc | _, _, .eqN a b, acc
  | _, _, .and a b, acc | _, _, .pair a b, acc | _, _, .letE a b, acc | _, _, .cons a b, acc
  | _, _, .take a b, acc | _, _, .tget a b, acc => by
      change exprLoopCapsPq a ++ exprLoopCapsPq b ++ acc = exprLoopCapsAcc a (exprLoopCapsAcc b acc)
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, List.append_assoc]
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc | _, _, .caseSum c a b, acc
  | _, _, .tset c a b, acc => by
      change exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b ++ acc =
        exprLoopCapsAcc c (exprLoopCapsAcc a (exprLoopCapsAcc b acc))
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, ← exprLoopCapsPq_eq_acc c,
        List.append_assoc, List.append_assoc]
  | _, _, .appendL K a b, acc | _, _, .findB K a b, acc | _, _, .anyB K a b, acc
  | _, _, .mapB K a b, acc => by
      change K :: (exprLoopCapsPq a ++ exprLoopCapsPq b) ++ acc =
        K :: exprLoopCapsAcc a (exprLoopCapsAcc b acc)
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, List.cons_append, List.append_assoc]
  | _, _, .foldrB K l z f, acc => by
      change K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f) ++ acc =
        K :: exprLoopCapsAcc l (exprLoopCapsAcc z (exprLoopCapsAcc f acc))
      rw [← exprLoopCapsPq_eq_acc f acc, ← exprLoopCapsPq_eq_acc z, ← exprLoopCapsPq_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

/-- Accumulator-passing `@Comp.rec` loop-cap collector for legacy `pqxdhOps` computations. -/
@[expose] noncomputable def compLoopCapsPqAcc {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : List ℕ → List ℕ :=
  @Comp.rec pqSig ι T pqxdhOps I (fun _ _ _ => List ℕ → List ℕ)
    (fun e acc => exprLoopCapsAcc e acc)
    (fun _ _ fc fk acc => fc (fk acc))
    (fun e _ _ fc fd acc => exprLoopCapsAcc e (fc (fd acc)))
    (fun e _ _ fn fs acc => exprLoopCapsAcc e (fn (fs acc)))
    (fun e _ _ fl fr acc => exprLoopCapsAcc e (fl (fr acc)))
    (fun _ _ acc => acc)
    (fun _ e acc => exprLoopCapsAcc e acc)
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K l _ mk fp acc => K :: exprLoopCapsAcc l (fp (exprLoopCapsAcc mk acc)))
    (fun K l z _ ff acc => K :: exprLoopCapsAcc l (exprLoopCapsAcc z (ff acc)))
    Γ t c

theorem compLoopCapsPq_eq_acc_aux {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t) (acc : List ℕ), compLoopCapsPq c ++ acc = compLoopCapsPqAcc I c acc
  | _, _, .ret e, acc | _, _, .query _ e, acc => exprLoopCapsPq_eq_acc e acc
  | _, _, .sample _ _, _ => rfl
  | _, _, .bind c k, acc => by
      change compLoopCapsPq c ++ compLoopCapsPq k ++ acc =
        compLoopCapsPqAcc I c (compLoopCapsPqAcc I k acc)
      rw [← compLoopCapsPq_eq_acc_aux I k acc, ← compLoopCapsPq_eq_acc_aux I c, List.append_assoc]
  | _, _, .ite e c d, acc | _, _, .caseOpt e c d, acc | _, _, .caseSum e c d, acc => by
      change exprLoopCapsPq e ++ compLoopCapsPq c ++ compLoopCapsPq d ++ acc =
        exprLoopCapsAcc e (compLoopCapsPqAcc I c (compLoopCapsPqAcc I d acc))
      rw [← compLoopCapsPq_eq_acc_aux I d acc, ← compLoopCapsPq_eq_acc_aux I c,
        ← exprLoopCapsPq_eq_acc e, List.append_assoc, List.append_assoc]
  | _, _, .iter K e bd, acc | _, _, .findM K e bd, acc | _, _, .anyM K e bd, acc
  | _, _, .mapM K e bd, acc => by
      change K :: (exprLoopCapsPq e ++ compLoopCapsPq bd) ++ acc =
        K :: exprLoopCapsAcc e (compLoopCapsPqAcc I bd acc)
      rw [← compLoopCapsPq_eq_acc_aux I bd acc, ← exprLoopCapsPq_eq_acc e, List.cons_append,
        List.append_assoc]
  | _, _, .consumeFirstM K l p mk, acc => by
      change K :: (exprLoopCapsPq l ++ compLoopCapsPq p ++ exprLoopCapsPq mk) ++ acc =
        K :: exprLoopCapsAcc l (compLoopCapsPqAcc I p (exprLoopCapsAcc mk acc))
      rw [← exprLoopCapsPq_eq_acc mk acc, ← compLoopCapsPq_eq_acc_aux I p,
        ← exprLoopCapsPq_eq_acc l, List.cons_append, List.append_assoc, List.append_assoc]
  | _, _, .foldM K l z f, acc => by
      change K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPq f) ++ acc =
        K :: exprLoopCapsAcc l (exprLoopCapsAcc z (compLoopCapsPqAcc I f acc))
      rw [← compLoopCapsPq_eq_acc_aux I f acc, ← exprLoopCapsPq_eq_acc z,
        ← exprLoopCapsPq_eq_acc l, List.cons_append, List.append_assoc, List.append_assoc]

theorem compLoopCapsPq_eq_acc {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ t} (c : Comp pqxdhOps I Γ t) : compLoopCapsPq c = compLoopCapsPqAcc I c [] :=
  (List.append_nil _).symm.trans (compLoopCapsPq_eq_acc_aux I c [])

/-- Check that all numeric literals in a legacy `Expr pqxdhOps` AST are bounded by `B`. -/
@[expose] def exprLitsLeBPq (B : ℕ) : ∀ {Γ t}, Expr pqxdhOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeBPq B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeBPq B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeBPq B a && exprLitsLeBPq B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeBPq B c && exprLitsLeBPq B a && exprLitsLeBPq B b

theorem exprLitsLeB_mapOpExpr (B : ℕ) {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLitsLeB B (mapOpExpr o e') = exprLitsLeB B e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

theorem exprLitsLeB_mapExpr (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeB B (mapExpr e) = exprLitsLeBPq B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .tconst a => exprLitsLeB_mapExpr B a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a]
  | _, _, .op o a => (exprLitsLeB_mapOpExpr B o (mapExpr a)).trans (exprLitsLeB_mapExpr B a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B c,
        exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]

/-- Check that all numeric literals and sampler bounds in a legacy `Comp pqxdhOps` AST are `≤ B`. -/
@[expose] def compLitsLeBPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (smpOk : I.smp.Samp → Bool) (B : ℕ) : ∀ {Γ t}, Comp pqxdhOps I Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq B e
  | _, _, .sample s _ => smpOk s
  | _, _, .bind c k => compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B bd
  | _, _, .consumeFirstM _ l p mk =>
      exprLitsLeBPq B l && compLitsLeBPq smpOk B p && exprLitsLeBPq B mk
  | _, _, .foldM _ l z f => exprLitsLeBPq B l && exprLitsLeBPq B z && compLitsLeBPq smpOk B f

/-- Check that a legacy `PSamp` sampler's index bound (if any) is `≤ B`. -/
@[expose] def psampLitsLeB (B : ℕ) : PSamp → Bool
  | .index n => decide (n ≤ B)
  | _ => true

/-- Kernel-friendly `Nat.ble` version of `psampLitsLeB`. -/
@[expose] def psampLitsLeBFast (B : ℕ) : PSamp → Bool
  | .index n => Nat.ble n B
  | .bytes32 | .drKey96 | .bool | .random64 | .msgKeys80 => true

theorem psampLitsLeB_eq_fast (B : ℕ) (s : PSamp) : psampLitsLeB B s = psampLitsLeBFast B s := by
  cases s with
  | index n =>
      exact Bool.eq_iff_iff.mpr (by simp only [psampLitsLeB, psampLitsLeBFast, Nat.ble_eq, decide_eq_true_eq])
  | bytes32 | drKey96 | bool | random64 | msgKeys80 => rfl

theorem compLitsLeBI_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hA : A.toIface.smp = atomicBaseSamplers 0 Empty)
    (smpOk : I.smp.Samp → Bool) (B : ℕ)
    (hS : ∀ {Γ} (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      compLitsLeBI A.toIface hA B (mapComp tl (.sample s u)) = smpOk s)
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compLitsLeBI A.toIface hA B (mapComp tl (.query g e)) = exprLitsLeBPq B e) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t),
      compLitsLeBI A.toIface hA B (mapComp tl c) = compLitsLeBPq smpOk B c
  | _, _, .ret e => exprLitsLeB_mapExpr B e
  | _, _, .sample s u => hS s u
  | _, _, .query g e => hQ g e
  | _, _, .bind c k => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ c, compLitsLeBI_mapComp tl hA smpOk B hS hQ k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ c, compLitsLeBI_mapComp tl hA smpOk B hS hQ d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        compLitsLeBI_mapComp tl hA smpOk B hS hQ p, exprLitsLeB_mapExpr B mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        exprLitsLeB_mapExpr B z, compLitsLeBI_mapComp tl hA smpOk B hS hQ f]

theorem compLitsLeBPq_liftPrim (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle) (B : ℕ) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLitsLeBPq (psampLitsLeB B) B (liftPrimComp (C := C) c) =
      compLitsLeBPq (psampLitsLeB B) B c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim C B c, compLitsLeBPq_liftPrim C B k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim C B c, compLitsLeBPq_liftPrim C B d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd
  | _, _, .consumeFirstM _ _ bd _ | _, _, .foldM _ _ _ bd => by
      simp only [liftPrimComp, compLitsLeBPq, compLitsLeBPq_liftPrim C B bd]

theorem exprLitsLeBPq_eq_fast (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeBPq B e = exprLitsLeBFast B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => rfl
  | _, _, .nat n =>
      Bool.eq_iff_iff.mpr (by simp only [exprLitsLeBPq, exprLitsLeBFast, Nat.ble_eq, decide_eq_true_eq])
  | _, _, .mulK k a => by
      change (decide (k ≤ 1024) && exprLitsLeBPq B a) = bAnd (Nat.ble k 1024) (exprLitsLeBFast B a)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a]
      exact congrArg (· && exprLitsLeBPq B a)
        (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .divK k a | _, _, .modK k a => by
      change (decide (k ≤ B) && exprLitsLeBPq B a) = bAnd (Nat.ble k B) (exprLitsLeBFast B a)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a]
      exact congrArg (· && exprLitsLeBPq B a)
        (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq_eq_fast B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      change (exprLitsLeBPq B a && exprLitsLeBPq B b) =
        bAnd (exprLitsLeBFast B a) (exprLitsLeBFast B b)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a, ← exprLitsLeBPq_eq_fast B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      change ((exprLitsLeBPq B c && exprLitsLeBPq B a) && exprLitsLeBPq B b) =
        bAnd (exprLitsLeBFast B c) (bAnd (exprLitsLeBFast B a) (exprLitsLeBFast B b))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B c, ← exprLitsLeBPq_eq_fast B a,
        ← exprLitsLeBPq_eq_fast B b, Bool.and_assoc]

/-- Fast `@Comp.rec` literal-bound checker for legacy `pqxdhOps` computations. -/
@[expose] noncomputable def compLitsLeBPqFast {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (smpOk : I.smp.Samp → Bool) (B : ℕ) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : Bool :=
  @Comp.rec pqSig ι T pqxdhOps I (fun _ _ _ => Bool)
    (fun e => exprLitsLeBFast B e)
    (fun _ _ fc fk => bAnd fc fk)
    (fun e _ _ fc fd => bAnd (exprLitsLeBFast B e) (bAnd fc fd))
    (fun e _ _ fn fs => bAnd (exprLitsLeBFast B e) (bAnd fn fs))
    (fun e _ _ fl fr => bAnd (exprLitsLeBFast B e) (bAnd fl fr))
    (fun s _ => smpOk s)
    (fun _ e => exprLitsLeBFast B e)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ l _ mk fp => bAnd (exprLitsLeBFast B l) (bAnd fp (exprLitsLeBFast B mk)))
    (fun _ l z _ ff => bAnd (exprLitsLeBFast B l) (bAnd (exprLitsLeBFast B z) ff))
    Γ t c

theorem compLitsLeBPq_eq_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {smpOk smpOkF : I.smp.Samp → Bool} (hS : ∀ s, smpOk s = smpOkF s) (B : ℕ) :
    ∀ {Γ t} (c : Comp pqxdhOps I Γ t), compLitsLeBPq smpOk B c = compLitsLeBPqFast I smpOkF B c
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq_eq_fast B e
  | _, _, .sample s _ => hS s
  | _, _, .bind c k => by
      change (compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B k) =
        bAnd (compLitsLeBPqFast I smpOkF B c) (compLitsLeBPqFast I smpOkF B k)
      rw [bAnd_eq, ← compLitsLeBPq_eq_fast I hS B c, ← compLitsLeBPq_eq_fast I hS B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      change ((exprLitsLeBPq B e && compLitsLeBPq smpOk B c) && compLitsLeBPq smpOk B d) =
        bAnd (exprLitsLeBFast B e) (bAnd (compLitsLeBPqFast I smpOkF B c) (compLitsLeBPqFast I smpOkF B d))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B e, ← compLitsLeBPq_eq_fast I hS B c,
        ← compLitsLeBPq_eq_fast I hS B d, Bool.and_assoc]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      change (exprLitsLeBPq B e && compLitsLeBPq smpOk B bd) =
        bAnd (exprLitsLeBFast B e) (compLitsLeBPqFast I smpOkF B bd)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B e, ← compLitsLeBPq_eq_fast I hS B bd]
  | _, _, .consumeFirstM _ l p mk => by
      change ((exprLitsLeBPq B l && compLitsLeBPq smpOk B p) && exprLitsLeBPq B mk) =
        bAnd (exprLitsLeBFast B l) (bAnd (compLitsLeBPqFast I smpOkF B p) (exprLitsLeBFast B mk))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B l, ← compLitsLeBPq_eq_fast I hS B p,
        ← exprLitsLeBPq_eq_fast B mk, Bool.and_assoc]
  | _, _, .foldM _ l z f => by
      change ((exprLitsLeBPq B l && exprLitsLeBPq B z) && compLitsLeBPq smpOk B f) =
        bAnd (exprLitsLeBFast B l) (bAnd (exprLitsLeBFast B z) (compLitsLeBPqFast I smpOkF B f))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B l, ← exprLitsLeBPq_eq_fast B z,
        ← compLitsLeBPq_eq_fast I hS B f, Bool.and_assoc]

/-! ## §3. Direct Legacy Relational Abstract Interpreter (`evalExprRPq` / `evalCompRPq`) -/

/-- Direct abstract evaluation of a legacy `pqxdhOps.Op` mapped through `pqOpEval`. -/
@[expose] def evalPqOp (o : pqxdhOps.Op) (sa : RShp (embedTy (pqxdhOps.dom o))) :
    Option (RShp (embedTy (pqxdhOps.cod o)) × WorkP) :=
  match o with
  | .inl (.lit w v) => pqOpEval (.pbytesLit w v) sa
  | .inl (.cat m n) => pqOpEval (.pbytesCat m n) sa
  | .inl (.cons b w) => pqOpEval (.pbytesCons b w) sa
  | .inl (.widen w d) => pqOpEval (.pbytesWiden w d) sa
  | .inl (.takeK w k) => pqOpEval (.pbytesTakeK w k) sa
  | .inl (.take w) => pqOpEval (.pbytesTake w) sa
  | .inl (.drop w) => pqOpEval (.pbytesDrop w) sa
  | .inl (.len w) => pqOpEval (.pbytesLen w) sa
  | .inl (.eq m n) => pqOpEval (.pbytesEq m n) sa
  | .inl .varint => pqOpEval .pbVarint sa
  | .inr (.lit k) => pqOpEval (.pu32Lit k) sa
  | .inr .ofNat => pqOpEval .pu32OfNat sa
  | .inr .toNat => pqOpEval .pu32ToNat sa
  | .inr .eq => pqOpEval .pu32Eq sa

/-- Direct relational abstract interpreter for legacy `Expr pqxdhOps` expressions. -/
@[expose] def evalExprRPq (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ →
    Expr pqxdhOps Γ t → Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a => evalExprRPq litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a => evalExprRPq (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprRPq litNat ts ε c
      let (sa, wa, ts2) ← evalExprRPq litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprRPq litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalExprRPq litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprRPq litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalExprRPq litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprRPq litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (s', wo) ← evalPqOp o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprRPq litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprRPq litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprRPq litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprRPq litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprRPq litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprRPq litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprRPq litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

theorem evalExprR_mapOpExpr (litNat : Bool) {Γ} (ts : List FuelTag) (ε : REnv Γ) :
    (o : pqxdhOps.Op) → (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    evalExprR litNat ts ε (mapOpExpr o e') =
      (do let (sa, wa, ts1) ← evalExprR litNat ts ε e'
          let (s', wo) ← evalPqOp o sa; some (s', wa.add wo, ts1))
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

theorem evalExprR_mapExpr (litNat : Bool) : ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (e : Expr pqxdhOps Γ t),
    evalExprR litNat ts ε.toREnv (mapExpr e) = evalExprRPq litNat ts ε e
  | _, _, ts, ε, .var v => by simp only [mapExpr, evalExprR, evalExprRPq, REnvP.get_toREnv]
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a | _, _, ts, ε, .tconst a =>
      evalExprR_mapExpr litNat ts ε a
  | _, _, ts, ε, .mulK _ a | _, _, ts, ε, .not a | _, _, ts, ε, .fst a | _, _, ts, ε, .snd a
  | _, _, ts, ε, .inl a | _, _, ts, ε, .inr a | _, _, ts, ε, .some a | _, _, ts, ε, .len a => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
  | _, _, ts, ε, .op o a => by
      rw [mapExpr, evalExprR_mapOpExpr, evalExprR_mapExpr litNat ts ε a]; rfl
  | _, _, ts, ε, .add a b | _, _, ts, ε, .sub a b | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b
  | _, _, ts, ε, .and a b | _, _, ts, ε, .pair a b | _, _, ts, ε, .cons a b | _, _, ts, ε, .take a b
  | _, _, ts, ε, .tget a b => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, evalExprR_mapExpr litNat _ ε b]
  | _, _, ts, ε, .letE a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p =>
          rcases p with ⟨sa, wa, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sa ε.toREnv = (REnvP.cons sa ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons sa ε) b]
  | _, _, ts, ε, .ite c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
              cases sc <;> rfl
  | _, _, ts, ε, .tset c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε n]
          cases evalExprRPq litNat ts1 ε n with
          | none => rfl
          | some q =>
              rcases q with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ae ε) s]
              cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons al ε) l]
          cases evalExprRPq litNat ts1 (.cons al ε) l with
          | none => rfl
          | some q =>
              rcases q with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ar ε) r]
              cases tg <;> rfl
  | _, _, ts, ε, .appendL _ a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some p =>
          rcases p with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε a]
          cases evalExprRPq litNat ts0 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨⟨la, sa⟩, wa, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε b]
  | _, _, ts, ε, .findB _ l p | _, _, ts, ε, .anyB _ l p | _, _, ts, ε, .mapB _ l p => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .foldrB _ l z f => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalExprR litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapExpr f) =
                      evalExprRPq litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalExprRPq litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1))]

/-- Evaluate a legacy `PSamp` sampler via atomic `RIfHooks` for an `AtomicIface`. -/
@[expose] def evalSampAtomic {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (H : RIfHooks A.toIface) : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP)
  | .bool => H.smpEval .bool ()
  | .index N => H.smpEval (.index N) ()
  | .bytes32 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← pqOpEval .bv256ToPbytes32 s0
      some (s1, w0.add w1)
  | .random64 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (sc, wc) ← pqOpEval (.pbytesCat 32 32) (a0, a1)
      some (sc, w0.add (w1.add ((wa0.add wa1).add wc)))
  | .drKey96 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (a2, wa2) ← pqOpEval .bv256ToPbytes32 s2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add wa2)))))
  | .msgKeys80 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv128) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (b2, wb2) ← pqOpEval .bv128ToBytes16 s2
      let (a2, wa2) ← pqOpEval (.bytesToPbytes 16) b2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add (wb2.add wa2))))))

theorem evalCompR_mapSamp {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (H : RIfHooks A.toIface) (litNat : Bool)
    {Γ : List AtT} (ts : List FuelTag) (ε : REnv Γ) (s : PSamp) :
    evalCompR A.toIface H litNat ts ε (mapSamp A s) =
      (do let (so, ws) ← evalSampAtomic A H s; some (so, ws, ts)) := by
  have hZero : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hAssoc : ∀ a b c : WorkP, (a.add b).add c = a.add (b.add c) :=
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ => by
      simp [WorkP.add, Nat.add_assoc]
  cases s with
  | bool =>
      dsimp only [mapSamp, evalSampAtomic, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval .bool () with
      | none => rfl
      | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | index N =>
      dsimp only [mapSamp, evalSampAtomic, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval (.index N) () with
      | none => rfl
      | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | bytes32 =>
      dsimp only [mapSamp, aop, evalSampAtomic, evalCompR, evalExprR, Expr.v0, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | random64 =>
      dsimp only [mapSamp, aop, evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa =>
              rcases pa with ⟨a0, wa0⟩
              dsimp only [Option.bind]
              cases pqOpEval (.pbytesCat 32 32) (a0, a0) with
              | none => rfl
              | some pc => rcases pc with ⟨c0, wc0⟩; dsimp only [Option.bind]; simp [hZero, hAssoc]
  | drKey96 =>
      dsimp only [mapSamp, aop, evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2,
        bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | msgKeys80 =>
      dsimp only [mapSamp, aop, evalSampAtomic, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2,
        bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases H.smpEval (.base .bv128) () with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨s2, w2⟩
              change RShp (.base .bv128) at s2
              dsimp only [Option.bind, REnv.get]
              cases pqOpEval .bv256ToPbytes32 s0 with
              | none => rfl
              | some pa =>
                  rcases pa with ⟨a0, wa0⟩
                  dsimp only [Option.bind]
                  cases pqOpEval .bv128ToBytes16 s2 with
                  | none => rfl
                  | some pb =>
                      rcases pb with ⟨b2, wb2⟩
                      dsimp only [Option.bind]
                      cases pqOpEval (.bytesToPbytes 16) b2 with
                      | none => rfl
                      | some pc => rcases pc with ⟨c2, wc2⟩; dsimp only [Option.bind]; simp [hZero]

/-- Direct relational abstract interpreter for legacy `Comp pqxdhOps` computations. -/
@[expose] def evalCompRPq {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ → Comp pqxdhOps I Γ t →
      Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprRPq litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompRPq I evalS evalQ litNat ts ε c
      let (sk, wk, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprRPq litNat ts ε b
      let (sc, wc, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompRPq I evalS evalQ litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, _, .sample s _ => do
      let (so, ws) ← evalS s
      some (so, ws, ts)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprRPq litNat ts ε e
      let (so, wq) ← evalQ g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprRPq litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprRPq litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprRPq litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

theorem evalCompR_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (H : RIfHooks A.toIface)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (litNat : Bool)
    (hS : ∀ {Γ} (ts : List FuelTag) (ε : REnvP Γ) (s : I.smp.Samp) (u : Expr pqxdhOps Γ (I.smp.sDom s)),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl (.sample s u)) =
        (do let (so, ws) ← evalS s; some (so, ws, ts)))
    (hQ : ∀ {Γ} (ts : List FuelTag) (ε : REnvP Γ) (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl (.query g e)) =
        (do let (se, we, ts1) ← evalExprRPq litNat ts ε e; let (so, wq) ← evalQ g se; some (so, we.add wq, ts1))) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps I Γ t),
      evalCompR A.toIface H litNat ts ε.toREnv (mapComp tl c) =
        evalCompRPq I evalS evalQ litNat ts ε c
  | _, _, ts, ε, .ret e => evalExprR_mapExpr litNat ts ε e
  | _, _, ts, ε, .sample s u => hS ts ε s u
  | _, _, ts, ε, .query g e => hQ ts ε g e
  | _, _, ts, ε, .bind c k => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts ε c]
      cases evalCompRPq I evalS evalQ litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sc ε.toREnv = (REnvP.cons sc ε).toREnv from rfl,
            evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε b]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 ε c]
          cases evalCompRPq I evalS evalQ litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 ε d]
              cases evalCompRPq I evalS evalQ litNat ts2 ε d with
              | none => rfl
              | some pd => rcases pd with ⟨sd, wd, ts3⟩; cases sb <;> rfl
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 ε n]
          cases evalCompRPq I evalS evalQ litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons ae ε) s]
              cases evalCompRPq I evalS evalQ litNat ts2 (.cons ae ε) s with
              | none => rfl
              | some ps => rcases ps with ⟨ss, ws, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons al ε) l]
          cases evalCompRPq I evalS evalQ litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons ar ε) r]
              cases evalCompRPq I evalS evalQ litNat ts2 (.cons ar ε) r with
              | none => rfl
              | some pr => rcases pr with ⟨sr, wr, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε e]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompR A.toIface H litNat ts1 (.cons x ε.toREnv) (mapComp tl bd) =
                  evalCompRPq I evalS evalQ litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq I evalS evalQ litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq I evalS evalQ litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte, REnvP.noI_toREnv]
                          cases ε.noI with
                          | false => rfl
                          | true =>
                              simp only [↓reduceIte]
                              rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompR A.toIface H litNat ts1 (.cons x ε.toREnv) (mapComp tl p) =
                  evalCompRPq I evalS evalQ litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  have hM : ∀ x, evalExprR litNat ts2 (.cons x ε.toREnv) (mapExpr mk) =
                      evalExprRPq litNat ts2 (.cons x ε) mk := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons x ε) mk
                  rw [hM sl]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
                        cases evalCompRPq I evalS evalQ litNat ts1 (.cons (RShp.join _ sl sm) ε) p with
                        | none => rfl
                        | some pp2 =>
                            rcases pp2 with ⟨sp2, wp2, ts4⟩
                            dsimp only [Option.bind]
                            rw [hM (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR A.toIface H litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapComp tl f) =
                      evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_mapComp tl H evalS evalQ litNat hS hQ ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

/-- Polymorphic transport of `evalCompRPq` across `liftPrimComp` for any legacy challenger oracle. -/
theorem evalCompRPq_liftPrim (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle)
    (evalS : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP))
    (evalQ : (g : (pqChalIface C).Tag) → RShp (embedTy ((pqChalIface C).dom g)) →
      Option (RShp (embedTy ((pqChalIface C).cod g)) × WorkP))
    (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t),
      evalCompRPq (pqChalIface C) evalS evalQ litNat ts ε (liftPrimComp (C := C) c) =
        evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      rw [evalCompRPq_liftPrim C evalS evalQ litNat ts ε c]
      cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim C evalS evalQ litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim C evalS evalQ litNat ts1 ε c]
          cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim C evalS evalQ litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim C evalS evalQ litNat ts1 ε n]
          cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim C evalS evalQ litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftPrim C evalS evalQ litNat ts1 (.cons al ε) l]
          cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim C evalS evalQ litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompRPq (pqChalIface C) evalS evalQ litNat ts1 (.cons x ε)
                    (liftPrimComp (C := C) bd) =
                  evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 (.cons x ε) bd :=
                fun x => evalCompRPq_liftPrim C evalS evalQ litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1
                        (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some p2 =>
                        rcases p2 with ⟨sb2, wb2, _⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true =>
                              simp only [↓reduceIte]
                              rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftPrim C evalS evalQ litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompRPq (pqChalIface C) evalS evalQ litNat ts1 (.cons x ε)
                    (liftPrimComp (C := C) p) =
                  evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 (.cons x ε) p :=
                fun x => evalCompRPq_liftPrim C evalS evalQ litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [liftPrimComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompRPq (pqChalIface C) evalS evalQ litNat ts2 (.cons sl (.cons x ε))
                        (liftPrimComp (C := C) f) =
                      evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts2 (.cons sl (.cons x ε)) f :=
                    fun x => evalCompRPq_liftPrim C evalS evalQ litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts2
                      (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) litNat ts2
                            (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨sf2, wf2, _⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

/-! ## §4. Kernel-Fast `@Expr.rec` / `@Comp.rec` Legacy Evaluator (`evalLegCompFast`) -/

/-- Kernel-fast `pqxdhOps` operator evaluator matching `evalPqOp`. -/
@[expose] noncomputable def fLegOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), _ =>
      let n := v.length
      match Nat.ble n 36 with
      | false => none
      | true =>
        match Nat.ble n 16777216 with
        | false => none
        | true =>
          let ib := fPbIo ⟨n, 0⟩
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (⟨n, 0⟩, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val n)) (Nat.mul 1377 (Nat.add 1 ib.c)),
              Nat.mul 1377 ib.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cat _ _), (a, b) =>
      let s' := fLinAdd a b
      match fLinFitsOk s' with
      | false => none
      | true =>
        let ia1 := fPbIo a; let ia2 := fPbIo b; let ib := fPbIo s'
        match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 s'.c) 66, Nat.mul 38 s'.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cons _ _), a =>
      let s' : LinB := ⟨Nat.add a.c 1, a.aM⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.widen _ _), a =>
      match fLinFitsOk a with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true => some (a, ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.takeK _ k), a =>
      let s' : LinB := ⟨k.val, 0⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.take w), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a; let ia : LinB := ⟨Nat.add 2 ia0.c, ia0.aM⟩
        match fLinFitsOk ia with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val 1)) (Nat.mul 1377 (Nat.add ia.c ia0.c)),
              Nat.mul 1377 (Nat.add ia.aM ia0.aM), 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.drop _), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a
        match fLinFitsOk ⟨Nat.add 2 ia0.c, ia0.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.len _), a =>
      let s' : NatB := ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩
      match fNatFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true => some (s', ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.eq _ _), (a, b) =>
      let ia1 := fPbIo a; let ia2 := fPbIo b
      match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
      | false => none
      | true =>
        let p := fLinPick a b
        some (BoolAbs.top, ⟨Nat.mul 139 (Nat.add (Nat.div p.c 64) 2), Nat.mul 3 p.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl .varint, _ => some (⟨193, 0⟩, ⟨26163, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr (.lit _), _ => some ((), ⟨4131, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .ofNat, _ => some ((), ⟨16, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .toNat, _ => some (⟨4294967295, 0, 0⟩, ⟨46818, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .eq, _ => some (BoolAbs.top, ⟨6885, 0, 0, 0, 0, 0, 0, 0, 0⟩)

theorem fLegOpEval_eq (o : pqxdhOps.Op) (a : LShp (pqxdhOps.dom o)) :
    (fLegOpEval o a).map (fun r => (lToR _ r.1, r.2)) = evalPqOp o (lToR _ a) := by
  have hFit1 : LinB.fitsOk ⟨1, 0⟩ = true := by rw [← fLinFitsOk_eq]; rfl
  rcases o with o | o
  · cases o with
    | lit w v =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, pqAuthExtraOpB, pqLitK, LinB.const,
          WorkP.lin, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
          _root_.ReductionDsl.AtomicPureOp.cost, bind, Option.bind, Bool.or_false]
        have h0 : fPbIo ⟨v.length, 0⟩ = ⟨(v.length + 62) / 32 + 1, 0⟩ := by
          unfold fPbIo; simp [nat_div_eq]
        have h1 : Nat.ble v.length 36 = decide (v.length ≤ 36) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]
        have h2 : Nat.ble v.length 16777216 = LinB.fitsOk ⟨v.length, 0⟩ := by
          rw [← fLinFitsOk_eq]; unfold fLinFitsOk; cases Nat.ble v.length 16777216 <;> rfl
        have h4 : (0 + 31) / 32 = 0 := rfl
        simp only [fLinFitsOk_eq, h0, h1, h2, hFit1, h4, nat_add_eq, nat_mul_eq, Bool.or_false,
          Bool.true_and]
        cases decide (v.length ≤ 36) <;> cases LinB.fitsOk ⟨v.length, 0⟩ <;>
          cases LinB.fitsOk ⟨(v.length + 62) / 32 + 1, 0⟩ <;> rfl
    | cat m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cat m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.lin, LinB.add, fLinAdd,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | cons b w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cons b w))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | widen w d =>
        refine optMap_id_apply (f := evalPqOp (.inl (.widen w d))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_div_eq, Bool.true_or, ↓reduceIte, Bool.and_self]
        exact match2_ite2 rfl rfl _
    | takeK w k =>
        refine optMap_id_apply (f := evalPqOp (.inl (.takeK w k))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, LinB.const, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | take w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.take w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add,
          Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | drop w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.drop w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add,
          Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | len w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.len w))) (a := a) ?_
        have hOp : pqAuthMFOpB (.pbytesLen w) = true := by simp [pqAuthMFOpB, pqMFOpB]
        have hOut : pqOpOut (.pbytesLen w) a = some ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩ := by
          dsimp only [pqOpOut, NatB.const]
          congr 1; congr 1
          have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
          rw [Nat.mul_comm a.aM (2 ^ 20), hpow]
          rfl
        dsimp only [fLegOpEval, evalPqOp]
        unfold pqOpEval
        rw [hOp, hOut]
        dsimp only [bind, Option.bind, ↓reduceIte, RShp.capsOk, ioCapR, baseIoCap, pqOpWork, WorkP.const]
        have hIo : fLinFitsOk (fPbIo a) = (LinB.fitsOk (fPbIo a) && LinB.fitsOk ⟨1, 0⟩) := by
          rw [fLinFitsOk_eq, hFit1, Bool.and_true]
        exact match2_ite2 (fNatFitsOk_eq _) hIo _
    | eq m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.eq m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fLinPick_eq, fPbIo, hFit1, nat_add_eq, nat_mul_eq, nat_div_eq,
          Bool.true_or, ↓reduceIte, Bool.and_true]
        exact match1_eq_ite rfl rfl
    | varint =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, pqAuthExtraOpB, LinB.const,
          WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]
        rfl
  · cases o with
    | lit _ | ofNat | eq =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, BaseShp.capsOk, pqAuthMFOpB, pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]
        rfl
    | toNat =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, pqOpOut, pqOpWork, ioCapR, baseIoCap,
          RShp.capsOk, pqAuthMFOpB, pqMFOpB, NatB.const, WorkP.const, bind, Option.bind]
        simp only [← fNatFitsOk_eq, ← fLinFitsOk_eq]
        rfl

/-- Fast `@Expr.rec` legacy expression evaluator over `LShp` and `FEnv`. -/
@[expose] noncomputable def evalLegExprFast (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (lBot t, rc.2.1, rb.2.2)
        | _ => some (lJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, lBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, lBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, lBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (fLegOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, lBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', lJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, lJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (lLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := lJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (lLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := lBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (lLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (lJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

theorem evalLegExprFast_eq_pq (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : REnvP Γ) :
    (evalLegExprFast litNat e ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalExprRPq litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fEnvGet_ofREnvP ε v)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (lBot_toR _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (lBot_toR _)
  | nat k =>
      dsimp only [evalLegExprFast, evalExprRPq, Option.map, lToR, id]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · simp only [bIf, Nat.ble_eq.mpr h, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by
            cases hb : k.ble 1024
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | some _ ih | len _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => rfl
  | inl _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | inr _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | mulK _ _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        bIf_map_eq_ite _ (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (fLegOpEval_eq o sa) _ _ fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun ⟨sb, _, _⟩ =>
          bIf_map_eq_ite _ (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _
          (by rw [fEnvOfREnvP_cons]; exact ihb _ (.cons (lToR _ sa) ε)) _ _ fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_map_eq_bind _ _ _ _ (ihx ts ε) _ _ fun ⟨sx, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihl _ ε) _ _ fun ⟨⟨ll, sl⟩, _, _⟩ => by
          have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
            dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
          dsimp only [evalLegExprFast, evalExprRPq, lToR_list]
          rw [hll]
          exact bIf_map_eq_ite _ (fNatFitsOk_eq (ll.add (NatB.const 1)))
            (by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (iha _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            cases sc <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
              cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _
          (by rw [fEnvOfREnvP_cons]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
              cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with
      | nil => rfl
      | cons _ ts0 =>
        exact optB_map_eq_bind _ _ _ _ (iha ts0 ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp)
              _ _ fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y
          exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (ihz _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _
                  (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _
                    ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1)))
                    ?_ ?_
                  · exact optB_map_eq_bind id _ _ _
                      (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [fEnvOfREnvP_cons]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε))
                      ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl)
                      (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl)
                        (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpDiffF _ sf2 (lJoinF _ sz sf1), fEnvOfREnvP ε) by
                          rw [← lJoinF_toR, ← lBumpDiffF_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpDiffF _ sf2 (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpDiffF_toR _ sf2 _).trans
                          (congrArg (RShp.bumpDiff _ _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _
                        (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpDiffF_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | tset _ _ _ ihm ihi ihv =>
      exact optB_map_eq_bind _ _ _ _ (ihm ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihi _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihv _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_tbl, lJoinF_toR, fWorkAdd_eq]; rfl

/-- Closed-form sampler evaluator for legacy `PSamp` matching `evalSampAtomic _ H` under `authAtomicSmpEval`. -/
@[expose] noncomputable def legSmpEval : (s : PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

theorem legSmpEval_eq {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (H : RIfHooks A.toIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (s : PSamp) :
    (legSmpEval s).map (fun r => (lToR s.ty r.1, r.2)) = evalSampAtomic A H s := by
  rcases H with ⟨smp, qry⟩
  dsimp only at hSmp
  subst hSmp
  cases s <;> krfl

/-- Fast `@Comp.rec` legacy computation evaluator over `LShp` and `FEnv`. -/
@[expose] noncomputable def evalLegCompFast {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP))
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec pqSig ι T pqxdhOps I
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalLegExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s _ ts _ => optB (smpEval s) fun rs => some (rs.1, rs.2, ts))
    (fun g e ts ε => optB (evalLegExprFast litNat e ts ε) fun re => optB (qryEval g re.1) fun rq =>
      some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (lLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := lJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (lLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fEnvNoI ε)
                     (let invI := lBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (lLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (lCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalLegExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (lLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := lJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalLegExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (lLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (evalLegExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (lLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := lJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (lLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := lBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (lLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

theorem evalLegCompFast_eq {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s, (smpEval s).map (fun r => (lToR _ r.1, r.2)) = evalS s)
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (hQry : ∀ g a, (qryEval g a).map (fun r => (lToR _ r.1, r.2)) = evalQ g (lToR _ a))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t)
    (ts : List FuelTag) (ε : REnvP Γ) :
    (evalLegCompFast I smpEval qryEval litNat c ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalCompRPq I evalS evalQ litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalLegExprFast_eq_pq litNat e ts ε
  | sample s _ => exact optB_map_eq_bind _ _ _ _ (hSmp s) _ _ fun _ => rfl
  | query g e =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨se, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (hQry g se) _ _ fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _
          (by rw [fEnvOfREnvP_cons]; exact ihk _ (.cons (lToR _ sc) ε)) _ _ fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat b ts ε) _ _ fun ⟨sb, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihc _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihd _ ε) _ _ fun _ => by
            cases sb <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
              cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _
          (by rw [fEnvOfREnvP_cons]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
              cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) :=
          fun x => fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts0 ε) _ _ fun ⟨se, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihb ts1 (.cons (lToR _ se) ε)) _ _ fun ⟨sb1, wb1, _⟩ => by
            refine bIf_map_eq_ite _ (lLeF_toR _ sb1 se) ?_ ?_
            · exact optB_map_eq_bind id _ _ _
                (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb1) _ _ fun _ => rfl
            · refine optB_map_eq_bind _ _ _ _
                (by rw [h1, lJoinF_toR]; exact ihb ts1 (.cons (RShp.join _ (lToR _ se) (lToR _ sb1)) ε)) _ _
                fun ⟨sb2, wb2, _⟩ => by
                  refine bIf_map_eq_ite _ (by rw [← lJoinF_toR]; exact lLeF_toR _ sb2 (lJoinF _ se sb1)) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _
                      (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (fEnvNoI_ofREnvP ε) ?_ rfl
                    refine optB_map_eq_bind _ _ _ _
                      (by
                        rw [h1, lBumpI_toR, lJoinF_toR]
                        exact ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ se) (lToR _ sb1))) ε)) _ _
                      fun ⟨sb3, wb3, _⟩ => by
                        refine bIf_map_eq_ite _
                          (by rw [← lJoinF_toR, ← lBumpI_toR]; exact lLeStepF_toR _ sb3 (lBumpI 2 _ (lJoinF _ se sb1)))
                          ?_ rfl
                        exact optB_map_eq_bind id _ _ _
                          (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb3) _ _
                          fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _
            (by rw [fEnvOfREnvP_cons]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _
              (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) :=
          fun x => fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihp ts1 (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, ts2⟩ =>
            optB_map_eq_bind _ _ _ _
              (by rw [h1]; exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (lToR _ sl) ε)) _ _
              fun ⟨sm, wm, _⟩ => by
                refine bIf_map_eq_ite _ (lLeF_toR _ sm sl) ?_ ?_
                · exact optB_map_eq_bind id _ _ _
                    (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp.add wm)) _ _ fun _ => rfl
                · refine optB_map_eq_bind _ _ _ _
                    (by rw [h1, lJoinF_toR]; exact ihp ts1 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                    fun ⟨_, wp2, _⟩ =>
                      optB_map_eq_bind _ _ _ _
                        (by
                          rw [h1, lJoinF_toR]
                          exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                        fun ⟨sm2, wm2, _⟩ => by
                          refine bIf_map_eq_ite _
                            ((lLeF_toR _ sm2 (lJoinF _ sl sm)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sl sm)))
                            ?_ rfl
                          exact optB_map_eq_bind id _ _ _
                            (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp2.add wm2)) _ _
                            fun _ => by simp only [Option.map, lToR_prod, lToR_bool, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | foldM _ l z _ ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y
          exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat z _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _
                  (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _
                    ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1)))
                    ?_ ?_
                  · exact optB_map_eq_bind id _ _ _
                      (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [fEnvOfREnvP_cons]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε))
                      ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl)
                      (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl)
                        (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpI 2 _ (lJoinF _ sz sf1), fEnvOfREnvP ε) by
                          rw [← lJoinF_toR, ← lBumpI_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpI 2 _ (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpI_toR 2 _ _).trans
                          (congrArg (RShp.bumpI 2 _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _
                        (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl

theorem evalLegCompFast_congr_qry {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP))
    {q1 q2 : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    (hq : ∀ g a, q1 g a = q2 g a) (litNat : Bool) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalLegCompFast I smpEval q1 litNat c ts ε = evalLegCompFast I smpEval q2 litNat c ts ε := by
  have h1 : q1 = q2 := funext fun g => funext fun a => hq g a
  subst h1
  rfl

/-- Polymorphic `liftPrimComp` transport for `evalLegCompFast`. -/
theorem evalLegCompFast_liftPrimComp (C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle)
    (smpEval : (s : PSamp) → Option (LShp s.ty × WorkP))
    (qryEval : (g : (pqChalIface C).Tag) → LShp ((pqChalIface C).dom g) →
      Option (LShp ((pqChalIface C).cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ts : List FuelTag) (ε : FEnv Γ) :
    evalLegCompFast (pqChalIface C) smpEval qryEval litNat (liftPrimComp (C := C) c) ts ε =
      evalLegCompFast pqPrimIface smpEval (fun g a => qryEval (.inl g) a) litNat c ts ε := by
  let evalS : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP) :=
    fun s => (smpEval s).map (fun r => (lToR s.ty r.1, r.2))
  let evalQ : (g : (pqChalIface C).Tag) → RShp (embedTy ((pqChalIface C).dom g)) →
      Option (RShp (embedTy ((pqChalIface C).cod g)) × WorkP) :=
    fun g sa => (qryEval g (lOfR _ sa)).map (fun r => (lToR _ r.1, r.2))
  have hQ : ∀ (g : (pqChalIface C).Tag) (a : LShp ((pqChalIface C).dom g)),
      (qryEval g a).map (fun r => (lToR _ r.1, r.2)) = evalQ g (lToR _ a) := fun g a => by
    simp only [evalQ, lOfR_toR]
  have hL :
      (evalLegCompFast (pqChalIface C) smpEval qryEval litNat (liftPrimComp (C := C) c) ts ε).map
        (fun r => (lToR t r.1, r.2)) =
      (evalLegCompFast pqPrimIface smpEval (fun g a => qryEval (.inl g) a) litNat c ts ε).map
        (fun r => (lToR t r.1, r.2)) := by
    rw [← fEnvOfREnvP_toREnvP ε]
    rw [evalLegCompFast_eq (pqChalIface C) evalS evalQ smpEval (fun _ => rfl) qryEval hQ
        litNat (liftPrimComp (C := C) c) ts (fEnvToREnvP ε),
      evalLegCompFast_eq pqPrimIface evalS (fun g sa => evalQ (.inl g) sa) smpEval (fun _ => rfl)
        (fun g a => qryEval (.inl g) a) (fun g a => hQ (.inl g) a) litNat c ts (fEnvToREnvP ε)]
    exact evalCompRPq_liftPrim C evalS evalQ litNat ts (fEnvToREnvP ε) c
  have hInv : ∀ x : Option (LShp t × WorkP × List FuelTag),
      (x.map (fun r => (lToR t r.1, r.2))).map (fun r => (lOfR t r.1, r.2)) = x := by
    rintro (_ | ⟨s, w, ts'⟩)
    · rfl
    · simp only [Option.map, lOfR_toR]
  rw [← hInv (evalLegCompFast (pqChalIface C) smpEval qryEval litNat (liftPrimComp (C := C) c) ts ε),
    hL, hInv]

/-! ## §5. Shared Interface Bridges (`pqAuthPrimIface`, `pqPrfMkIface`, `pqPrfHmacIface`) -/

/-- Restrict challenger-oracle hooks to `pqAuthPrimIface` across `embedPrim`. -/
@[expose] def chalToPrimHooks (C : ChallengerOracle) (H : RIfHooks (pqAuthChalIface C)) :
    RIfHooks pqAuthPrimIface where
  qryEval t sa := H.qryEval (.inl t) sa
  smpEval s a := H.smpEval s a

theorem evalCompR_embedPrim (C : ChallengerOracle) (H : RIfHooks (pqAuthChalIface C)) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnv Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      evalCompR (pqAuthChalIface C) H litNat ts ε (embedPrim C c) =
        evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      rw [evalCompR_embedPrim C H litNat ts ε c]
      cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim C H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim C H litNat ts1 ε c]
          cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim C H litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim C H litNat ts1 ε n]
          cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim C H litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases evalExprR litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompR_embedPrim C H litNat ts1 (.cons al ε) l]
          cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim C H litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x, evalCompR (pqAuthChalIface C) H litNat ts1 (.cons x ε) (embedPrim C bd) =
                  evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_embedPrim C H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1
                        (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true =>
                              simp only [↓reduceIte]
                              rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalCompR_embedPrim C H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x, evalCompR (pqAuthChalIface C) H litNat ts1 (.cons x ε) (embedPrim C p) =
                  evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_embedPrim C H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  cases evalExprR litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [embedPrim, evalCompR, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprR litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              cases evalExprR litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR (pqAuthChalIface C) H litNat ts2 (.cons sl (.cons x ε)) (embedPrim C f) =
                      evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_embedPrim C H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompR pqAuthPrimIface (chalToPrimHooks C H) litNat ts2
                            (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnv.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

/-- Evaluate a legacy `pqPrimIface` query via atomic `RIfHooks pqAuthPrimIface`. -/
@[expose] def evalQryPrim (H : RIfHooks pqAuthPrimIface) :
    (g : pqPrimIface.Tag) → RShp (embedTy (pqPrimIface.dom g)) →
      Option (RShp (embedTy (pqPrimIface.cod g)) × WorkP)
  | .x25519, sa => H.qryEval (.inl .x25519) sa
  | .x25519Base, sa => H.qryEval (.inl .x25519Base) sa
  | .isCanonical, sa => H.qryEval (.inl .isCanonical) sa
  | .pow8, sa => H.qryEval (.inl .pow8) sa
  | .sigPkGen, sa => H.qryEval (.inl .sigPkGen) sa
  | .sigSign m, sa => H.qryEval (.inl (.sigSign m)) sa
  | .sigVerify m, sa => H.qryEval (.inl (.sigVerify m)) sa
  | .kemKeyGen, sa => H.qryEval (.inl .kemKeyGen) sa
  | .kemEncaps, sa => H.qryEval (.inl .kemEncaps) sa
  | .kemDecaps, sa => H.qryEval (.inl .kemDecaps) sa
  | .hkdfDerive96 w, sa => H.qryEval (.inl (.hkdfDerive96 w)) sa
  | .rootCreateChain, sa => H.qryEval (.inr .rootCreateChain) sa
  | .chainKdfSeed, sa => H.qryEval (.inr .chainKdfSeed) sa
  | .chainKdfNext, sa => H.qryEval (.inr .chainKdfNext) sa
  | .spqrInitSend p c, sa => H.qryEval (.inr (.spqrInitSend p c)) sa
  | .spqrInitRecv p c, sa => H.qryEval (.inr (.spqrInitRecv p c)) sa
  | .deriveMsgKeys s, sa => H.qryEval (.inr (.deriveMsgKeys s)) sa
  | .aeadEnc a m c, sa => H.qryEval (.inr (.aeadEnc a m c)) sa
  | .aeadDec a c m, sa => H.qryEval (.inr (.aeadDec a c m)) sa

/-- Evaluate a legacy `pqPrfMkIface` query via atomic `RIfHooks pqPrfMkIface`. -/
@[expose] def evalQryMk (H : RIfHooks pqPrfMkIface) :
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) →
      RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g)) →
      Option (RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.cod g)) × WorkP)
  | .inl t, sa => evalQryPrim (chalToPrimHooks msgKeyPrfOracle H) t sa
  | .inr s, sa => H.qryEval (.inr s) sa

/-- Evaluate a legacy `pqPrfHmacIface` query via atomic `RIfHooks pqPrfHmacIface`. -/
@[expose] def evalQryHm (H : RIfHooks pqPrfHmacIface) :
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag) →
      RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g)) →
      Option (RShp (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.cod g)) × WorkP)
  | .inl t, sa => evalQryPrim (chalToPrimHooks hmacPrfOracle H) t sa
  | .inr s, sa => H.qryEval (.inr s) sa

theorem compLoopCaps_mapPrim {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlAuthPrim (fun s _ => by cases s <;> rfl)
    (fun g e => by cases g <;> exact exprLoopCaps_mapExpr e) c

theorem compLoopCaps_mapMk {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    compLoopCaps pqPrfMkIface (mapComp tlPrfMk c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlPrfMk (fun s _ => by cases s <;> rfl)
    (fun g e => by cases g with
      | inl t => cases t <;> exact exprLoopCaps_mapExpr e
      | inr _ => exact exprLoopCaps_mapExpr e) c

theorem compLoopCaps_mapHm {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) :
    compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlPrfHmac (fun s _ => by cases s <;> rfl)
    (fun g e => by cases g with
      | inl t => cases t <;> exact exprLoopCaps_mapExpr e
      | inr _ => exact exprLoopCaps_mapExpr e) c

theorem compLitsLeBI_mapPrim (B : ℕ) {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlAuthPrim rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by cases g <;> exact exprLitsLeB_mapExpr B e) c

theorem compLitsLeBI_mapMk (B : ℕ) {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (mapComp tlPrfMk c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlPrfMk rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by cases g with
      | inl t => cases t <;> exact exprLitsLeB_mapExpr B e
      | inr _ => exact exprLitsLeB_mapExpr B e) c

theorem compLitsLeBI_mapHm (B : ℕ) {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) :
    compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlPrfHmac rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by cases g with
      | inl t => cases t <;> exact exprLitsLeB_mapExpr B e
      | inr _ => exact exprLitsLeB_mapExpr B e) c

theorem evalCompR_mapPrim (H : RIfHooks pqAuthPrimIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t) :
    evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim c) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim H) (evalQryPrim H) litNat ts ε c :=
  evalCompR_mapComp tlAuthPrim H (evalSampAtomic aiAuthPrim H) (evalQryPrim H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiAuthPrim H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1)) := by
        cases g <;> rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

theorem evalCompR_mapMkPrim (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t) :
    evalCompR pqPrfMkIface H litNat ts ε.toREnv (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c)) =
      evalCompRPq pqPrimIface (evalSampAtomic aiAuthPrim (chalToPrimHooks msgKeyPrfOracle H))
        (evalQryPrim (chalToPrimHooks msgKeyPrfOracle H)) litNat ts ε c :=
  (evalCompR_embedPrim msgKeyPrfOracle H litNat ts ε.toREnv (mapComp tlAuthPrim c)).trans
    (evalCompR_mapPrim (chalToPrimHooks msgKeyPrfOracle H) litNat ts ε c)

theorem evalCompR_mapMk (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    evalCompR pqPrfMkIface H litNat ts ε.toREnv (mapComp tlPrfMk c) =
      evalCompRPq _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
        (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat ts ε c :=
  evalCompR_mapComp tlPrfMk H (evalSampAtomic aiPrfMk H) (evalQryMk H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiPrfMk H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR pqPrfMkIface H litNat ts ε.toREnv (mapComp tlPrfMk (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryMk H g se; some (so, we.add wq, ts1)) := by
        cases g with
        | inl t => cases t <;> rfl
        | inr _ => rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryMk H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

theorem evalCompR_mapHm (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) :
    evalCompR pqPrfHmacIface H litNat ts ε.toREnv (mapComp tlPrfHmac c) =
      evalCompRPq _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
        (evalSampAtomic aiPrfHmac H) (evalQryHm H) litNat ts ε c :=
  evalCompR_mapComp tlPrfHmac H (evalSampAtomic aiPrfHmac H) (evalQryHm H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiPrfHmac H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR pqPrfHmacIface H litNat ts ε.toREnv (mapComp tlPrfHmac (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryHm H g se; some (so, we.add wq, ts1)) := by
        cases g with
        | inl t => cases t <;> rfl
        | inr _ => rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryHm H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

/-- Fast `Nat.ble` canonical-width range check for legacy `PTag` primitive queries. -/
@[expose] def legPrimInRangeFast (W : CanonWidths) : PTag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen | .kemKeyGen | .kemEncaps | .kemDecaps
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .sigSign m | .sigVerify m => Nat.ble m.val W.sig.val
  | .hkdfDerive96 m => Nat.ble m.val W.hkdf.val
  | .spqrInitSend p c => bAnd (Nat.ble W.spqrP.val p.val) (Nat.ble W.spqrC.val c.val)
  | .spqrInitRecv p c => bAnd (Nat.ble W.spqrP.val p.val) (Nat.ble c.val W.spqrRecvC.val)
  | .deriveMsgKeys s => Nat.ble s.val W.dmk.val
  | .aeadEnc a m c =>
      bAnd (Nat.ble a.val W.encA.val) (bAnd (Nat.ble m.val W.encM.val) (Nat.ble W.encC.val c.val))
  | .aeadDec a c m =>
      bAnd (Nat.ble a.val W.decA.val) (bAnd (Nat.ble c.val W.decC.val) (Nat.ble W.decM.val m.val))

/-- Fast canonical-width range check for legacy `pqPrfMkIface` queries. -/
@[expose] noncomputable def legMkInRangeFast (W : CanonWidths) :
    _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → Bool
  | .inl t => legPrimInRangeFast W t
  | .inr _ => true

theorem compQPred_mapPrim_inRange (W : CanonWidths) {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compQPred (authPTagInRangeB W) (mapComp tlAuthPrim c) =
      compQPredFast pqPrimIface (legPrimInRangeFast W) c :=
  compQPred_mapComp_fast tlAuthPrim (authPTagInRangeB W) (legPrimInRangeFast W)
    (fun s _ => compQPred_mapSamp' aiAuthPrim _ s)
    (fun g _ => by
      cases g with
      | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps
      | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
      | sigSign _ | sigVerify _ | hkdfDerive96 _ | deriveMsgKeys _ =>
          exact Bool.eq_iff_iff.mpr (by simp only [tlAuthPrim, compQPred, authPTagInRangeB,
            legPrimInRangeFast, mapAuthPrimQuery, Nat.ble_eq, decide_eq_true_eq])
      | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          exact Bool.eq_iff_iff.mpr (by simp only [tlAuthPrim, compQPred, authPTagInRangeB,
            legPrimInRangeFast, mapAuthPrimQuery, bAnd_eq, Bool.and_eq_true, Nat.ble_eq,
            decide_eq_true_eq])) c

theorem compQPred_mapMk_inRange (W : CanonWidths) {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    compQPred (prfMkTagInRangeB W) (mapComp tlPrfMk c) =
      compQPredFast _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (legMkInRangeFast W) c :=
  compQPred_mapComp_fast tlPrfMk (prfMkTagInRangeB W) (legMkInRangeFast W)
    (fun s _ => compQPred_mapSamp' aiPrfMk _ s)
    (fun g _ => by
      rcases g with t | s
      · cases t with
        | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps
        | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
        | sigSign _ | sigVerify _ | hkdfDerive96 _ | deriveMsgKeys _ =>
            exact Bool.eq_iff_iff.mpr (by simp only [tlPrfMk, compQPred, prfMkTagInRangeB,
              authPTagInRangeB, legMkInRangeFast, legPrimInRangeFast, mapAuthPrimQuery,
              Nat.ble_eq, decide_eq_true_eq])
        | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            exact Bool.eq_iff_iff.mpr (by simp only [tlPrfMk, compQPred, prfMkTagInRangeB,
              authPTagInRangeB, legMkInRangeFast, legPrimInRangeFast, mapAuthPrimQuery,
              bAnd_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq])
      · rfl) c

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
