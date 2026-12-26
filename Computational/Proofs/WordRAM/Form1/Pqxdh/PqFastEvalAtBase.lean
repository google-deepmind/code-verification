/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase

/-!
# Shared Kernel-Fast Atomic `pqAtomicOps` Evaluator & Static Passes (`PqFastEvalAtBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the single polymorphic kernel-fast atomic evaluator and static checkers replacing the
per-interface copies (`evalMkCompAtFast`, `evalPrimCompAtFast`, `evalSdCompFast`,
`compLitsLeBMkFast`, `compLitsLeBPrimFast`, `compLitsLeBSdFast`) across the PQXDH `WordRAM/Form1`
certification modules:

1. Atomic loop-cap and literal-bound passes (`compLoopCapsAtAcc`, and `compLitsLeBAtFast` for any
   atomic interface with `hSmp : I.smp = atomicBaseSamplers 0 Empty`) plus `compRename` invariance
   lemmas;
2. Fast `@Expr.rec` atomic expression evaluator (`evalAtExprFast` + `evalAtExprFast_eq`);
3. Fully polymorphic `@Comp.rec` atomic computation evaluator (`evalAtCompFast` + `evalAtCompFast_eq`)
   parameterized by any atomic interface `I : Iface pqAtomicSig T`;
4. Generic atomic certificate transfer drivers (`checkWp1_at_of_fast`, `checkWp2_at_of_fast`,
   `checkShort_at_of_fast`, `checkHon1_at_of_fast`, `checkHon2_at_of_fast`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase

open OracleSpec
open _root_.ReductionDsl
  (Comp Expr Iface Var atomicBaseSamplers pqAtomicOps pqAtomicSig)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename liftRen)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (checkHon1 checkHon2 checkShort checkWp1 checkWp2 compLitsLeBI exprLitsLeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
  (RIfHooks compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
  (FuelTag NatB REnv RShp WorkP pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
  (AtT FAtEnv aBot aBot_eq aBumpDiffF aBumpDiffF_eq aBumpI aBumpI_eq aCollapseI aCollapseI_eq
   aJoinF aJoinF_eq aLeF aLeF_eq aLeStepF aLeStepF_eq bAnd bAnd_eq bIf bIf_eq_ite
   checkHon1A checkHon1_eq_A checkHon2A checkHon2_eq_A checkShortA checkShort_eq_A
   checkWp1A checkWp1_eq_A checkWp2A checkWp2_eq_A fAtEnvGet fAtEnvGet_ofREnv fAtEnvNoI
   fAtEnvNoI_ofREnv fAtEnvOfREnv fNatAdd fNatFitsOk fNatFitsOk_eq fNatSmul fWorkAdd fWorkAdd_eq
   fWorkJoin fWorkJoin_eq fWorkMulTag fWorkMulTag_eq nat_add_eq optB optB_eq_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
  (exprLitsLeBFast exprLoopCapsAcc)

/-! ## §1. Atomic Fast Loop Caps, Literal Bounds, & `compRename` Invariance -/

theorem exprLoopCaps_eq_acc : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (acc : List ℕ),
    exprLoopCaps e ++ acc = exprLoopCapsAcc e acc
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc | _, _, .not a, acc
  | _, _, .fst a, acc | _, _, .snd a, acc | _, _, .inl a, acc | _, _, .inr a, acc
  | _, _, .some a, acc | _, _, .op _ a, acc | _, _, .len a, acc | _, _, .tconst a, acc =>
      exprLoopCaps_eq_acc a acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc | _, _, .eqN a b, acc
  | _, _, .and a b, acc | _, _, .pair a b, acc | _, _, .letE a b, acc | _, _, .cons a b, acc
  | _, _, .take a b, acc | _, _, .tget a b, acc => by
      change exprLoopCaps a ++ exprLoopCaps b ++ acc = exprLoopCapsAcc a (exprLoopCapsAcc b acc)
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, List.append_assoc]
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc | _, _, .caseSum c a b, acc
  | _, _, .tset c a b, acc => by
      change exprLoopCaps c ++ exprLoopCaps a ++ exprLoopCaps b ++ acc =
        exprLoopCapsAcc c (exprLoopCapsAcc a (exprLoopCapsAcc b acc))
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, ← exprLoopCaps_eq_acc c,
        List.append_assoc, List.append_assoc]
  | _, _, .appendL K a b, acc | _, _, .findB K a b, acc | _, _, .anyB K a b, acc
  | _, _, .mapB K a b, acc => by
      change K :: (exprLoopCaps a ++ exprLoopCaps b) ++ acc =
        K :: exprLoopCapsAcc a (exprLoopCapsAcc b acc)
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, List.cons_append, List.append_assoc]
  | _, _, .foldrB K l z f, acc => by
      change K :: (exprLoopCaps l ++ exprLoopCaps z ++ exprLoopCaps f) ++ acc =
        K :: exprLoopCapsAcc l (exprLoopCapsAcc z (exprLoopCapsAcc f acc))
      rw [← exprLoopCaps_eq_acc f acc, ← exprLoopCaps_eq_acc z, ← exprLoopCaps_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

/-- Accumulator-passing `@Comp.rec` loop-cap collector for atomic `pqAtomicOps` computations. -/
@[expose] noncomputable def compLoopCapsAtAcc {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t) :
    List ℕ → List ℕ :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => List ℕ → List ℕ)
    (fun e acc => exprLoopCapsAcc e acc)
    (fun _ _ fc fk acc => fc (fk acc))
    (fun e _ _ fc fd acc => exprLoopCapsAcc e (fc (fd acc)))
    (fun e _ _ fn fs acc => exprLoopCapsAcc e (fn (fs acc)))
    (fun e _ _ fl fr acc => exprLoopCapsAcc e (fl (fr acc)))
    (fun _ e acc => exprLoopCapsAcc e acc)
    (fun _ e acc => exprLoopCapsAcc e acc)
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAcc e (fb acc))
    (fun K l _ mk fp acc => K :: exprLoopCapsAcc l (fp (exprLoopCapsAcc mk acc)))
    (fun K l z _ ff acc => K :: exprLoopCapsAcc l (exprLoopCapsAcc z (ff acc)))
    Γ t c

theorem compLoopCaps_eq_acc_aux {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (acc : List ℕ),
      compLoopCaps I c ++ acc = compLoopCapsAtAcc I c acc
  | _, _, .ret e, acc | _, _, .sample _ e, acc | _, _, .query _ e, acc => exprLoopCaps_eq_acc e acc
  | _, _, .bind c k, acc => by
      change compLoopCaps I c ++ compLoopCaps I k ++ acc =
        compLoopCapsAtAcc I c (compLoopCapsAtAcc I k acc)
      rw [← compLoopCaps_eq_acc_aux I k acc, ← compLoopCaps_eq_acc_aux I c, List.append_assoc]
  | _, _, .ite e c d, acc | _, _, .caseOpt e c d, acc | _, _, .caseSum e c d, acc => by
      change exprLoopCaps e ++ compLoopCaps I c ++ compLoopCaps I d ++ acc =
        exprLoopCapsAcc e (compLoopCapsAtAcc I c (compLoopCapsAtAcc I d acc))
      rw [← compLoopCaps_eq_acc_aux I d acc, ← compLoopCaps_eq_acc_aux I c,
        ← exprLoopCaps_eq_acc e, List.append_assoc, List.append_assoc]
  | _, _, .iter K e bd, acc | _, _, .findM K e bd, acc | _, _, .anyM K e bd, acc
  | _, _, .mapM K e bd, acc => by
      change K :: (exprLoopCaps e ++ compLoopCaps I bd) ++ acc =
        K :: exprLoopCapsAcc e (compLoopCapsAtAcc I bd acc)
      rw [← compLoopCaps_eq_acc_aux I bd acc, ← exprLoopCaps_eq_acc e, List.cons_append,
        List.append_assoc]
  | _, _, .consumeFirstM K l p mk, acc => by
      change K :: (exprLoopCaps l ++ compLoopCaps I p ++ exprLoopCaps mk) ++ acc =
        K :: exprLoopCapsAcc l (compLoopCapsAtAcc I p (exprLoopCapsAcc mk acc))
      rw [← exprLoopCaps_eq_acc mk acc, ← compLoopCaps_eq_acc_aux I p,
        ← exprLoopCaps_eq_acc l, List.cons_append, List.append_assoc, List.append_assoc]
  | _, _, .foldM K l z f, acc => by
      change K :: (exprLoopCaps l ++ exprLoopCaps z ++ compLoopCaps I f) ++ acc =
        K :: exprLoopCapsAcc l (exprLoopCapsAcc z (compLoopCapsAtAcc I f acc))
      rw [← compLoopCaps_eq_acc_aux I f acc, ← exprLoopCaps_eq_acc z,
        ← exprLoopCaps_eq_acc l, List.cons_append, List.append_assoc, List.append_assoc]

theorem compLoopCaps_eq_acc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ t} (c : Comp pqAtomicOps I Γ t) : compLoopCaps I c = compLoopCapsAtAcc I c [] :=
  (List.append_nil _).symm.trans (compLoopCaps_eq_acc_aux I c [])

theorem exprLoopCapsAcc_rename {Γ Δ : List AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : AtT} (e : Expr pqAtomicOps Γ t) (acc : List ℕ) :
    exprLoopCapsAcc (exprRename ξ e) acc = exprLoopCapsAcc e acc := by
  induction e generalizing Δ acc with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih ξ acc
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
      change exprLoopCapsAcc _ (exprLoopCapsAcc _ acc) = exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)
      rw [ihb ξ acc, iha ξ _]
  | letE _ _ iha ihb =>
      change exprLoopCapsAcc _ (exprLoopCapsAcc _ acc) = exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)
      rw [ihb (liftRen ξ) acc, iha ξ _]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      change exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)) =
        exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc))
      rw [ihb ξ acc, iha ξ _, ihc ξ _]
  | caseOpt _ _ _ ihe ihn ihs =>
      change exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)) =
        exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc))
      rw [ihs (liftRen ξ) acc, ihn ξ _, ihe ξ _]
  | caseSum _ _ _ ihe ihl ihr =>
      change exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)) =
        exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc))
      rw [ihr (liftRen ξ) acc, ihl (liftRen ξ) _, ihe ξ _]
  | appendL _ _ _ iha ihb =>
      change _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ acc) =
        _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)
      rw [ihb ξ acc, iha ξ _]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      change _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ acc) =
        _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)
      rw [ihp (liftRen ξ) acc, ihl ξ _]
  | foldrB _ _ _ _ ihl ihz ihf =>
      change _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc)) =
        _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ (exprLoopCapsAcc _ acc))
      rw [ihf (liftRen (liftRen ξ)) acc, ihz ξ _, ihl ξ _]

theorem compLoopCapsAtAcc_rename {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ Δ : List AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : AtT} (c : Comp pqAtomicOps I Γ t) (acc : List ℕ) :
    compLoopCapsAtAcc I (compRename ξ c) acc = compLoopCapsAtAcc I c acc := by
  induction c generalizing Δ acc with
  | ret e | sample _ e | query _ e => exact exprLoopCapsAcc_rename ξ e acc
  | bind _ _ ihc ihk =>
      change compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc) =
        compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc)
      rw [ihk (liftRen ξ) acc, ihc ξ _]
  | ite e _ _ ihc ihd =>
      change exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc)) =
        exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc))
      rw [ihd ξ acc, ihc ξ _, exprLoopCapsAcc_rename ξ e _]
  | caseOpt e _ _ ihn ihs =>
      change exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc)) =
        exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc))
      rw [ihs (liftRen ξ) acc, ihn ξ _, exprLoopCapsAcc_rename ξ e _]
  | caseSum e _ _ ihl ihr =>
      change exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc)) =
        exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (compLoopCapsAtAcc I _ acc))
      rw [ihr (liftRen ξ) acc, ihl (liftRen ξ) _, exprLoopCapsAcc_rename ξ e _]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      change _ :: exprLoopCapsAcc _ (compLoopCapsAtAcc I _ acc) =
        _ :: exprLoopCapsAcc _ (compLoopCapsAtAcc I _ acc)
      rw [ihb (liftRen ξ) acc, exprLoopCapsAcc_rename ξ e _]
  | consumeFirstM _ l _ mk ihp =>
      change _ :: exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (exprLoopCapsAcc _ acc)) =
        _ :: exprLoopCapsAcc _ (compLoopCapsAtAcc I _ (exprLoopCapsAcc _ acc))
      rw [exprLoopCapsAcc_rename (liftRen ξ) mk acc, ihp (liftRen ξ) _, exprLoopCapsAcc_rename ξ l _]
  | foldM _ l z _ ihf =>
      change _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ (compLoopCapsAtAcc I _ acc)) =
        _ :: exprLoopCapsAcc _ (exprLoopCapsAcc _ (compLoopCapsAtAcc I _ acc))
      rw [ihf (liftRen (liftRen ξ)) acc, exprLoopCapsAcc_rename ξ z _, exprLoopCapsAcc_rename ξ l _]

theorem exprLitsLeB_eq_fast (B : ℕ) : ∀ {Γ t} (e : Expr pqAtomicOps Γ t),
    exprLitsLeB B e = exprLitsLeBFast B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => rfl
  | _, _, .nat n =>
      Bool.eq_iff_iff.mpr (by simp only [exprLitsLeB, exprLitsLeBFast, Nat.ble_eq, decide_eq_true_eq])
  | _, _, .mulK k a => by
      change (decide (k ≤ 1024) && exprLitsLeB B a) = bAnd (Nat.ble k 1024) (exprLitsLeBFast B a)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a]
      exact congrArg (· && exprLitsLeB B a)
        (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .divK k a | _, _, .modK k a => by
      change (decide (k ≤ B) && exprLitsLeB B a) = bAnd (Nat.ble k B) (exprLitsLeBFast B a)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a]
      exact congrArg (· && exprLitsLeB B a)
        (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeB_eq_fast B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      change (exprLitsLeB B a && exprLitsLeB B b) = bAnd (exprLitsLeBFast B a) (exprLitsLeBFast B b)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a, ← exprLitsLeB_eq_fast B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      change ((exprLitsLeB B c && exprLitsLeB B a) && exprLitsLeB B b) =
        bAnd (exprLitsLeBFast B c) (bAnd (exprLitsLeBFast B a) (exprLitsLeBFast B b))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B c, ← exprLitsLeB_eq_fast B a,
        ← exprLitsLeB_eq_fast B b, Bool.and_assoc]

/-- Fast atomic base-sampler literal bound check. -/
@[expose] def atSmpLitsLeB (B : ℕ) : (atomicBaseSamplers 0 Empty).Samp → Bool
  | .index n => Nat.ble n B
  | _ => true

/-- Polymorphic `@Comp.rec` literal-bound checker for any atomic interface with `atomicBaseSamplers 0 Empty`. -/
@[expose] noncomputable def compLitsLeBAtFast {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T) (hSmp : I.smp = atomicBaseSamplers 0 Empty) (B : ℕ)
    {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t) : Bool :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Bool)
    (fun e => exprLitsLeBFast B e)
    (fun _ _ fc fk => bAnd fc fk)
    (fun e _ _ fc fd => bAnd (exprLitsLeBFast B e) (bAnd fc fd))
    (fun e _ _ fn fs => bAnd (exprLitsLeBFast B e) (bAnd fn fs))
    (fun e _ _ fl fr => bAnd (exprLitsLeBFast B e) (bAnd fl fr))
    (fun s e => bAnd (atSmpLitsLeB B (hSmp ▸ s)) (exprLitsLeBFast B e))
    (fun _ e => exprLitsLeBFast B e)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBFast B e) fb)
    (fun _ l _ mk fp => bAnd (exprLitsLeBFast B l) (bAnd fp (exprLitsLeBFast B mk)))
    (fun _ l z _ ff => bAnd (exprLitsLeBFast B l) (bAnd (exprLitsLeBFast B z) ff))
    Γ t c

theorem compLitsLeBI_eq_fast {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T) (hSmp : I.smp = atomicBaseSamplers 0 Empty) (B : ℕ) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compLitsLeBI I hSmp B c = compLitsLeBAtFast I hSmp B c
  | _, _, .ret e | _, _, .query _ e => exprLitsLeB_eq_fast B e
  | _, _, .sample s e => by
      dsimp only [compLitsLeBI, compLitsLeBAtFast]
      cases hs : hSmp ▸ s with
      | index n =>
          change (decide (n ≤ B) && exprLitsLeB B e) = bAnd (Nat.ble n B) (exprLitsLeBFast B e)
          rw [bAnd_eq, ← exprLitsLeB_eq_fast B e]
          exact congrArg (· && exprLitsLeB B e)
            (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
      | _ =>
          change exprLitsLeB B e = exprLitsLeBFast B e
          exact exprLitsLeB_eq_fast B e
  | _, _, .bind c k => by
      change (compLitsLeBI I hSmp B c && compLitsLeBI I hSmp B k) =
        bAnd (compLitsLeBAtFast I hSmp B c) (compLitsLeBAtFast I hSmp B k)
      rw [bAnd_eq, ← compLitsLeBI_eq_fast I hSmp B c, ← compLitsLeBI_eq_fast I hSmp B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      change ((exprLitsLeB B e && compLitsLeBI I hSmp B c) && compLitsLeBI I hSmp B d) =
        bAnd (exprLitsLeBFast B e) (bAnd (compLitsLeBAtFast I hSmp B c) (compLitsLeBAtFast I hSmp B d))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B e, ← compLitsLeBI_eq_fast I hSmp B c,
        ← compLitsLeBI_eq_fast I hSmp B d, Bool.and_assoc]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      change (exprLitsLeB B e && compLitsLeBI I hSmp B bd) =
        bAnd (exprLitsLeBFast B e) (compLitsLeBAtFast I hSmp B bd)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B e, ← compLitsLeBI_eq_fast I hSmp B bd]
  | _, _, .consumeFirstM _ l p mk => by
      change ((exprLitsLeB B l && compLitsLeBI I hSmp B p) && exprLitsLeB B mk) =
        bAnd (exprLitsLeBFast B l) (bAnd (compLitsLeBAtFast I hSmp B p) (exprLitsLeBFast B mk))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B l, ← compLitsLeBI_eq_fast I hSmp B p,
        ← exprLitsLeB_eq_fast B mk, Bool.and_assoc]
  | _, _, .foldM _ l z f => by
      change ((exprLitsLeB B l && exprLitsLeB B z) && compLitsLeBI I hSmp B f) =
        bAnd (exprLitsLeBFast B l) (bAnd (exprLitsLeBFast B z) (compLitsLeBAtFast I hSmp B f))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B l, ← exprLitsLeB_eq_fast B z,
        ← compLitsLeBI_eq_fast I hSmp B f, Bool.and_assoc]

theorem exprLitsLeBFast_rename (B : ℕ) {Γ Δ : List AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : AtT} (e : Expr pqAtomicOps Γ t) :
    exprLitsLeBFast B (exprRename ξ e) = exprLitsLeBFast B e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | op _ _ ih | len _ ih | tconst _ ih => exact ih ξ
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      change bAnd _ (exprLitsLeBFast B _) = bAnd _ (exprLitsLeBFast B _)
      rw [ih ξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb
  | appendL _ _ _ iha ihb =>
      change bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _) =
        bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)
      rw [iha ξ, ihb ξ]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      change bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _) =
        bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)
      rw [iha ξ, ihb (liftRen ξ)]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      change bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _))
      rw [ihc ξ, iha ξ, ihb ξ]
  | caseOpt _ _ _ ihe ihn ihs =>
      change bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _))
      rw [ihe ξ, ihn ξ, ihs (liftRen ξ)]
  | caseSum _ _ _ ihe ihl ihr =>
      change bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _))
      rw [ihe ξ, ihl (liftRen ξ), ihr (liftRen ξ)]
  | foldrB _ _ _ _ ihl ihz ihf =>
      change bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (exprLitsLeBFast B _))
      rw [ihl ξ, ihz ξ, ihf (liftRen (liftRen ξ))]

theorem compLitsLeBAtFast_rename {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T) (hSmp : I.smp = atomicBaseSamplers 0 Empty) (B : ℕ)
    {Γ Δ : List AtT} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : AtT} (c : Comp pqAtomicOps I Γ t) :
    compLitsLeBAtFast I hSmp B (compRename ξ c) = compLitsLeBAtFast I hSmp B c := by
  induction c generalizing Δ with
  | ret e | query _ e => exact exprLitsLeBFast_rename B ξ e
  | sample _ e =>
      change bAnd _ (exprLitsLeBFast B (exprRename ξ e)) = bAnd _ (exprLitsLeBFast B e)
      rw [exprLitsLeBFast_rename B ξ e]
  | bind _ _ ihc ihk =>
      change bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _) =
        bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _)
      rw [ihc ξ, ihk (liftRen ξ)]
  | ite e _ _ ihc ihd =>
      change bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _))
      rw [exprLitsLeBFast_rename B ξ e, ihc ξ, ihd ξ]
  | caseOpt e _ _ ihn ihs =>
      change bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _))
      rw [exprLitsLeBFast_rename B ξ e, ihn ξ, ihs (liftRen ξ)]
  | caseSum e _ _ ihl ihr =>
      change bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (compLitsLeBAtFast I hSmp B _))
      rw [exprLitsLeBFast_rename B ξ e, ihl (liftRen ξ), ihr (liftRen ξ)]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      change bAnd (exprLitsLeBFast B _) (compLitsLeBAtFast I hSmp B _) =
        bAnd (exprLitsLeBFast B _) (compLitsLeBAtFast I hSmp B _)
      rw [exprLitsLeBFast_rename B ξ e, ihb (liftRen ξ)]
  | consumeFirstM _ l _ mk ihp =>
      change bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (exprLitsLeBFast B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (compLitsLeBAtFast I hSmp B _) (exprLitsLeBFast B _))
      rw [exprLitsLeBFast_rename B ξ l, ihp (liftRen ξ), exprLitsLeBFast_rename B (liftRen ξ) mk]
  | foldM _ l z _ ihf =>
      change bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (compLitsLeBAtFast I hSmp B _)) =
        bAnd (exprLitsLeBFast B _) (bAnd (exprLitsLeBFast B _) (compLitsLeBAtFast I hSmp B _))
      rw [exprLitsLeBFast_rename B ξ l, exprLitsLeBFast_rename B ξ z, ihf (liftRen (liftRen ξ))]

/-! ## §2. Fast Atomic `@Expr.rec` & Polymorphic `@Comp.rec` Evaluators -/

/-- Fast `@Expr.rec` atomic expression evaluator over `RShp` and `FAtEnv`. -/
@[expose] noncomputable def evalAtExprFast (litNat : Bool) {Γ : List AtT} {t : AtT}
    (e : Expr pqAtomicOps Γ t) : List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fAtEnvGet v ε, WorkP.zero, ts))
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
        | BoolAbs.bot => some (aBot t, rc.2.1, rb.2.2)
        | _ => some (aJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, aBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, aBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, aBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (pqOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, aBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', aJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, aJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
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
            bIf (aLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := aJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (aLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := aBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (aLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (aJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

theorem evalAtExprFast_eq (litNat : Bool) {Γ : List AtT} {t : AtT}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalAtExprFast litNat e ts (fAtEnvOfREnv ε) = evalExprR litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fAtEnvGet_ofREnv v ε)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (aBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (aBot_eq _)
  | nat k =>
      dsimp only [evalAtExprFast, evalExprR]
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
      exact optB_eq_bind (ih ts ε) fun _ => rfl
  | inl _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | inr _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | mulK _ _ ih =>
      exact optB_eq_bind (ih ts ε) fun ⟨sa, _, _⟩ => bIf_eq_ite (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op _ _ ih =>
      exact optB_eq_bind (ih ts ε) fun _ => optB_eq_bind rfl fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ ε) fun ⟨sb, _, _⟩ =>
        bIf_eq_ite (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ (.cons sa ε)) fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_eq_bind (ihx ts ε) fun ⟨_, _, _⟩ => optB_eq_bind (ihl _ ε) fun ⟨⟨ll, _⟩, _, _⟩ => by
        have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
          dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
        dsimp only [evalAtExprFast, evalExprR]; rw [hll]
        exact bIf_eq_ite (fNatFitsOk_eq (ll.add (NatB.const 1))) (by simp only [aJoinF_eq, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (iha _ ε) fun _ =>
        optB_eq_bind (ihb _ ε) fun _ => by cases sc <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ => optB_eq_bind (ihn _ ε) fun _ =>
        optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with
      | nil => rfl
      | cons _ ts0 =>
        exact optB_eq_bind (iha ts0 ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => by
          simp only [aJoinF_eq, fWorkAdd_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihz _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpDiffF_eq]
                          refine optB_eq_bind
                            (ihf ts2 (.cons sl (.cons (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))
  | tset _ _ _ ihm ihi ihv =>
      exact optB_eq_bind (ihm ts ε) fun _ => optB_eq_bind (ihi _ ε) fun _ =>
        optB_eq_bind (ihv _ ε) fun _ => by simp only [aJoinF_eq, fWorkAdd_eq]; rfl

/-- Fully polymorphic `@Comp.rec` atomic evaluator parameterized over any atomic interface `I`. -/
@[expose] noncomputable def evalAtCompFast {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (qryEval : (g : I.Tag) → RShp (I.dom g) → Option (RShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t) :
    List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalAtExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalAtExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (aBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (aJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (smpEval s re.1) fun rs => some (rs.1, fWorkAdd re.2.1 rs.2, re.2.2))
    (fun g e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (qryEval g re.1) fun rq => some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (aLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := aJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (aLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fAtEnvNoI ε)
                     (let invI := aBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (aLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (aCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalAtExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (aLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := aJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalAtExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (aLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (evalAtExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (aLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := aJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (aLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := aBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (aLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

theorem evalAtCompFast_eq {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    (qryEval : (g : I.Tag) → RShp (I.dom g) → Option (RShp (I.cod g) × WorkP))
    (hQry : ∀ g a, qryEval g a = H.qryEval g a)
    (litNat : Bool) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t)
    (ts : List FuelTag) (ε : REnv Γ) :
    evalAtCompFast I smpEval qryEval litNat c ts (fAtEnvOfREnv ε) = evalCompR I H litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalAtExprFast_eq litNat e ts ε
  | sample s e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (hSmp s se) fun _ => rfl
  | query g e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (hQry g se) fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (ihk _ (.cons sc ε)) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_eq_bind (evalAtExprFast_eq litNat b ts ε) fun ⟨sb, _, _⟩ =>
        optB_eq_bind (ihc _ ε) fun _ => optB_eq_bind (ihd _ ε) fun _ => by
          cases sb <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_eq_bind (ihn _ ε) fun _ => optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat e ts0 ε) fun ⟨se, _, ts1⟩ =>
          optB_eq_bind (ihb ts1 (.cons se ε)) fun ⟨sb1, wb1, _⟩ =>
            bIf_eq_ite (aLeF_eq _ sb1 se)
              (optB_eq_bind (fWorkMulTag_eq tg wb1) fun _ => rfl)
              (by
                rw [aJoinF_eq]
                refine optB_eq_bind (ihb ts1 (.cons (RShp.join _ se sb1) ε)) fun ⟨sb2, wb2, _⟩ =>
                  bIf_eq_ite (aLeF_eq _ sb2 _)
                    (optB_eq_bind (fWorkMulTag_eq tg wb2) fun _ => rfl)
                    (bIf_eq_ite (fAtEnvNoI_ofREnv ε)
                      (by
                        rw [aBumpI_eq]
                        refine optB_eq_bind (ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ se sb1)) ε))
                          fun ⟨sb3, wb3, _⟩ =>
                          bIf_eq_ite (aLeStepF_eq _ sb3 _)
                            (optB_eq_bind (fWorkMulTag_eq tg wb3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                            rfl)
                      rfl))
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_eq_bind (ihp ts1 (.cons sl ε)) fun ⟨_, wp, ts2⟩ =>
            optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons sl ε)) fun ⟨sm, wm, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sm sl)
                (optB_eq_bind (fWorkMulTag_eq tg (wp.add wm)) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihp ts1 (.cons (RShp.join _ sl sm) ε)) fun ⟨_, wp2, _⟩ =>
                    optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons (RShp.join _ sl sm) ε)) fun ⟨sm2, wm2, _⟩ =>
                      bIf_eq_ite (aLeF_eq _ sm2 _)
                        (optB_eq_bind (fWorkMulTag_eq tg (wp2.add wm2)) fun _ => rfl)
                        rfl)
  | foldM _ l z _ ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (evalAtExprFast_eq litNat z _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpI_eq]
                          refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.bumpI 2 _ (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))

/-! ## §3. Generic Atomic Certificate Drivers -/

theorem checkWp1_at_of_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    {Γ : List AtT} {b : AtT} (c : Comp pqAtomicOps I Γ b)
    (ts : List FuelTag) (ε : REnv Γ) (outS : RShp b) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1A outS c0 c1 c2 c3 (evalAtCompFast I smpEval H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp1 outS c0 c1 c2 c3 (evalCompR I H true ts ε c) = true := by
  rw [← evalAtCompFast_eq I H smpEval hSmp H.qryEval (fun _ _ => rfl) true c ts ε, checkWp1_eq_A]
  exact h

theorem checkWp2_at_of_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    {Γ : List AtT} {b1 b2 : AtT} (c : Comp pqAtomicOps I Γ (.prod b1 b2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp b1) (out2 : RShp b2) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2A out1 out2 c0 c1 c2 c3 (evalAtCompFast I smpEval H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR I H true ts ε c) = true := by
  rw [← evalAtCompFast_eq I H smpEval hSmp H.qryEval (fun _ _ => rfl) true c ts ε, checkWp2_eq_A]
  exact h

theorem checkShort_at_of_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    {Γ : List AtT} {b : AtT} (c : Comp pqAtomicOps I Γ b)
    (ts : List FuelTag) (ε : REnv Γ)
    (h : checkShortA (evalAtCompFast I smpEval H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkShort (evalCompR I H true ts ε c) = true := by
  rw [← evalAtCompFast_eq I H smpEval hSmp H.qryEval (fun _ _ => rfl) true c ts ε, checkShort_eq_A]
  exact h

theorem checkHon1_at_of_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    {Γ : List AtT} {b : AtT} (c : Comp pqAtomicOps I Γ b)
    (ts : List FuelTag) (ε : REnv Γ) (outS : RShp b)
    (h : checkHon1A outS (evalAtCompFast I smpEval H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkHon1 outS (evalCompR I H true ts ε c) = true := by
  rw [← evalAtCompFast_eq I H smpEval hSmp H.qryEval (fun _ _ => rfl) true c ts ε, checkHon1_eq_A]
  exact h

theorem checkHon2_at_of_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I)
    (smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP))
    (hSmp : ∀ s a, smpEval s a = H.smpEval s a)
    {Γ : List AtT} {b1 b2 : AtT} (c : Comp pqAtomicOps I Γ (.prod b1 b2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp b1) (out2 : RShp b2)
    (h : checkHon2A out1 out2 (evalAtCompFast I smpEval H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkHon2 out1 out2 (evalCompR I H true ts ε c) = true := by
  rw [← evalAtCompFast_eq I H smpEval hSmp H.qryEval (fun _ _ => rfl) true c ts ε, checkHon2_eq_A]
  exact h

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase
