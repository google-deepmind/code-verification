/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AstCostSpec`/`astExprM`/`astCompM`/`astExprQF`/`astCompQF` in exported theorems)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
-- proof-setup: allow-public-import (`auto_ast` tactic re-exported for `Session/TightAdvice*`)
public import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
-- proof-setup: allow-public-import (`tightExprLen`/`tightCompLen` in exported theorems)
public import Computational.Proofs.WordRAM.Session.TightAdviceCore
-- proof-setup: allow-public-import (`macroExprLen`/`macroCompLen`/`compVarCount`/`compQWeight`/`compSQWeight` in exported theorems)
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro
-- proof-setup: allow-public-import (`qfExprLen`/`qfCompLen`/`compSmallCtrlNodes`/`compLoopCtrlNodes` in exported theorems)
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
-- proof-setup: allow-public-import (`compQueries` in exported theorems)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
-- proof-setup: allow-public-import (`renExpr`/`renComp`/`wk1Expr`/`wk1Comp`/`liftExpr`/`liftCompCoins` in exported bridges)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`ckaTOpL`/`ckaOpL` in exported `ckaTOpL_le_ckaOpL6` and `close_multiFsSharp`)
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros

/-!
# Exact Bridges Between Session `TightAdvice*` Metrics and `Auto.AstMetric`

Untrusted, proof-only, `std3`-axiom-clean.
Equates every static AST metric used in `Session/TightAdvice*` (`tightExprLen`, `tightCompLen`,
`macroExprLen`, `macroCompLen`, `qfExprLen`, `qfCompLen`, `exprOpW`, `compOpW`, `exprVarCount`,
`compVarCount`, `compQWeight`, `compSQWeight`, `compSmallCtrlNodes`, `compLoopCtrlNodes`,
`compQueries`, and `TightAdviceFig8Core.exprQFree`) to its exact `Auto.AstMetric` representation so
that `Auto.AstTactic.auto_ast` discharges all Session static advice bounds directly in O(|DAG|).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface Var Expr Comp bits UniformSamplerTag atomicSig
  atomicSamplers atomicSessionOps)
open CryptoGames.CKA (CKAOp DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface liftCompCoins
  liftExpr liftOpExpr liftSampComp liftTy renComp renExpr wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed withOpQ qFree)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprLitW compLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (exprOpW compOpW ExprOps CompOps)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompQF astExprM
  astExprQF exprQFree loopCtrlSpec macroLenSpec opWSpec qWeightSpec smallCtrlSpec sqWeightSpec
  tightLenSpec varCountSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (tightExprLen tightCompLen
  liftExprLen liftCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (macroExprLen macroCompLen
  exprVarCount compVarCount compQWeight compSQWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (qfExprLen qfCompLen
  compSmallCtrlNodes compLoopCtrlNodes)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaTOpL)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem add_rot2 (a b c : Nat) : a + b + c = c + a + b := by omega
private theorem add_rot3 (a b c d : Nat) : a + b + c + d = d + a + b + c := by omega
private theorem add_zero_l2 (a b : Nat) : a + b = 0 + a + b := by omega
private theorem add_zero_l3 (a b c : Nat) : a + b + c = 0 + a + b + c := by omega
private theorem add_op6 (a c : Nat) : a + c + 6 = (c + 6) + a := by omega

theorem exprQFree_eq (qOp : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      TightAdviceFig8Core.exprQFree qOp e =
        Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprQFree (fun o => !qOp o) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [TightAdviceFig8Core.exprQFree,
        Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprQFree]
      rw [Bool.not_not, exprQFree_eq qOp a]
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a =>
      exprQFree_eq qOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [TightAdviceFig8Core.exprQFree,
        Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprQFree]
      rw [exprQFree_eq qOp a, exprQFree_eq qOp b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [TightAdviceFig8Core.exprQFree,
        Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprQFree]
      rw [exprQFree_eq qOp c, exprQFree_eq qOp a, exprQFree_eq qOp b]

theorem tightExprLen_eq_ast (I : Iface S T) (opL : O.Op → Nat) (sL : I.smp.Samp → Nat) (qL : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      tightExprLen opL e = astExprM (tightLenSpec I opL sL qL) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [tightExprLen, astExprM]
      rw [tightExprLen_eq_ast I opL sL qL a]
      exact Nat.add_comm _ _
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [tightExprLen, astExprM]
      rw [tightExprLen_eq_ast I opL sL qL a, tightExprLen_eq_ast I opL sL qL b]
      exact add_rot2 _ _ _
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [tightExprLen, astExprM]
      rw [tightExprLen_eq_ast I opL sL qL c, tightExprLen_eq_ast I opL sL qL a,
        tightExprLen_eq_ast I opL sL qL b]
      exact add_rot3 _ _ _ _

theorem tightCompLen_eq_ast (opL : O.Op → Nat) (sL : Nat) (qL : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen opL sL qL c = astCompM (tightLenSpec I opL (fun _ => sL) qL) c
  | _, _, .ret e => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL e]
      exact (Nat.zero_add _).symm
  | _, _, .bind c k => by
      dsimp only [tightCompLen, astCompM]
      rw [tightCompLen_eq_ast opL sL qL c, tightCompLen_eq_ast opL sL qL k]
      exact add_rot2 _ _ _
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL b, tightCompLen_eq_ast opL sL qL c,
        tightCompLen_eq_ast opL sL qL d]
      exact add_rot3 _ _ _ _
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL e]
      exact Nat.add_comm _ _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL e, tightCompLen_eq_ast opL sL qL b]
      exact add_rot2 _ _ _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL l, tightCompLen_eq_ast opL sL qL p,
        tightExprLen_eq_ast I opL (fun _ => sL) qL mk]
      exact add_rot3 _ _ _ _
  | _, _, .foldM _ l z f => by
      dsimp only [tightCompLen, astCompM]
      rw [tightExprLen_eq_ast I opL (fun _ => sL) qL l,
        tightExprLen_eq_ast I opL (fun _ => sL) qL z, tightCompLen_eq_ast opL sL qL f]
      exact add_rot3 _ _ _ _

theorem macroExprLen_eq_ast (I : Iface S T) (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      macroExprLen opW e = astExprM (macroLenSpec I opW sW qW) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [macroExprLen, astExprM]
      rw [macroExprLen_eq_ast I opW sW qW a]
      exact Nat.add_comm _ _
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [macroExprLen, astExprM]
      rw [macroExprLen_eq_ast I opW sW qW a, macroExprLen_eq_ast I opW sW qW b]
      exact add_rot2 _ _ _
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [macroExprLen, astExprM]
      rw [macroExprLen_eq_ast I opW sW qW c, macroExprLen_eq_ast I opW sW qW a,
        macroExprLen_eq_ast I opW sW qW b]
      exact add_rot3 _ _ _ _

theorem macroCompLen_eq_ast (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      macroCompLen opW sW qW c = astCompM (macroLenSpec I opW sW qW) c
  | _, _, .ret e => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW e]
      exact (Nat.zero_add _).symm
  | _, _, .bind c k => by
      dsimp only [macroCompLen, astCompM]
      rw [macroCompLen_eq_ast opW sW qW c, macroCompLen_eq_ast opW sW qW k]
      exact add_rot2 _ _ _
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW b, macroCompLen_eq_ast opW sW qW c,
        macroCompLen_eq_ast opW sW qW d]
      exact add_rot3 _ _ _ _
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW e]
      exact Nat.add_comm _ _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW e, macroCompLen_eq_ast opW sW qW b]
      exact add_rot2 _ _ _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW l, macroCompLen_eq_ast opW sW qW p,
        macroExprLen_eq_ast I opW sW qW mk]
      exact add_rot3 _ _ _ _
  | _, _, .foldM _ l z f => by
      dsimp only [macroCompLen, astCompM]
      rw [macroExprLen_eq_ast I opW sW qW l, macroExprLen_eq_ast I opW sW qW z,
        macroCompLen_eq_ast opW sW qW f]
      exact add_rot3 _ _ _ _

theorem qfExprLen_eq_ast (I : Iface S T) (qOp : O.Op → Bool) (tOpL mOpL : O.Op → Nat)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qfExprLen qOp tOpL mOpL e =
        astExprQF (fun o => !qOp o) (tightLenSpec I tOpL (fun s => sW s + 6) (fun g => qW g + 6))
          (macroLenSpec I (fun o => mOpL o + 6) (fun s => sW s + 6) (fun g => qW g + 6)) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih =>
      unfold qfExprLen astExprQF; rw [exprQFree_eq]
      split_ifs
      · exact tightExprLen_eq_ast I tOpL _ _ _
      · dsimp only; rw [ih]; exact add_op6 _ _
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      unfold qfExprLen astExprQF; rw [exprQFree_eq]
      split_ifs
      · exact tightExprLen_eq_ast I tOpL _ _ _
      · dsimp only; rw [ih]; exact Nat.add_comm _ _
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 =>
      unfold qfExprLen astExprQF; rw [exprQFree_eq]
      split_ifs
      · exact tightExprLen_eq_ast I tOpL _ _ _
      · dsimp only; rw [ih1, ih2]; exact add_rot2 _ _ _
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      unfold qfExprLen astExprQF; rw [exprQFree_eq]
      split_ifs
      · exact tightExprLen_eq_ast I tOpL _ _ _
      · dsimp only; rw [ih1, ih2, ih3]; exact add_rot3 _ _ _ _

theorem qfCompLen_eq_ast (qOp : O.Op → Bool) (tOpL mOpL : O.Op → Nat)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      qfCompLen qOp tOpL mOpL sW qW c =
        astCompQF (fun o => !qOp o) (tightLenSpec I tOpL (fun s => sW s + 6) (fun g => qW g + 6))
          (macroLenSpec I (fun o => mOpL o + 6) (fun s => sW s + 6) (fun g => qW g + 6)) c
  | _, _, .ret e => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW e]
      exact (Nat.zero_add _).symm
  | _, _, .bind c k => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfCompLen_eq_ast qOp tOpL mOpL sW qW c, qfCompLen_eq_ast qOp tOpL mOpL sW qW k]
      exact add_rot2 _ _ _
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW b, qfCompLen_eq_ast qOp tOpL mOpL sW qW c,
        qfCompLen_eq_ast qOp tOpL mOpL sW qW d, exprQFree_eq]
      split_ifs <;> exact add_rot3 _ _ _ _
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW e]
      exact add_op6 _ _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW e, qfCompLen_eq_ast qOp tOpL mOpL sW qW b,
        exprQFree_eq]
      split_ifs <;> exact add_rot2 _ _ _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW l, qfCompLen_eq_ast qOp tOpL mOpL sW qW p,
        qfExprLen_eq_ast I qOp tOpL mOpL sW qW mk, exprQFree_eq, exprQFree_eq]
      split_ifs <;> exact add_rot3 _ _ _ _
  | _, _, .foldM _ l z f => by
      dsimp only [qfCompLen, astCompQF]
      rw [qfExprLen_eq_ast I qOp tOpL mOpL sW qW l, qfExprLen_eq_ast I qOp tOpL mOpL sW qW z,
        qfCompLen_eq_ast qOp tOpL mOpL sW qW f, exprQFree_eq, exprQFree_eq]
      split_ifs <;> exact add_rot3 _ _ _ _

theorem exprOpW_eq_ast (I : Iface S T) (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprOpW opW e = astExprM (opWSpec I opW) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [exprOpW, astExprM]; rw [exprOpW_eq_ast I opW a]; rfl
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [exprOpW, astExprM]; rw [exprOpW_eq_ast I opW a]; exact (Nat.zero_add _).symm
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [exprOpW, astExprM]
      rw [exprOpW_eq_ast I opW a, exprOpW_eq_ast I opW b]
      exact add_zero_l2 _ _
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [exprOpW, astExprM]
      rw [exprOpW_eq_ast I opW c, exprOpW_eq_ast I opW a, exprOpW_eq_ast I opW b]
      exact add_zero_l3 _ _ _

theorem compOpW_eq_ast (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW c = astCompM (opWSpec I opW) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [compOpW, astCompM]; rw [exprOpW_eq_ast I opW e]; exact (Nat.zero_add _).symm
  | _, _, .bind c k => by
      dsimp only [compOpW, astCompM]
      rw [compOpW_eq_ast opW c, compOpW_eq_ast opW k]; exact add_zero_l2 _ _
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compOpW, astCompM]
      rw [exprOpW_eq_ast I opW b, compOpW_eq_ast opW c, compOpW_eq_ast opW d]
      exact add_zero_l3 _ _ _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compOpW, astCompM]
      rw [exprOpW_eq_ast I opW e, compOpW_eq_ast opW b]; exact add_zero_l2 _ _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compOpW, astCompM]
      rw [exprOpW_eq_ast I opW l, compOpW_eq_ast opW p, exprOpW_eq_ast I opW mk]
      exact add_zero_l3 _ _ _
  | _, _, .foldM _ l z f => by
      dsimp only [compOpW, astCompM]
      rw [exprOpW_eq_ast I opW l, exprOpW_eq_ast I opW z, compOpW_eq_ast opW f]
      exact add_zero_l3 _ _ _

theorem exprVarCount_eq_ast (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprVarCount e = astExprM (varCountSpec S O I) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [exprVarCount, astExprM]; rw [exprVarCount_eq_ast I a]; exact (Nat.zero_add _).symm
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [exprVarCount, astExprM]
      rw [exprVarCount_eq_ast I a, exprVarCount_eq_ast I b]; exact add_zero_l2 _ _
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [exprVarCount, astExprM]
      rw [exprVarCount_eq_ast I c, exprVarCount_eq_ast I a, exprVarCount_eq_ast I b]
      exact add_zero_l3 _ _ _

theorem compVarCount_eq_ast :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compVarCount c = astCompM (varCountSpec S O I) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [compVarCount, astCompM]; rw [exprVarCount_eq_ast I e]; exact (Nat.zero_add _).symm
  | _, _, .bind c k => by
      dsimp only [compVarCount, astCompM]
      rw [compVarCount_eq_ast c, compVarCount_eq_ast k]; exact add_zero_l2 _ _
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compVarCount, astCompM]
      rw [exprVarCount_eq_ast I b, compVarCount_eq_ast c, compVarCount_eq_ast d]
      exact add_zero_l3 _ _ _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compVarCount, astCompM]
      rw [exprVarCount_eq_ast I e, compVarCount_eq_ast b]; exact add_zero_l2 _ _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compVarCount, astCompM]
      rw [exprVarCount_eq_ast I l, compVarCount_eq_ast p, exprVarCount_eq_ast I mk]
      exact add_zero_l3 _ _ _
  | _, _, .foldM _ l z f => by
      dsimp only [compVarCount, astCompM]
      rw [exprVarCount_eq_ast I l, exprVarCount_eq_ast I z, compVarCount_eq_ast f]
      exact add_zero_l3 _ _ _

private theorem astExprM_zero (sp : AstCostSpec S O I)
    (h0 : sp.cVar = 0 ∧ sp.cUnit = 0 ∧ sp.cBool = 0 ∧ (∀ n, sp.cNat n = 0) ∧
          sp.cNone = 0 ∧ sp.cNil = 0 ∧ (∀ o, sp.cOp o = 0) ∧ sp.cNot = 0 ∧
          sp.cFst = 0 ∧ sp.cSnd = 0 ∧ sp.cInl = 0 ∧ sp.cInr = 0 ∧ sp.cSome = 0 ∧
          sp.cLen = 0 ∧ sp.cTconst = 0 ∧ (∀ k, sp.cMulK k = 0) ∧ (∀ k, sp.cDivK k = 0) ∧
          (∀ k, sp.cModK k = 0) ∧ sp.cAdd = 0 ∧ sp.cSub = 0 ∧ sp.cLt = 0 ∧ sp.cEqN = 0 ∧
          sp.cAnd = 0 ∧ sp.cPair = 0 ∧ sp.cCons = 0 ∧ sp.cTake = 0 ∧ sp.cTget = 0 ∧
          sp.cLetE = 0 ∧ (∀ k, sp.cAppendL k = 0) ∧ (∀ k, sp.cFindB k = 0) ∧
          (∀ k, sp.cAnyB k = 0) ∧ (∀ k, sp.cMapB k = 0) ∧ sp.cIte = 0 ∧ sp.cCaseOpt = 0 ∧
          sp.cCaseSum = 0 ∧ sp.cTset = 0 ∧ (∀ k, sp.cFoldrB k = 0)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), astExprM sp e = 0 := by
  rcases h0 with ⟨hVar, hUnit, hBool, hNat, hNone, hNil, hOp, hNot, hFst, hSnd, hInl, hInr, hSome,
    hLen, hTconst, hMulK, hDivK, hModK, hAdd, hSub, hLt, hEqN, hAnd, hPair, hCons, hTake, hTget,
    hLetE, hApp, hFind, hAny, hMap, hIte, hCO, hCS, hTset, hFold⟩
  intro Γ t e
  induction e with
  | var _ => exact hVar | unit => exact hUnit | bool _ => exact hBool
  | nat n => exact hNat n | none => exact hNone | nil => exact hNil
  | op o _ ih => dsimp only [astExprM]; rw [hOp o, ih]
  | not _ ih => dsimp only [astExprM]; rw [hNot, ih]
  | fst _ ih => dsimp only [astExprM]; rw [hFst, ih]
  | snd _ ih => dsimp only [astExprM]; rw [hSnd, ih]
  | inl _ ih => dsimp only [astExprM]; rw [hInl, ih]
  | inr _ ih => dsimp only [astExprM]; rw [hInr, ih]
  | some _ ih => dsimp only [astExprM]; rw [hSome, ih]
  | len _ ih => dsimp only [astExprM]; rw [hLen, ih]
  | tconst _ ih => dsimp only [astExprM]; rw [hTconst, ih]
  | mulK k _ ih => dsimp only [astExprM]; rw [hMulK k, ih]
  | divK k _ ih => dsimp only [astExprM]; rw [hDivK k, ih]
  | modK k _ ih => dsimp only [astExprM]; rw [hModK k, ih]
  | add _ _ ih1 ih2 => dsimp only [astExprM]; rw [hAdd, ih1, ih2]
  | sub _ _ ih1 ih2 => dsimp only [astExprM]; rw [hSub, ih1, ih2]
  | lt _ _ ih1 ih2 => dsimp only [astExprM]; rw [hLt, ih1, ih2]
  | eqN _ _ ih1 ih2 => dsimp only [astExprM]; rw [hEqN, ih1, ih2]
  | and _ _ ih1 ih2 => dsimp only [astExprM]; rw [hAnd, ih1, ih2]
  | pair _ _ ih1 ih2 => dsimp only [astExprM]; rw [hPair, ih1, ih2]
  | cons _ _ ih1 ih2 => dsimp only [astExprM]; rw [hCons, ih1, ih2]
  | take _ _ ih1 ih2 => dsimp only [astExprM]; rw [hTake, ih1, ih2]
  | tget _ _ ih1 ih2 => dsimp only [astExprM]; rw [hTget, ih1, ih2]
  | letE _ _ ih1 ih2 => dsimp only [astExprM]; rw [hLetE, ih1, ih2]
  | appendL k _ _ ih1 ih2 => dsimp only [astExprM]; rw [hApp k, ih1, ih2]
  | findB k _ _ ih1 ih2 => dsimp only [astExprM]; rw [hFind k, ih1, ih2]
  | anyB k _ _ ih1 ih2 => dsimp only [astExprM]; rw [hAny k, ih1, ih2]
  | mapB k _ _ ih1 ih2 => dsimp only [astExprM]; rw [hMap k, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 => dsimp only [astExprM]; rw [hIte, ih1, ih2, ih3]
  | caseOpt _ _ _ ih1 ih2 ih3 => dsimp only [astExprM]; rw [hCO, ih1, ih2, ih3]
  | caseSum _ _ _ ih1 ih2 ih3 => dsimp only [astExprM]; rw [hCS, ih1, ih2, ih3]
  | tset _ _ _ ih1 ih2 ih3 => dsimp only [astExprM]; rw [hTset, ih1, ih2, ih3]
  | foldrB k _ _ _ ih1 ih2 ih3 => dsimp only [astExprM]; rw [hFold k, ih1, ih2, ih3]

theorem compQWeight_eq_ast (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQWeight qW c = astCompM (qWeightSpec I qW) c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (qWeightSpec I qW) e = 0 :=
    astExprM_zero _ ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => dsimp only [compQWeight, astCompM]; rw [he0]; exact (Nat.add_zero _).symm
  | bind _ _ ih1 ih2 => dsimp only [compQWeight, astCompM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compQWeight, astCompM]; rw [he0, ih1, ih2]; exact add_zero_l2 _ _
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compQWeight, astCompM]; rw [he0, ih]; exact (Nat.zero_add _).symm
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compQWeight, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + _ + 0; omega
  | foldM _ _ _ _ ih =>
      dsimp only [compQWeight, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + 0 + _; omega

theorem compSQWeight_eq_ast (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW qW c = astCompM (sqWeightSpec I sW qW) c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (sqWeightSpec I sW qW) e = 0 :=
    astExprM_zero _ ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => dsimp only [compSQWeight, astCompM]; rw [he0]; exact (Nat.add_zero _).symm
  | bind _ _ ih1 ih2 => dsimp only [compSQWeight, astCompM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compSQWeight, astCompM]; rw [he0, ih1, ih2]; exact add_zero_l2 _ _
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compSQWeight, astCompM]; rw [he0, ih]; exact (Nat.zero_add _).symm
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compSQWeight, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + _ + 0; omega
  | foldM _ _ _ _ ih =>
      dsimp only [compSQWeight, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + 0 + _; omega

theorem compSmallCtrlNodes_eq_ast :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSmallCtrlNodes c = astCompM (smallCtrlSpec S O I) c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (smallCtrlSpec S O I) e = 0 :=
    astExprM_zero _ ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => dsimp only [compSmallCtrlNodes, astCompM]; rw [he0]; rfl
  | bind _ _ ih1 ih2 => dsimp only [compSmallCtrlNodes, astCompM]; rw [ih1, ih2]; exact add_rot2 _ _ 1
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compSmallCtrlNodes, astCompM]; rw [he0, ih1, ih2]; exact add_rot2 _ _ 1
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compSmallCtrlNodes, astCompM]; rw [he0, ih]; exact (Nat.zero_add _).symm
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compSmallCtrlNodes, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + _ + 0; omega
  | foldM _ _ _ _ ih =>
      dsimp only [compSmallCtrlNodes, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + 0 + _; omega

theorem compLoopCtrlNodes_eq_ast :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLoopCtrlNodes c = astCompM (loopCtrlSpec S O I) c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (loopCtrlSpec S O I) e = 0 :=
    astExprM_zero _ ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => dsimp only [compLoopCtrlNodes, astCompM]; rw [he0]; rfl
  | bind _ _ ih1 ih2 => dsimp only [compLoopCtrlNodes, astCompM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compLoopCtrlNodes, astCompM]; rw [he0, ih1, ih2]; exact add_zero_l2 _ _
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compLoopCtrlNodes, astCompM]; rw [he0, ih]; exact Nat.add_comm _ 1
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compLoopCtrlNodes, astCompM]; rw [he0, he0, ih]; change _ + 1 = 1 + 0 + _ + 0; omega
  | foldM _ _ _ _ ih =>
      dsimp only [compLoopCtrlNodes, astCompM]; rw [he0, he0, ih]; change _ + 1 = 1 + 0 + 0 + _; omega

theorem compQueries_eq_ast :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQueries c = astCompM (qWeightSpec I (fun _ => 1)) c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (qWeightSpec I (fun _ => 1)) e = 0 :=
    astExprM_zero _ ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => dsimp only [compQueries, astCompM]; rw [he0]; rfl
  | bind _ _ ih1 ih2 => dsimp only [compQueries, astCompM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compQueries, astCompM]; rw [he0, ih1, ih2]; exact add_zero_l2 _ _
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compQueries, astCompM]; rw [he0, ih]; exact (Nat.zero_add _).symm
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compQueries, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + _ + 0; omega
  | foldM _ _ _ _ ih =>
      dsimp only [compQueries, astCompM]; rw [he0, he0, ih]; change _ = 0 + 0 + 0 + _; omega

/-- Pointwise sum of two `AstCostSpec`s (fuses multi-metric sums into 1 O(|DAG|) pass!). -/
@[expose] def addSpec (a b : AstCostSpec S O I) : AstCostSpec S O I where
  cVar := a.cVar + b.cVar; cUnit := a.cUnit + b.cUnit; cBool := a.cBool + b.cBool
  cNat n := a.cNat n + b.cNat n; cNone := a.cNone + b.cNone; cNil := a.cNil + b.cNil
  cOp o := a.cOp o + b.cOp o; cNot := a.cNot + b.cNot; cFst := a.cFst + b.cFst
  cSnd := a.cSnd + b.cSnd; cInl := a.cInl + b.cInl; cInr := a.cInr + b.cInr
  cSome := a.cSome + b.cSome; cLen := a.cLen + b.cLen; cTconst := a.cTconst + b.cTconst
  cMulK k := a.cMulK k + b.cMulK k; cDivK k := a.cDivK k + b.cDivK k; cModK k := a.cModK k + b.cModK k
  cAdd := a.cAdd + b.cAdd; cSub := a.cSub + b.cSub; cLt := a.cLt + b.cLt; cEqN := a.cEqN + b.cEqN
  cAnd := a.cAnd + b.cAnd; cPair := a.cPair + b.cPair; cCons := a.cCons + b.cCons
  cTake := a.cTake + b.cTake; cTget := a.cTget + b.cTget; cLetE := a.cLetE + b.cLetE
  cAppendL k := a.cAppendL k + b.cAppendL k; cFindB k := a.cFindB k + b.cFindB k
  cAnyB k := a.cAnyB k + b.cAnyB k; cMapB k := a.cMapB k + b.cMapB k
  cIte := a.cIte + b.cIte; cCaseOpt := a.cCaseOpt + b.cCaseOpt; cCaseSum := a.cCaseSum + b.cCaseSum
  cTset := a.cTset + b.cTset; cFoldrB k := a.cFoldrB k + b.cFoldrB k
  cRet := a.cRet + b.cRet; cBind := a.cBind + b.cBind; cCIte := a.cCIte + b.cCIte
  cCCaseOpt := a.cCCaseOpt + b.cCCaseOpt; cCCaseSum := a.cCCaseSum + b.cCCaseSum
  cSample s := a.cSample s + b.cSample s; cQuery g := a.cQuery g + b.cQuery g
  cIter k := a.cIter k + b.cIter k; cFindM k := a.cFindM k + b.cFindM k
  cAnyM k := a.cAnyM k + b.cAnyM k; cMapM k := a.cMapM k + b.cMapM k
  cConsumeFirstM k := a.cConsumeFirstM k + b.cConsumeFirstM k; cFoldM k := a.cFoldM k + b.cFoldM k

/-- Constant scalar multiple of an `AstCostSpec`. -/
@[expose] def scaleSpec (m : Nat) (a : AstCostSpec S O I) : AstCostSpec S O I where
  cVar := m * a.cVar; cUnit := m * a.cUnit; cBool := m * a.cBool
  cNat n := m * a.cNat n; cNone := m * a.cNone; cNil := m * a.cNil
  cOp o := m * a.cOp o; cNot := m * a.cNot; cFst := m * a.cFst
  cSnd := m * a.cSnd; cInl := m * a.cInl; cInr := m * a.cInr
  cSome := m * a.cSome; cLen := m * a.cLen; cTconst := m * a.cTconst
  cMulK k := m * a.cMulK k; cDivK k := m * a.cDivK k; cModK k := m * a.cModK k
  cAdd := m * a.cAdd; cSub := m * a.cSub; cLt := m * a.cLt; cEqN := m * a.cEqN
  cAnd := m * a.cAnd; cPair := m * a.cPair; cCons := m * a.cCons
  cTake := m * a.cTake; cTget := m * a.cTget; cLetE := m * a.cLetE
  cAppendL k := m * a.cAppendL k; cFindB k := m * a.cFindB k
  cAnyB k := m * a.cAnyB k; cMapB k := m * a.cMapB k
  cIte := m * a.cIte; cCaseOpt := m * a.cCaseOpt; cCaseSum := m * a.cCaseSum
  cTset := m * a.cTset; cFoldrB k := m * a.cFoldrB k
  cRet := m * a.cRet; cBind := m * a.cBind; cCIte := m * a.cCIte
  cCCaseOpt := m * a.cCCaseOpt; cCCaseSum := m * a.cCCaseSum
  cSample s := m * a.cSample s; cQuery g := m * a.cQuery g
  cIter k := m * a.cIter k; cFindM k := m * a.cFindM k
  cAnyM k := m * a.cAnyM k; cMapM k := m * a.cMapM k
  cConsumeFirstM k := m * a.cConsumeFirstM k; cFoldM k := m * a.cFoldM k

private theorem add_interleave1 (a b x y : Nat) : (a + x) + (b + y) = (a + b) + (x + y) := by omega
private theorem add_interleave2 (a b x1 y1 x2 y2 : Nat) :
    (a + x1 + x2) + (b + y1 + y2) = (a + b) + (x1 + y1) + (x2 + y2) := by omega
private theorem add_interleave3 (a b x1 y1 x2 y2 x3 y3 : Nat) :
    (a + x1 + x2 + x3) + (b + y1 + y2 + y3) = (a + b) + (x1 + y1) + (x2 + y2) + (x3 + y3) := by omega

theorem astExprM_addSpec (a b : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM a e + astExprM b e = astExprM (addSpec a b) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      dsimp only [astExprM]; rw [← ih]; exact add_interleave1 _ _ _ _
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [astExprM]; rw [← ih1, ← ih2]; exact add_interleave2 _ _ _ _ _ _
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [astExprM]; rw [← ih1, ← ih2, ← ih3]; exact add_interleave3 _ _ _ _ _ _ _ _

theorem astCompM_addSpec (a b : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM a c + astCompM b c = astCompM (addSpec a b) c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      dsimp only [astCompM]; rw [← astExprM_addSpec a b e]; exact add_interleave1 _ _ _ _
  | bind _ _ ih1 ih2 =>
      dsimp only [astCompM]; rw [← ih1, ← ih2]; exact add_interleave2 _ _ _ _ _ _
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [astCompM]; rw [← astExprM_addSpec a b e, ← ih1, ← ih2]
      exact add_interleave3 _ _ _ _ _ _ _ _
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [astCompM]; rw [← astExprM_addSpec a b e, ← ih]
      exact add_interleave2 _ _ _ _ _ _
  | consumeFirstM _ l _ mk ih =>
      dsimp only [astCompM]
      rw [← astExprM_addSpec a b l, ← ih, ← astExprM_addSpec a b mk]
      exact add_interleave3 _ _ _ _ _ _ _ _
  | foldM _ l z _ ih =>
      dsimp only [astCompM]
      rw [← astExprM_addSpec a b l, ← astExprM_addSpec a b z, ← ih]
      exact add_interleave3 _ _ _ _ _ _ _ _

theorem astExprM_scaleSpec (m : Nat) (a : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      m * astExprM a e = astExprM (scaleSpec m a) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      dsimp only [astExprM]; rw [Nat.mul_add, ih]; rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [astExprM]; rw [Nat.mul_add, Nat.mul_add, ih1, ih2]; rfl
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [astExprM]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ih1, ih2, ih3]; rfl

theorem astCompM_scaleSpec (m : Nat) (a : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      m * astCompM a c = astCompM (scaleSpec m a) c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      dsimp only [astCompM]; rw [Nat.mul_add, astExprM_scaleSpec m a e]; rfl
  | bind _ _ ih1 ih2 =>
      dsimp only [astCompM]; rw [Nat.mul_add, Nat.mul_add, ih1, ih2]; rfl
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [astCompM]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, astExprM_scaleSpec m a e, ih1, ih2]; rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [astCompM]; rw [Nat.mul_add, Nat.mul_add, astExprM_scaleSpec m a e, ih]; rfl
  | consumeFirstM _ l _ mk ih =>
      dsimp only [astCompM]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, astExprM_scaleSpec m a l, ih, astExprM_scaleSpec m a mk]; rfl
  | foldM _ l z _ ih =>
      dsimp only [astCompM]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, astExprM_scaleSpec m a l, astExprM_scaleSpec m a z, ih]; rfl

/-- Fused single-pass `AstCostSpec` for `compVarCount + compOpW opW + compQWeight qW`. -/
@[expose] def varOpQSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I :=
  addSpec (addSpec (varCountSpec S O I) (opWSpec I opW)) (qWeightSpec I qW)

theorem compVarOpQ_eq_ast (opW : O.Op → Nat) (qW : I.Tag → Nat)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compVarCount c + compOpW opW c + compQWeight qW c = astCompM (varOpQSpec I opW qW) c := by
  rw [compVarCount_eq_ast, compOpW_eq_ast, compQWeight_eq_ast, astCompM_addSpec, astCompM_addSpec]
  rfl

/-- Fused single-pass `AstCostSpec` for `cWeight = 434 * macroCompLen opM sW qW + compOpW opW`. -/
@[expose] def cWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I :=
  addSpec (scaleSpec 434 (macroLenSpec I opM sW qW)) (opWSpec I opW)

theorem cWeightForm_eq_ast (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    434 * macroCompLen opM sW qW c + compOpW opW c = astCompM (cWeightSpec I opM opW sW qW) c := by
  rw [macroCompLen_eq_ast, compOpW_eq_ast, astCompM_scaleSpec, astCompM_addSpec]
  rfl

theorem eWeightForm_eq_ast (I : Iface S T) (opM opW : O.Op → Nat)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    434 * macroExprLen opM e + exprOpW opW e = astExprM (cWeightSpec I opM opW sW qW) e := by
  rw [macroExprLen_eq_ast I opM sW qW, exprOpW_eq_ast I opW, astExprM_scaleSpec, astExprM_addSpec]
  rfl

/-- `AstCostSpec` for `exprLitW` / `compLitW` (`2 * bits k + 2` on every Nat literal / loop bound). -/
@[expose] def litWSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cNat n := 2 * bits n + 2
  cMulK k := 2 * bits k + 2
  cDivK k := 2 * bits k + 2
  cModK k := 2 * bits k + 2
  cAppendL k := 2 * bits k + 2
  cFindB k := 2 * bits k + 2
  cAnyB k := 2 * bits k + 2
  cMapB k := 2 * bits k + 2
  cFoldrB k := 2 * bits k + 2
  cIter k := 2 * bits k + 2
  cFindM k := 2 * bits k + 2
  cAnyM k := 2 * bits k + 2
  cMapM k := 2 * bits k + 2
  cConsumeFirstM k := 2 * bits k + 2
  cFoldM k := 2 * bits k + 2

theorem exprLitW_eq_ast (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprLitW e = astExprM (litWSpec S O I) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      dsimp only [exprLitW, astExprM]; rw [ih]; rfl
  | op _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih =>
      dsimp only [exprLitW, astExprM]; rw [ih]; exact (Nat.zero_add _).symm
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [exprLitW, astExprM]; rw [ih1, ih2]; rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      dsimp only [exprLitW, astExprM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [exprLitW, astExprM]; rw [ih1, ih2, ih3]; rfl
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [exprLitW, astExprM]; rw [ih1, ih2, ih3]; exact add_zero_l3 _ _ _

theorem compLitW_eq_ast :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLitW c = astCompM (litWSpec S O I) c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      dsimp only [compLitW, astCompM]; rw [exprLitW_eq_ast I e]; exact (Nat.zero_add _).symm
  | bind _ _ ih1 ih2 =>
      dsimp only [compLitW, astCompM]; rw [ih1, ih2]; exact add_zero_l2 _ _
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [compLitW, astCompM]; rw [exprLitW_eq_ast I e, ih1, ih2]; exact add_zero_l3 _ _ _
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [compLitW, astCompM]; rw [exprLitW_eq_ast I e, ih]; rfl
  | consumeFirstM _ l _ mk ih =>
      dsimp only [compLitW, astCompM]
      rw [exprLitW_eq_ast I l, ih, exprLitW_eq_ast I mk]; rfl
  | foldM _ l z _ ih =>
      dsimp only [compLitW, astCompM]
      rw [exprLitW_eq_ast I l, exprLitW_eq_ast I z, ih]; rfl

theorem qFree_eq_ast {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = exprQFree (fun o => (tbl o).isSome) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih => dsimp only [qFree, exprQFree]; rw [ih]
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [qFree, exprQFree]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [qFree, exprQFree]; rw [ih1, ih2, ih3]

/-- Per-op macro cost matching `liftExprLen tbl opL qL_op`. -/
@[expose] def liftOpCost {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (opL : O.Op → Nat) (qL_op : {o : O.Op // (tbl o).isSome = true} → Nat) (o : O.Op) : Nat :=
  if h : (tbl o).isSome then qL_op ⟨o, h⟩ + 24 else opL o + 12

/-- `liftExprLen` equals `astExprQF` with `tightLenSpec` and `macroLenSpec` using `liftOpCost`! -/
theorem liftExprLen_eq_ast {ι' : Type} {T' : OracleSpec ι'} (I : Iface S T)
    (tbl : OpQTbl O T') (opL : O.Op → Nat) (qL_op : {o : O.Op // (tbl o).isSome = true} → Nat)
    (sT sM : I.smp.Samp → Nat) (qT qM : I.Tag → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL qL_op e =
        astExprQF (fun o => (tbl o).isSome)
          (tightLenSpec I opL sT qT)
          (macroLenSpec I (liftOpCost tbl opL qL_op) sM qM) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      dsimp only [liftExprLen, qFree, astExprQF, exprQFree, ↓reduceIte]; rfl
  | op o a ih =>
      unfold liftExprLen astExprQF; rw [qFree_eq_ast tbl]; split_ifs
      · exact tightExprLen_eq_ast I opL sT qT _
      · dsimp only; rw [ih]
        by_cases h : (tbl o).isSome = true
        · rw [dite_eq_left_of_eq_true (eq_true h)]
          change _ + qL_op ⟨o, h⟩ + 24 = liftOpCost tbl opL qL_op o + _
          dsimp only [liftOpCost]; rw [dite_eq_left_of_eq_true (eq_true h)]; omega
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          change _ + opL o + 12 = liftOpCost tbl opL qL_op o + _
          dsimp only [liftOpCost]; rw [dite_eq_right_of_eq_false (eq_false h)]; omega
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      unfold liftExprLen astExprQF; rw [qFree_eq_ast tbl]; split_ifs
      · exact tightExprLen_eq_ast I opL sT qT _
      · dsimp only; rw [ih]; exact Nat.add_comm _ _
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      unfold liftExprLen astExprQF; rw [qFree_eq_ast tbl]; split_ifs
      · exact tightExprLen_eq_ast I opL sT qT _
      · dsimp only; rw [ih1, ih2]; exact add_rot2 _ _ _
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      unfold liftExprLen astExprQF; rw [qFree_eq_ast tbl]; split_ifs
      · exact tightExprLen_eq_ast I opL sT qT _
      · dsimp only; rw [ih1, ih2, ih3]; exact add_rot3 _ _ _ _

/-- `liftCompLen` upper-bounded sharply by `astCompQF` (within ≤ 12 per `sample`/`query`). -/
theorem liftCompLen_le_ast {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (opL : O.Op → Nat) (sL : Nat) (qL : (withOpQ I E tbl stbl).Tag → Nat) :
    let sM : I.smp.Samp → Nat := fun s =>
      (if h : (stbl s).isSome then qL (.inr (.inl ⟨s, h⟩)) else sL) + 12
    let qM : I.Tag → Nat := fun g => qL (.inr (.inr g)) + 12
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL c ≤
        astCompQF (fun o => (tbl o).isSome)
          (tightLenSpec I opL sM qM)
          (macroLenSpec I (liftOpCost tbl opL (fun g => qL (.inl g))) sM qM) c := by
  intro sM qM Γ t c
  induction c with
  | ret e =>
      dsimp only [liftCompLen, astCompQF]
      rw [liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      dsimp only [macroLenSpec]; exact (Nat.zero_add _).symm.le
  | bind _ _ ih1 ih2 =>
      dsimp only [liftCompLen, astCompQF]; change _ + _ + 6 ≤ 6 + _ + _; omega
  | sample s e =>
      dsimp only [liftCompLen, astCompQF]
      rw [liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      change _ + _ + _ ≤ sM s + _; dsimp only [sM]; split_ifs <;> omega
  | query g e =>
      dsimp only [liftCompLen, astCompQF]
      rw [liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      change _ + _ + _ ≤ qM g + _; dsimp only [qM]; split_ifs <;> omega
  | ite e _ _ ih1 ih2 =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + _ + 6 ≤ 6 + _ + _ + _; omega
      · change _ + _ + _ + 18 ≤ 18 + _ + _ + _; omega
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + _ + 21 ≤ 21 + _ + _ + _; omega
      · change _ + _ + _ + 33 ≤ 33 + _ + _ + _; omega
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + _ + 39 ≤ 39 + _ + _ + _; omega
      · change _ + _ + _ + 51 ≤ 51 + _ + _ + _; omega
  | iter _ e _ ih =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + 28 ≤ 28 + _ + _; omega
      · change _ + _ + 40 ≤ 40 + _ + _; omega
  | findM _ e _ ih | anyM _ e _ ih =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + 47 ≤ 47 + _ + _; omega
      · change _ + _ + 59 ≤ 59 + _ + _; omega
  | mapM _ e _ ih =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl e, liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM e]
      split_ifs
      · change _ + _ + 52 ≤ 52 + _ + _; omega
      · change _ + _ + 64 ≤ 64 + _ + _; omega
  | consumeFirstM _ l _ mk ih =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl l, qFree_eq_ast tbl mk,
        liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM l,
        liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM mk]
      split_ifs
      · change _ + _ + _ + 104 ≤ 104 + _ + _ + _; omega
      · change _ + _ + _ + 406 ≤ 406 + _ + _ + _; omega
  | foldM _ l z _ ih =>
      dsimp only [liftCompLen, astCompQF]
      rw [qFree_eq_ast tbl l, qFree_eq_ast tbl z,
        liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM l,
        liftExprLen_eq_ast I tbl opL (fun g => qL (.inl g)) sM sM qM qM z]
      split_ifs
      · change _ + _ + _ + 47 ≤ 47 + _ + _ + _; omega
      · change _ + _ + _ + 71 ≤ 71 + _ + _ + _; omega

/-- Discharge `ExprOps P e` via `auto_ast` on `astExprM (opWSpec I w) e ≤ 0`! -/
theorem exprOps_of_opW_zero {P : O.Op → Prop} {w : O.Op → Nat} (hw : ∀ o, w o = 0 → P o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t},
      astExprM (opWSpec I w) e ≤ 0 → ExprOps P e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o _ ih =>
      intro h; dsimp only [astExprM] at h
      change w o + _ ≤ 0 at h
      exact ⟨hw o (by omega), ih (by omega)⟩
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      intro h; dsimp only [astExprM] at h; change 0 + _ ≤ 0 at h; exact ih (by omega)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      intro h; dsimp only [astExprM] at h; change 0 + _ + _ ≤ 0 at h
      exact ⟨ih1 (by omega), ih2 (by omega)⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      intro h; dsimp only [astExprM] at h; change 0 + _ + _ + _ ≤ 0 at h
      exact ⟨ih1 (by omega), ih2 (by omega), ih3 (by omega)⟩

/-- Discharge `CompOps P c` via `auto_ast` on `astCompM (opWSpec I w) c ≤ 0`! -/
theorem compOps_of_opW_zero {P : O.Op → Prop} {w : O.Op → Nat} (hw : ∀ o, w o = 0 → P o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t},
      astCompM (opWSpec I w) c ≤ 0 → CompOps P c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      intro h; dsimp only [astCompM] at h; change 0 + _ ≤ 0 at h
      exact exprOps_of_opW_zero (I := I) hw (by omega)
  | bind _ _ ih1 ih2 =>
      intro h; dsimp only [astCompM] at h; change 0 + _ + _ ≤ 0 at h
      exact ⟨ih1 (by omega), ih2 (by omega)⟩
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      intro h; dsimp only [astCompM] at h; change 0 + _ + _ + _ ≤ 0 at h
      exact ⟨exprOps_of_opW_zero (I := I) hw (by omega), ih1 (by omega), ih2 (by omega)⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro h; dsimp only [astCompM] at h; change 0 + _ + _ ≤ 0 at h
      exact ⟨exprOps_of_opW_zero (I := I) hw (by omega), ih (by omega)⟩
  | consumeFirstM _ l _ mk ih =>
      intro h; dsimp only [astCompM] at h; change 0 + _ + _ + _ ≤ 0 at h
      exact ⟨exprOps_of_opW_zero (I := I) hw (by omega), ih (by omega),
        exprOps_of_opW_zero (I := I) hw (by omega)⟩
  | foldM _ l z _ ih =>
      intro h; dsimp only [astCompM] at h; change 0 + _ + _ + _ ≤ 0 at h
      exact ⟨exprOps_of_opW_zero (I := I) hw (by omega),
        exprOps_of_opW_zero (I := I) hw (by omega), ih (by omega)⟩

/-! ## `AtomicSessionBridge` Rename & E2E-Lift AST Bridges -/

/-- `astExprM` is invariant under `AtomicSessionBridge.renExpr`. -/
theorem astExprM_renExpr (sp : AstCostSpec S O I) :
    ∀ ⦃Γ Δ : List (Ty S)⦄ ⦃t : Ty S⦄ (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      astExprM sp (renExpr f e) = astExprM sp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a
  | _, _, _, f, .inl a | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a
  | _, _, _, f, .tconst a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a => by
      dsimp only [renExpr, astExprM]; rw [astExprM_renExpr sp f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .tget a b | _, _, _, f, .appendL _ a b => by
      dsimp only [renExpr, astExprM]; rw [astExprM_renExpr sp f a, astExprM_renExpr sp f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      dsimp only [renExpr, astExprM]; rw [astExprM_renExpr sp f a, astExprM_renExpr sp _ b]
  | _, _, _, f, .ite c a b | _, _, _, f, .tset c a b => by
      dsimp only [renExpr, astExprM]
      rw [astExprM_renExpr sp f c, astExprM_renExpr sp f a, astExprM_renExpr sp f b]
  | _, _, _, f, .caseOpt c a b => by
      dsimp only [renExpr, astExprM]
      rw [astExprM_renExpr sp f c, astExprM_renExpr sp f a, astExprM_renExpr sp _ b]
  | _, _, _, f, .caseSum c a b => by
      dsimp only [renExpr, astExprM]
      rw [astExprM_renExpr sp f c, astExprM_renExpr sp _ a, astExprM_renExpr sp _ b]
  | _, _, _, f, .foldrB _ c a b => by
      dsimp only [renExpr, astExprM]
      rw [astExprM_renExpr sp f c, astExprM_renExpr sp f a, astExprM_renExpr sp _ b]

/-- `astCompM` is invariant under `AtomicSessionBridge.renComp`. -/
theorem astCompM_renComp (sp : AstCostSpec S O I) :
    ∀ ⦃Γ Δ : List (Ty S)⦄ ⦃t : Ty S⦄ (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      astCompM sp (renComp f c) = astCompM sp c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      dsimp only [renComp, astCompM]; rw [astExprM_renExpr sp f e]
  | _, _, _, f, .bind c k => by
      dsimp only [renComp, astCompM]; rw [astCompM_renComp sp f c, astCompM_renComp sp _ k]
  | _, _, _, f, .ite e c d => by
      dsimp only [renComp, astCompM]
      rw [astExprM_renExpr sp f e, astCompM_renComp sp f c, astCompM_renComp sp f d]
  | _, _, _, f, .caseOpt e c d => by
      dsimp only [renComp, astCompM]
      rw [astExprM_renExpr sp f e, astCompM_renComp sp f c, astCompM_renComp sp _ d]
  | _, _, _, f, .caseSum e c d => by
      dsimp only [renComp, astCompM]
      rw [astExprM_renExpr sp f e, astCompM_renComp sp _ c, astCompM_renComp sp _ d]
  | _, _, _, f, .iter _ e b | _, _, _, f, .findM _ e b | _, _, _, f, .anyM _ e b
  | _, _, _, f, .mapM _ e b => by
      dsimp only [renComp, astCompM]; rw [astExprM_renExpr sp f e, astCompM_renComp sp _ b]
  | _, _, _, f, .consumeFirstM _ l b mk => by
      dsimp only [renComp, astCompM]
      rw [astExprM_renExpr sp f l, astCompM_renComp sp _ b, astExprM_renExpr sp _ mk]
  | _, _, _, f, .foldM _ l z b => by
      dsimp only [renComp, astCompM]
      rw [astExprM_renExpr sp f l, astExprM_renExpr sp f z, astCompM_renComp sp _ b]

/-- `astExprM` is invariant under `AtomicSessionBridge.wk1Expr`. -/
theorem astExprM_wk1Expr (sp : AstCostSpec S O I) ⦃a b : Ty S⦄ ⦃Γ : List (Ty S)⦄
    (e : Expr O [a] b) :
    astExprM sp (wk1Expr (Γ := Γ) e) = astExprM sp e :=
  astExprM_renExpr sp _ e

/-- `astCompM` is invariant under `AtomicSessionBridge.wk1Comp`. -/
theorem astCompM_wk1Comp (sp : AstCostSpec S O I) ⦃a b : Ty S⦄ ⦃Γ : List (Ty S)⦄
    (c : Comp O I [a] b) :
    astCompM sp (wk1Comp (Γ := Γ) c) = astCompM sp c :=
  astCompM_renComp sp _ c

section E2ELiftBridge

/-- E2E signature shorthand used by Session AST lift bridges. -/
abbrev ESigLoc (ℓ : ℕ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ

/-- E2E operation table shorthand used by Session AST lift bridges. -/
abbrev EOpsLoc (ℓ : ℕ) (C : Crypto) (K : MlKem) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ zeroPqxdhPrims C K
    decT encT

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Pulls an `AstCostSpec` on `atomicSessionOps` back along `AtomicSessionBridge.liftExpr` /
`liftCompCoins` to an `AstCostSpec` on `EOpsLoc`. -/
@[expose] def liftE2ESpec {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I') :
    AstCostSpec (ESigLoc ℓ) (EOpsLoc ℓ C K decT encT) (coinE2EIface I') where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat
  cNone := sp.cNone; cNil := sp.cNil
  cOp o := astExprM { sp with cVar := 0 }
    (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o
      (.var (Γ := [liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o)]) .zero))
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK
  cAdd := sp.cAdd; cSub := sp.cSub; cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd
  cPair := sp.cPair; cCons := sp.cCons; cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE
  cAppendL := sp.cAppendL; cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB
  cIte := sp.cIte; cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset
  cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind
  cSample s := astCompM { sp with cVar := 0 }
    (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' hsmp s (.var (Γ := [.unit]) .zero))
  cQuery g := g.elim
  cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt; cCCaseSum := sp.cCCaseSum
  cIter := sp.cIter; cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM
  cConsumeFirstM := sp.cConsumeFirstM; cFoldM := sp.cFoldM

omit [SampleableType Pt] in
/-- Exact `astExprM` decomposition of `AtomicSessionBridge.liftOpExpr`. -/
theorem astExprM_liftOpExpr {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I')
    (o : (EOpsLoc ℓ C K decT encT).Op) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o))) :
    astExprM sp (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) o a) =
      astExprM { sp with cVar := 0 }
        (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) o
          (.var (Γ := [liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o)]) .zero)) +
        astExprM sp a := by
  rcases o with o | cc | c
  · cases o <;> (simp only [liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPureOp,
      astExprM, Nat.add_zero]; rfl)
  · cases cc <;> (simp only [liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCurveOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessCurveOp,
      astExprM, Nat.add_zero]; rfl)
  · cases c <;> (simp only [liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPureOp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessSymOp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessSpqrKemOp,
      astExprM, Nat.add_zero]; try ac_rfl)

/-- Exact `astExprM` pullback along `AtomicSessionBridge.liftExpr`. -/
theorem astExprM_liftExpr {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I') :
    ∀ ⦃Γ : List (Ty (ESigLoc ℓ))⦄ ⦃t : Ty (ESigLoc ℓ)⦄ (e : Expr (EOpsLoc ℓ C K decT encT) Γ t),
      astExprM sp (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) = astExprM (liftE2ESpec I' hsmp sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [liftExpr, astExprM]
      rw [astExprM_liftOpExpr sp o, astExprM_liftExpr hsmp sp a]; rfl
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [liftExpr, astExprM]; rw [astExprM_liftExpr hsmp sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [liftExpr, astExprM]
      rw [astExprM_liftExpr hsmp sp a, astExprM_liftExpr hsmp sp b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [liftExpr, astExprM]
      rw [astExprM_liftExpr hsmp sp c, astExprM_liftExpr hsmp sp a,
        astExprM_liftExpr hsmp sp b]; rfl

/-- Exact `astCompM` decomposition of `AtomicSessionBridge.liftSampComp`. -/
theorem astCompM_liftSampComp {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I')
    (s : UniformSamplerTag Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EUnifBase)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .unit) :
    astCompM sp (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) I' hsmp s a) =
      astCompM { sp with cVar := 0 }
        (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) I' hsmp s (.var (Γ := [.unit]) .zero)) + astExprM sp a := by
  rcases I' with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at hsmp; subst hsmp
  rcases s with _ | N | (_ | _) <;> simp only [liftSampComp, astCompM, astExprM, Nat.add_zero]

/-- Exact `astCompM` pullback along `AtomicSessionBridge.liftCompCoins`. -/
theorem astCompM_liftCompCoins {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I') :
    ∀ ⦃Γ : List (Ty (ESigLoc ℓ))⦄ ⦃t : Ty (ESigLoc ℓ)⦄
      (c : Comp (EOpsLoc ℓ C K decT encT) (coinE2EIface I') Γ t),
      astCompM sp (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hsmp c) = astCompM (liftE2ESpec I' hsmp sp) c
  | _, _, .ret e => by
      dsimp only [liftCompCoins, astCompM]; rw [astExprM_liftExpr hsmp sp e]; rfl
  | _, _, .bind c k => by
      dsimp only [liftCompCoins, astCompM]
      rw [astCompM_liftCompCoins hsmp sp c, astCompM_liftCompCoins hsmp sp k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftCompCoins, astCompM]
      rw [astExprM_liftExpr hsmp sp b, astCompM_liftCompCoins hsmp sp c,
        astCompM_liftCompCoins hsmp sp d]; rfl
  | _, _, .sample s a => by
      dsimp only [liftCompCoins, astCompM]
      rw [astCompM_liftSampComp I' hsmp sp s, astExprM_liftExpr hsmp sp a]; rfl
  | _, _, .query g _ => g.elim
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftCompCoins, astCompM]
      rw [astExprM_liftExpr hsmp sp e, astCompM_liftCompCoins hsmp sp b]; rfl
  | _, _, .consumeFirstM _ l b mk => by
      dsimp only [liftCompCoins, astCompM]
      rw [astExprM_liftExpr hsmp sp l, astCompM_liftCompCoins hsmp sp b,
        astExprM_liftExpr hsmp sp mk]; rfl
  | _, _, .foldM _ l z b => by
      dsimp only [liftCompCoins, astCompM]
      rw [astExprM_liftExpr hsmp sp l, astExprM_liftExpr hsmp sp z,
        astCompM_liftCompCoins hsmp sp b]; rfl

end E2ELiftBridge

/-! ## Shared `MultiFsSrcBoundsSharp` Helper & `close_multiFsSharp` Tactic Macro -/

/-- Pointwise dominance of tight vs macro CKA op length bounds (`ckaTOpL o ≤ ckaOpL o + 6`). -/
theorem ckaTOpL_le_ckaOpL6 (o : CKAOp) : ckaTOpL o ≤ ckaOpL o + 6 := by
  cases o <;> dsimp only [ckaTOpL, ckaOpL] <;> omega

/-- Shared tactic macro discharging all 8 fields of `MultiFsSrcBoundsSharp` via `auto_ast`. -/
macro "close_multiFsSharp" : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.qfCompLen_eq_ast]
      auto_ast [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.ckaTOpL_le_ckaOpL6]
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compOpW_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compVarOpQ_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compSmallCtrlNodes_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compSQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.TightAdviceAstBridge.compLoopCtrlNodes_eq_ast]; auto_ast))

end Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
