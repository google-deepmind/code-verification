/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import

/-!
# `compileComp` code size → `ramProgramBits`

Untrusted. The `Comp`-level analogue of `CodeSizeCompile`.

* `compileComp_genW`: `GenW N (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
  (compLitW cm)`, given `15 ≤ N`, `w ≤ N`, the expression holes `ExtW N E` and the computation
  holes `ExtWC N E EC`. `ret` reuses `compileExpr_genW`, and `bind` reuses `genW_let`, since
  `bind` compiles as `codeLet`. Every other constructor is an `ExtCodeC` hole.
* `compLen_le_nodes`: `compLen E EC cm ≤ C * compNodes cm` for `C ≥ 52`, given that holes add
  `≤ C` (`ExtL`, `ExtLC`).
* `ramProgramBits_compileComp`: with `s = compSize cm`,
  `ramProgramBits (compileComp w E EC cm offs dst o) ≤ 28 (C s + 2) bits (C s + 16 + N) + 10 s`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeComp

open _root_.MainSecurity (ramProgramBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface bits)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes compLitW_le compNodes_le
  ramProgramBits_le_wide)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots compSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode compileExpr exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW ExtW ExtL genW_let
  compileExpr_genW exprLen_le_nodes)
open OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Size hypotheses on the computation holes, in the same shape as `ExtW`: bounded children give a
bounded hole, a loop bound `K` / iteration count `n` is charged once at `2 * bits K + 2`, and no
other wide constant appears (macro ids and branch targets are `≤ N`). -/
structure ExtWC (N : Nat) (EC : ExtCodeC O I) : Prop where
  ite : ∀ (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen) (lc rc Lc : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (EC.ite ga la gb lb gc lc) (EC.iteLen la lb lc) (EC.iteReq ra rb rc) (La + Lb + Lc)
  caseOpt : ∀ (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (EC.caseOpt ga la gb lb gc lc) (EC.caseOptLen la lb lc) (EC.caseOptReq ra rb rc)
      (La + Lb + Lc)
  caseSum : ∀ (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (EC.caseSum ga la gb lb gc lc) (EC.caseSumLen la lb lc) (EC.caseSumReq ra rb rc)
      (La + Lb + Lc)
  sample : ∀ (s : I.smp.Samp) (ga : Gen) (la ra La : Nat), GenW N ga la ra La →
    GenW N (EC.sample s ga la) (EC.sampleLen s la) (EC.sampleReq s ra) La
  query : ∀ (g : I.Tag) (ga : Gen) (la ra La : Nat), GenW N ga la ra La →
    GenW N (EC.query g ga la) (EC.queryLen g la) (EC.queryReq g ra) La
  iter : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (EC.iter K ga la gb lb) (EC.iterLen K la lb) (EC.iterReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  findM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (EC.findM K ga la gb lb) (EC.findMLen K la lb) (EC.findMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  anyM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (EC.anyM K ga la gb lb) (EC.anyMLen K la lb) (EC.anyMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  mapM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (EC.mapM K ga la gb lb) (EC.mapMLen K la lb) (EC.mapMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  consumeFirstM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (EC.consumeFirstM K ga la gb lb gc lc) (EC.consumeFirstMLen K la lb lc)
      (EC.consumeFirstMReq K ra rb rc) (2 * bits K + 2 + La + Lb + Lc)
  foldM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (EC.foldM K ga la gb lb gc lc) (EC.foldMLen K la lb lc) (EC.foldMReq K ra rb rc)
      (2 * bits K + 2 + La + Lb + Lc)

/-- **Code-size invariant of the computation compiler.** -/
theorem compileComp_genW {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hN : 15 ≤ N)
    (hw : w ≤ N) (hE : ExtW N E) (hC : ExtWC N EC) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) (compLitW cm)
  | _, _, .ret e => compileExpr_genW E hN hw hE e
  | _, _, .bind c k => genW_let hN (compileComp_genW E EC hN hw hE hC c)
      (compileComp_genW E EC hN hw hE hC k)
  | _, _, .ite b c d => hC.ite _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE b)
      (compileComp_genW E EC hN hw hE hC c) (compileComp_genW E EC hN hw hE hC d)
  | _, _, .caseOpt e n s => hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE e)
      (compileComp_genW E EC hN hw hE hC n) (compileComp_genW E EC hN hw hE hC s)
  | _, _, .caseSum e l r => hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE e)
      (compileComp_genW E EC hN hw hE hC l) (compileComp_genW E EC hN hw hE hC r)
  | _, _, .sample s e => hC.sample s _ _ _ _ (compileExpr_genW E hN hw hE e)
  | _, _, .query g e => hC.query g _ _ _ _ (compileExpr_genW E hN hw hE e)
  | _, _, .iter n e body => hC.iter n _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE e)
      (compileComp_genW E EC hN hw hE hC body)
  | _, _, .findM K l p => hC.findM K _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE l)
      (compileComp_genW E EC hN hw hE hC p)
  | _, _, .anyM K l p => hC.anyM K _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE l)
      (compileComp_genW E EC hN hw hE hC p)
  | _, _, .mapM K l f => hC.mapM K _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE l)
      (compileComp_genW E EC hN hw hE hC f)
  | _, _, .consumeFirstM K l p mk => hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW E hN hw hE l) (compileComp_genW E EC hN hw hE hC p)
      (compileExpr_genW E hN hw hE mk)
  | _, _, .foldM K l z f => hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW E hN hw hE l)
      (compileExpr_genW E hN hw hE z) (compileComp_genW E EC hN hw hE hC f)

/-- Computation-hole lengths add at most `C` to their children's lengths. -/
structure ExtLC (C : Nat) (EC : ExtCodeC O I) : Prop where
  ite : ∀ la lb lc, EC.iteLen la lb lc ≤ la + lb + lc + C
  caseOpt : ∀ la lb lc, EC.caseOptLen la lb lc ≤ la + lb + lc + C
  caseSum : ∀ la lb lc, EC.caseSumLen la lb lc ≤ la + lb + lc + C
  sample : ∀ s la, EC.sampleLen s la ≤ la + C
  query : ∀ g la, EC.queryLen g la ≤ la + C
  iter : ∀ K la lb, EC.iterLen K la lb ≤ la + lb + C
  findM : ∀ K la lb, EC.findMLen K la lb ≤ la + lb + C
  anyM : ∀ K la lb, EC.anyMLen K la lb ≤ la + lb + C
  mapM : ∀ K la lb, EC.mapMLen K la lb ≤ la + lb + C
  consumeFirstM : ∀ K la lb lc, EC.consumeFirstMLen K la lb lc ≤ la + lb + lc + C
  foldM : ∀ K la lb lc, EC.foldMLen K la lb lc ≤ la + lb + lc + C

/-- `compLen E EC cm ≤ C * compNodes cm` for `C ≥ 52`. -/
theorem compLen_le_nodes {C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hC52 : 52 ≤ C)
    (hL : ExtL C E) (hLC : ExtLC C EC) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compLen E EC cm ≤ C * compNodes cm := by
  induction cm with
  | ret e =>
    have := exprLen_le_nodes E hC52 hL e
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | bind c k ihc ihk =>
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | ite b c d ihc ihd =>
    have := exprLen_le_nodes E hC52 hL b
    have := hLC.ite (exprLen E b) (compLen E EC c) (compLen E EC d)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | caseOpt e n s ihn ihs =>
    have := exprLen_le_nodes E hC52 hL e
    have := hLC.caseOpt (exprLen E e) (compLen E EC n) (compLen E EC s)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | caseSum e l r ihl ihr =>
    have := exprLen_le_nodes E hC52 hL e
    have := hLC.caseSum (exprLen E e) (compLen E EC l) (compLen E EC r)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | sample s e =>
    have := exprLen_le_nodes E hC52 hL e
    have := hLC.sample s (exprLen E e)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | query g e =>
    have := exprLen_le_nodes E hC52 hL e
    have := hLC.query g (exprLen E e)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | iter n e body ih =>
    have := exprLen_le_nodes E hC52 hL e
    have := hLC.iter n (exprLen E e) (compLen E EC body)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | findM K l p ih =>
    have := exprLen_le_nodes E hC52 hL l
    have := hLC.findM K (exprLen E l) (compLen E EC p)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | anyM K l p ih =>
    have := exprLen_le_nodes E hC52 hL l
    have := hLC.anyM K (exprLen E l) (compLen E EC p)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | mapM K l f ih =>
    have := exprLen_le_nodes E hC52 hL l
    have := hLC.mapM K (exprLen E l) (compLen E EC f)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | consumeFirstM K l p mk ih =>
    have := exprLen_le_nodes E hC52 hL l
    have := exprLen_le_nodes E hC52 hL mk
    have := hLC.consumeFirstM K (exprLen E l) (compLen E EC p) (exprLen E mk)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega
  | foldM K l z f ih =>
    have := exprLen_le_nodes E hC52 hL l
    have := exprLen_le_nodes E hC52 hL z
    have := hLC.foldM K (exprLen E l) (exprLen E z) (compLen E EC f)
    simp only [compLen, compileComp.compLen, compNodes, Nat.mul_add, Nat.mul_one] at *; omega

end Computational.Proofs.WordRAM.Compile.CodeSizeComp
