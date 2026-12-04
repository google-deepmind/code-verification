/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import

/-!
# `compSize` vs `R.size`, `.op` literal charges, and `< 2 ^ 63` advice closure (`CodeSizeDepth`)

Untrusted. Closes the program-size and `.op`-literal gaps between `Compile` and the headline's
trusted `R.size` / `ramDesc` (mirrored here as `dsl*Size` and `ramDescH`).

* §1 **Sandwich bound (`dslCompSize ≤ compSize ≤ 2 · dslCompSize`).** Because compiled `.var`
  access is the fixed 6-instruction `copyFin (varSlot …)`, `exprSize (.var _) = 1` needs no
  context-depth premise: `.nat n` and `.mulK/.divK/.modK k` pay `1 + bits k ≤ 2 bits k`
  (`1 ≤ bits k`), and every other node matches. Thus `compSize ≤ 2 · dslRedSize R` on every phase.
* §2 **Context-depth bound (`≤ (D + 1) · size`)** for the legacy `1 + varIdx` charge
  (`exprSizeVar`, `compSizeVar`), where `D ≥ 1` bounds `|Γ| + bindDepth` along the AST.
* §3 **Tag-carried `.op` literal charges (`ExtWOp`, `exprOpW`, `compOpW`, `redOpW`).** Inline
  literal ops (`bytesLit`/`pbytesLit`, `≤ 64` B = `512` raw bits per op node, `≤ 2 ^ 33` raw bits
  total at `R.size ≤ 2 ^ 24`) are not in `R.size`. `ExtWOp N opW E` allows `.op o` to emit `opW o`
  wide bits, adding `5 · redOpW opW R` to `compileCodec.descBits` (`compileCodec_descBits_le_op`).
  When `RedOps (fun o => opW o ≤ Wop) R`, `redOpW opW R ≤ Wop · dslRedSize R`.
* §4 **`descBits ≤ ramDescH s τ w` closure (`K ≤ 2 · s`, plus `.op` literals and `dBits`).**
  Since `15 ≤ N < 2 ^ w` forces `4 ≤ w`, `5 + 3 b + w ≤ 3 (b + w)`, leaving
  `1580 (s + 1) (τ + 1)² (b + w) ≥ 37920 (s + 1)` bits of headroom inside `ramDescK = 8192`.
  This absorbs any per-op wide-bit charge `Wop ≤ 7584` (covering `512` raw bits and `≤ 1074`
  Elias-gamma bits) directly inside `ramDescH s τ w` (`compileCodec_descBits_le_ramDesc_op`), and
  also gives the unrestricted additive form `descBits ≤ ramDescH s τ w + 5 · redOpW opW R`.
* §5 **Numeric `< 2 ^ 63` closure** (`ramDescH_lt_two_pow_63`, `ramDescH_add_lt_two_pow_63`,
  `compileCodec_descBits_lt_two_pow_63`, `compileCodec_descBits_op_lt_two_pow_63`): for
  `s ≤ 2 ^ 24`, `τ ≤ 533`, `w ≤ 154`, `ramDescH s τ w = 7015286474854465536 < 2 ^ 63` (with
  `> 2 ^ 60` margin above `2 ^ 33`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeDepth

open _root_.MainSecurity (RAMInstr RAMProgram OracleRAMTransducer ramProgramBits)
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction bits)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits bits_mono)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs varIdx exprSize compSize)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons exprLitW compLitW compNodes exprLitW_le compLitW_le compNodes_le)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin constFin varSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (nilCode)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode compileExpr exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW ExtW ExtL wideSum_of_smallP
  varSlot_le genW_leaf genW_bin genW_tern genW_un genW_ite genW_let genW_caseOpt genW_caseSum
  genW_len genW_take sp_copyFin sp_constFin sp_nilCode wideSum_natLit finW_add finW_sub
  finW_and finW_lt finW_eq finW_not finW_mulK finW_divK finW_modK finW_pair finW_proj finW_boxCS
  finW_some finW_cons finW_tconst finW_tget finW_appendL finW_tset)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compileRed compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec initPC
  handlePC finishPC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK initPC_caps
  handlePC_caps finishPC_caps compileCodec_descBits_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow lt_two_pow_bits'
  bits_mul_le ramDescH)
open OracleSpec

/-! ## 1. Trusted `Expr.size` / `Comp.size` mirror and `compSize ≤ 2 · size` -/

section DslSize

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Mirror of the headline's trusted `Expr.size` (`ReductionDsl.Core`). -/
@[expose] def dslExprSize : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .nat n => bits n
  | _, _, .add a b => dslExprSize a + dslExprSize b + 1
  | _, _, .sub a b => dslExprSize a + dslExprSize b + 1
  | _, _, .mulK k a => dslExprSize a + bits k
  | _, _, .divK k a => dslExprSize a + bits k
  | _, _, .modK k a => dslExprSize a + bits k
  | _, _, .lt a b => dslExprSize a + dslExprSize b + 1
  | _, _, .eqN a b => dslExprSize a + dslExprSize b + 1
  | _, _, .not a => dslExprSize a + 1
  | _, _, .and a b => dslExprSize a + dslExprSize b + 1
  | _, _, .ite c a b => dslExprSize c + dslExprSize a + dslExprSize b + 1
  | _, _, .pair a b => dslExprSize a + dslExprSize b + 1
  | _, _, .fst a => dslExprSize a + 1
  | _, _, .snd a => dslExprSize a + 1
  | _, _, .inl a => dslExprSize a + 1
  | _, _, .inr a => dslExprSize a + 1
  | _, _, .none => 1
  | _, _, .some a => dslExprSize a + 1
  | _, _, .caseOpt e n s => dslExprSize e + dslExprSize n + dslExprSize s + 1
  | _, _, .caseSum e l r => dslExprSize e + dslExprSize l + dslExprSize r + 1
  | _, _, .letE e b => dslExprSize e + dslExprSize b + 1
  | _, _, .op _ a => dslExprSize a + 1
  | _, _, .nil => 1
  | _, _, .cons x l => dslExprSize x + dslExprSize l + 1
  | _, _, .len l => dslExprSize l + 1
  | _, _, .take n l => dslExprSize n + dslExprSize l + 1
  | _, _, .appendL K a b => dslExprSize a + dslExprSize b + bits K + 1
  | _, _, .findB K l p => dslExprSize l + dslExprSize p + bits K + 1
  | _, _, .anyB K l p => dslExprSize l + dslExprSize p + bits K + 1
  | _, _, .mapB K l f => dslExprSize l + dslExprSize f + bits K + 1
  | _, _, .foldrB K l z f => dslExprSize l + dslExprSize z + dslExprSize f + bits K + 1
  | _, _, .tconst a => dslExprSize a + 1
  | _, _, .tget m i => dslExprSize m + dslExprSize i + 1
  | _, _, .tset m i a => dslExprSize m + dslExprSize i + dslExprSize a + 1

/-- Mirror of the headline's trusted `Comp.size` (`ReductionDsl.Core`). -/
@[expose] def dslCompSize : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => dslExprSize e + 1
  | _, _, .bind c k => dslCompSize c + dslCompSize k + 1
  | _, _, .ite b c d => dslExprSize b + dslCompSize c + dslCompSize d + 1
  | _, _, .caseOpt e n s => dslExprSize e + dslCompSize n + dslCompSize s + 1
  | _, _, .caseSum e l r => dslExprSize e + dslCompSize l + dslCompSize r + 1
  | _, _, .sample _ e => dslExprSize e + 1
  | _, _, .query _ e => dslExprSize e + 1
  | _, _, .iter n e body => dslExprSize e + dslCompSize body + bits n + 1
  | _, _, .findM K l p => dslExprSize l + dslCompSize p + bits K + 1
  | _, _, .anyM K l p => dslExprSize l + dslCompSize p + bits K + 1
  | _, _, .mapM K l f => dslExprSize l + dslCompSize f + bits K + 1
  | _, _, .consumeFirstM K l p mk => dslExprSize l + dslCompSize p + dslExprSize mk + bits K + 1
  | _, _, .foldM K l z f => dslExprSize l + dslExprSize z + dslCompSize f + bits K + 1

/-- Mirror of `CostedReduction.size` (`R.init.size + R.handle.size + R.finish.size`). -/
@[expose] def dslRedSize {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  dslCompSize R.init + dslCompSize R.handle + dslCompSize R.finish

/-- Mirror of `TwoStageCostedReduction.size`. -/
@[expose] def dslRed2Size {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  dslCompSize R.init + dslCompSize R.handlePre + dslCompSize R.chDone + dslCompSize R.resume +
    dslCompSize R.handlePost + dslCompSize R.finish

theorem dslExprSize_pos {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ dslExprSize e := by
  induction e with
  | nat n => simpa only [dslExprSize] using one_le_bits n
  | _ => simp only [dslExprSize]; omega

theorem dslCompSize_pos {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : 1 ≤ dslCompSize cm := by
  cases cm <;> simp only [dslCompSize] <;> omega

/-- `dslExprSize e ≤ exprSize e` (`exprSize` adds `1` on `.nat` and `mulK/divK/modK`). -/
theorem dslExprSize_le_exprSize {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    dslExprSize e ≤ exprSize e := by
  induction e <;> simp only [dslExprSize, exprSize] <;> omega

/-- **`exprSize e ≤ 2 * dslExprSize e`** unconditionally (with `.var _ => 1` in `exprSize`). -/
theorem exprSize_le_two_dslExprSize {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprSize e ≤ 2 * dslExprSize e := by
  induction e with
  | nat n => have := one_le_bits n; simp only [exprSize, dslExprSize]; omega
  | mulK k a ih => have := one_le_bits k; simp only [exprSize, dslExprSize]; omega
  | divK k a ih => have := one_le_bits k; simp only [exprSize, dslExprSize]; omega
  | modK k a ih => have := one_le_bits k; simp only [exprSize, dslExprSize]; omega
  | _ => simp only [exprSize, dslExprSize]; omega

/-- `dslCompSize cm ≤ compSize cm`. -/
theorem dslCompSize_le_compSize {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    dslCompSize cm ≤ compSize cm := by
  induction cm with
  | ret e => have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | bind c k ihc ihk => simp only [dslCompSize, compSize]; omega
  | ite b c d ihc ihd => have := dslExprSize_le_exprSize b; simp only [dslCompSize, compSize]; omega
  | caseOpt e n s ihn ihs =>
    have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | caseSum e l r ihl ihr =>
    have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | sample _ e => have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | query _ e => have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | iter n e body ih =>
    have := dslExprSize_le_exprSize e; simp only [dslCompSize, compSize]; omega
  | findM K l p ih => have := dslExprSize_le_exprSize l; simp only [dslCompSize, compSize]; omega
  | anyM K l p ih => have := dslExprSize_le_exprSize l; simp only [dslCompSize, compSize]; omega
  | mapM K l f ih => have := dslExprSize_le_exprSize l; simp only [dslCompSize, compSize]; omega
  | consumeFirstM K l p mk ih =>
    have := dslExprSize_le_exprSize l
    have := dslExprSize_le_exprSize mk
    simp only [dslCompSize, compSize]; omega
  | foldM K l z f ih =>
    have := dslExprSize_le_exprSize l
    have := dslExprSize_le_exprSize z
    simp only [dslCompSize, compSize]; omega

/-- **`compSize cm ≤ 2 * dslCompSize cm`** unconditionally. -/
theorem compSize_le_two_dslCompSize {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compSize cm ≤ 2 * dslCompSize cm := by
  induction cm with
  | ret e => have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | bind c k ihc ihk => simp only [compSize, dslCompSize]; omega
  | ite b c d ihc ihd =>
    have := exprSize_le_two_dslExprSize b; simp only [compSize, dslCompSize]; omega
  | caseOpt e n s ihn ihs =>
    have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | caseSum e l r ihl ihr =>
    have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | sample _ e => have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | query _ e => have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | iter n e body ih =>
    have := exprSize_le_two_dslExprSize e; simp only [compSize, dslCompSize]; omega
  | findM K l p ih =>
    have := exprSize_le_two_dslExprSize l; simp only [compSize, dslCompSize]; omega
  | anyM K l p ih =>
    have := exprSize_le_two_dslExprSize l; simp only [compSize, dslCompSize]; omega
  | mapM K l f ih =>
    have := exprSize_le_two_dslExprSize l; simp only [compSize, dslCompSize]; omega
  | consumeFirstM K l p mk ih =>
    have := exprSize_le_two_dslExprSize l
    have := exprSize_le_two_dslExprSize mk
    simp only [compSize, dslCompSize]; omega
  | foldM K l z f ih =>
    have := exprSize_le_two_dslExprSize l
    have := exprSize_le_two_dslExprSize z
    simp only [compSize, dslCompSize]; omega

/-- Every phase's `compSize` of a 1-stage reduction is `≤ 2 * dslRedSize R`. -/
theorem red_compSize_le_two_dslRedSize {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) :
    compSize R.init ≤ 2 * dslRedSize R ∧
    compSize R.handle ≤ 2 * dslRedSize R ∧
    compSize R.finish ≤ 2 * dslRedSize R := by
  have hi := compSize_le_two_dslCompSize R.init
  have hh := compSize_le_two_dslCompSize R.handle
  have hf := compSize_le_two_dslCompSize R.finish
  unfold dslRedSize
  exact ⟨by omega, by omega, by omega⟩

end DslSize

/-! ## 2. Context-depth bound (`≤ (D + 1) · size`) for `1 + varIdx` accounting -/

section Depth

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

end Depth

/-! ## 3. Tag-carried `.op` literal charges (`ExtWOp`, `exprOpW`, `compOpW`, `redOpW`) -/

section OpLit

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Total extra wide-field budget `opW o` summed over all `.op o _` nodes in `e`. -/
@[expose] def exprOpW (opW : O.Op → Nat) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => opW o + exprOpW opW a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW opW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpW opW a + exprOpW opW b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprOpW opW a + exprOpW opW b + exprOpW opW c

/-- Total extra wide-field budget `opW o` summed over all `.op o _` nodes in `cm`. -/
@[expose] def compOpW (opW : O.Op → Nat) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW opW e
  | _, _, .bind c k => compOpW opW c + compOpW opW k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpW opW b + compOpW opW c + compOpW opW d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprOpW opW e + compOpW opW body
  | _, _, .consumeFirstM _ l p mk => exprOpW opW l + compOpW opW p + exprOpW opW mk
  | _, _, .foldM _ l z f => exprOpW opW l + exprOpW opW z + compOpW opW f

/-- Total `.op` wide-field budget across the three phases of `R`. -/
@[expose] def redOpW {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (opW : O.Op → Nat) (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compOpW opW R.init + compOpW opW R.handle + compOpW opW R.finish

/-- Every `.op o _` in `e` satisfies `P o`. -/
@[expose] def ExprOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op o a => P o ∧ ExprOps P a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => ExprOps P a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ExprOps P a ∧ ExprOps P b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ExprOps P a ∧ ExprOps P b ∧ ExprOps P c

/-- Every `.op o _` in `cm` satisfies `P o`. -/
@[expose] def CompOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => ExprOps P e
  | _, _, .bind c k => CompOps P c ∧ CompOps P k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ExprOps P b ∧ CompOps P c ∧ CompOps P d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ExprOps P e ∧ CompOps P body
  | _, _, .consumeFirstM _ l p mk => ExprOps P l ∧ CompOps P p ∧ ExprOps P mk
  | _, _, .foldM _ l z f => ExprOps P l ∧ ExprOps P z ∧ CompOps P f

/-- Every `.op o _` in `R` satisfies `P o`. -/
@[expose] def RedOps {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (P : O.Op → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop :=
  CompOps P R.init ∧ CompOps P R.handle ∧ CompOps P R.finish

theorem exprOpW_le_of_ops {opW : O.Op → Nat} {Wop : Nat} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} (h : ExprOps (fun o => opW o ≤ Wop) e) :
    exprOpW opW e ≤ Wop * dslExprSize e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [exprOpW]; omega
  | op o a ih =>
    simp only [ExprOps] at h
    have iha := ih h.2
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega
  | mulK k a ih | divK k a ih | modK k a ih =>
    simp only [ExprOps] at h
    have iha := ih h
    simp only [exprOpW, dslExprSize, Nat.mul_add]; omega
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    simp only [ExprOps] at h
    have iha := ih h
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
    simp only [ExprOps] at h
    have ha := iha h.1; have hb := ihb h.2
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega
  | appendL K a b iha ihb | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    simp only [ExprOps] at h
    have ha := iha h.1; have hb := ihb h.2
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | tset a b c iha ihb ihc =>
    simp only [ExprOps] at h
    have ha := iha h.1; have hb := ihb h.2.1; have hc := ihc h.2.2
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K a b c iha ihb ihc =>
    simp only [ExprOps] at h
    have ha := iha h.1; have hb := ihb h.2.1; have hc := ihc h.2.2
    simp only [exprOpW, dslExprSize, Nat.mul_add, Nat.mul_one]; omega

theorem compOpW_le_of_ops {opW : O.Op → Nat} {Wop : Nat} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} (h : CompOps (fun o => opW o ≤ Wop) cm) :
    compOpW opW cm ≤ Wop * dslCompSize cm := by
  induction cm with
  | ret e | sample _ e | query _ e =>
    have he := exprOpW_le_of_ops h
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega
  | bind c k ihc ihk =>
    simp only [CompOps] at h
    have hc := ihc h.1; have hk := ihk h.2
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [CompOps] at h
    have hb := exprOpW_le_of_ops h.1; have hc := ihc h.2.1; have hd := ihd h.2.2
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega
  | iter K e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
    simp only [CompOps] at h
    have he := exprOpW_le_of_ops h.1; have hb := ih h.2
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l p mk ih =>
    simp only [CompOps] at h
    have hl := exprOpW_le_of_ops h.1; have hp := ih h.2.1; have hmk := exprOpW_le_of_ops h.2.2
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z f ih =>
    simp only [CompOps] at h
    have hl := exprOpW_le_of_ops h.1; have hz := exprOpW_le_of_ops h.2.1; have hf := ih h.2.2
    simp only [compOpW, dslCompSize, Nat.mul_add, Nat.mul_one]; omega

/-- If every `.op` node in `R` uses `≤ Wop` wide bits, `redOpW opW R ≤ Wop * dslRedSize R`. -/
theorem redOpW_le_of_ops {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {opW : O.Op → Nat} {Wop : Nat}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (h : RedOps (fun o => opW o ≤ Wop) R) :
    redOpW opW R ≤ Wop * dslRedSize R := by
  have hi := compOpW_le_of_ops h.1
  have hh := compOpW_le_of_ops h.2.1
  have hf := compOpW_le_of_ops h.2.2
  unfold redOpW dslRedSize
  simp only [Nat.mul_add]; omega

/-- Monotonicity of `GenW` in the wide-field budget `L`. -/
theorem genW_mono_L {N : Nat} {g : Gen} {len req L L' : Nat}
    (h : GenW N g len req L) (hL : L ≤ L') : GenW N g len req L' :=
  fun offs dst o ho hd hl =>
    let ⟨h1, h2⟩ := h offs dst o ho hd hl
    ⟨h1, h2.trans hL⟩

/-- Generalisation of `ExtW N E` allowing `.op o` to emit up to `opW o` wide bits (for inline
`bytesLit`/`pbytesLit` constants exceeding the small-field cap `N`). -/
structure ExtWOp (N : Nat) (opW : O.Op → Nat) (E : ExtCode O) : Prop where
  findB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.findB K ga la gb lb) (E.findBLen K la lb) (E.findBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  anyB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.anyB K ga la gb lb) (E.anyBLen K la lb) (E.anyBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  mapB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.mapB K ga la gb lb) (E.mapBLen K la lb) (E.mapBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  foldrB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (E.foldrB K ga la gb lb gc lc) (E.foldrBLen K la lb lc) (E.foldrBReq K ra rb rc)
      (2 * bits K + 2 + La + Lb + Lc)
  op : ∀ (o : O.Op) (ga : Gen) (la ra La : Nat), GenW N ga la ra La →
    GenW N (E.op o ga la) (E.opLen o la) (E.opReq o ra) (opW o + La)

/-- Any `ExtW N E` (`opW = 0`) lifts to `ExtWOp N opW E` for any `opW`. -/
theorem extW_to_extWOp {N : Nat} {E : ExtCode O} (h : ExtW N E) (opW : O.Op → Nat) :
    ExtWOp N opW E where
  findB := h.findB
  anyB := h.anyB
  mapB := h.mapB
  foldrB := h.foldrB
  op o ga la ra La hg := genW_mono_L (h.op o ga la ra La hg) (by omega)

/-- **Expression code-size invariant with `.op` wide-bit charges.** -/
theorem compileExpr_genW_op {N w : Nat} {opW : O.Op → Nat} (E : ExtCode O) (hN : 15 ≤ N)
    (hw : w ≤ N) (hE : ExtWOp N opW E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      GenW N (compileExpr w E e) (exprLen E e) (exprReq E e) (exprLitW e + exprOpW opW e)
  | _, _, .var v => genW_leaf (fun offs dst => copyFin (varSlot offs v) dst) 0
      (fun offs _ ho hd => ⟨rfl, (wideSum_of_smallP hN
        (sp_copyFin (by omega) (varSlot_le offs v ho))).le⟩)
  | _, _, .unit => genW_leaf (fun _ dst => constFin 0 dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_constFin (by omega) (by omega))).le⟩)
  | _, _, .bool b => genW_leaf (fun _ dst => constFin (if b then 1 else 0) dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN
        (sp_constFin (by omega) (by split <;> omega))).le⟩)
  | _, _, .nat n => genW_leaf (fun _ dst => constFin n dst) (2 * bits n + 2 + 0)
      (fun _ _ _ hd => ⟨rfl, wideSum_natLit hN (by omega)⟩)
  | _, _, .none => genW_leaf (fun _ dst => constFin 0 dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_constFin (by omega) (by omega))).le⟩)
  | _, _, .nil => genW_leaf (fun _ dst => nilCode dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_nilCode (by omega) (by omega))).le⟩)
  | _, _, .add a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_add hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .sub a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_sub hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .and a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_and hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .lt a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_lt hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .eqN a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_eq hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .pair a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_pair hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .cons a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_cons hN) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .tget a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_tget hN hw)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .not a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_not hN)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .mulK k a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_mulK hN k)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .divK k a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_divK hN k)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .modK k a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_modK hN k)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .fst a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_proj hN (by omega))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .snd a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_proj hN (by omega))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .inl a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_boxCS hN (by omega))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .inr a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_boxCS hN (by omega))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .some a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_some hN)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .tconst a => genW_un (compileExpr_genW_op E hN hw hE a) (finW_tconst hN)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .ite c a b => genW_mono_L (genW_ite hN (compileExpr_genW_op E hN hw hE c)
      (compileExpr_genW_op E hN hw hE a) (compileExpr_genW_op E hN hw hE b))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .letE x b => genW_mono_L (genW_let hN (compileExpr_genW_op E hN hw hE x)
      (compileExpr_genW_op E hN hw hE b)) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .caseOpt e n s => genW_mono_L (genW_caseOpt hN (compileExpr_genW_op E hN hw hE e)
      (compileExpr_genW_op E hN hw hE n) (compileExpr_genW_op E hN hw hE s))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .caseSum e l r => genW_mono_L (genW_caseSum hN (compileExpr_genW_op E hN hw hE e)
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE r))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .len l => genW_len hN (compileExpr_genW_op E hN hw hE l)
  | _, _, .take n l => genW_mono_L (genW_take hN (compileExpr_genW_op E hN hw hE n)
      (compileExpr_genW_op E hN hw hE l)) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .op o a => genW_mono_L (hE.op o _ _ _ _ (compileExpr_genW_op E hN hw hE a))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .appendL K a b => genW_bin (compileExpr_genW_op E hN hw hE a)
      (compileExpr_genW_op E hN hw hE b) (finW_appendL hN K)
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .findB K l q => genW_mono_L (hE.findB K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE q))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .anyB K l q => genW_mono_L (hE.anyB K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE q))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .mapB K l f => genW_mono_L (hE.mapB K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE f))
      (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .foldrB K l z f => genW_mono_L (hE.foldrB K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE z)
      (compileExpr_genW_op E hN hw hE f)) (by simp only [exprLitW, exprOpW]; omega)
  | _, _, .tset m i a => genW_tern (compileExpr_genW_op E hN hw hE m)
      (compileExpr_genW_op E hN hw hE i) (compileExpr_genW_op E hN hw hE a) (finW_tset hN hw)
      (by simp only [exprLitW, exprOpW]; omega)

/-- **Computation code-size invariant with `.op` wide-bit charges.** -/
theorem compileComp_genW_op {N w : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hC : ExtWC N EC) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
        (compLitW cm + compOpW opW cm)
  | _, _, .ret e => compileExpr_genW_op E hN hw hE e
  | _, _, .bind c k => genW_mono_L (genW_let hN (compileComp_genW_op E EC hN hw hE hC c)
      (compileComp_genW_op E EC hN hw hE hC k)) (by simp only [compLitW, compOpW]; omega)
  | _, _, .ite b c d => genW_mono_L (hC.ite _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE b) (compileComp_genW_op E EC hN hw hE hC c)
      (compileComp_genW_op E EC hN hw hE hC d)) (by simp only [compLitW, compOpW]; omega)
  | _, _, .caseOpt e n s => genW_mono_L (hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE e) (compileComp_genW_op E EC hN hw hE hC n)
      (compileComp_genW_op E EC hN hw hE hC s)) (by simp only [compLitW, compOpW]; omega)
  | _, _, .caseSum e l r => genW_mono_L (hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE e) (compileComp_genW_op E EC hN hw hE hC l)
      (compileComp_genW_op E EC hN hw hE hC r)) (by simp only [compLitW, compOpW]; omega)
  | _, _, .sample s e => hC.sample s _ _ _ _ (compileExpr_genW_op E hN hw hE e)
  | _, _, .query g e => hC.query g _ _ _ _ (compileExpr_genW_op E hN hw hE e)
  | _, _, .iter n e body => genW_mono_L (hC.iter n _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE e) (compileComp_genW_op E EC hN hw hE hC body))
      (by simp only [compLitW, compOpW]; omega)
  | _, _, .findM K l p => genW_mono_L (hC.findM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileComp_genW_op E EC hN hw hE hC p))
      (by simp only [compLitW, compOpW]; omega)
  | _, _, .anyM K l p => genW_mono_L (hC.anyM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileComp_genW_op E EC hN hw hE hC p))
      (by simp only [compLitW, compOpW]; omega)
  | _, _, .mapM K l f => genW_mono_L (hC.mapM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileComp_genW_op E EC hN hw hE hC f))
      (by simp only [compLitW, compOpW]; omega)
  | _, _, .consumeFirstM K l p mk => genW_mono_L (hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileComp_genW_op E EC hN hw hE hC p)
      (compileExpr_genW_op E hN hw hE mk)) (by simp only [compLitW, compOpW]; omega)
  | _, _, .foldM K l z f => genW_mono_L (hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE z)
      (compileComp_genW_op E EC hN hw hE hC f)) (by simp only [compLitW, compOpW]; omega)

/-- Phase length and wide-bit caps under `ExtWOp N opW E`. -/
theorem compilePhase_caps_op {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compSize cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + 2 * compSize cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho
    hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have h5 : C * compNodes cm ≤ C * compSize cm := Nat.mul_le_mul_left C (compNodes_le cm)
  have h6 := compLitW_le cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
  omega

/-- **`compileCodec.descBits` under `ExtWOp N opW E`:** adds `5 * redOpW opW R` over `ExtW`. -/
theorem compileCodec_descBits_le_op {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP K : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K)) +
        5 * redOpW opW R := by
  have cI := (initPC_caps hN hc hw hL.fb hL.hb hL.dstN hL.endI (room := compReq E EC R.init)
    (xMax := xI)).mono hL.cpI
  have cS := (handlePC_caps hN hc hw hL.fb hL.dstN hL.endS (room := compReq E EC R.handle)
    (xMax := xS)).mono hL.cpS
  have cF := (finishPC_caps hN hc hw hL.fb hL.dstN hL.endF (room := compReq E EC R.finish)
    (xMax := xF)).mono hL.cpF
  have hlI : (codecRC w E EC R cc FB HB dst xI xS xF).init.pre.length +
      compLen E EC R.init ≤ N := by
    have := hL.endI
    simp only [codecRC, initPC, List.length_append, cc.des_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode, List.length_cons, List.length_nil]
    omega
  have hlS : (codecRC w E EC R cc FB HB dst xI xS xF).step.pre.length +
      compLen E EC R.handle ≤ N := by
    have := hL.endS
    simp only [codecRC, handlePC, List.length_append, cc.des_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode, List.length_cons, List.length_nil]
    omega
  have hlF : (codecRC w E EC R cc FB HB dst xI xS xF).fin.pre.length +
      compLen E EC R.finish ≤ N := by
    have := hL.endF
    simp only [codecRC, finishPC, List.length_append, cc.des_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode, List.length_cons, List.length_nil]
    omega
  obtain ⟨i1, i2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL _ R.init cI.2.2
    hL.reqI hlI
  obtain ⟨s1, s2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL _ R.handle cS.2.2
    hL.reqS hlS
  obtain ⟨f1, f2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL _ R.finish cF.2.2
    hL.reqF hlF
  have hCKI : C * compSize R.init ≤ C * K := Nat.mul_le_mul_left _ hK.1
  have hCKS : C * compSize R.handle ≤ C * K := Nat.mul_le_mul_left _ hK.2.1
  have hCKF : C * compSize R.finish ≤ C * K := Nat.mul_le_mul_left _ hK.2.2
  have pI : ramProgramBits (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init
      R.init) ≤
      28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
        5 * (2 * K + compOpW opW R.init) :=
    ramProgramBits_le_caps (by have := cI.1; simp only [codecRC] at i1 ⊢; omega)
      (by have := cI.2.1; simp only [codecRC] at i2 ⊢; omega)
  have pS : ramProgramBits (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step
      R.handle) ≤
      28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
        5 * (2 * K + compOpW opW R.handle) :=
    ramProgramBits_le_caps (by have := cS.1; simp only [codecRC] at s1 ⊢; omega)
      (by have := cS.2.1; simp only [codecRC] at s2 ⊢; omega)
  have pF : ramProgramBits (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin
      R.finish) ≤
      28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
        5 * (2 * K + compOpW opW R.finish) :=
    ramProgramBits_le_caps (by have := cF.1; simp only [codecRC] at f1 ⊢; omega)
      (by have := cF.2.1; simp only [codecRC] at f2 ⊢; omega)
  simp only [compileCodec, OracleRAMTransducer.descBits, compileRed, mkTransducer, redOpW]
  omega

end OpLit

/-! ## 4. `descBits ≤ ramDescH s τ w` absorbing `K ≤ 2 · s` and `.op` literal charges -/

section Desc

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Core arithmetic closure: for any `C ≤ 13 * (τ + 1) ^ 2` (including `C = 52` at `1 ≤ τ` and
`C ≤ 6975` for `OpCall` with `tyNodes ≤ 37 ≤ τ`), `K ≤ 2 * s`, `cP ≤ 20 * (τ + 1) ^ 2`, `1 ≤ τ`,
and `15 ≤ N < 2 ^ w` (`4 ≤ w`), the base 3-phase `descBits` bound is `≤ 6612 P (b + w)`,
leaving `1580 (s + 1) (τ + 1)² (b + w)` bits of headroom inside `ramDescH s τ w`. -/
theorem base_desc_add_le_ramDescH {N w C cP K s τ dBits : Nat}
    (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ)
    (hd : dBits ≤ 1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + 16 + N) + 5 * (2 * K)) + dBits ≤
      ramDescH s τ w := by
  set Q := (τ + 1) ^ 2 with hQ
  set P := (s + 1) * Q with hP
  set b := bits (s + τ + 1) with hb
  have hQ4 : 4 ≤ Q := by rw [hQ]; nlinarith
  have hw4 : 4 ≤ w := by
    by_contra hc'
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hNw <;> omega
  have hCK : C * K ≤ 26 * (s * Q) := by
    have : C * K ≤ (13 * Q) * (2 * s) := Nat.mul_le_mul hCQ hKs
    nlinarith
  have hPQ : s * Q + Q = P := by rw [hP]; ring
  have hA : cP + C * K + 1 + 2 ≤ 26 * P := by omega
  have hA' : cP + C * K + 1 + 17 ≤ 26 * P := by omega
  have hB1 : bits (cP + C * K + 1 + 16 + N) ≤ bits (cP + C * K + 1 + 17) + w := by
    have h1 := lt_two_pow_bits' (cP + C * K + 1 + 17)
    have h2 : cP + C * K + 1 + 16 + N < 2 ^ (bits (cP + C * K + 1 + 17) + w) := by
      rw [Nat.pow_add]
      have hm1 : (cP + C * K + 1 + 16) * 1 ≤ (cP + C * K + 1 + 16) * 2 ^ w :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : (cP + C * K + 1 + 17) * 2 ^ w < 2 ^ bits (cP + C * K + 1 + 17) * 2 ^ w :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      have hm3 : (cP + C * K + 1 + 16) * 2 ^ w + 2 ^ w = (cP + C * K + 1 + 17) * 2 ^ w := by ring
      omega
    exact bits_le_of_lt_two_pow (by omega) h2
  have hB2 : bits (cP + C * K + 1 + 17) ≤ 5 + 3 * b := by
    have m := bits_mono hA'
    have m1 := bits_mul_le 26 P
    have m2 : bits P ≤ bits (s + 1) + bits Q := by rw [hP]; exact bits_mul_le _ _
    have m3 : bits Q ≤ 2 * bits (τ + 1) := by
      have := bits_mul_le (τ + 1) (τ + 1); rw [hQ, sq]; omega
    have m4 : bits (s + 1) ≤ b := bits_mono (by omega)
    have m5 : bits (τ + 1) ≤ b := bits_mono (by omega)
    have e : bits 26 = 5 := by decide
    omega
  have hB : bits (cP + C * K + 1 + 16 + N) ≤ 3 * (b + w) := by omega
  have hM : 28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + 16 + N) ≤
      28 * (26 * P) * (3 * (b + w)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 28 hA) hB
  have hKP : K ≤ 2 * (P * (b + w)) := by
    have hsP : s + 1 ≤ P := by
      have : s * 4 ≤ s * Q := Nat.mul_le_mul_left s hQ4
      omega
    have hPb : P ≤ P * (b + w) := Nat.le_mul_of_pos_right P (by omega)
    omega
  have e1 : 28 * (26 * P) * (3 * (b + w)) = 2184 * (P * (b + w)) := by ring
  have hd' : dBits ≤ 1580 * (P * (b + w)) := by
    have : 1580 * (s + 1) * Q * (b + w) = 1580 * (P * (b + w)) := by
      rw [hP]; ring
    omega
  have e2 : ramDescH s τ w = 8192 * (P * (b + w)) := by
    simp only [ramDescH, hP, hQ, hb]; ring
  rw [e2]
  omega

/-- Lower bound on the `1580` headroom: `37920 * (s + 1) ≤ 1580 * (s + 1) * (τ + 1)² * (b + w)`
whenever `1 ≤ τ` and `15 ≤ N < 2 ^ w`. -/
theorem headroom_ge_linear {N s τ w : Nat} (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hτ : 1 ≤ τ) :
    37920 * (s + 1) ≤ 1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) := by
  have hQ4 : 4 ≤ (τ + 1) ^ 2 := by nlinarith
  have hb2 : 2 ≤ bits (s + τ + 1) := by
    have : bits 2 ≤ bits (s + τ + 1) := bits_mono (by omega)
    have e : bits 2 = 2 := by decide
    omega
  have hw4 : 4 ≤ w := by
    by_contra hc'
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hNw <;> omega
  have h1 : 4 * (s + 1) ≤ (s + 1) * (τ + 1) ^ 2 := by
    have := Nat.mul_le_mul_left (s + 1) hQ4; omega
  have h2 : 6 * ((s + 1) * (τ + 1) ^ 2) ≤
      (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) := by
    have := Nat.mul_le_mul_left ((s + 1) * (τ + 1) ^ 2) (by omega : 6 ≤ bits (s + τ + 1) + w)
    omega
  have e : 1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) =
      1580 * ((s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) := by ring
  rw [e]
  omega

/-- **`descBits + dBits ≤ ramDescH s τ w`** when `compSize ≤ K ≤ 2 * s` (`ExtW N E`). -/
theorem compileCodec_descBits_add_le_ramDesc2 {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP K s τ dBits : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ)
    (hd : dBits ≤ 1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits + dBits ≤ ramDescH s τ w := by
  have hD := compileCodec_descBits_le E EC R cc FB HB dst xI xS xF hN hw (le_refl 52) hEW hECW
    hEL hECL hc hL hK
  simp only [numRegs] at hD
  have h52 : 52 ≤ 13 * (τ + 1) ^ 2 := by nlinarith
  have hB := base_desc_add_le_ramDescH hN hNw h52 hcP hKs hτ hd
  omega

/-- **`descBits ≤ ramDescH s τ w`** when `compSize ≤ K ≤ 2 * s` (`ExtW N E`). -/
theorem compileCodec_descBits_le_ramDesc2 {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP K s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤ ramDescH s τ w := by
  simpa only [Nat.add_zero] using compileCodec_descBits_add_le_ramDesc2 (dBits := 0) E EC R cc FB
    HB dst xI xS xF hN hw hNw hEW hECW hEL hECL hc hL hK hcP hKs hτ (Nat.zero_le _)

/-- **Direct closure from `dslRedSize R ≤ s` (`ExtW N E`).** -/
theorem compileCodec_descBits_le_ramDesc_dsl {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ s) (hτ : 1 ≤ τ) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤ ramDescH s τ w :=
  compileCodec_descBits_le_ramDesc2 E EC R cc FB HB dst xI xS xF hN hw hNw hEW hECW hEL hECL hc hL
    (red_compSize_le_two_dslRedSize R) hcP (Nat.mul_le_mul_left 2 hs) hτ

/-- **Unrestricted additive `.op`-literal form (`ExtWOp N opW E`, `52 ≤ C ≤ 13 * (τ + 1)²`):**
for ANY `opW : O.Op → Nat`, `descBits ≤ ramDescH s τ w + 5 * redOpW opW R`. -/
theorem compileCodec_descBits_le_ramDesc_add_op {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O)
    (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w)
    (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ s) (hτ : 1 ≤ τ) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤
      ramDescH s τ w + 5 * redOpW opW R := by
  have hD := compileCodec_descBits_le_op E EC R cc FB HB dst xI xS xF hN hw hC52 hEW hECW
    hEL hECL hc hL (red_compSize_le_two_dslRedSize R)
  simp only [numRegs] at hD
  have hB := base_desc_add_le_ramDescH (dBits := 0) hN hNw hCQ hcP (Nat.mul_le_mul_left 2 hs) hτ
    (Nat.zero_le _)
  omega

/-- **Absorbed `.op`-literal closure (`descBits ≤ ramDescH s τ w`, no bound change!):** when every
`.op` node in `R` uses `opW o ≤ Wop` wide bits with `Wop ≤ 7584` (covering `512` raw bits and
`≤ 1300` Elias-gamma bits for 64–66 B `bytesLit`/`pbytesLit`/`bv512Lit`), `5 * redOpW opW R` fits
inside the `1580` headroom of `ramDescH s τ w`. -/
theorem compileCodec_descBits_le_ramDesc_op {N w C : Nat} {opW : O.Op → Nat} {Wop : Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ s) (hτ : 1 ≤ τ) (hOps : RedOps (fun o => opW o ≤ Wop) R)
    (hWop : Wop ≤ 7584) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤ ramDescH s τ w := by
  have hD := compileCodec_descBits_le_op E EC R cc FB HB dst xI xS xF hN hw hC52 hEW hECW
    hEL hECL hc hL (red_compSize_le_two_dslRedSize R)
  simp only [numRegs] at hD
  have hOp1 := redOpW_le_of_ops hOps
  have hOp2 : Wop * dslRedSize R ≤ 7584 * s := Nat.mul_le_mul hWop hs
  have hHr := headroom_ge_linear (s := s) hN hNw hτ
  have hB := base_desc_add_le_ramDescH (dBits := 5 * redOpW opW R) hN hNw hCQ hcP
    (Nat.mul_le_mul_left 2 hs) hτ (by omega)
  omega

end Desc

/-! ## 5. Numeric `< 2 ^ 63` advice-cap closure at the ledger bounds -/

theorem ramDescH_mono {s₁ s₂ τ₁ τ₂ w₁ w₂ : Nat}
    (hs : s₁ ≤ s₂) (hτ : τ₁ ≤ τ₂) (hw : w₁ ≤ w₂) :
    ramDescH s₁ τ₁ w₁ ≤ ramDescH s₂ τ₂ w₂ := by
  unfold ramDescH
  have hb : bits (s₁ + τ₁ + 1) ≤ bits (s₂ + τ₂ + 1) := bits_mono (by omega)
  have h1 : 8192 * (s₁ + 1) ≤ 8192 * (s₂ + 1) := Nat.mul_le_mul_left 8192 (by omega)
  have h2 : (τ₁ + 1) ^ 2 ≤ (τ₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by omega)

theorem bits_ledger_max : bits (2 ^ 24 + 533 + 1) = 25 := by
  have e24 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have e25 : (2 : Nat) ^ (24 + 1) = 33554432 := by norm_num
  unfold bits
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by rw [e24]; omega) (by rw [e24, e25]; omega)]

/-! ### Extended word-width window (`w ≤ 192`, `RAMWordWindow'`) -/

/-- Ledger value at `s = 2 ^ 24`, `τ = 533` (`kindRed`), `w = 192` (`wTop`): `≈ 2 ^ 62.88`. -/
theorem ramDescH_ledger_192 : ramDescH (2 ^ 24) 533 192 = 8504565167840329728 := by
  unfold ramDescH; rw [bits_ledger_max]; norm_num

/-- **Numeric `< 2 ^ 63` closure at `w ≤ 192`:** `ramDescH s τ w < 2 ^ 63` for `s ≤ 2 ^ 24`,
`τ ≤ 533`, `w ≤ 192` (`> 7.18 × 10 ^ 17` bits of headroom). -/
theorem ramDescH_lt_two_pow_63_192 {s τ w : Nat} (hs : s ≤ 2 ^ 24) (hτ : τ ≤ 533)
    (hw : w ≤ 192) : ramDescH s τ w < 2 ^ 63 := by
  calc ramDescH s τ w ≤ ramDescH (2 ^ 24) 533 192 := ramDescH_mono hs hτ hw
    _ = 8504565167840329728 := ramDescH_ledger_192
    _ < 2 ^ 63 := by norm_num

/-- **Numeric `< 2 ^ 63` closure at `w ≤ 192` with additive term `extra ≤ 2 ^ 59`**
(`≈ 5.76 × 10 ^ 17`, leaving `> 1.42 × 10 ^ 17` headroom). -/
theorem ramDescH_add_lt_two_pow_63_192 {s τ w extra : Nat} (hs : s ≤ 2 ^ 24) (hτ : τ ≤ 533)
    (hw : w ≤ 192) (hex : extra ≤ 2 ^ 59) :
    ramDescH s τ w + extra < 2 ^ 63 := by
  have h1 := ramDescH_mono hs hτ hw
  rw [ramDescH_ledger_192] at h1
  have e59 : (2 : Nat) ^ 59 = 576460752303423488 := by norm_num
  have e63 : (2 : Nat) ^ 63 = 9223372036854775808 := by norm_num
  omega

/-- **Numeric `< 2 ^ 64` (`adviceBudget`) closure at `w ≤ 192` with additive term
`extra ≤ 2 ^ 63`** (covering any `extra ≤ 2 ^ 60` with `> 7.18 × 10 ^ 17` headroom). -/
theorem ramDescH_add_lt_two_pow_64_192 {s τ w extra : Nat} (hs : s ≤ 2 ^ 24) (hτ : τ ≤ 533)
    (hw : w ≤ 192) (hex : extra ≤ 2 ^ 63) :
    ramDescH s τ w + extra < 2 ^ 64 := by
  have h1 := ramDescH_mono hs hτ hw
  rw [ramDescH_ledger_192] at h1
  have e63 : (2 : Nat) ^ 63 = 9223372036854775808 := by norm_num
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  omega

/-- **End-to-end `< 2 ^ 63` description bound at `w ≤ 192`** (`ExtW N E`). -/
theorem compileCodec_descBits_lt_two_pow_63_192 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 63 :=
  Nat.lt_of_le_of_lt
    (compileCodec_descBits_le_ramDesc_dsl E EC R cc FB HB dst xI xS xF hN hw hNw hEW hECW hEL hECL
      hc hL hcP (le_refl _) hτ1)
    (ramDescH_lt_two_pow_63_192 hs hτ hw192)

/-- **End-to-end `< 2 ^ 63` description bound at `w ≤ 192` with `.op` literal charges
(`ExtWOp N opW E`, `redOpW opW R ≤ 2 ^ 56`).** -/
theorem compileCodec_descBits_op_lt_two_pow_63_192 {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C)
    (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 56) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 63 := by
  have hD := compileCodec_descBits_le_ramDesc_add_op E EC R cc FB HB dst xI xS xF hN hw hNw hC52
    hCQ hEW hECW hEL hECL hc hL hcP (le_refl _) hτ1
  have h5 : 5 * redOpW opW R ≤ 2 ^ 59 := by
    have e1 : (2 : Nat) ^ 56 = 72057594037927936 := by norm_num
    have e2 : (2 : Nat) ^ 59 = 576460752303423488 := by norm_num
    omega
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans hD (Nat.add_le_add_left h5 _))
    (ramDescH_add_lt_two_pow_63_192 hs hτ hw192 (le_refl _))

/-- **End-to-end `< 2 ^ 64` description bound at `w ≤ 192`** (`ExtW N E`). -/
theorem compileCodec_descBits_lt_two_pow_64_192 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hEW : ExtW N E)
    (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 64 :=
  Nat.lt_trans
    (compileCodec_descBits_lt_two_pow_63_192 E EC R cc FB HB dst xI xS xF hN hw hNw hw192 hEW hECW
      hEL hECL hc hL hcP hs hτ1 hτ)
    (by norm_num)

/-- **End-to-end `< 2 ^ 64` description bound at `w ≤ 192` with `.op` literal charges
(`ExtWOp N opW E`, `redOpW opW R ≤ 2 ^ 60`).** -/
theorem compileCodec_descBits_op_lt_two_pow_64_192 {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C)
    (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 60) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 64 := by
  have hD := compileCodec_descBits_le_ramDesc_add_op E EC R cc FB HB dst xI xS xF hN hw hNw hC52
    hCQ hEW hECW hEL hECL hc hL hcP (le_refl _) hτ1
  have h5 : 5 * redOpW opW R ≤ 2 ^ 63 := by
    have e1 : (2 : Nat) ^ 60 = 1152921504606846976 := by norm_num
    have e2 : (2 : Nat) ^ 63 = 9223372036854775808 := by norm_num
    omega
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans hD (Nat.add_le_add_left h5 _))
    (ramDescH_add_lt_two_pow_64_192 hs hτ hw192 (le_refl _))

end Computational.Proofs.WordRAM.Compile.CodeSizeDepth
