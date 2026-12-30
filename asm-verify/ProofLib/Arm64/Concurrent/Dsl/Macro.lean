/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Dsl.Core
public meta import Lean

/-!
# Concurrent Specification DSL Macros (`ProofLib.Arm64.Concurrent.Dsl.Macro`)

- **Layer / Role**: Untrusted AArch64 concurrency specification macro surface (`Role::Proof`,
  `0` TCB edits).
- **Purpose**: Mirrors the sequential `Specs.Dsl` (`c_spec` / `rust_spec`) surface for
  higher-order Iris-ARM64 concurrency specifications over `MtWpUnified.wpModeStop`:
  - **`mt_c_spec` / `mt_rust_spec`** (commands with optional doc comment, `@[expose]`,
    `public`/`private`, `abbrev`): define named `MtFnSpec Extra α` declarations.
  - **`mt_fn_spec%`** (inline term macro): constructs an anonymous `MtFnSpec Extra α` value
    usable directly inside `MtFnTriple`, `MtFnTripleWith`, `FnSpecAtMt`, interface `structure`
    fields, and higher-order callback specifications.
  - Full AAPCS64 parameter and return lowering over `AtomSep.MachineRegs` (`u8`–`u128`,
    `i8`–`i128`, `u32_zext`, `usize`, `isize`, `ptr`, `f32`, `f64`, `bool`, `rust_bool`,
    `bool32`, `bool64`, `sret`, `sp`, `slice8`/`slice64`/`slice_ptr`, `@ reg`, pinned `_ := v`,
    and AAPCS64 stack spills past `x7`), dependent-aware `∀ (...)` ghost quantifiers, and
    concurrency-native clauses (`mode`, `prog`, `extra`, `mask`, `mask_contains`, `mask_cond`,
    `excl_mon`, `callee`, `trace`, `tpidr`, `later_credit`, `stack`, `stack16`, `stack32`,
    `stack_bytes`, `guard`, `requires_pure`, `requires_cond`, `view_shift`, `requires`,
    `preserves`, `ensures`, `ensures_pure`, `returns`, `exists`, `let`, `env`, `arg`, `ret`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Concurrent.Dsl

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI

meta section MtSpecDSL

open Lean

/-- One ABI parameter inside `fn% (...)` of an `mt_c_spec` / `mt_rust_spec` / `mt_fn_spec%`. -/
declare_syntax_cat mtAbiArg
syntax "_" ":" term:max "@" term ":=" term : mtAbiArg
syntax "_" ":" term ":=" term : mtAbiArg
syntax "_" ":" term : mtAbiArg
syntax ident+ ":" term:max "@" term : mtAbiArg
syntax ident+ ":" term : mtAbiArg

/-- One parenthesized ghost binder inside `∀ (...)` / `forall (...)`. -/
declare_syntax_cat mtGhostBinder
syntax "(" ident+ ":" term ")" : mtGhostBinder

/-- Ghost quantifier group (`∀ (x y : T) (z : U)` or `forall (x : T)`). -/
declare_syntax_cat mtGhostQuant
syntax "∀" mtGhostBinder+ : mtGhostQuant
syntax "forall" mtGhostBinder+ : mtGhostQuant

/-- Return specification on a concurrent spec header (`: u64`, `: (ret : ptr)`, `: bool64`,
    `: u32_zext`, `: pair_u64`, `: option_u64`, `: niche_u64`, `: u64 @ .x1`, etc.). -/
declare_syntax_cat mtAbiRetSpec
syntax ":" "(" ident ":" term ("@" term)? ")" : mtAbiRetSpec
syntax ":" term:max ("@" term:max)? : mtAbiRetSpec

/-- Body clause in an `mt_c_spec` / `mt_rust_spec` / `mt_fn_spec%` specification.
    Single-word configuration clauses (`mode`, `prog`, `extra`, `mask`, `callee`, `trace`, `tpidr`,
    `arg`, `ret`, `env`) are parsed via leading `ident` so those names remain unreserved across
    Lean code. -/
declare_syntax_cat mtSpecClause
syntax "mask_contains " term : mtSpecClause
syntax "mask_cond " term : mtSpecClause
syntax "excl_mon " ident : mtSpecClause
syntax "later_credit " term : mtSpecClause
syntax "later_credit" : mtSpecClause
syntax "stack16" : mtSpecClause
syntax "stack32" : mtSpecClause
syntax "stack_bytes " term : mtSpecClause
syntax "guard " term : mtSpecClause
syntax "requires_pure " term : mtSpecClause
syntax "requires_cond " str " : " term : mtSpecClause
syntax "requires_cond " term : mtSpecClause
syntax "view_shift " term : mtSpecClause
syntax "requires " term : mtSpecClause
syntax "preserves " term : mtSpecClause
syntax "ensures " term : mtSpecClause
syntax "ensures_pure " term : mtSpecClause
syntax "returns " term : mtSpecClause
syntax "exists " mtGhostBinder+ : mtSpecClause
syntax "let " ident (" : " term)? " := " term : mtSpecClause
-- Non-reserved leading-ident clauses (`mode`, `prog`, `extra`, `mask`, `callee`, `trace`, `tpidr`,
-- `arg`, `ret`, `env`) keeping all common identifiers usable as parameter and variable names.
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)* " ⇝ " (colGt term:max)+) : mtSpecClause
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)* " ~> " (colGt term:max)+) : mtSpecClause
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)*) : mtSpecClause
syntax withPosition(ident " : " colGt ident (colGt term:max)*) : mtSpecClause
syntax withPosition(ident colGt term " ⇝ " colGt term) : mtSpecClause
syntax withPosition(ident colGt term " ~> " colGt term) : mtSpecClause
syntax withPosition(ident colGt term) : mtSpecClause

/-- Optional declaration modifiers for `mt_c_spec` / `mt_rust_spec`. -/
syntax mtSpecExpose := "@[expose]"
syntax mtSpecVis := "public" <|> "private"
syntax mtSpecAbbrev := "abbrev"

private def gpRegFieldTerm (rb : Ident) (idx : Nat) : MacroM Term := do
  match idx with
  | 0 => `(($rb).x0)
  | 1 => `(($rb).x1)
  | 2 => `(($rb).x2)
  | 3 => `(($rb).x3)
  | 4 => `(($rb).x4)
  | 5 => `(($rb).x5)
  | 6 => `(($rb).x6)
  | 7 => `(($rb).x7)
  | _ => Macro.throwError s!"ABI argument index {idx} exceeds register arguments x0..x7"

private def gpRegOverrideTerm (rb : Ident) (reg : Term) : MacroM Term := do
  match reg with
  | `(.x0)  => `(($rb).x0)
  | `(.x1)  => `(($rb).x1)
  | `(.x2)  => `(($rb).x2)
  | `(.x3)  => `(($rb).x3)
  | `(.x4)  => `(($rb).x4)
  | `(.x5)  => `(($rb).x5)
  | `(.x6)  => `(($rb).x6)
  | `(.x7)  => `(($rb).x7)
  | `(.x8)  => `(($rb).x8)
  | `(.x30) => `(($rb).x30)
  | `(.sp)  => `(($rb).sp)
  | _       => `(AtomSep.MachineRegs.readReg64 $rb $reg)

private def vRegIdxTerm (idx : Nat) : MacroM Term := do
  match idx with
  | 0 => `(0#5)
  | 1 => `(1#5)
  | 2 => `(2#5)
  | 3 => `(3#5)
  | 4 => `(4#5)
  | 5 => `(5#5)
  | 6 => `(6#5)
  | 7 => `(7#5)
  | _ => Macro.throwError s!"ABI FP argument index {idx} exceeds register arguments v0..v7"

/-- AAPCS64 parameter allocation counters: next GP register (`ngrn`, `0..8`), next SIMD/FP
    register (`nsrn`, `0..8`), and next stacked argument byte offset above `rb.sp` (`nsaa`). -/
private structure MtAbiSlotState where
  ngrn : Nat := 0
  nsrn : Nat := 0
  nsaa : Nat := 0

private def stackSlotAddr (rb : Ident) (off : Nat) : MacroM Term := do
  if off == 0 then
    `(($rb).sp)
  else
    let offLit := Syntax.mkNumLit (toString off)
    `(($rb).sp + BitVec.ofNat 64 $offLit)

private def expandSingleArgSlot (rb : Ident) (regOverride? : Option Term)
    (slots : MtAbiSlotState)
    (mkReg : Term → MacroM Term)
    (mkStack : Nat → MacroM (Array Term × Array Term)) :
    MacroM (Array Term × Array Term × Array Term × MtAbiSlotState) := do
  match regOverride? with
  | some r =>
    let rt ← gpRegOverrideTerm rb r
    return (#[← mkReg rt], #[], #[], slots)
  | none =>
    if slots.ngrn < 8 then
      let rt ← gpRegFieldTerm rb slots.ngrn
      return (#[← mkReg rt], #[], #[], { slots with ngrn := slots.ngrn + 1 })
    else
      let off := slots.nsaa
      let (preSp, postSp) ← mkStack off
      return (#[], preSp, postSp, { slots with nsaa := off + 8 })

private def expandSingleFpSlot (regOverride? : Option Term)
    (slots : MtAbiSlotState)
    (mkReg : Term → MacroM Term)
    (mkStack : Nat → MacroM (Array Term × Array Term)) :
    MacroM (Array Term × Array Term × Array Term × MtAbiSlotState) := do
  match regOverride? with
  | some r => return (#[← mkReg r], #[], #[], slots)
  | none =>
    if slots.nsrn < 8 then
      let r ← vRegIdxTerm slots.nsrn
      return (#[← mkReg r], #[], #[], { slots with nsrn := slots.nsrn + 1 })
    else
      let off := slots.nsaa
      let (preSp, postSp) ← mkStack off
      return (#[], preSp, postSp, { slots with nsaa := off + 8 })

private def resolveAbiLeanType (ty : Term) : MacroM Term := do
  match ty with
  | `($id:ident) =>
    match id.getId.toString with
    | "u128" | "i128" => `(BitVec 128)
    | "u64" | "i64" | "usize" | "isize" | "ptr" | "sret" | "sp" | "f64" => `(BitVec 64)
    | "u32" | "i32" | "u32_zext" | "f32" => `(BitVec 32)
    | "u16" | "i16" => `(BitVec 16)
    | "u8"  | "i8"  => `(BitVec 8)
    | "bool" | "bool32" | "rust_bool" | "bool64" => `(Bool)
    | "slice8" | "slice64" => `(BitVec 64 × BitVec 64)
    | _ => pure ty
  | `($fn:ident $_arg:term) =>
    match fn.getId.toString with
    | "slice8" | "slice64" | "slice_ptr" => `(BitVec 64)
    | _ => pure ty
  | _ => pure ty

private def expandAbiParam (rb rb' : Ident) (x : Term) (ty : Term)
    (regOverride? : Option Term) (slots : MtAbiSlotState) :
    MacroM (Option Term × Array Term × Array Term × Array Term × MtAbiSlotState) := do
  let mkStack64 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr rb off
    let af ← stackSlotAddr rb' off
    return (#[← `(ProofLib.Arm64.Concurrent.Lib.ptsTo64 $a0 (.own 1) $val)],
            #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $af 8)])
  let mkStack32 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr rb off
    let a0Pad ← stackSlotAddr rb (off + 4)
    let af ← stackSlotAddr rb' off
    return (#[← `(ProofLib.Arm64.Concurrent.Lib.ptsTo32 $a0 (.own 1) $val),
              ← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $a0Pad 4)],
            #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $af 8)])
  let mkStack16 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr rb off
    let a0Pad ← stackSlotAddr rb (off + 2)
    let af ← stackSlotAddr rb' off
    return (#[← `(ProofLib.Arm64.Concurrent.Dsl.mtPtsTo16 $a0 (.own 1) $val),
              ← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $a0Pad 6)],
            #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $af 8)])
  let mkStack8 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr rb off
    let a0Pad ← stackSlotAddr rb (off + 1)
    let af ← stackSlotAddr rb' off
    return (#[← `(ProofLib.Arm64.Concurrent.Dsl.mtPtsTo8 $a0 (.own 1) $val),
              ← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $a0Pad 7)],
            #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $af 8)])
  match ty with
  | `($id:ident) =>
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for 128-bit parameter type '{id.getId}'"
      let aligned := if slots.ngrn % 2 == 1 then slots.ngrn + 1 else slots.ngrn
      if aligned + 1 < 8 then
        let rLo ← gpRegFieldTerm rb aligned
        let rHi ← gpRegFieldTerm rb (aligned + 1)
        let eqLo ← `($rLo = ($x).extractLsb' 0 64)
        let eqHi ← `($rHi = ($x).extractLsb' 64 64)
        return (some (← `(BitVec 128)), #[eqLo, eqHi], #[], #[], { slots with ngrn := aligned + 2 })
      else
        let off := ((slots.nsaa + 15) / 16) * 16
        let a0 ← stackSlotAddr rb off
        let af ← stackSlotAddr rb' off
        return (some (← `(BitVec 128)), #[],
          #[← `(ProofLib.Arm64.Concurrent.Dsl.mtPtsTo128 $a0 (.own 1) $x)],
          #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $af 16)],
          { slots with ngrn := 8, nsaa := off + 16 })
    | "f32" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleFpSlot regOverride? slots
        (fun r => `(AtomSep.MachineRegs.readVReg32 $rb $r = $x)) (mkStack32 x)
      return (some (← `(BitVec 32)), eqs, preSp, postSp, nextSlots)
    | "f64" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleFpSlot regOverride? slots
        (fun r => `(AtomSep.MachineRegs.readVReg64 $rb $r = $x)) (mkStack64 x)
      return (some (← `(BitVec 64)), eqs, preSp, postSp, nextSlots)
    | "u64" | "i64" | "usize" | "isize" | "ptr" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `($r = $x)) (mkStack64 x)
      return (some (← `(BitVec 64)), eqs, preSp, postSp, nextSlots)
    | "u32" | "i32" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 32 = $x)) (mkStack32 x)
      return (some (← `(BitVec 32)), eqs, preSp, postSp, nextSlots)
    | "u32_zext" =>
      let zext ← `(($x).zeroExtend 64)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `($r = $zext)) (mkStack64 zext)
      return (some (← `(BitVec 32)), eqs, preSp, postSp, nextSlots)
    | "u16" | "i16" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 16 = $x)) (mkStack16 x)
      return (some (← `(BitVec 16)), eqs, preSp, postSp, nextSlots)
    | "u8" | "i8" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 8 = $x)) (mkStack8 x)
      return (some (← `(BitVec 8)), eqs, preSp, postSp, nextSlots)
    | "bool" =>
      let b8 ← `(if $x then 1#8 else 0#8)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 8 = $b8)) (mkStack8 b8)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "rust_bool" =>
      let b32 ← `(if $x then 1#32 else 0#32)
      let b8 ← `(if $x then 1#8 else 0#8)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 32 = $b32)) (mkStack8 b8)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "bool32" =>
      let b32 ← `(if $x then 1#32 else 0#32)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `(($r).truncate 32 = $b32)) (mkStack32 b32)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "bool64" =>
      let b64 ← `(if $x then 1#64 else 0#64)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `($r = $b64)) (mkStack64 b64)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "sret" =>
      let rt ← match regOverride? with | some r => gpRegOverrideTerm rb r | none => `(($rb).x8)
      let eq ← `($rt = $x)
      return (some (← `(BitVec 64)), #[eq], #[], #[], slots)
    | "sp" =>
      if regOverride?.isSome then
        Macro.throwError "Explicit register override is not supported for 'sp' binders"
      let eq ← `(($rb).sp = $x)
      return (some (← `(BitVec 64)), #[eq], #[], #[], slots)
    | "slice8" | "slice64" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for fat-pointer slice binders '{ty}'"
      let p0 ← `(($x).1)
      let p1 ← `(($x).2)
      let (eq0, pre0, post0, slots1) ← expandSingleArgSlot rb none slots
        (fun r => `($r = $p0)) (mkStack64 p0)
      let (eq1, pre1, post1, slots2) ← expandSingleArgSlot rb none slots1
        (fun r => `($r = $p1)) (mkStack64 p1)
      return (some (← `(BitVec 64 × BitVec 64)), eq0 ++ eq1, pre0 ++ pre1, post0 ++ post1, slots2)
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI parameter type '{other}'; expected u8, i8, u16, i16, u32, i32, u32_zext, \
          u64, i64, u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, bool64, \
          sret, sp, slice8, or slice64"
  | `($fn:ident $listArg:term) =>
    match fn.getId.toString with
    | "slice8" | "slice64" | "slice_ptr" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for fat-pointer slice binders '{ty}'"
      let lenBv ← `(BitVec.ofNat 64 ($listArg).length)
      let (eq0, pre0, post0, slots1) ← expandSingleArgSlot rb none slots
        (fun r => `($r = $x)) (mkStack64 x)
      let (eq1, pre1, post1, slots2) ← expandSingleArgSlot rb none slots1
        (fun r => `($r = $lenBv)) (mkStack64 lenBv)
      return (some (← `(BitVec 64)), eq0 ++ eq1, pre0 ++ pre1, post0 ++ post1, slots2)
    | _ =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
        (fun r => `($r = $x)) (mkStack64 x)
      return (some ty, eqs, preSp, postSp, nextSlots)
  | _ =>
    let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot rb regOverride? slots
      (fun r => `($r = $x)) (mkStack64 x)
    return (some ty, eqs, preSp, postSp, nextSlots)

private def expandAbiReturn (rb' : Ident) (retSpec? : Option (Term × Option Term))
    (retExpr : Term) : MacroM (Array Term) := do
  let (retTyRaw, regOverride?) ← match retSpec? with
    | some p => pure p
    | none => pure (← `(u64), none)
  let retTy := match retTyRaw with
    | `(($inner)) => inner
    | t => t
  let rt ← match regOverride? with
    | some reg => gpRegOverrideTerm rb' reg
    | none => `(($rb').x0)
  match retTy with
  | `($id:ident) =>
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwErrorAt id s!"Explicit register override is not supported for 128-bit return type '{id.getId}'"
      return #[← `(($rb').x0 = ($retExpr).extractLsb' 0 64),
               ← `(($rb').x1 = ($retExpr).extractLsb' 64 64)]
    | "f32" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return #[← `(AtomSep.MachineRegs.readVReg32 $rb' $vr = $retExpr)]
    | "f64" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return #[← `(AtomSep.MachineRegs.readVReg64 $rb' $vr = $retExpr)]
    | "u64" | "i64" | "usize" | "isize" | "ptr" | "void" | "unit" =>
      return #[← `($rt = $retExpr)]
    | "u32" | "i32" =>
      return #[← `(($rt).truncate 32 = $retExpr)]
    | "u32_zext" =>
      return #[← `($rt = ($retExpr).zeroExtend 64)]
    | "u16" | "i16" =>
      return #[← `(($rt).truncate 16 = $retExpr)]
    | "u8" | "i8" =>
      return #[← `(($rt).truncate 8 = $retExpr)]
    | "bool" =>
      return #[← `(($rt).truncate 8 = if $retExpr then 1#8 else 0#8)]
    | "bool32" | "rust_bool" =>
      return #[← `(($rt).truncate 32 = if $retExpr then 1#32 else 0#32)]
    | "bool64" =>
      return #[← `($rt = if $retExpr then 1#64 else 0#64)]
    | "pair_u64" | "result_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($a, $b)) => return #[← `(($rb').x0 = $a), ← `(($rb').x1 = $b)]
      | _ => return #[← `(($rb').x0 = ($retExpr).1), ← `(($rb').x1 = ($retExpr).2)]
    | "option_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($disc, $payload)) =>
        return #[← `(($rb').x0.truncate 32 = $disc), ← `(($rb').x1 = $payload)]
      | _ =>
        return #[← `(($rb').x0.truncate 32 = ($retExpr).1), ← `(($rb').x1 = ($retExpr).2)]
    | "option_u8" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($disc, $payload)) =>
        return #[← `(($rb').x0.truncate 32 = $disc), ← `(($rb').x1.truncate 8 = $payload)]
      | _ =>
        return #[← `(($rb').x0.truncate 32 = ($retExpr).1), ← `(($rb').x1.truncate 8 = ($retExpr).2)]
    | "niche_u64" =>
      return #[← `(ProofLib.Arm64.Concurrent.Dsl.mtDecodeNiche64 $rt = $retExpr)]
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI return type '{other}'; expected void, unit, u8, i8, u16, i16, u32, i32, \
          u32_zext, u64, i64, u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, \
          bool64, pair_u64, result_u64, option_u64, option_u8, or niche_u64"
  | _ =>
    return #[← `($rt = $retExpr)]

private def expandAbiReturnAccess (rb' : Ident) (retTy : Term) (regOverride? : Option Term) :
    MacroM (Term × Array Term) := do
  let rt ← match regOverride? with
    | some reg => gpRegOverrideTerm rb' reg
    | none => `(($rb').x0)
  match retTy with
  | `($id:ident) =>
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwErrorAt id s!"Explicit register override is not supported for 128-bit return type '{id.getId}'"
      return (← `(($rb').x1 ++ ($rb').x0), #[])
    | "f32" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return (← `(AtomSep.MachineRegs.readVReg32 $rb' $vr), #[])
    | "f64" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return (← `(AtomSep.MachineRegs.readVReg64 $rb' $vr), #[])
    | "u64" | "i64" | "usize" | "isize" | "ptr" | "void" | "unit" =>
      return (rt, #[])
    | "u32" | "i32" =>
      return (← `(($rt).truncate 32), #[])
    | "u32_zext" =>
      return (← `(($rt).truncate 32), #[← `($rt = (($rt).truncate 32).zeroExtend 64)])
    | "u16" | "i16" =>
      return (← `(($rt).truncate 16), #[])
    | "u8" | "i8" =>
      return (← `(($rt).truncate 8), #[])
    | "bool" =>
      return (← `(decide (($rt).truncate 8 ≠ 0#8)),
              #[← `(($rt).truncate 8 = 0#8 ∨ ($rt).truncate 8 = 1#8)])
    | "bool32" | "rust_bool" =>
      return (← `(decide (($rt).truncate 32 ≠ 0#32)),
              #[← `(($rt).truncate 32 = 0#32 ∨ ($rt).truncate 32 = 1#32)])
    | "bool64" =>
      return (← `(decide ($rt ≠ 0#64)),
              #[← `($rt = 0#64 ∨ $rt = 1#64)])
    | "pair_u64" | "result_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      return (← `((($rb').x0, ($rb').x1)), #[])
    | "option_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      return (← `((($rb').x0.truncate 32, ($rb').x1)), #[])
    | "option_u8" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      return (← `((($rb').x0.truncate 32, ($rb').x1.truncate 8)), #[])
    | "niche_u64" =>
      return (← `(ProofLib.Arm64.Concurrent.Dsl.mtDecodeNiche64 $rt), #[])
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI return type '{other}' for named return binder"
  | _ => return (rt, #[])

private def replaceIdentInStx (target : Name) (replacement : Syntax) : Nat → Syntax → Syntax
  | 0, stx => stx
  | _ + 1, stx@(Syntax.ident info rawVal val preresolved) =>
    if val == target then replacement
    else if val.getRoot == target then
      match replacement with
      | Syntax.ident _ _ repName _ =>
        let view := extractMacroScopes repName
        Syntax.ident info rawVal ({ view with name := val.replacePrefix target view.name }.review) preresolved
      | _ =>
        let rec mkProj : Name → Syntax
          | .str p field =>
            let base := if p == target then replacement else mkProj p
            Syntax.node info ``Lean.Parser.Term.proj
              #[base, mkAtom ".", mkIdent (Name.mkSimple field)]
          | _ => stx
        mkProj val
    else stx
  | fuel + 1, Syntax.node info kind args =>
    if kind == ``Lean.Parser.Term.proj && args.size ≥ 3 then
      Syntax.node info kind (args.set! 0 (replaceIdentInStx target replacement fuel args[0]!))
    else if kind == ``Lean.Parser.Term.structInstField && args.size ≥ 1 then
      let hasAssign := args.any fun c => c.isAtom && (c.getAtomVal == ":=" || c.getAtomVal == "=")
      if hasAssign then
        let newArgs := args.mapIdx fun i c =>
          if i == 0 then c else replaceIdentInStx target replacement fuel c
        Syntax.node info kind newArgs
      else
        Syntax.node info kind (args.map (replaceIdentInStx target replacement fuel))
    else
      Syntax.node info kind (args.map (replaceIdentInStx target replacement fuel))
  | _ + 1, stx => stx

private def replaceIdentInTerm (target : Name) (replacement : Term) (t : Term) : Term :=
  ⟨replaceIdentInStx target replacement.raw 64 t.raw⟩

private def stxMentionsIdent (stx : Syntax) (id : Ident) : Bool :=
  match stx with
  | Syntax.ident _ _ val _ => val == id.getId || val.getRoot == id.getId
  | Syntax.node _ _ args => args.any (stxMentionsIdent · id)
  | _ => false

private def collectAndAtoms : Nat → Term → Array Term
  | 0, t => #[t]
  | fuel + 1, t =>
    match t with
    | `($a ∧ $b) => collectAndAtoms fuel a ++ collectAndAtoms fuel b
    | _ => #[t]

private def foldAndRight (ts : Array Term) : MacroM (Option Term) := do
  match ts.toList.reverse with
  | [] => return none
  | last :: revInit =>
    let combined ← revInit.foldlM (fun acc t => `($t ∧ $acc)) last
    return some combined

private def foldIpropSepRight (ts : Array Term) : MacroM Term := do
  match ts.toList.reverse with
  | [] => `(iprop(emp))
  | last :: revInit =>
    let body ← revInit.foldlM (fun acc t => `($t ∗ $acc)) last
    `(iprop($body))

private def mkIpropBody (pureTerms : Array Term) (spatialTerms : Array Term) : MacroM Term := do
  let pureOpt ← foldAndRight pureTerms
  match pureOpt, spatialTerms.isEmpty with
  | none, true => `(iprop(emp))
  | some p, true => `(iprop(⌜$p⌝))
  | none, false => foldIpropSepRight spatialTerms
  | some p, false =>
    let all := #[← `(⌜$p⌝)] ++ spatialTerms
    foldIpropSepRight all

private def wrapUsedLets (lets : Array (Ident × Option Term × Term)) (body : Term) :
    MacroM Term := do
  let mut acc := body
  for (id, ty?, val) in lets.reverse do
    if stxMentionsIdent acc.raw id then
      match ty? with
      | some ty => acc ← `(let $id : $ty := $val; $acc)
      | none    => acc ← `(let $id := $val; $acc)
  return acc

private def parseRetSpec? (retOpt? : Option (TSyntax `mtAbiRetSpec)) :
    MacroM (Option (Option Ident × Term × Option Term)) := do
  match retOpt? with
  | none => return none
  | some rs =>
    match rs with
    | `(mtAbiRetSpec| : ($retId:ident : $retTy:term @ $reg:term)) =>
      return some (some retId, retTy, some reg)
    | `(mtAbiRetSpec| : ($retId:ident : $retTy:term)) =>
      return some (some retId, retTy, none)
    | `(mtAbiRetSpec| : $retTy:term @ $reg:term) =>
      return some (none, retTy, some reg)
    | `(mtAbiRetSpec| : $retTy:term) =>
      return some (none, retTy, none)
    | _ => Macro.throwUnsupported

private structure MtLoweredRefinement where
  preWf  : Array Term := #[]
  pre    : Array Term := #[]
  postWf : Array Term := #[]
  post   : Array Term := #[]

private def foldAppTerms (stx : Syntax) (ts : Array Term) : MacroM Term := do
  if ts.isEmpty then
    Macro.throwErrorAt stx "expected at least one term"
  let mut acc := ts[0]!
  for i in [1:ts.size] do
    acc ← `($acc $(ts[i]!))
  return acc

private def splitTypeAndModel (stx : Syntax) (mode : String) (args : Array Term) :
    MacroM (Term × Term) := do
  if args.size < 2 then
    Macro.throwErrorAt stx s!"'{mode}' expects a semantic type `T` followed by a model term `m`"
  let ty ← foldAppTerms stx (args.extract 0 (args.size - 1))
  return (ty, args.back!)

private def lowerRefinementClause (extraOpt? : Option Term) (x : Term) (mode : Ident)
    (args posts : Array Term) (isRet : Bool) : MacroM MtLoweredRefinement := do
  let mkPureWf (ty mv : Term) : MacroM Term := do
    match extraOpt? with
    | some ex => `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.pureWf (Extra := $ex) $ty $x $mv)
    | none => `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.pureWf $ty $x $mv)
  let m := mode.getId.toString
  if isRet then
    if !posts.isEmpty then
      Macro.throwErrorAt mode s!"'ret' does not accept `⇝` transitions (got '{m}')"
    match m with
    | "Own" =>
      let (ty, mv) ← splitTypeAndModel mode m args
      return { postWf := #[← mkPureWf ty mv],
               post   := #[← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv)] }
    | "ShrRef" | "MutRef" =>
      let (ty, mv) ← splitTypeAndModel mode m args
      return { postWf := #[← mkPureWf ty mv] }
    | _ =>
      Macro.throwErrorAt mode
        s!"unsupported `ret` mode '{m}'; expected `Own T m`, `ShrRef T m`, or `MutRef T m`"
  match m, posts.isEmpty with
  | "Own", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    return { preWf := #[← mkPureWf ty mv],
             pre   := #[← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv)] }
  | "ShrRef", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    let sp ← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv)
    return { preWf := #[← mkPureWf ty mv],
             pre := #[sp], post := #[sp] }
  | "MutRef", false =>
    let (ty, mv) ← splitTypeAndModel mode m args
    let mv' ← foldAppTerms mode posts
    return { preWf  := #[← mkPureWf ty mv],
             pre    := #[← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv)],
             postWf := #[← mkPureWf ty mv'],
             post   := #[← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv')] }
  | "Uninit", false | "UninitSlot", false =>
    let n ← foldAppTerms mode args
    let (ty, mv') ← splitTypeAndModel mode m posts
    return { pre    := #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $x $n)],
             postWf := #[← mkPureWf ty mv'],
             post   := #[← `(ProofLib.Arm64.Concurrent.Dsl.MtSemType.interp $ty $x $mv')] }
  | "OutPtr", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    return { pre  := #[← `(ProofLib.Arm64.Concurrent.Dsl.mtStackUninitAt $x 8)],
             post := #[← `(ProofLib.Arm64.Concurrent.Dsl.mtOutPtrPost $ty $x $mv)] }
  | _, _ =>
    Macro.throwErrorAt mode
      s!"unsupported `arg` mode '{m}'; expected `Own T m`, `ShrRef T m`, `MutRef T m ⇝ m'`, \
        `Uninit n ⇝ T m'`, or `OutPtr T m`"

private def collectIdents : Nat → Syntax → Array Name
  | 0, _ => #[]
  | _ + 1, Syntax.ident _ _ val _ => #[val]
  | fuel + 1, Syntax.node _ _ args => args.foldl (fun acc s => acc ++ collectIdents fuel s) #[]
  | _ + 1, _ => #[]

private def collectBracketedBinderNames (b : TSyntax ``Lean.Parser.Term.bracketedBinder) :
    Array Name := Id.run do
  let inner := if b.raw.getNumArgs == 1 then b.raw[0]! else b.raw
  let mut out : Array Name := #[]
  for child in inner.getArgs do
    if child.isAtom && child.getAtomVal == ":" then break
    out := out ++ collectIdents 8 child
  return out

private def parseGhostBinders (gbs : Array (TSyntax `mtGhostBinder)) :
    MacroM (Array Ident × Array Term) := do
  let mut ids : Array Ident := #[]
  let mut tys : Array Term := #[]
  for gb in gbs do
    match gb with
    | `(mtGhostBinder| ( $[$xs:ident]* : $ty:term )) =>
      let leanTy ← resolveAbiLeanType ty
      for x in xs do
        ids := ids.push x
        tys := tys.push leanTy
    | _ => Macro.throwUnsupported
  return (ids, tys)

/-- Build a packed witness type and destructuring pattern for `ids`/`tys`: uses plain `Prod`
    (`A × B`, `(x, rest)`) when no subsequent binder type mentions `x`, and dependent `Sigma`
    (`(x : A) × B`, `⟨x, rest⟩`) when a subsequent binder type depends on `x`. -/
private def mkDependentTupleTypeAndPat (ids : Array Ident) (tys : Array Term) :
    MacroM (Term × Term) := do
  if ids.isEmpty then
    return (← `(Unit), ← `(_))
  let n := ids.size
  let mut accTy : Term := tys[n - 1]!
  let mut accPat : Term := ids[n - 1]!
  for revI in [1:n] do
    let idx := n - 1 - revI
    let id := ids[idx]!
    let ty := tys[idx]!
    if stxMentionsIdent accTy.raw id then
      accTy ← `(Sigma (fun ($id : $ty) => $accTy))
      accPat ← `(⟨$id, $accPat⟩)
    else
      accTy ← `($ty × $accTy)
      accPat ← `(($id, $accPat))
  return (accTy, accPat)

private structure ExpandedMtSpec where
  extraOpt?   : Option Term
  specType    : Term
  binderPat   : Term
  tidId       : Ident
  eId         : Ident
  rbId        : Ident
  rb'Id       : Ident
  modeTerm    : Term
  progTerm    : Term
  calleeTerm  : Term
  exclMonTerm : Term
  traceTerm   : Term
  maskOkBody  : Term
  stackBody   : Term
  prePureBody : Term
  preBody     : Term
  postBody    : Term

private def expandMtSpecBody
    (outerNames : Array Name)
    (defaultExtra? : Option Term)
    (abiArgs : Array (TSyntax `mtAbiArg))
    (retOpt? : Option (TSyntax `mtAbiRetSpec))
    (ghostQuants : Array (TSyntax `mtGhostQuant))
    (clauses : Array (TSyntax `mtSpecClause)) : MacroM ExpandedMtSpec := do
  let tidId := mkIdent `tid
  let eId := mkIdent `E
  let rbId := mkIdent `rb
  let rb'Id := mkIdent `rb'
  let mut binderIds : Array Ident := #[]
  let mut binderTypes : Array Term := #[]
  let mut abiArgNames : Array Name := #[]
  let mut userNames : Array Name := outerNames
  let mut regEqs : Array Term := #[]
  let mut abiPreSpatial : Array Term := #[]
  let mut abiPostSpatial : Array Term := #[]
  let mut slots : MtAbiSlotState := {}
  for a in abiArgs do
    match a with
    | `(mtAbiArg| _ : $ty:term @ $reg:term := $val:term) =>
      let (_, eqs, preSp, postSp, nextSlots) ← expandAbiParam rbId rb'Id val ty (some reg) slots
      regEqs := regEqs ++ eqs
      abiPreSpatial := abiPreSpatial ++ preSp
      abiPostSpatial := abiPostSpatial ++ postSp
      slots := nextSlots
    | `(mtAbiArg| _ : $ty:term := $val:term) =>
      let (_, eqs, preSp, postSp, nextSlots) ← expandAbiParam rbId rb'Id val ty none slots
      regEqs := regEqs ++ eqs
      abiPreSpatial := abiPreSpatial ++ preSp
      abiPostSpatial := abiPostSpatial ++ postSp
      slots := nextSlots
    | `(mtAbiArg| _ : $ty:term) =>
      let (_, _, _, _, nextSlots) ← expandAbiParam rbId rb'Id (← `(0#64)) ty none slots
      slots := nextSlots
    | `(mtAbiArg| $[$xs:ident]* : $ty:term @ $reg:term) =>
      for x in xs do
        let (some leanTy, eqs, preSp, postSp, nextSlots) ←
          expandAbiParam rbId rb'Id x ty (some reg) slots
          | Macro.throwUnsupported
        binderIds := binderIds.push x
        binderTypes := binderTypes.push leanTy
        abiArgNames := abiArgNames.push x.getId
        userNames := userNames.push x.getId
        regEqs := regEqs ++ eqs
        abiPreSpatial := abiPreSpatial ++ preSp
        abiPostSpatial := abiPostSpatial ++ postSp
        slots := nextSlots
    | `(mtAbiArg| $[$xs:ident]* : $ty:term) =>
      for x in xs do
        let (some leanTy, eqs, preSp, postSp, nextSlots) ←
          expandAbiParam rbId rb'Id x ty none slots
          | Macro.throwUnsupported
        binderIds := binderIds.push x
        binderTypes := binderTypes.push leanTy
        abiArgNames := abiArgNames.push x.getId
        userNames := userNames.push x.getId
        regEqs := regEqs ++ eqs
        abiPreSpatial := abiPreSpatial ++ preSp
        abiPostSpatial := abiPostSpatial ++ postSp
        slots := nextSlots
    | _ => Macro.throwUnsupported
  for q in ghostQuants do
    let gbs : Array (TSyntax `mtGhostBinder) ← match q with
      | `(mtGhostQuant| ∀ $[$gbs:mtGhostBinder]*) => pure gbs
      | `(mtGhostQuant| forall $[$gbs:mtGhostBinder]*) => pure gbs
      | _ => Macro.throwUnsupported
    let (ids, tys) ← parseGhostBinders gbs
    binderIds := binderIds ++ ids
    binderTypes := binderTypes ++ tys
    for x in ids do userNames := userNames.push x.getId
  let (gTy, bPat) ← mkDependentTupleTypeAndPat binderIds binderTypes
  let retSpec? ← parseRetSpec? retOpt?
  let retTypeAndReg? := retSpec?.map fun (_, ty, r?) => (ty, r?)
  let retId? := retSpec?.bind fun (id?, _, _) => id?
  let mut modeOpt? : Option Term := none
  let mut progOpt? : Option Term := none
  let mut extraOpt? : Option Term := none
  -- Pre-scan for `extra` so `arg`/`ret` clauses can appear in any order relative to `extra`.
  for c in clauses do
    if let `(mtSpecClause| $kw:ident $sp:term) := c then
      if kw.getId.toString == "extra" then
        if extraOpt?.isSome then Macro.throwErrorAt kw "duplicate 'extra' clause"
        extraOpt? := some sp
  let mut calleeOpt? : Option Term := none
  let mut exclMonOpt? : Option Term := none
  let mut traceOpt? : Option Term := none
  let mut stackOpt? : Option Term := none
  let mut maskAtoms : Array Term := #[]
  let mut preGuards : Array Term := #[]
  let mut preArgWf : Array Term := #[]
  let mut preConds : Array Term := #[]
  let mut preArgSpatial : Array Term := #[]
  let mut preUserSpatial : Array Term := #[]
  let mut postArgWf : Array Term := #[]
  let mut postUserPure : Array Term := #[]
  let mut postArgSpatial : Array Term := #[]
  let mut postUserSpatial : Array Term := #[]
  let mut typedArgs : Array Name := #[]
  let mut hasRetClause : Bool := false
  let mut postExists : Array (Ident × Term) := #[]
  let mut specLets : Array (Ident × Option Term × Term) := #[]
  for c in clauses do
    match c with
    | `(mtSpecClause| mask_contains $m:term) =>
      maskAtoms := maskAtoms.push (← `($m ⊆ $eId))
    | `(mtSpecClause| mask_cond $p:term) =>
      maskAtoms := maskAtoms ++ collectAndAtoms 32 p
    | `(mtSpecClause| excl_mon $em:ident) =>
      if exclMonOpt?.isSome then Macro.throwErrorAt em "duplicate 'excl_mon' clause"
      match em.getId.toString with
      | "none" => exclMonOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.ExclMonMode.none))
      | "clobber" => exclMonOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.ExclMonMode.clobber))
      | "arbitrary" => exclMonOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.ExclMonMode.arbitrary))
      | other =>
        Macro.throwErrorAt em
          s!"unknown 'excl_mon' mode '{other}'; expected 'none', 'clobber', or 'arbitrary'"
    | `(mtSpecClause| later_credit $n:term) =>
      preUserSpatial := preUserSpatial.push (← `(£ $n))
    | `(mtSpecClause| later_credit) =>
      preUserSpatial := preUserSpatial.push (← `(£ 1))
    | `(mtSpecClause| stack16) =>
      if stackOpt?.isSome then Macro.throwErrorAt c "duplicate 'stack' / 'stack_bytes' clause"
      stackOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.StackMode.uninit 16))
    | `(mtSpecClause| stack32) =>
      if stackOpt?.isSome then Macro.throwErrorAt c "duplicate 'stack' / 'stack_bytes' clause"
      stackOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.StackMode.uninit 32))
    | `(mtSpecClause| stack_bytes $len:term) =>
      if stackOpt?.isSome then Macro.throwErrorAt c "duplicate 'stack' / 'stack_bytes' clause"
      stackOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.StackMode.bytes $len))
    | `(mtSpecClause| guard $p:term)
    | `(mtSpecClause| requires_pure $p:term) =>
      preGuards := preGuards ++ collectAndAtoms 32 p
    | `(mtSpecClause| requires_cond $_:str : $p:term)
    | `(mtSpecClause| requires_cond $p:term)
    | `(mtSpecClause| view_shift $p:term) =>
      preConds := preConds ++ collectAndAtoms 32 p
    | `(mtSpecClause| requires $sp:term) =>
      preUserSpatial := preUserSpatial.push sp
    | `(mtSpecClause| preserves $sp:term) =>
      preUserSpatial := preUserSpatial.push sp
      postUserSpatial := postUserSpatial.push sp
    | `(mtSpecClause| ensures $sp:term) =>
      postUserSpatial := postUserSpatial.push sp
    | `(mtSpecClause| ensures_pure $p:term) =>
      postUserPure := postUserPure ++ collectAndAtoms 32 p
    | `(mtSpecClause| returns $r:term) =>
      let rEqs ← expandAbiReturn rb'Id retTypeAndReg? r
      postUserPure := postUserPure ++ rEqs
    | `(mtSpecClause| exists $[$gbs:mtGhostBinder]*) =>
      let (ids, tys) ← parseGhostBinders gbs
      for i in [0:ids.size] do
        postExists := postExists.push (ids[i]!, tys[i]!)
    | `(mtSpecClause| let $id:ident : $ty:term := $val:term) =>
      specLets := specLets.push (id, some ty, val)
    | `(mtSpecClause| let $id:ident := $val:term) =>
      specLets := specLets.push (id, none, val)
    | `(mtSpecClause| $kw:ident $x:ident : $mode:ident $args:term* ⇝ $posts:term*)
    | `(mtSpecClause| $kw:ident $x:ident : $mode:ident $args:term* ~> $posts:term*) =>
      if kw.getId != `arg then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'arg'"
      if !abiArgNames.contains x.getId then
        Macro.throwErrorAt x s!"`arg {x.getId}` does not name an ABI parameter of `fn% (...)`"
      if typedArgs.contains x.getId then
        Macro.throwErrorAt x s!"duplicate `arg` clause for '{x.getId}'"
      typedArgs := typedArgs.push x.getId
      let l ← lowerRefinementClause (extraOpt? <|> defaultExtra?) x mode args posts false
      preArgWf := preArgWf ++ l.preWf
      preArgSpatial := preArgSpatial ++ l.pre
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(mtSpecClause| $kw:ident $x:ident : $mode:ident $args:term*) =>
      if kw.getId != `arg then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'arg'"
      if !abiArgNames.contains x.getId then
        Macro.throwErrorAt x s!"`arg {x.getId}` does not name an ABI parameter of `fn% (...)`"
      if typedArgs.contains x.getId then
        Macro.throwErrorAt x s!"duplicate `arg` clause for '{x.getId}'"
      typedArgs := typedArgs.push x.getId
      let l ← lowerRefinementClause (extraOpt? <|> defaultExtra?) x mode args #[] false
      preArgWf := preArgWf ++ l.preWf
      preArgSpatial := preArgSpatial ++ l.pre
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(mtSpecClause| $kw:ident : $mode:ident $args:term*) =>
      if kw.getId != `ret then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'ret'"
      let some rid := retId?
        | Macro.throwErrorAt c "`ret` clause requires a named return in the header, e.g. `: (ret : ptr)`"
      if hasRetClause then
        Macro.throwErrorAt c "duplicate `ret` clause"
      hasRetClause := true
      let l ← lowerRefinementClause (extraOpt? <|> defaultExtra?) rid mode args #[] true
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(mtSpecClause| $kw:ident $r:term ⇝ $r':term)
    | `(mtSpecClause| $kw:ident $r:term ~> $r':term) =>
      if kw.getId != `env then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'env'"
      preUserSpatial := preUserSpatial.push r
      postUserSpatial := postUserSpatial.push r'
    | `(mtSpecClause| $kw:ident $sp:term) =>
      match kw.getId.toString with
      | "env" =>
        preUserSpatial := preUserSpatial.push sp
        postUserSpatial := postUserSpatial.push sp
      | "mode" =>
        if modeOpt?.isSome then Macro.throwErrorAt kw "duplicate 'mode' clause"
        modeOpt? := some sp
      | "prog" =>
        if progOpt?.isSome then Macro.throwErrorAt kw "duplicate 'prog' clause"
        progOpt? := some sp
      | "extra" =>
        pure () -- handled in pre-scan above
      | "mask" =>
        maskAtoms := maskAtoms.push (← `($eId = $sp))
      | "tpidr" =>
        preUserSpatial := preUserSpatial.push (← `(AtomSep.MtIris.tpidrOwnAt $tidId .discard $sp))
      | "stack" =>
        if stackOpt?.isSome then Macro.throwErrorAt kw "duplicate 'stack' / 'stack_bytes' clause"
        stackOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.StackMode.uninit $sp))
      | "callee" =>
        if calleeOpt?.isSome then Macro.throwErrorAt kw "duplicate 'callee' clause"
        match sp with
        | `($cm:ident) =>
          match cm.getId.toString with
          | "aapcs64" => calleeOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.CalleeMode.aapcs64))
          | "exact" | "exactRegs" =>
            calleeOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.CalleeMode.exactRegs))
          | other =>
            Macro.throwErrorAt cm s!"unknown 'callee' mode '{other}'; expected 'aapcs64' or 'exact'"
        | _ => Macro.throwErrorAt sp "expected 'aapcs64' or 'exact' after 'callee'"
      | "trace" =>
        if traceOpt?.isSome then Macro.throwErrorAt kw "duplicate 'trace' clause"
        match sp with
        | `($tm:ident) =>
          match tm.getId.toString with
          | "erased" => traceOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.TraceMode.erased))
          | "none" => traceOpt? := some (← `(ProofLib.Arm64.Concurrent.Dsl.TraceMode.none))
          | other =>
            Macro.throwErrorAt tm s!"unknown 'trace' mode '{other}'; expected 'erased' or 'none'"
        | _ => Macro.throwErrorAt sp "expected 'erased' or 'none' after 'trace'"
      | other =>
        Macro.throwErrorAt kw
          s!"unknown spec clause '{other}'; expected 'mode', 'prog', 'extra', 'mask', 'callee', \
            'trace', 'tpidr', or 'env'"
    | _ => Macro.throwUnsupported
  let substAmbient (withRb' : Bool) (t : Term) : Term :=
    let t1 := if userNames.contains `tid then t else replaceIdentInTerm `tid tidId t
    let t2 := if userNames.contains `E then t1 else replaceIdentInTerm `E eId t1
    let t3 := if userNames.contains `rb then t2 else replaceIdentInTerm `rb rbId t2
    if withRb' && !userNames.contains `rb' then replaceIdentInTerm `rb' rb'Id t3 else t3
  let maskRaw ← match (← foldAndRight maskAtoms) with
    | some m => pure m
    | none => `(True)
  let maskOkBody := substAmbient false (← wrapUsedLets specLets maskRaw)
  let stackRaw ← match stackOpt? with
    | some s => pure s
    | none => `(ProofLib.Arm64.Concurrent.Dsl.StackMode.none)
  let stackBody ← wrapUsedLets specLets stackRaw
  let prePureAtoms := preGuards ++ regEqs ++ preArgWf ++ preConds
  let prePureRaw ← match (← foldAndRight prePureAtoms) with
    | some p => pure p
    | none => `(True)
  let prePureBody := substAmbient false (← wrapUsedLets specLets prePureRaw)
  let preSpatial := abiPreSpatial ++ preArgSpatial ++ preUserSpatial
  let preInner ← mkIpropBody #[] preSpatial
  let preBody := substAmbient false (← wrapUsedLets specLets preInner)
  let (retAccess?, retCanon) ← match retSpec? with
    | some (some retId, retTy, regOverride?) =>
      let (retAccess, canon) ← expandAbiReturnAccess rb'Id retTy regOverride?
      pure (some (retId, retAccess), canon)
    | _ => pure (none, #[])
  let postPure := retCanon ++ postArgWf ++ postUserPure
  let postSpatial := abiPostSpatial ++ postArgSpatial ++ postUserSpatial
  let mut postInner ← mkIpropBody postPure postSpatial
  for (x, ty) in postExists.reverse do
    postInner ← `(iprop(∃ ($x:ident : $ty), $postInner))
  let postWithLets ← wrapUsedLets specLets postInner
  let postWithRet := match retAccess? with
    | some (retId, retAccess) => replaceIdentInTerm retId.getId retAccess postWithLets
    | none => postWithLets
  let postBody := substAmbient true postWithRet
  let modeTerm ← match modeOpt? with | some m => pure m | none => `(AtomSep.MtIris.WpMode.div)
  let progTerm ← match progOpt? with | some p => pure p | none => `(Arm64.Program.pureMem)
  let calleeTerm ← match calleeOpt? with
    | some cm => pure cm | none => `(ProofLib.Arm64.Concurrent.Dsl.CalleeMode.aapcs64)
  let exclMonTerm ← match exclMonOpt? with
    | some em => pure em | none => `(ProofLib.Arm64.Concurrent.Dsl.ExclMonMode.none)
  let traceTerm ← match traceOpt? with
    | some tm => pure tm | none => `(ProofLib.Arm64.Concurrent.Dsl.TraceMode.erased)
  return {
    extraOpt?, specType := gTy, binderPat := bPat,
    tidId, eId, rbId, rb'Id,
    modeTerm, progTerm, calleeTerm, exclMonTerm, traceTerm,
    maskOkBody, stackBody, prePureBody, preBody, postBody
  }

private def mkMtSpecStructTerm (e : ExpandedMtSpec) : MacroM Term := do
  let extraTy ← match e.extraOpt? with | some ex => pure ex | none => `(_)
  `(
    ({ mode    := $(e.modeTerm)
       prog    := $(e.progTerm)
       callee  := $(e.calleeTerm)
       exclMon := $(e.exclMonTerm)
       trace   := $(e.traceTerm)
       maskOk  := fun $(e.binderPat) $(e.eId) => $(e.maskOkBody)
       stack   := fun $(e.binderPat) => $(e.stackBody)
       prePure := fun $(e.binderPat) $(e.tidId) $(e.eId) $(e.rbId) => $(e.prePureBody)
       pre     := fun $(e.binderPat) $(e.tidId) $(e.eId) $(e.rbId) => $(e.preBody)
       post    := fun $(e.binderPat) $(e.tidId) $(e.eId) $(e.rbId) $(e.rb'Id) => $(e.postBody) }
      : ProofLib.Arm64.Concurrent.Dsl.MtFnSpec $extraTy ($(e.specType)))
  )

private def expandMtSpecCmd
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (expose? : Option (TSyntax ``mtSpecExpose))
    (vis? : Option (TSyntax ``mtSpecVis))
    (abbrev? : Option (TSyntax ``mtSpecAbbrev))
    (name : Ident)
    (outerBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (abiArgs : Array (TSyntax `mtAbiArg))
    (retOpt? : Option (TSyntax `mtAbiRetSpec))
    (ghostQuants : Array (TSyntax `mtGhostQuant))
    (clauses : Array (TSyntax `mtSpecClause)) : MacroM Command := do
  let mut outerNames : Array Name := #[]
  let mut outerMentionsExtra := false
  for ob in outerBinders do
    outerNames := outerNames ++ collectBracketedBinderNames ob
    if stxMentionsIdent ob.raw (mkIdent `Extra) then
      outerMentionsExtra := true
  let defaultExtra? : Option Term :=
    if outerNames.contains `Extra || outerMentionsExtra then some (mkIdent `Extra) else none
  let e ← expandMtSpecBody outerNames defaultExtra? abiArgs retOpt? ghostQuants clauses
  let extraOpt? : Option Term := e.extraOpt? <|> defaultExtra?
  let specTy := e.specType
  let valTerm ← mkMtSpecStructTerm { e with extraOpt? := extraOpt? }
  let isExpose := expose?.isSome
  let isAbbrev := abbrev?.isSome
  let visKind : String := match vis? with
    | some v => if (v.raw.reprint.getD "").trimAscii.toString == "private" then "private" else "public"
    | none => ""
  match extraOpt?, isExpose, visKind, isAbbrev with
  | some extraTy, false, "", false =>
    `($[$doc?:docComment]?
      def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, false, "", true =>
    `($[$doc?:docComment]?
      abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, false, "public", false =>
    `($[$doc?:docComment]?
      public def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, false, "public", true =>
    `($[$doc?:docComment]?
      public abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, false, "private", false =>
    `($[$doc?:docComment]?
      private def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, false, "private", true =>
    `($[$doc?:docComment]?
      private abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "", false =>
    `($[$doc?:docComment]?
      @[expose] def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "public", false =>
    `($[$doc?:docComment]?
      @[expose] public def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "private", false =>
    `($[$doc?:docComment]?
      @[expose] private def $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "", true =>
    `($[$doc?:docComment]?
      @[expose] abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "public", true =>
    `($[$doc?:docComment]?
      @[expose] public abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | some extraTy, true, "private", true =>
    `($[$doc?:docComment]?
      @[expose] private abbrev $name $[$outerBinders:bracketedBinder]* :
          ProofLib.Arm64.Concurrent.Dsl.MtFnSpec ($extraTy) ($specTy) := $valTerm)
  | none, false, "", false =>
    `($[$doc?:docComment]? def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, false, "", true =>
    `($[$doc?:docComment]? abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, false, "public", false =>
    `($[$doc?:docComment]? public def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, false, "public", true =>
    `($[$doc?:docComment]? public abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, false, "private", false =>
    `($[$doc?:docComment]? private def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, false, "private", true =>
    `($[$doc?:docComment]? private abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "", false =>
    `($[$doc?:docComment]? @[expose] def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "public", false =>
    `($[$doc?:docComment]? @[expose] public def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "private", false =>
    `($[$doc?:docComment]? @[expose] private def $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "", true =>
    `($[$doc?:docComment]? @[expose] abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "public", true =>
    `($[$doc?:docComment]? @[expose] public abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | none, true, "private", true =>
    `($[$doc?:docComment]? @[expose] private abbrev $name $[$outerBinders:bracketedBinder]* := $valTerm)
  | _, _, _, _ => Macro.throwUnsupported

/-- Top-level concurrent C/AAPCS64 specification command (`mt_c_spec`), mirroring `Specs.Dsl`'s
    `c_spec` and elaborating to a `ProofLib.Arm64.Concurrent.Dsl.MtFnSpec`. -/
syntax (docComment)? (mtSpecExpose)? (mtSpecVis)? (mtSpecAbbrev)? "mt_c_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(mtAbiArg, ",", ",", allowTrailingSep) ")"
    (mtAbiRetSpec)?
    (mtGhostQuant)*
    ("where")?
    manyIndent(mtSpecClause) : command

macro_rules
  | `($[$doc?:docComment]? $[$exp?:mtSpecExpose]? $[$vis?:mtSpecVis]? $[$abb?:mtSpecAbbrev]?
      mt_c_spec $name:ident $[$obs:bracketedBinder]*
      fn% ($args,*) $[$ret?:mtAbiRetSpec]? $[$qs:mtGhostQuant]* $[where]? $[$cs:mtSpecClause]*) =>
    expandMtSpecCmd doc? exp? vis? abb? name obs args.getElems ret? qs cs

/-- Top-level concurrent Rust specification command (`mt_rust_spec`); same DSL and expansion as
    `mt_c_spec`. -/
syntax (docComment)? (mtSpecExpose)? (mtSpecVis)? (mtSpecAbbrev)? "mt_rust_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(mtAbiArg, ",", ",", allowTrailingSep) ")"
    (mtAbiRetSpec)?
    (mtGhostQuant)*
    ("where")?
    manyIndent(mtSpecClause) : command

macro_rules
  | `($[$doc?:docComment]? $[$exp?:mtSpecExpose]? $[$vis?:mtSpecVis]? $[$abb?:mtSpecAbbrev]?
      mt_rust_spec $name:ident $[$obs:bracketedBinder]*
      fn% ($args,*) $[$ret?:mtAbiRetSpec]? $[$qs:mtGhostQuant]* $[where]? $[$cs:mtSpecClause]*) =>
    expandMtSpecCmd doc? exp? vis? abb? name obs args.getElems ret? qs cs

/-- Inline concurrent specification term macro (`mt_fn_spec%`), producing a `MtFnSpec` value
    usable directly inside `MtFnTriple`, `MtFnTripleWith`, `FnSpecAtMt`, interface `structure`
    fields, and higher-order callback specifications. -/
syntax (name := mtFnSpecTerm) "mt_fn_spec%"
    "fn%" "(" sepBy(mtAbiArg, ",", ",", allowTrailingSep) ")"
    (mtAbiRetSpec)?
    (mtGhostQuant)*
    ("where" withPosition((colGe mtSpecClause)*))? : term

macro_rules
  | `(mt_fn_spec% fn% ($args,*) $[$ret?:mtAbiRetSpec]? $[$qs:mtGhostQuant]*
      $[where $[$cs:mtSpecClause]*]?) => do
    let clauses := match cs with | some arr => arr | none => #[]
    let e ← expandMtSpecBody #[] none args.getElems ret? qs clauses
    mkMtSpecStructTerm e

end MtSpecDSL

end ProofLib.Arm64.Concurrent.Dsl
