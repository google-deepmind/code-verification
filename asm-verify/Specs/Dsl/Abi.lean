/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public import Specs.Dsl.Linux
public import Specs.Dsl.RustAbi
public import Specs.Dsl.Types

/-!
# Unified Functional Specification DSL (`Specs.Dsl.Abi`)

- **Role:** Opt-in library specification macro surface (`Lib::Specs`, `Role::Spec`, in
  `LIBRARY_SPEC_MODULES` and `SPEC_MACRO_SYNTAX_ALLOWLIST`, `0` `ProofLib` / `Iris` imports,
  `0` theorems).
- **Purpose:** Provides the unified `c_spec` / `rust_spec` commands (functional `Specs.Dsl.Spec α`)
  and `constant_time c_spec` / `constant_time rust_spec` commands (constant-time
  `Specs.Dsl.FnEncoding Layout Pub Sec Out`), sharing the exact same outer Lean `def` binders,
  `fn% (...)` AAPCS64/Rust ABI signatures (including stack-spilled arguments past `x7`),
  `∀ (...)` ghost quantifiers, return encoders (`RustAbi.*`, `decodeNiche64`), opt-in `SemType`
  refinement clauses (`arg`, `ret`, `env`, `exists`), and separation-logic Hoare clause lowering.
-/

set_option autoImplicit false

public section

namespace Specs.Dsl

open Arm64
open scoped Specs.Dsl

/-- Decode a niche-optimized 64-bit value (`0` = `none`, non-zero `v` = `some v`). -/
@[expose] def decodeNiche64 (r : BitVec 64) : Option (BitVec 64) :=
  if r = 0#64 then none else some r

/-! ## Specification Macro DSL (`c_spec` / `rust_spec`) -/

meta section SpecDSL

open Lean

/-- One ABI parameter inside `fn% (...)` of a `c_spec` / `rust_spec`:
    - `x : u64` / `p : ptr` / `n : usize` / `x : u32` / `x : u16` / `x : u8`
      (arguments `0..7` bind `x0..x7`; arguments `≥ 8` spill to 8-byte outgoing AAPCS64 stack
      slots `[sp + off, sp + off + 8)` with value points-to in `pre` and `memRegion 8`
      ownership returned in `post`)
    - `x : u128` / `x : i128` (AAPCS64 16-byte even-register alignment `(x_{2k}, x_{2k+1})`;
      spills to a 16-byte-aligned stack slot `[sp + off, sp + off + 16)` with `pointsTo128`
      in `pre` and `memRegion 16` in `post`, exhausting `NGRN := 8`)
    - `x : f32` / `x : f64` (independent SIMD/FP register counter `S0..S7` / `D0..D7`; spills
      to an 8-byte outgoing stack slot on the shared AAPCS64 `NSAA`)
    - `x : bool` / `x : rust_bool` / `x : bool32` / `x : bool64`
    - `x : sret` (binds `Reg.x8` without advancing argument slot index)
    - `x : sp` (binds `s0.sp` without advancing argument slot index)
    - `p : slice8 bs` / `p : slice64 ws` (fat pointer across 2 argument slots)
    - `x : u64 @ .x1` / `x : f32 @ 2#5` (explicit register binding without advancing slot counters)
    - `_ : u64 := expr` / `_ : u64 @ .x1 := expr` (pinned argument precondition)
    - `_ : u64` (skips the next argument slot) -/
declare_syntax_cat abiArg
syntax "_" ":" term:max "@" term ":=" term : abiArg
syntax "_" ":" term ":=" term : abiArg
syntax "_" ":" term : abiArg
syntax ident+ ":" term:max "@" term : abiArg
syntax ident+ ":" term : abiArg

/-- One parenthesized ghost binder inside `∀ (...)` / `forall (...)`. -/
declare_syntax_cat ghostBinder
syntax "(" ident+ ":" term ")" : ghostBinder

/-- Ghost quantifier group (`∀ (x y : T) (z : U)` or `forall (x : T)`). -/
declare_syntax_cat ghostQuant
syntax "∀" ghostBinder+ : ghostQuant
syntax "forall" ghostBinder+ : ghostQuant

/-- Constant-time `FnEncoding` header clause (`pub (u : T) ...`, `secret (k : T) ...`, or
    `output (out : T)`). Uses a leading `ident` checked at macro-expansion time so `pub`,
    `secret`, and `output` stay non-reserved identifiers across all Lean files. -/
declare_syntax_cat ctClause
syntax ident ghostBinder+ : ctClause

/-- Return specification on a `c_spec` / `rust_spec` header (`: u64`, `: (ret : u64)`, `: bool64`,
    `: option_u64`, `: pair_u64`, `: RustAbi.optionU64`, `: u64 @ .x3`, etc.). -/
declare_syntax_cat abiRetSpec
syntax ":" "(" ident ":" term ("@" term)? ")" : abiRetSpec
syntax ":" term:max ("@" term:max)? : abiRetSpec

/-- Clause in a `c_spec` or `rust_spec` body: freely mixes opt-in `SemType` refinement clauses
    (`arg`, `ret`, `env`, `exists`, `caveat`) with general Hoare-logic clauses (`requires`,
    `preserves`, `ensures`, `requires_cond`, `ensures_pure`, `returns`, `stack`, `on_panic`,
    `on_exit`, `on_oom`, `let`). -/
declare_syntax_cat specClause
syntax "load_addr " ident : specClause
syntax "valid_layout " ident " => " term : specClause
syntax "valid_layout " term : specClause
syntax "guard " term : specClause
syntax "requires_pure " term : specClause
syntax "requires_cond " str " : " term : specClause
syntax "requires_cond " term : specClause
syntax "requires " term : specClause
syntax "preserves " term : specClause
syntax "ensures " term : specClause
syntax "ensures_pure " term : specClause
syntax "returns " term : specClause
syntax "stack " term : specClause
syntax "stack16" : specClause
syntax "stack32" : specClause
syntax "let " ident (" : " term)? " := " term : specClause
syntax "panics_when " term : specClause
syntax "on_panic " term : specClause
syntax "on_exit " ident " => " term : specClause
syntax "on_exit " term : specClause
syntax "oom_when " term : specClause
syntax "on_oom " term : specClause
syntax "exists " "(" ident+ " : " term ")" : specClause
syntax "caveat " "[" ident "] " str " : " term : specClause
-- Non-reserved leading-ident clauses (`arg`, `ret`, `env`) so common C/Lean identifiers
-- like `arg`, `ret`, and `env` remain usable as parameter and variable names.
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)* " ⇝ " (colGt term:max)+) : specClause
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)* " ~> " (colGt term:max)+) : specClause
syntax withPosition(ident colGt ident " : " colGt ident (colGt term:max)*) : specClause
syntax withPosition(ident " : " colGt ident (colGt term:max)*) : specClause
syntax withPosition(ident colGt term " ⇝ " colGt term) : specClause
syntax withPosition(ident colGt term " ~> " colGt term) : specClause
syntax withPosition(ident colGt term) : specClause

private def gpRegDotTerm (idx : Nat) : MacroM Term := do
  match idx with
  | 0 => `(.x0)
  | 1 => `(.x1)
  | 2 => `(.x2)
  | 3 => `(.x3)
  | 4 => `(.x4)
  | 5 => `(.x5)
  | 6 => `(.x6)
  | 7 => `(.x7)
  | _ => Macro.throwError s!"ABI argument index {idx} exceeds register arguments x0..x7"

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
    register (`nsrn`, `0..8`), and next stacked argument byte offset above `sp` (`nsaa`). -/
private structure AbiSlotState where
  ngrn : Nat := 0
  nsrn : Nat := 0
  nsaa : Nat := 0

/-- Address term for an AAPCS64 stack-spilled argument slot at byte offset `off` above `s.sp`. -/
private def stackSlotAddr (s : Ident) (off : Nat) : MacroM Term := do
  if off == 0 then
    `(Arm64.CpuState.sp $s)
  else
    let offLit := Syntax.mkNumLit (toString off)
    `(Arm64.CpuState.sp $s + BitVec.ofNat 64 $offLit)

/-- Place one scalar GP AAPCS64 argument in `regOverride?`, GP register `x0..x7` (`ngrn < 8`),
    or an 8-byte outgoing stack slot at `sp + nsaa` (`ngrn ≥ 8`). -/
private def expandSingleArgSlot (regOverride? : Option Term) (slots : AbiSlotState)
    (mkReg : Term → MacroM Term) (mkStack : Nat → MacroM (Array Term × Array Term)) :
    MacroM (Array Term × Array Term × Array Term × AbiSlotState) := do
  match regOverride? with
  | some r => return (#[← mkReg r], #[], #[], slots)
  | none =>
    if slots.ngrn < 8 then
      let r ← gpRegDotTerm slots.ngrn
      return (#[← mkReg r], #[], #[], { slots with ngrn := slots.ngrn + 1 })
    else
      let off := slots.nsaa
      let (preSp, postSp) ← mkStack off
      return (#[], preSp, postSp, { slots with nsaa := off + 8 })

/-- Place one scalar SIMD/FP AAPCS64 argument in `regOverride?`, FP register `v0..v7`
    (`nsrn < 8`), or an 8-byte outgoing stack slot at `sp + nsaa` (`nsrn ≥ 8`). -/
private def expandSingleFpSlot (regOverride? : Option Term) (slots : AbiSlotState)
    (mkReg : Term → MacroM Term) (mkStack : Nat → MacroM (Array Term × Array Term)) :
    MacroM (Array Term × Array Term × Array Term × AbiSlotState) := do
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
    | "u32" | "i32" | "f32" => `(BitVec 32)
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

private def expandAbiParam (s0 sf : Ident) (x : Term) (ty : Term) (regOverride? : Option Term)
    (slots : AbiSlotState) :
    MacroM (Option Term × Array Term × Array Term × Array Term × AbiSlotState) := do
  let mkStack64 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr s0 off
    let af ← stackSlotAddr sf off
    return (#[← `(Specs.Dsl.pointsTo64 $a0 $val)], #[← `(Specs.Dsl.memRegion $af 8)])
  let mkStack32 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr s0 off
    let a0Pad ← stackSlotAddr s0 (off + 4)
    let af ← stackSlotAddr sf off
    return (#[← `(Specs.Dsl.pointsTo32 $a0 $val), ← `(Specs.Dsl.memRegion $a0Pad 4)],
            #[← `(Specs.Dsl.memRegion $af 8)])
  let mkStack16 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr s0 off
    let a0Pad ← stackSlotAddr s0 (off + 2)
    let af ← stackSlotAddr sf off
    return (#[← `(Specs.Dsl.pointsTo16 $a0 $val), ← `(Specs.Dsl.memRegion $a0Pad 6)],
            #[← `(Specs.Dsl.memRegion $af 8)])
  let mkStack8 (val : Term) (off : Nat) : MacroM (Array Term × Array Term) := do
    let a0 ← stackSlotAddr s0 off
    let a0Pad ← stackSlotAddr s0 (off + 1)
    let af ← stackSlotAddr sf off
    return (#[← `(Specs.Dsl.pointsTo8 $a0 $val), ← `(Specs.Dsl.memRegion $a0Pad 7)],
            #[← `(Specs.Dsl.memRegion $af 8)])
  match ty with
  | `($id:ident) =>
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for 128-bit parameter type '{id.getId}'"
      let aligned := if slots.ngrn % 2 == 1 then slots.ngrn + 1 else slots.ngrn
      if aligned + 1 < 8 then
        let rLo ← gpRegDotTerm aligned
        let rHi ← gpRegDotTerm (aligned + 1)
        let eqLo ← `(Arm64.CpuState.readReg64 $s0 $rLo = ($x).extractLsb' 0 64)
        let eqHi ← `(Arm64.CpuState.readReg64 $s0 $rHi = ($x).extractLsb' 64 64)
        return (some (← `(BitVec 128)), #[eqLo, eqHi], #[], #[], { slots with ngrn := aligned + 2 })
      else
        let off := ((slots.nsaa + 15) / 16) * 16
        let a0 ← stackSlotAddr s0 off
        let af ← stackSlotAddr sf off
        return (some (← `(BitVec 128)), #[],
          #[← `(Specs.Dsl.pointsTo128 $a0 $x)],
          #[← `(Specs.Dsl.memRegion $af 16)],
          { slots with ngrn := 8, nsaa := off + 16 })
    | "f32" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleFpSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readVReg32 $s0 $r = $x)) (mkStack32 x)
      return (some (← `(BitVec 32)), eqs, preSp, postSp, nextSlots)
    | "f64" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleFpSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readVReg64 $s0 $r = $x)) (mkStack64 x)
      return (some (← `(BitVec 64)), eqs, preSp, postSp, nextSlots)
    | "u64" | "i64" | "usize" | "isize" | "ptr" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $x)) (mkStack64 x)
      return (some (← `(BitVec 64)), eqs, preSp, postSp, nextSlots)
    | "u32" | "i32" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg32 $s0 $r = $x)) (mkStack32 x)
      return (some (← `(BitVec 32)), eqs, preSp, postSp, nextSlots)
    | "u16" | "i16" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `((Arm64.CpuState.readReg32 $s0 $r).truncate 16 = $x)) (mkStack16 x)
      return (some (← `(BitVec 16)), eqs, preSp, postSp, nextSlots)
    | "u8" | "i8" =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `((Arm64.CpuState.readReg32 $s0 $r).truncate 8 = $x)) (mkStack8 x)
      return (some (← `(BitVec 8)), eqs, preSp, postSp, nextSlots)
    | "bool" =>
      let b8 ← `(if $x then 1#8 else 0#8)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `((Arm64.CpuState.readReg32 $s0 $r).truncate 8 = $b8)) (mkStack8 b8)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "rust_bool" =>
      let b32 ← `(if $x then 1#32 else 0#32)
      let b8 ← `(if $x then 1#8 else 0#8)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg32 $s0 $r = $b32)) (mkStack8 b8)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "bool32" =>
      let b32 ← `(if $x then 1#32 else 0#32)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg32 $s0 $r = $b32)) (mkStack32 b32)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "bool64" =>
      let b64 ← `(if $x then 1#64 else 0#64)
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = if $x then 1 else 0)) (mkStack64 b64)
      return (some (← `(Bool)), eqs, preSp, postSp, nextSlots)
    | "sret" =>
      let r ← match regOverride? with | some r => pure r | none => `(.x8)
      let eq ← `(Arm64.CpuState.readReg64 $s0 $r = $x)
      return (some (← `(BitVec 64)), #[eq], #[], #[], slots)
    | "sp" =>
      if regOverride?.isSome then
        Macro.throwError "Explicit register override is not supported for 'sp' binders"
      let eq ← `(Arm64.CpuState.sp $s0 = $x)
      return (some (← `(BitVec 64)), #[eq], #[], #[], slots)
    | "slice8" | "slice64" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for fat-pointer slice binders '{ty}'"
      let p0 ← `(($x).1)
      let p1 ← `(($x).2)
      let (eq0, pre0, post0, slots1) ← expandSingleArgSlot none slots
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $p0)) (mkStack64 p0)
      let (eq1, pre1, post1, slots2) ← expandSingleArgSlot none slots1
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $p1)) (mkStack64 p1)
      return (some (← `(BitVec 64 × BitVec 64)), eq0 ++ eq1, pre0 ++ pre1, post0 ++ post1, slots2)
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI parameter type '{other}'; expected u8, i8, u16, i16, u32, i32, u64, i64, \
          u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, bool64, sret, sp, \
          slice8, or slice64 \
          (use `(ghost {x.raw.reprint.getD "x"} : {other})` for ghost parameters)"
  | `($fn:ident $listArg:term) =>
    match fn.getId.toString with
    | "slice8" | "slice64" | "slice_ptr" =>
      if regOverride?.isSome then
        Macro.throwError s!"Explicit register override is not supported for fat-pointer slice binders '{ty}'"
      let lenBv ← `(BitVec.ofNat 64 ($listArg).length)
      let (eq0, pre0, post0, slots1) ← expandSingleArgSlot none slots
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $x)) (mkStack64 x)
      let (eq1, pre1, post1, slots2) ← expandSingleArgSlot none slots1
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $lenBv)) (mkStack64 lenBv)
      return (some (← `(BitVec 64)), eq0 ++ eq1, pre0 ++ pre1, post0 ++ post1, slots2)
    | _ =>
      let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
        (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $x)) (mkStack64 x)
      return (some ty, eqs, preSp, postSp, nextSlots)
  | _ =>
    let (eqs, preSp, postSp, nextSlots) ← expandSingleArgSlot regOverride? slots
      (fun r => `(Arm64.CpuState.readReg64 $s0 $r = $x)) (mkStack64 x)
    return (some ty, eqs, preSp, postSp, nextSlots)

private def expandAbiReturn (sf : Ident) (retSpec? : Option (Term × Option Term))
    (retExpr : Term) : MacroM (Array Term) := do
  let (retTyRaw, regOverride?) ← match retSpec? with
    | some p => pure p
    | none => pure (← `(u64), none)
  let retTy := match retTyRaw with
    | `(($inner)) => inner
    | t => t
  let r ← match regOverride? with
    | some reg => pure reg
    | none => `(.x0)
  match retTy with
  | `($id:ident) =>
    if id.getId.getRoot == `RustAbi then
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for Rust ABI return encoder '{retTy}'"
      let enc := mkIdentFrom id (`Specs.Dsl ++ id.getId)
      return #[← `(Specs.Dsl.RustAbi.RetEnc.holds $enc $sf $retExpr)]
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwErrorAt id s!"Explicit register override is not supported for 128-bit return type '{id.getId}'"
      return #[← `(Arm64.CpuState.readReg64 $sf .x0 = ($retExpr).extractLsb' 0 64),
               ← `(Arm64.CpuState.readReg64 $sf .x1 = ($retExpr).extractLsb' 64 64)]
    | "f32" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return #[← `(Arm64.CpuState.readVReg32 $sf $vr = $retExpr)]
    | "f64" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return #[← `(Arm64.CpuState.readVReg64 $sf $vr = $retExpr)]
    | "u64" | "i64" | "usize" | "isize" | "ptr" | "void" | "unit" =>
      return #[← `(Arm64.CpuState.readReg64 $sf $r = $retExpr)]
    | "u32" | "i32" =>
      return #[← `(Arm64.CpuState.readReg32 $sf $r = $retExpr)]
    | "u16" | "i16" =>
      return #[← `((Arm64.CpuState.readReg32 $sf $r).truncate 16 = $retExpr)]
    | "u8" | "i8" =>
      return #[← `((Arm64.CpuState.readReg32 $sf $r).truncate 8 = $retExpr)]
    | "bool" =>
      return #[← `((Arm64.CpuState.readReg32 $sf $r).truncate 8 = if $retExpr then 1#8 else 0#8)]
    | "bool32" | "rust_bool" =>
      return #[← `(Arm64.CpuState.readReg32 $sf $r = if $retExpr then 1#32 else 0#32)]
    | "bool64" =>
      return #[← `(Arm64.CpuState.readReg64 $sf $r = if $retExpr then 1 else 0)]
    | "pair_u64" | "result_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($a, $b)) =>
        return #[← `(Arm64.CpuState.readReg64 $sf .x0 = $a), ← `(Arm64.CpuState.readReg64 $sf .x1 = $b)]
      | _ =>
        return #[← `(Arm64.CpuState.readReg64 $sf .x0 = ($retExpr).1), ← `(Arm64.CpuState.readReg64 $sf .x1 = ($retExpr).2)]
    | "option_u64" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($disc, $payload)) =>
        return #[← `(Arm64.CpuState.readReg32 $sf .x0 = $disc), ← `(Arm64.CpuState.readReg64 $sf .x1 = $payload)]
      | _ =>
        return #[← `(Arm64.CpuState.readReg32 $sf .x0 = ($retExpr).1), ← `(Arm64.CpuState.readReg64 $sf .x1 = ($retExpr).2)]
    | "option_u8" =>
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for multi-register return type '{retTy}'"
      match retExpr with
      | `(($disc, $payload)) =>
        return #[← `(Arm64.CpuState.readReg32 $sf .x0 = $disc), ← `((Arm64.CpuState.readReg32 $sf .x1).truncate 8 = $payload)]
      | _ =>
        return #[← `(Arm64.CpuState.readReg32 $sf .x0 = ($retExpr).1),
                 ← `((Arm64.CpuState.readReg32 $sf .x1).truncate 8 = ($retExpr).2)]
    | "niche_u64" =>
      return #[← `(Specs.Dsl.decodeNiche64 (Arm64.CpuState.readReg64 $sf $r) = $retExpr)]
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI return type '{other}'; expected u8, i8, u16, i16, u32, i32, u64, i64, \
          u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, bool64, pair_u64, \
          result_u64, option_u64, option_u8, niche_u64, or a `RustAbi.*` encoder"
  | `($fn:ident $args:term*) =>
    if fn.getId.getRoot == `RustAbi then
      if let some reg := regOverride? then
        Macro.throwError s!"Explicit register override '@ {reg}' is not supported for Rust ABI return encoder '{retTy}'"
      let encFn := mkIdentFrom fn (`Specs.Dsl ++ fn.getId)
      let mut enc : Term := encFn
      for a in args do
        enc ← `($enc $a)
      return #[← `(Specs.Dsl.RustAbi.RetEnc.holds $enc $sf $retExpr)]
    return #[← `(Arm64.CpuState.readReg64 $sf $r = $retExpr)]
  | _ =>
    return #[← `(Arm64.CpuState.readReg64 $sf $r = $retExpr)]

private def expandAbiReturnAccess (sf : Ident) (retTy : Term) (regOverride? : Option Term) :
    MacroM (Term × Array Term) := do
  let r ← match regOverride? with
    | some reg => pure reg
    | none => `(.x0)
  match retTy with
  | `($id:ident) =>
    if id.getId.getRoot == `RustAbi then
      Macro.throwErrorAt id
        s!"Rust ABI return encoder '{id.getId}' cannot be used with a named return binder; \
          use an unnamed return type with `returns <Option/Except value>`"
    match id.getId.toString with
    | "u128" | "i128" =>
      if regOverride?.isSome then
        Macro.throwErrorAt id s!"Explicit register override is not supported for 128-bit return type '{id.getId}'"
      return (← `(Arm64.CpuState.readReg64 $sf .x1 ++ Arm64.CpuState.readReg64 $sf .x0), #[])
    | "f32" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return (← `(Arm64.CpuState.readVReg32 $sf $vr), #[])
    | "f64" =>
      let vr ← match regOverride? with | some reg => pure reg | none => `(0#5)
      return (← `(Arm64.CpuState.readVReg64 $sf $vr), #[])
    | "u64" | "i64" | "usize" | "isize" | "ptr" | "void" | "unit" =>
      return (← `(Arm64.CpuState.readReg64 $sf $r), #[])
    | "u32" | "i32" =>
      return (← `(Arm64.CpuState.readReg32 $sf $r), #[])
    | "u16" | "i16" =>
      return (← `((Arm64.CpuState.readReg32 $sf $r).truncate 16), #[])
    | "u8"  | "i8"  =>
      return (← `((Arm64.CpuState.readReg32 $sf $r).truncate 8), #[])
    | "bool" =>
      let access ← `((Arm64.CpuState.readReg32 $sf $r).truncate 8 != 0#8)
      let canon ← `((Arm64.CpuState.readReg32 $sf $r).truncate 8 = if $access then 1#8 else 0#8)
      return (access, #[canon])
    | "bool32" | "rust_bool" =>
      let access ← `((Arm64.CpuState.readReg32 $sf $r) != 0#32)
      let canon ← `(Arm64.CpuState.readReg32 $sf $r = if $access then 1#32 else 0#32)
      return (access, #[canon])
    | "bool64" =>
      let access ← `((Arm64.CpuState.readReg64 $sf $r) != 0#64)
      let canon ← `(Arm64.CpuState.readReg64 $sf $r = if $access then 1 else 0)
      return (access, #[canon])
    | "niche_u64" =>
      return (← `(Specs.Dsl.decodeNiche64 (Arm64.CpuState.readReg64 $sf $r)), #[])
    | "pair_u64" | "result_u64" =>
      return (← `((Arm64.CpuState.readReg64 $sf .x0, Arm64.CpuState.readReg64 $sf .x1)), #[])
    | "option_u64" =>
      return (← `((Arm64.CpuState.readReg32 $sf .x0, Arm64.CpuState.readReg64 $sf .x1)), #[])
    | "option_u8" =>
      return (← `((Arm64.CpuState.readReg32 $sf .x0, (Arm64.CpuState.readReg32 $sf .x1).truncate 8)), #[])
    | other =>
      Macro.throwErrorAt id
        s!"unknown ABI return type '{other}'; expected u8, i8, u16, i16, u32, i32, u64, i64, \
          u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, bool64, pair_u64, \
          result_u64, option_u64, option_u8, or niche_u64"
  | _ => return (← `(Arm64.CpuState.readReg64 $sf $r), #[])

private def replaceIdentInStx (target : Name) (replacement : Syntax) : Nat → Syntax → Syntax
  | 0, stx => stx
  | _ + 1, stx@(Syntax.ident info rawVal val preresolved) =>
    if val == target then
      replacement
    else if val.getRoot == target then
      match replacement with
      | Syntax.ident _ _ repName _ =>
        let view := extractMacroScopes repName
        Syntax.ident info rawVal ({ view with name := val.replacePrefix target view.name }.review) preresolved
      | _ =>
        match val with
        | Name.str p field =>
          if p == target then
            Syntax.node info ``Lean.Parser.Term.proj
              #[replacement, mkAtom ".", mkIdent (Name.mkSimple field)]
          else stx
        | _ => stx
    else
      stx
  | fuel + 1, Syntax.node info kind args =>
    if kind == ``Lean.Parser.Term.proj && args.size ≥ 3 then
      Syntax.node info kind (args.set! 0 (replaceIdentInStx target replacement fuel args[0]!))
    else
      Syntax.node info kind (args.map (replaceIdentInStx target replacement fuel))
  | _ + 1, stx => stx

private def replaceIdentInTerm (target : Name) (replacement : Term) (t : Term) : Term :=
  ⟨replaceIdentInStx target replacement.raw 64 t.raw⟩

private def collectSepConjAtoms : Nat → Term → Array Term
  | 0, t => #[t]
  | fuel + 1, t =>
    match t with
    | `($a ∗ $b) => collectSepConjAtoms fuel a ++ collectSepConjAtoms fuel b
    | _ => #[t]

private def collectAndAtoms : Nat → Term → Array Term
  | 0, t => #[t]
  | fuel + 1, t =>
    match t with
    | `($a ∧ $b) => collectAndAtoms fuel a ++ collectAndAtoms fuel b
    | _ => #[t]

private def foldSepConjRight (ts : Array Term) : MacroM Term := do
  match ts.toList.reverse with
  | [] => `(Specs.Dsl.SepProp.emp)
  | last :: revInit =>
    revInit.foldlM (fun acc t => `(Specs.Dsl.SepProp.sepConj $t $acc)) last

private def foldAndRight (ts : Array Term) : MacroM (Option Term) := do
  match ts.toList.reverse with
  | [] => pure none
  | last :: revInit =>
    let conj ← revInit.foldlM (fun acc t => `($t ∧ $acc)) last
    pure (some conj)

private def mkSepBody (pureTerms : Array Term) (spatialTerms : Array Term) : MacroM Term := do
  let pureOpt ← foldAndRight pureTerms
  match pureOpt with
  | some p =>
    let pureSep ← `(Specs.Dsl.SepProp.pure $p)
    if spatialTerms.isEmpty then
      pure pureSep
    else
      foldSepConjRight (#[pureSep] ++ spatialTerms)
  | none =>
    if spatialTerms.isEmpty then
      `(Specs.Dsl.SepProp.emp)
    else
      foldSepConjRight spatialTerms

private def stxMentionsIdent (stx : Syntax) (id : Ident) : Bool :=
  (stx.find? fun s => s.isIdent && (s.getId == id.getId || s.getId.getRoot == id.getId)).isSome

private def stxMentionsFreeIdent (target : Name) : Nat → Syntax → Bool
  | 0, _ => false
  | _ + 1, Syntax.ident _ _ val _ =>
    val == target || val.getRoot == target
  | fuel + 1, Syntax.node _ kind args =>
    if kind == ``Lean.Parser.Term.proj && args.size ≥ 3 then
      stxMentionsFreeIdent target fuel args[0]!
    else if kind == ``Lean.Parser.Term.structInstField && args.size ≥ 1 then
      let hasAssign := ((Syntax.node .none kind args).find? fun s => s.isAtom && s.getAtomVal == ":=").isSome
      if hasAssign then
        (args.extract 1 args.size).any (stxMentionsFreeIdent target fuel)
      else
        args.any (stxMentionsFreeIdent target fuel)
    else
      args.any (stxMentionsFreeIdent target fuel)
  | _ + 1, _ => false

private def wrapUsedLets (lets : Array (Ident × Option Term × Term)) (body : Term) : MacroM Term := do
  lets.toList.reverse.foldlM (fun acc (id, ty?, val) => do
    if stxMentionsIdent acc.raw id then
      match ty? with
      | some ty => `(let $id : $ty := $val; $acc)
      | none    => `(let $id := $val; $acc)
    else
      pure acc
  ) body

private def parseRetSpec? (retOpt? : Option (TSyntax `abiRetSpec)) :
    MacroM (Option (Option Ident × Term × Option Term)) := do
  match retOpt? with
  | none => pure none
  | some retStx =>
    match retStx with
    | `(abiRetSpec| : ($retId:ident : $ty:term @ $reg:term)) => pure (some (some retId, ty, some reg))
    | `(abiRetSpec| : ($retId:ident : $ty:term)) => pure (some (some retId, ty, none))
    | `(abiRetSpec| : $ty:term @ $reg:term) => pure (some (none, ty, some reg))
    | `(abiRetSpec| : $ty:term) => pure (some (none, ty, none))
    | _ => Macro.throwUnsupported

private structure LoweredRefinement where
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

private def lowerRefinementClause (x : Term) (mode : Ident) (args posts : Array Term)
    (isRet : Bool) : MacroM LoweredRefinement := do
  let m := mode.getId.toString
  if isRet then
    if !posts.isEmpty then
      Macro.throwErrorAt mode s!"'ret' does not accept `⇝` transitions (got '{m}')"
    match m with
    | "Own" =>
      let (ty, mv) ← splitTypeAndModel mode m args
      return { postWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv)],
               post   := #[← `(Specs.Dsl.SemType.interp $ty $x $mv)] }
    | "ShrRef" | "MutRef" =>
      let (ty, mv) ← splitTypeAndModel mode m args
      return { postWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv)] }
    | _ =>
      Macro.throwErrorAt mode
        s!"unsupported `ret` mode '{m}'; expected `Own T m`, `ShrRef T m`, or `MutRef T m` \
          (use `returns <expr>` for scalar return values)"
  match m, posts.isEmpty with
  | "Own", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    return { preWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv)],
             pre   := #[← `(Specs.Dsl.SemType.interp $ty $x $mv)] }
  | "ShrRef", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    let sp ← `(Specs.Dsl.SemType.interp $ty $x $mv)
    return { preWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv)], pre := #[sp], post := #[sp] }
  | "MutRef", false =>
    let (ty, mv) ← splitTypeAndModel mode m args
    let mv' ← foldAppTerms mode posts
    return { preWf  := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv)],
             pre    := #[← `(Specs.Dsl.SemType.interp $ty $x $mv)],
             postWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv')],
             post   := #[← `(Specs.Dsl.SemType.interp $ty $x $mv')] }
  | "Uninit", false | "UninitSlot", false =>
    let n ← foldAppTerms mode args
    let (ty, mv') ← splitTypeAndModel mode m posts
    return { pre    := #[← `(Specs.Dsl.memRegion $x $n)],
             postWf := #[← `(Specs.Dsl.SemType.pureWf $ty $x $mv')],
             post   := #[← `(Specs.Dsl.SemType.interp $ty $x $mv')] }
  | "OutPtr", true =>
    let (ty, mv) ← splitTypeAndModel mode m args
    return { pre  := #[← `(Specs.Dsl.memRegion $x 8)],
             post := #[← `(Specs.Dsl.outPtrPost $ty $x $mv)] }
  | _, _ =>
    Macro.throwErrorAt mode
      s!"unsupported `arg` mode '{m}'; expected `Own T m`, `ShrRef T m`, `MutRef T m ⇝ m'`, \
        `Uninit n ⇝ T m'`, or `OutPtr T m`"

private def expandSpecClauses (sp s0 sf : Ident) (abiArgNames : Array Name) (regEqs : Array Term)
    (abiPreSpatial abiPostSpatial : Array Term)
    (retSpec? : Option (Option Ident × Term × Option Term))
    (clauses : Array (TSyntax `specClause)) :
    MacroM (Option Term × Term × Term × Option Term × Option (Ident × Term) × Option Term) := do
  let retTypeAndReg? := retSpec?.map fun (_, ty, r?) => (ty, r?)
  let retId? := retSpec?.bind fun (id?, _, _) => id?
  let mut validLayoutAtoms : Array Term := #[]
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
  let mut onPanic? : Option Term := none
  let mut onExit? : Option (Ident × Term) := none
  let mut onOom? : Option Term := none
  for c in clauses do
    match c with
    | `(specClause| load_addr $_:ident) => pure ()
    | `(specClause| valid_layout $spId:ident => $p:term) =>
      let p' := replaceIdentInTerm spId.getId sp p
      validLayoutAtoms := validLayoutAtoms ++ collectAndAtoms 32 p'
    | `(specClause| valid_layout $p:term) =>
      validLayoutAtoms := validLayoutAtoms ++ collectAndAtoms 32 p
    | `(specClause| guard $p:term) =>
      preGuards := preGuards ++ collectAndAtoms 32 p
    | `(specClause| requires_pure $p:term) =>
      preGuards := preGuards ++ collectAndAtoms 32 p
    | `(specClause| requires_cond $_:str : $p:term)
    | `(specClause| requires_cond $p:term)
    | `(specClause| caveat [$_:ident] $_:str : $p:term) =>
      preConds := preConds ++ collectAndAtoms 32 p
    | `(specClause| requires $sp:term) =>
      preUserSpatial := preUserSpatial ++ collectSepConjAtoms 32 sp
    | `(specClause| preserves $sp:term) =>
      let atoms := collectSepConjAtoms 32 sp
      preUserSpatial := preUserSpatial ++ atoms
      postUserSpatial := postUserSpatial ++ atoms
    | `(specClause| ensures $sp:term) =>
      postUserSpatial := postUserSpatial ++ collectSepConjAtoms 32 sp
    | `(specClause| ensures_pure $p:term) =>
      postUserPure := postUserPure ++ collectAndAtoms 32 p
    | `(specClause| returns $r:term) =>
      let rEqs ← expandAbiReturn sf retTypeAndReg? r
      postUserPure := postUserPure ++ rEqs
    | `(specClause| $kw:ident $x:ident : $mode:ident $args:term* ⇝ $posts:term*)
    | `(specClause| $kw:ident $x:ident : $mode:ident $args:term* ~> $posts:term*) =>
      if kw.getId != `arg then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'arg'"
      if !abiArgNames.contains x.getId then
        Macro.throwErrorAt x s!"`arg {x.getId}` does not name an ABI parameter of `fn% (...)`"
      if typedArgs.contains x.getId then
        Macro.throwErrorAt x s!"duplicate `arg` clause for '{x.getId}'"
      typedArgs := typedArgs.push x.getId
      let l ← lowerRefinementClause x mode args posts false
      preArgWf := preArgWf ++ l.preWf
      preArgSpatial := preArgSpatial ++ l.pre
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(specClause| $kw:ident $x:ident : $mode:ident $args:term*) =>
      if kw.getId != `arg then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'arg'"
      if !abiArgNames.contains x.getId then
        Macro.throwErrorAt x s!"`arg {x.getId}` does not name an ABI parameter of `fn% (...)`"
      if typedArgs.contains x.getId then
        Macro.throwErrorAt x s!"duplicate `arg` clause for '{x.getId}'"
      typedArgs := typedArgs.push x.getId
      let l ← lowerRefinementClause x mode args #[] false
      preArgWf := preArgWf ++ l.preWf
      preArgSpatial := preArgSpatial ++ l.pre
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(specClause| $kw:ident : $mode:ident $args:term*) =>
      if kw.getId != `ret then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'ret'"
      let some rid := retId?
        | Macro.throwErrorAt c "`ret` clause requires a named return in the header, e.g. `: (ret : ptr)`"
      if hasRetClause then
        Macro.throwErrorAt c "duplicate `ret` clause"
      hasRetClause := true
      let l ← lowerRefinementClause rid mode args #[] true
      postArgWf := postArgWf ++ l.postWf
      postArgSpatial := postArgSpatial ++ l.post
    | `(specClause| $kw:ident $r:term ⇝ $r':term)
    | `(specClause| $kw:ident $r:term ~> $r':term) =>
      if kw.getId != `env then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'env'"
      preUserSpatial := preUserSpatial ++ collectSepConjAtoms 32 r
      postUserSpatial := postUserSpatial ++ collectSepConjAtoms 32 r'
    | `(specClause| $kw:ident $sp:term) =>
      if kw.getId != `env then
        Macro.throwErrorAt kw s!"unknown spec clause '{kw.getId}'; expected 'env'"
      let atoms := collectSepConjAtoms 32 sp
      preUserSpatial := preUserSpatial ++ atoms
      postUserSpatial := postUserSpatial ++ atoms
    | `(specClause| exists ($xs:ident* : $ty:term)) =>
      for x in xs do postExists := postExists.push (x, ty)
    | `(specClause| stack $len:term) =>
      preUserSpatial := preUserSpatial.push (← `(Specs.Dsl.stackFrame $s0 $len))
      postUserSpatial := postUserSpatial.push (← `(Specs.Dsl.stackFrame $sf $len))
    | `(specClause| stack16) =>
      preUserSpatial := preUserSpatial.push (← `(Specs.Dsl.stackFrame16 $s0))
      postUserSpatial := postUserSpatial.push (← `(Specs.Dsl.stackFrame16 $sf))
    | `(specClause| stack32) =>
      preUserSpatial := preUserSpatial.push (← `(Specs.Dsl.stackFrame32 $s0))
      postUserSpatial := postUserSpatial.push (← `(Specs.Dsl.stackFrame32 $sf))
    | `(specClause| let $id:ident : $ty:term := $val:term) =>
      specLets := specLets.push (id, some ty, val)
    | `(specClause| let $id:ident := $val:term) =>
      specLets := specLets.push (id, none, val)
    | `(specClause| panics_when $p:term) =>
      if onPanic?.isSome then
        Macro.throwError "duplicate 'panics_when' or 'on_panic' clause"
      onPanic? := some (← `(Specs.Dsl.SepProp.pure $p))
    | `(specClause| on_panic $sp:term) =>
      if onPanic?.isSome then
        Macro.throwError "duplicate 'panics_when' or 'on_panic' clause"
      onPanic? := some sp
    | `(specClause| on_exit $codeId:ident => $sp:term) =>
      if onExit?.isSome then
        Macro.throwError "duplicate 'on_exit' clause"
      onExit? := some (codeId, sp)
    | `(specClause| on_exit $sp:term) =>
      if onExit?.isSome then
        Macro.throwError "duplicate 'on_exit' clause"
      onExit? := some (mkIdent `_, sp)
    | `(specClause| oom_when $p:term) =>
      if onOom?.isSome then
        Macro.throwError "duplicate 'oom_when' or 'on_oom' clause"
      onOom? := some (← `(Specs.Dsl.SepProp.pure $p))
    | `(specClause| on_oom $sp:term) =>
      if onOom?.isSome then
        Macro.throwError "duplicate 'oom_when' or 'on_oom' clause"
      onOom? := some sp
    | _ => Macro.throwUnsupported
  let prePure := preGuards ++ regEqs ++ preArgWf ++ preConds
  let preSpatial := abiPreSpatial ++ preArgSpatial ++ preUserSpatial
  let preInner ← mkSepBody prePure preSpatial
  let preBody ← wrapUsedLets specLets preInner
  let (retAccess?, retCanon) ← match retSpec? with
    | some (some retId, retTy, regOverride?) =>
      let (retAccess, canon) ← expandAbiReturnAccess sf retTy regOverride?
      pure (some (retId, retAccess), canon)
    | _ => pure (none, #[])
  let postPure := retCanon ++ postArgWf ++ postUserPure
  let postSpatial := abiPostSpatial ++ postArgSpatial ++ postUserSpatial
  let mut postInner ← mkSepBody postPure postSpatial
  for (x, ty) in postExists.reverse do
    postInner ← `(Specs.Dsl.SepProp.sepExists (fun ($x:ident : $ty) => $postInner))
  let postWithLets ← wrapUsedLets specLets postInner
  let postBody := match retAccess? with
    | some (retId, retAccess) => replaceIdentInTerm retId.getId retAccess postWithLets
    | none => postWithLets
  let onPanicBody? ← match onPanic? with
    | some p => some <$> wrapUsedLets specLets p
    | none   => pure none
  let onExitBody? ← match onExit? with
    | some (cId, eBody) =>
      let wrapped ← wrapUsedLets specLets eBody
      pure (some (cId, wrapped))
    | none => pure none
  let onOomBody? ← match onOom? with
    | some o => some <$> wrapUsedLets specLets o
    | none   => pure none
  let validLayoutBody? ← match (← foldAndRight validLayoutAtoms) with
    | some vl => some <$> wrapUsedLets specLets vl
    | none    => pure none
  return (validLayoutBody?, preBody, postBody, onPanicBody?, onExitBody?, onOomBody?)

private def mkSpecDeclCmd (isAbbrev : Bool) (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (name : Ident) (ctxBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (specType : Term) (binderPat : Term) (s0 sf : Ident)
    (preBody postBody : Term) (onPanic? : Option Term)
    (onExit? : Option (Ident × Term)) (onOom? : Option Term) : MacroM Command := do
  match isAbbrev, onPanic?, onExit?, onOom? with
  | false, none, none, none =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre  := fun $binderPat $s0 => $preBody
        post := fun $binderPat $s0 $sf => $postBody)
  | false, some panicBody, none, none =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody)
  | false, none, some (exitId, exitBody), none =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre    := fun $binderPat $s0 => $preBody
        post   := fun $binderPat $s0 $sf => $postBody
        onExit := fun $binderPat $exitId $s0 $sf => $exitBody)
  | false, some panicBody, some (exitId, exitBody), none =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onExit  := fun $binderPat $exitId $s0 $sf => $exitBody)
  | false, none, none, some oomBody =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre   := fun $binderPat $s0 => $preBody
        post  := fun $binderPat $s0 $sf => $postBody
        onOom := fun $binderPat $s0 $sf => $oomBody)
  | false, some panicBody, none, some oomBody =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onOom   := fun $binderPat $s0 $sf => $oomBody)
  | false, none, some (exitId, exitBody), some oomBody =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre    := fun $binderPat $s0 => $preBody
        post   := fun $binderPat $s0 $sf => $postBody
        onExit := fun $binderPat $exitId $s0 $sf => $exitBody
        onOom  := fun $binderPat $s0 $sf => $oomBody)
  | false, some panicBody, some (exitId, exitBody), some oomBody =>
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onExit  := fun $binderPat $exitId $s0 $sf => $exitBody
        onOom   := fun $binderPat $s0 $sf => $oomBody)
  | true, none, none, none =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre  := fun $binderPat $s0 => $preBody
        post := fun $binderPat $s0 $sf => $postBody)
  | true, some panicBody, none, none =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody)
  | true, none, some (exitId, exitBody), none =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre    := fun $binderPat $s0 => $preBody
        post   := fun $binderPat $s0 $sf => $postBody
        onExit := fun $binderPat $exitId $s0 $sf => $exitBody)
  | true, some panicBody, some (exitId, exitBody), none =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onExit  := fun $binderPat $exitId $s0 $sf => $exitBody)
  | true, none, none, some oomBody =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre   := fun $binderPat $s0 => $preBody
        post  := fun $binderPat $s0 $sf => $postBody
        onOom := fun $binderPat $s0 $sf => $oomBody)
  | true, some panicBody, none, some oomBody =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onOom   := fun $binderPat $s0 $sf => $oomBody)
  | true, none, some (exitId, exitBody), some oomBody =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre    := fun $binderPat $s0 => $preBody
        post   := fun $binderPat $s0 $sf => $postBody
        onExit := fun $binderPat $exitId $s0 $sf => $exitBody
        onOom  := fun $binderPat $s0 $sf => $oomBody)
  | true, some panicBody, some (exitId, exitBody), some oomBody =>
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* : Specs.Dsl.Spec ($specType) where
        pre     := fun $binderPat $s0 => $preBody
        post    := fun $binderPat $s0 $sf => $postBody
        onPanic := fun $binderPat $s0 $sf => $panicBody
        onExit  := fun $binderPat $exitId $s0 $sf => $exitBody
        onOom   := fun $binderPat $s0 $sf => $oomBody)

private def collectIdents : Nat → Syntax → Array Name
  | 0, _ => #[]
  | _ + 1, Syntax.ident _ _ val _ => #[val]
  | fuel + 1, Syntax.node _ _ args => args.foldl (fun acc s => acc ++ collectIdents fuel s) #[]
  | _ + 1, _ => #[]

private def collectBracketedBinderNames (b : TSyntax ``Lean.Parser.Term.bracketedBinder) : Array Name := Id.run do
  let inner := if b.raw.getNumArgs == 1 then b.raw[0]! else b.raw
  let mut out : Array Name := #[]
  for child in inner.getArgs do
    if child.isAtom && child.getAtomVal == ":" then break
    out := out ++ collectIdents 8 child
  return out

private def parseGhostBinders (gbs : Array (TSyntax `ghostBinder)) :
    MacroM (Array Ident × Array Term) := do
  let mut ids : Array Ident := #[]
  let mut tys : Array Term := #[]
  for gb in gbs do
    match gb with
    | `(ghostBinder| ( $[$xs:ident]* : $ty:term )) =>
      let leanTy ← resolveAbiLeanType ty
      for x in xs do
        ids := ids.push x
        tys := tys.push leanTy
    | _ => Macro.throwUnsupported
  return (ids, tys)

private def mkTupleTypeAndPat (ids : Array Ident) (tys : Array Term) : MacroM (Term × Term) := do
  let gTy : Term ← match tys.toList.reverse with
    | [] => `(Unit)
    | last :: revInit => revInit.foldlM (fun acc ty => `($ty × $acc)) last
  let bPat : Term ← match ids.toList.reverse with
    | [] => `(_)
    | [single] => `($single)
    | last :: revInit =>
      revInit.foldlM (fun acc (id : Ident) => `(($id, $acc))) (← `($last))
  return (gTy, bPat)

private def mkFnEncodingDeclCmd (isAbbrev : Bool)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (name : Ident) (ctxBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (layoutTy pubTy secTy outTy : Term)
    (locPat pubPat secPat outPat : Term)
    (sp s0 sf : Ident)
    (validLayoutBody? : Option Term) (preBody postBody : Term) : MacroM Command := do
  let vlBody ← match validLayoutBody? with
    | some vl => pure vl
    | none => `(True)
  if isAbbrev then
    `($[$doc?:docComment]?
      abbrev $name $[$ctxBinders:bracketedBinder]* :
          Specs.Dsl.FnEncoding ($layoutTy) ($pubTy) (fun $pubPat => $secTy) (fun $pubPat => $outTy) where
        validLayout := fun $sp $locPat $pubPat => $vlBody
        pre         := fun $locPat $pubPat $secPat $s0 => $preBody
        post        := fun $locPat $pubPat $secPat $outPat $s0 $sf => $postBody)
  else
    `($[$doc?:docComment]?
      def $name $[$ctxBinders:bracketedBinder]* :
          Specs.Dsl.FnEncoding ($layoutTy) ($pubTy) (fun $pubPat => $secTy) (fun $pubPat => $outTy) where
        validLayout := fun $sp $locPat $pubPat => $vlBody
        pre         := fun $locPat $pubPat $secPat $s0 => $preBody
        post        := fun $locPat $pubPat $secPat $outPat $s0 $sf => $postBody)

/-- Check whether a `fn%` parameter type `ty` is an allowed named layout-pointer parameter in
    `constant_time c_spec` / `constant_time rust_spec`. Named `fn%` parameters become fields of
    public `Layout`, so scalar values and bare `(ptr, len)` slice pairs must be bound explicitly
    in `pub (...)` or `secret (...)` and passed via pinned anonymous `_ : <ty> := <expr>`. -/
private def isCtLayoutParamType : Term → Bool
  | `($id:ident) =>
    match id.getId.toString with
    | "ptr" | "sret" | "sp" => true
    | _ => false
  | `($fn:ident $_:term) =>
    match fn.getId.toString with
    | "slice8" | "slice64" | "slice_ptr" => true
    | _ => false
  | _ => false

/-- Expand a unified `c_spec` / `rust_spec` or `constant_time c_spec` / `constant_time rust_spec`
    declaration into either:
    - `Specs.Dsl.Spec α` (standard functional Hoare contract, `isCt = false`), or
    - `Specs.Dsl.FnEncoding Layout Pub Sec Out` (constant-time spec, `isCt = true`), reusing the
      exact same ABI argument, return, and clause lowering. -/
def expandSpecDecl (isAbbrev : Bool) (isCt : Bool) (cmdName : String)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (name : Ident)
    (outerBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (abiArgs : Array (TSyntax `abiArg))
    (retOpt? : Option (TSyntax `abiRetSpec))
    (ghostQuants : Array (TSyntax `ghostQuant))
    (ctClauses : Array (TSyntax `ctClause))
    (clauses : Array (TSyntax `specClause)) : MacroM Command := do
  let sp : Ident := ⟨(← MonadQuotation.withFreshMacroScope `(sp)).raw⟩
  let s0 := mkIdent `s0
  let sf := mkIdent `sf
  let mut ctxBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := outerBinders
  let mut binderIds : Array Ident := #[]
  let mut binderTypes : Array Term := #[]
  let mut abiArgNames : Array Name := #[]
  let mut regEqs : Array Term := #[]
  let mut abiPreSpatial : Array Term := #[]
  let mut abiPostSpatial : Array Term := #[]
  let mut slots : AbiSlotState := {}
  let mut loadAddr? : Option Ident := none
  let mut userNames : Array Name := #[]
  for ob in outerBinders do
    userNames := userNames ++ collectBracketedBinderNames ob
  for c in clauses do
    if let `(specClause| load_addr $b:ident) := c then
      if loadAddr?.isSome then
        Macro.throwErrorAt b "duplicate 'load_addr' declaration"
      loadAddr? := some b
  for a in abiArgs do
    match a with
    | `(abiArg| _ : $ty:term @ $reg:term := $val:term) =>
      let (_, eqs, preSp, postSp, nextSlots) ← expandAbiParam s0 sf val ty (some reg) slots
      regEqs := regEqs ++ eqs
      abiPreSpatial := abiPreSpatial ++ preSp
      abiPostSpatial := abiPostSpatial ++ postSp
      slots := nextSlots
    | `(abiArg| _ : $ty:term := $val:term) =>
      let (_, eqs, preSp, postSp, nextSlots) ← expandAbiParam s0 sf val ty none slots
      regEqs := regEqs ++ eqs
      abiPreSpatial := abiPreSpatial ++ preSp
      abiPostSpatial := abiPostSpatial ++ postSp
      slots := nextSlots
    | `(abiArg| _ : $ty:term) =>
      let (_, _, _, _, nextSlots) ← expandAbiParam s0 sf (← `(0#64)) ty none slots
      slots := nextSlots
    | `(abiArg| $[$xs:ident]* : $ty:term @ $reg:term) =>
      for x in xs do
        let (some leanTy, eqs, preSp, postSp, nextSlots) ← expandAbiParam s0 sf x ty (some reg) slots
          | Macro.throwUnsupported
        if isCt && !isCtLayoutParamType ty then
          Macro.throwErrorAt x
            s!"named non-pointer 'fn%' parameter '{x.getId}' is not allowed in 'constant_time {cmdName}' \
              (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or \
              'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' \
              (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%')"
        binderIds := binderIds.push x
        binderTypes := binderTypes.push leanTy
        abiArgNames := abiArgNames.push x.getId
        userNames := userNames.push x.getId
        regEqs := regEqs ++ eqs
        abiPreSpatial := abiPreSpatial ++ preSp
        abiPostSpatial := abiPostSpatial ++ postSp
        slots := nextSlots
    | `(abiArg| $[$xs:ident]* : $ty:term) =>
      for x in xs do
        let (some leanTy, eqs, preSp, postSp, nextSlots) ← expandAbiParam s0 sf x ty none slots
          | Macro.throwUnsupported
        if isCt && !isCtLayoutParamType ty then
          Macro.throwErrorAt x
            s!"named non-pointer 'fn%' parameter '{x.getId}' is not allowed in 'constant_time {cmdName}' \
              (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or \
              'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' \
              (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%')"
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
    let gbs : Array (TSyntax `ghostBinder) ← match q with
      | `(ghostQuant| ∀ $[$gbs:ghostBinder]*) => pure gbs
      | `(ghostQuant| forall $[$gbs:ghostBinder]*) => pure gbs
      | _ => Macro.throwUnsupported
    let (ids, tys) ← parseGhostBinders gbs
    binderIds := binderIds ++ ids
    binderTypes := binderTypes ++ tys
    for x in ids do userNames := userNames.push x.getId
  let mut pubIds : Array Ident := #[]
  let mut pubTypes : Array Term := #[]
  let mut hasPub := false
  let mut secIds : Array Ident := #[]
  let mut secTypes : Array Term := #[]
  let mut hasSec := false
  let mut outTy : Term ← `(Unit)
  let mut outPat : Term ← `(_)
  let mut hasOut := false
  if !isCt && !ctClauses.isEmpty then
    match ctClauses[0]! with
    | `(ctClause| $kw:ident $_:ghostBinder*) =>
      match kw.getId.toString with
      | "pub" | "secret" | "output" =>
        Macro.throwErrorAt kw
          s!"'{kw.getId}' clause is only valid in constant-time specs; use 'constant_time {cmdName}'"
      | other =>
        Macro.throwErrorAt kw
          s!"unknown header clause '{other}'; constant-time clauses ('pub', 'secret', 'output') require 'constant_time {cmdName}'"
    | _ => Macro.throwUnsupported
  for cc in ctClauses do
    match cc with
    | `(ctClause| $kw:ident $[$gbs:ghostBinder]*) =>
      match kw.getId.toString with
      | "pub" =>
        if hasPub then Macro.throwErrorAt kw "duplicate 'pub' clause"
        hasPub := true
        let (ids, tys) ← parseGhostBinders gbs
        pubIds := ids
        pubTypes := tys
        for x in ids do userNames := userNames.push x.getId
      | "secret" =>
        if hasSec then Macro.throwErrorAt kw "duplicate 'secret' clause"
        hasSec := true
        let (ids, tys) ← parseGhostBinders gbs
        secIds := ids
        secTypes := tys
        for x in ids do userNames := userNames.push x.getId
      | "output" =>
        if hasOut then Macro.throwErrorAt kw "duplicate 'output' clause"
        hasOut := true
        let (ids, tys) ← parseGhostBinders gbs
        if ids.size != 1 then
          Macro.throwErrorAt kw "'output' expects a single binder, e.g. `output (out : Bytes)`"
        outTy := tys[0]!
        let outId := ids[0]!
        outPat ← `($outId)
        userNames := userNames.push outId.getId
      | other =>
        Macro.throwErrorAt kw s!"unknown constant-time header clause '{other}'; expected 'pub', 'secret', or 'output'"
    | _ => Macro.throwUnsupported
  let (gTy, bPat) ← mkTupleTypeAndPat binderIds binderTypes
  let retSpec? ← parseRetSpec? retOpt?
  let (validLayoutRaw?, preRaw, postRaw, onPanicRaw?, onExitRaw?, onOomRaw?) ←
    expandSpecClauses sp s0 sf abiArgNames regEqs abiPreSpatial abiPostSpatial retSpec? clauses
  let usesFreeBase := loadAddr?.isNone && !userNames.contains `base &&
    ((validLayoutRaw?.map (fun t => stxMentionsFreeIdent `base 64 t.raw)).getD false ||
     stxMentionsFreeIdent `base 64 preRaw.raw ||
     stxMentionsFreeIdent `base 64 postRaw.raw ||
     (onPanicRaw?.map (fun t => stxMentionsFreeIdent `base 64 t.raw)).getD false ||
     (onExitRaw?.map (fun (_, t) => stxMentionsFreeIdent `base 64 t.raw)).getD false ||
     (onOomRaw?.map (fun t => stxMentionsFreeIdent `base 64 t.raw)).getD false)
  let baseId := mkIdent `base
  if usesFreeBase then
    loadAddr? := some baseId
  if let some b := loadAddr? then
    if userNames.contains b.getId then
      Macro.throwErrorAt b s!"load address name '{b.getId}' clashes with another specification binder"
    let baseBb ← `(bracketedBinder| ($b : BitVec 64))
    ctxBinders := ctxBinders.push baseBb
  let substStates (t : Term) : Term :=
    let t1 := if userNames.contains `s0 then t else replaceIdentInTerm `s0 s0 t
    let t2 := if userNames.contains `sf then t1 else replaceIdentInTerm `sf sf t1
    if usesFreeBase then replaceIdentInTerm `base baseId t2 else t2
  let substBase (t : Term) : Term :=
    if usesFreeBase then replaceIdentInTerm `base baseId t else t
  let validLayoutBody? := validLayoutRaw?.map substBase
  let preBody := substStates preRaw
  let postBody := substStates postRaw
  let onPanic? := onPanicRaw?.map substStates
  let onExit? := onExitRaw?.map fun (cId, eBody) => (cId, substStates eBody)
  let onOom? := onOomRaw?.map substStates
  if isCt then
    if !hasSec then
      Macro.throwError "constant-time spec requires a 'secret (...)' clause"
    if onPanic?.isSome || onExit?.isSome || onOom?.isSome then
      Macro.throwError
        "constant-time 'FnEncoding' specs require total normal return ('on_panic', 'on_exit', and 'on_oom' are not supported)"
    let (pubTy, pubPat) ← mkTupleTypeAndPat pubIds pubTypes
    let (secTy, secPat) ← mkTupleTypeAndPat secIds secTypes
    mkFnEncodingDeclCmd isAbbrev doc? name ctxBinders
      gTy pubTy secTy outTy bPat pubPat secPat outPat sp s0 sf validLayoutBody? preBody postBody
  else
    if validLayoutBody?.isSome then
      Macro.throwError
        s!"'valid_layout' clause is only valid in constant-time specs; use 'constant_time {cmdName}'"
    mkSpecDeclCmd isAbbrev doc? name ctxBinders gTy bPat s0 sf preBody postBody onPanic? onExit? onOom?

/-- Functional C/AAPCS64 specification command (`def` or `abbrev`), elaborating to
    `Specs.Dsl.Spec α`:
    `c_spec name (outerParams)* fn% (abiArgs,...) (: ret)? (∀ (ghosts : T))* where ...` -/
syntax (docComment)? ("abbrev ")? "c_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(abiArg, ",", ",", allowTrailingSep) ")"
    (abiRetSpec)?
    (ghostQuant)*
    (ctClause)*
    ("where")?
    manyIndent(specClause) : command

/-- Constant-time C/AAPCS64 specification command (`def` or `abbrev`), elaborating to
    `Specs.Dsl.FnEncoding Layout Pub Sec Out`:
    `constant_time c_spec name (outerParams)* fn% (abiArgs,...) (: ret)? (∀ (ghosts : T))* [pub (...)] secret (...) [output (...)] where ...` -/
syntax (docComment)? ("abbrev ")? "constant_time " "c_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(abiArg, ",", ",", allowTrailingSep) ")"
    (abiRetSpec)?
    (ghostQuant)*
    (ctClause)*
    ("where")?
    manyIndent(specClause) : command

macro_rules
  | `($[$doc?:docComment]? c_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl false false "c_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? abbrev c_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl true false "c_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? constant_time c_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl false true "c_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? abbrev constant_time c_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl true true "c_spec" doc? name obs args.getElems ret? qs cts cs

end SpecDSL

meta section RustSpecDSL

open Lean

/-- Functional Rust specification command (`def` or `abbrev`); same DSL and expansion as `c_spec`. -/
syntax (docComment)? ("abbrev ")? "rust_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(abiArg, ",", ",", allowTrailingSep) ")"
    (abiRetSpec)?
    (ghostQuant)*
    (ctClause)*
    ("where")?
    manyIndent(specClause) : command

/-- Constant-time Rust specification command (`def` or `abbrev`); same DSL and expansion as
    `constant_time c_spec`. -/
syntax (docComment)? ("abbrev ")? "constant_time " "rust_spec " ident
    (bracketedBinder)*
    "fn%" "(" sepBy(abiArg, ",", ",", allowTrailingSep) ")"
    (abiRetSpec)?
    (ghostQuant)*
    (ctClause)*
    ("where")?
    manyIndent(specClause) : command

macro_rules
  | `($[$doc?:docComment]? rust_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl false false "rust_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? abbrev rust_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl true false "rust_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? constant_time rust_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl false true "rust_spec" doc? name obs args.getElems ret? qs cts cs
  | `($[$doc?:docComment]? abbrev constant_time rust_spec $name:ident $[$obs:bracketedBinder]* fn% ($args,*) $[$ret?:abiRetSpec]? $[$qs:ghostQuant]* $[$cts:ctClause]* $[where]? $[$cs:specClause]*) =>
    expandSpecDecl true true "rust_spec" doc? name obs args.getElems ret? qs cts cs

end RustSpecDSL

end Specs.Dsl
