/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ABI.V2.Generic
public import ProofLib.Arm64.Logic.ABI

/-!
# Calling-Convention-Abstract Function Specifications (`ProofLib.ABI.V2.Contract`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - `RegLoc` restricts ABI arguments/returns to legal AAPCS64 locations (`x0..x7`, `x8` sret,
    `v0..v7`), excluding `x16`, `x18`, `x19..x29`, `x30`, and `sp` **by type**.
  - As a consequence, `FrameX16`, `FrameX30`, and `FrameX18` hold **universally** for every
    `CallSpec` (`CallSpec.toAbiSpec_frameX16`, `_frameX30`, `_frameX18`), eliminating per-spec
    register-framing boilerplate.
  - Typed constructors (`CallSpec.fn0`..`.fn6`, `.fn*_void`, `.fn*_pair`, `.sret*`) eliminate
    manual `args[i]!.as64` indexing in user specifications.
-/

public section

set_option autoImplicit false

namespace AtomSep.ABI.V2

open Arm64 AtomSep

/-- Legal AArch64 argument / return register location (`x0..x15` and `v0..v15`), plus Go context
    registers (`x26` closure context, `x28` goroutine pointer `g`) and caller `sp` when a callee
    reads outgoing stack arguments at `[rb.sp .. rb.sp + K)`:
    - `.x i` (`x0..x7`), `.sret` (`x8`), `.v i` (`v0..v7`) for AAPCS64,
    - `.xHi i` (`x9..x15`), `.vHi i` (`v8..v15`), `.x26` (closure context `ctxt`), and
      `.x28` (goroutine pointer `g`) for Go `ABIInternal`,
    - `.sp` for caller stack pointer (outgoing stack arguments).
    Excludes `x16`/`x17`, `x18`, `x19..x25`, `x27`, `x29`, and `x30` by construction. -/
inductive RegLoc where
  | x (i : Fin 8)
  | sret
  | xHi (i : Fin 7)
  | v (i : Fin 8)
  | vHi (i : Fin 8)
  | x26
  | x28
  | sp
  deriving DecidableEq, Repr

/-- Proof-free structural `BEq` on `RegLoc` so `decide` reduces `List RegLoc` comparisons
    without getting stuck on `Fin.decEq` proof wrappers. -/
@[reducible] instance : BEq RegLoc where
  beq
    | .x a, .x b => a.val == b.val
    | .sret, .sret => true
    | .xHi a, .xHi b => a.val == b.val
    | .v a, .v b => a.val == b.val
    | .vHi a, .vHi b => a.val == b.val
    | .x26, .x26 => true
    | .x28, .x28 => true
    | .sp, .sp => true
    | _, _ => false

instance : LawfulBEq RegLoc where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq] at h ⊢ <;> exact Fin.ext h
  rfl {a} := by
    cases a <;> simp [BEq.beq]

/-- Read a GPR `x0..x7` from `MachineRegs`. -/
@[expose, reducible] def readGpr8 (rb : MachineRegs) : Fin 8 → BitVec 64
  | ⟨0, _⟩ => rb.x0
  | ⟨1, _⟩ => rb.x1
  | ⟨2, _⟩ => rb.x2
  | ⟨3, _⟩ => rb.x3
  | ⟨4, _⟩ => rb.x4
  | ⟨5, _⟩ => rb.x5
  | ⟨6, _⟩ => rb.x6
  | ⟨7, _⟩ => rb.x7

/-- Read a GPR `x9..x15` from `MachineRegs`. -/
@[expose, reducible] def readGprHi7 (rb : MachineRegs) : Fin 7 → BitVec 64
  | ⟨0, _⟩ => rb.x9
  | ⟨1, _⟩ => rb.x10
  | ⟨2, _⟩ => rb.x11
  | ⟨3, _⟩ => rb.x12
  | ⟨4, _⟩ => rb.x13
  | ⟨5, _⟩ => rb.x14
  | ⟨6, _⟩ => rb.x15

/-- Read a SIMD register `v0..v7` from `MachineRegs`. -/
@[expose, reducible] def readSimd8 (rb : MachineRegs) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => rb.simd.v0
  | ⟨1, _⟩ => rb.simd.v1
  | ⟨2, _⟩ => rb.simd.v2
  | ⟨3, _⟩ => rb.simd.v3
  | ⟨4, _⟩ => rb.simd.v4
  | ⟨5, _⟩ => rb.simd.v5
  | ⟨6, _⟩ => rb.simd.v6
  | ⟨7, _⟩ => rb.simd.v7

/-- Read a SIMD register `v8..v15` from `MachineRegs`. -/
@[expose, reducible] def readSimdHi8 (rb : MachineRegs) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => rb.simd.v8
  | ⟨1, _⟩ => rb.simd.v9
  | ⟨2, _⟩ => rb.simd.v10
  | ⟨3, _⟩ => rb.simd.v11
  | ⟨4, _⟩ => rb.simd.v12
  | ⟨5, _⟩ => rb.simd.v13
  | ⟨6, _⟩ => rb.simd.v14
  | ⟨7, _⟩ => rb.simd.v15

/-- Read a `RegLoc` value from `MachineRegs`. -/
@[expose, reducible] def RegLoc.read (rb : MachineRegs) : RegLoc → AbiVal
  | .x i   => .gpr (readGpr8 rb i)
  | .sret  => .gpr rb.x8
  | .xHi i => .gpr (readGprHi7 rb i)
  | .v i   => .simd (readSimd8 rb i)
  | .vHi i => .simd (readSimdHi8 rb i)
  | .x26   => .gpr rb.x26
  | .x28   => .gpr rb.x28
  | .sp    => .gpr rb.sp

/-- Write a GPR `x0..x7` into `MachineRegs`. -/
@[expose, reducible] def writeGpr8 (rb : MachineRegs) : Fin 8 → BitVec 64 → MachineRegs
  | ⟨0, _⟩, v => { rb with x0 := v }
  | ⟨1, _⟩, v => { rb with x1 := v }
  | ⟨2, _⟩, v => { rb with x2 := v }
  | ⟨3, _⟩, v => { rb with x3 := v }
  | ⟨4, _⟩, v => { rb with x4 := v }
  | ⟨5, _⟩, v => { rb with x5 := v }
  | ⟨6, _⟩, v => { rb with x6 := v }
  | ⟨7, _⟩, v => { rb with x7 := v }

/-- Write a GPR `x9..x15` into `MachineRegs`. -/
@[expose, reducible] def writeGprHi7 (rb : MachineRegs) : Fin 7 → BitVec 64 → MachineRegs
  | ⟨0, _⟩, v => { rb with x9 := v }
  | ⟨1, _⟩, v => { rb with x10 := v }
  | ⟨2, _⟩, v => { rb with x11 := v }
  | ⟨3, _⟩, v => { rb with x12 := v }
  | ⟨4, _⟩, v => { rb with x13 := v }
  | ⟨5, _⟩, v => { rb with x14 := v }
  | ⟨6, _⟩, v => { rb with x15 := v }

/-- Write a SIMD register `v0..v7` into `MachineRegs`. -/
@[expose, reducible] def writeSimd8 (rb : MachineRegs) : Fin 8 → BitVec 128 → MachineRegs
  | ⟨0, _⟩, v => { rb with simd := { rb.simd with v0 := v } }
  | ⟨1, _⟩, v => { rb with simd := { rb.simd with v1 := v } }
  | ⟨2, _⟩, v => { rb with simd := { rb.simd with v2 := v } }
  | ⟨3, _⟩, v => { rb with simd := { rb.simd with v3 := v } }
  | ⟨4, _⟩, v => { rb with simd := { rb.simd with v4 := v } }
  | ⟨5, _⟩, v => { rb with simd := { rb.simd with v5 := v } }
  | ⟨6, _⟩, v => { rb with simd := { rb.simd with v6 := v } }
  | ⟨7, _⟩, v => { rb with simd := { rb.simd with v7 := v } }

/-- Write a SIMD register `v8..v15` into `MachineRegs`. -/
@[expose, reducible] def writeSimdHi8 (rb : MachineRegs) : Fin 8 → BitVec 128 → MachineRegs
  | ⟨0, _⟩, v => { rb with simd := { rb.simd with v8 := v } }
  | ⟨1, _⟩, v => { rb with simd := { rb.simd with v9 := v } }
  | ⟨2, _⟩, v => { rb with simd := { rb.simd with v10 := v } }
  | ⟨3, _⟩, v => { rb with simd := { rb.simd with v11 := v } }
  | ⟨4, _⟩, v => { rb with simd := { rb.simd with v12 := v } }
  | ⟨5, _⟩, v => { rb with simd := { rb.simd with v13 := v } }
  | ⟨6, _⟩, v => { rb with simd := { rb.simd with v14 := v } }
  | ⟨7, _⟩, v => { rb with simd := { rb.simd with v15 := v } }

/-- Write a `RegLoc` value into `MachineRegs`. -/
@[expose, reducible] def RegLoc.write (rb : MachineRegs) : RegLoc → AbiVal → MachineRegs
  | .x i,   val => writeGpr8 rb i val.as64
  | .sret,  val => { rb with x8 := val.as64 }
  | .xHi i, val => writeGprHi7 rb i val.as64
  | .v i,   val => writeSimd8 rb i val.as128
  | .vHi i, val => writeSimdHi8 rb i val.as128
  | .x26,   val => { rb with x26 := val.as64 }
  | .x28,   val => { rb with x28 := val.as64 }
  | .sp,    val => { rb with sp := val.as64 }

@[simp] theorem RegLoc.read_with_x16 (l : RegLoc) (rb : MachineRegs) (w : BitVec 64) :
    l.read { rb with x16 := w } = l.read rb := by
  cases l with
  | x i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | sret => rfl
  | xHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | v i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | vHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | x26 => rfl
  | x28 => rfl
  | sp => rfl

@[simp] theorem RegLoc.read_with_x30 (l : RegLoc) (rb : MachineRegs) (w : BitVec 64) :
    l.read { rb with x30 := w } = l.read rb := by
  cases l with
  | x i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | sret => rfl
  | xHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | v i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | vHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | x26 => rfl
  | x28 => rfl
  | sp => rfl

@[simp] theorem RegLoc.read_with_x18 (l : RegLoc) (rb : MachineRegs) (w : BitVec 64) :
    l.read { rb with x18 := w } = l.read rb := by
  cases l with
  | x i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | sret => rfl
  | xHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | v i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | vHi i =>
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | x26 => rfl
  | x28 => rfl
  | sp => rfl

/-- First `n` GPR argument/return locations `[.x 0, ..., .x (n-1)]` (clamped at 8). -/
@[expose] def RegLoc.gprs (n : Nat) : List RegLoc :=
  (List.finRange 8).take n |>.map RegLoc.x

/-- First `n` GPR argument/return locations from `x0..x15` (clamped at 16), used by Go `ABIInternal`. -/
@[expose] def RegLoc.gprs16 (n : Nat) : List RegLoc :=
  ((List.finRange 8).map RegLoc.x ++ [RegLoc.sret] ++ (List.finRange 7).map RegLoc.xHi).take n

/-- First `n` SIMD argument/return locations `[.v 0, ..., .v (n-1)]` (clamped at 8). -/
@[expose] def RegLoc.simds (n : Nat) : List RegLoc :=
  (List.finRange 8).take n |>.map RegLoc.v

/-- First `n` SIMD argument/return locations from `v0..v15` (clamped at 16), used by Go `ABIInternal`. -/
@[expose] def RegLoc.simds16 (n : Nat) : List RegLoc :=
  ((List.finRange 8).map RegLoc.v ++ (List.finRange 8).map RegLoc.vHi).take n

@[simp] theorem RegLoc.simds_zero : RegLoc.simds 0 = [] := rfl
@[simp] theorem RegLoc.simds16_zero : RegLoc.simds16 0 = [] := rfl

/-- Explicit AAPCS64 calling-convention signature for a function. -/
structure CallSig where
  argLocs   : List RegLoc
  retLocs   : List RegLoc
  stackNeed : Nat := 0
  flavor    : AbiFlavor := .sysv
  deriving DecidableEq, Repr

namespace CallSig

/-- Standard C/Rust GPR-only signature: `x0..x_{nArgs-1}` → `x0..x_{nRets-1}`. -/
@[expose] def c (nArgs nRets : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs   := RegLoc.gprs nArgs
  retLocs   := RegLoc.gprs nRets
  stackNeed := stackNeed
  flavor    := flavor

/-- Indirect-return (`x8` sret) signature: `[x8, x0, ..., x_{nArgs-1}]` → `[]`. -/
@[expose] def sret (nArgs : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs   := .sret :: RegLoc.gprs nArgs
  retLocs   := []
  stackNeed := stackNeed
  flavor    := flavor

/-- Mixed GPR + SIMD AAPCS64 signature: `x0..x_{nGprArgs-1}, v0..v_{nSimdArgs-1}` →
    `x0..x_{nGprRets-1}, v0..v_{nSimdRets-1}`. -/
@[expose] def mixed (nGprArgs nSimdArgs nGprRets nSimdRets : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs   := RegLoc.gprs nGprArgs ++ RegLoc.simds nSimdArgs
  retLocs   := RegLoc.gprs nGprRets ++ RegLoc.simds nSimdRets
  stackNeed := stackNeed
  flavor    := flavor

/-- Go AArch64 `ABIInternal` signature: `x0..x_{nGprArgs-1}, v0..v_{nSimdArgs-1}`
    (optionally followed by `x28` (`g`), `x26` (closure context `ctxt`), and/or `sp`) →
    `x0..x_{nGprRets-1}, v0..v_{nSimdRets-1}` (up to 16 GPRs and 16 FP/SIMD regs),
    preserving only `{x28, x29, sp}`. -/
@[expose] def goInternal (nGprArgs nGprRets : Nat)
    (nSimdArgs nSimdRets : Nat := 0) (stackNeed : Nat := 0)
    (withG : Bool := false) (withCtxt : Bool := false) (withSp : Bool := false) : CallSig where
  argLocs   := RegLoc.gprs16 nGprArgs ++ RegLoc.simds16 nSimdArgs ++
    (if withG then [.x28] else []) ++ (if withCtxt then [.x26] else []) ++
    (if withSp then [.sp] else [])
  retLocs   := RegLoc.gprs16 nGprRets ++ RegLoc.simds16 nSimdRets
  stackNeed := stackNeed
  flavor    := .goInternal

/-- Populate a canonical `MachineRegs` from parallel lists of `RegLoc`s and `AbiVal`s
    (unlisted registers default to zero). -/
@[expose, reducible] def regsOfVals : List RegLoc → List AbiVal → MachineRegs
  | [], _ => {}
  | _, [] => {}
  | l :: ls, v :: vs => l.write (regsOfVals ls vs) v

/-- Read all argument values from `rb` according to `sig.argLocs`. -/
@[expose, reducible] def readArgs (sig : CallSig) (rb : MachineRegs) : List AbiVal :=
  sig.argLocs.map (RegLoc.read rb)

/-- Read all return values from `rb'` according to `sig.retLocs`. -/
@[expose, reducible] def readRets (sig : CallSig) (rb' : MachineRegs) : List AbiVal :=
  sig.retLocs.map (RegLoc.read rb')

@[simp] theorem readArgs_with_x16 (sig : CallSig) (rb : MachineRegs) (w : BitVec 64) :
    sig.readArgs { rb with x16 := w } = sig.readArgs rb := by
  unfold readArgs
  exact List.map_congr_left fun l _ => RegLoc.read_with_x16 l rb w

@[simp] theorem readArgs_with_x30 (sig : CallSig) (rb : MachineRegs) (w : BitVec 64) :
    sig.readArgs { rb with x30 := w } = sig.readArgs rb := by
  unfold readArgs
  exact List.map_congr_left fun l _ => RegLoc.read_with_x30 l rb w

@[simp] theorem readArgs_with_x18 (sig : CallSig) (rb : MachineRegs) (w : BitVec 64) :
    sig.readArgs { rb with x18 := w } = sig.readArgs rb := by
  unfold readArgs
  exact List.map_congr_left fun l _ => RegLoc.read_with_x18 l rb w

@[simp] theorem readArgs_length (sig : CallSig) (rb : MachineRegs) :
    (sig.readArgs rb).length = sig.argLocs.length :=
  List.length_map ..

@[simp] theorem readRets_length (sig : CallSig) (rb' : MachineRegs) :
    (sig.readRets rb').length = sig.retLocs.length :=
  List.length_map ..

/-- Append caller `sp` (`RegLoc.sp`) to `sig.argLocs` so a `CallSpec` / `FnSpecAt`
    can bind `rb.sp` (e.g. for outgoing stack arguments at `[rb.sp .. rb.sp + K)`). -/
@[expose] def withSp (sig : CallSig) : CallSig :=
  { sig with argLocs := sig.argLocs ++ [.sp] }

@[simp] theorem withSp_readArgs (sig : CallSig) (rb : MachineRegs) :
    sig.withSp.readArgs rb = sig.readArgs rb ++ [.gpr rb.sp] := by
  simp only [withSp, readArgs, List.map_append, List.map_cons, List.map_nil, RegLoc.read]

@[simp] theorem withSp_readRets (sig : CallSig) (rb' : MachineRegs) :
    sig.withSp.readRets rb' = sig.readRets rb' := rfl

@[simp] theorem withSp_stackNeed (sig : CallSig) :
    sig.withSp.stackNeed = sig.stackNeed := rfl

@[simp] theorem withSp_flavor (sig : CallSig) :
    sig.withSp.flavor = sig.flavor := rfl

end CallSig

@[simp] theorem CallSpec.listGetD_append_eq {α : Type _} (xs : List α) (y d : α) :
    CallSpec.listGetD (xs ++ [y]) xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact ih

@[simp] theorem CallSpec.a64_append_gpr (xs : List AbiVal) (v : BitVec 64) :
    CallSpec.a64 (xs ++ [.gpr v]) xs.length = v := by
  simp [CallSpec.a64]

/-- Calling-convention-abstract AAPCS64 procedure contract.
    Because `pre` and `post` only see `List AbiVal` (projected through `CallSig`), every
    `CallSpec` is automatically independent of `x16`, `x30`, and `x18`. -/
abbrev CallSpec := GenericCallSpec CallSig SepProp

namespace CallSpec

/-- Convert a `CallSpec` to a V1 `AtomSep.AbiSpec`. -/
@[expose] def toAbiSpec (s : CallSpec) : AbiSpec where
  stackNeed := s.sig.stackNeed
  pre       := fun rb => s.pre (s.sig.readArgs rb)
  post      := fun rb rb' => s.post (s.sig.readArgs rb) (s.sig.readRets rb')

/-- Universal `FrameX16` proof — holds for EVERY `CallSpec` with zero per-spec boilerplate. -/
theorem toAbiSpec_frameX16 (s : CallSpec) : s.toAbiSpec.FrameX16 :=
  ⟨fun rb w => by simp [toAbiSpec], fun rb rb' w => by simp [toAbiSpec]⟩

/-- Universal `FrameX30` proof — holds for EVERY `CallSpec` with zero per-spec boilerplate. -/
theorem toAbiSpec_frameX30 (s : CallSpec) : s.toAbiSpec.FrameX30 :=
  ⟨fun rb w => by simp [toAbiSpec], fun rb rb' w => by simp [toAbiSpec]⟩

/-- Universal `FrameX18` proof — holds for EVERY `CallSpec` with zero per-spec boilerplate. -/
theorem toAbiSpec_frameX18 (s : CallSpec) : s.toAbiSpec.FrameX18 :=
  ⟨fun rb w => by simp [toAbiSpec], fun rb rb' w => by simp [toAbiSpec]⟩

/-- Frame an invariant resource `R` onto both `pre` and `post` of a `CallSpec`. -/
@[expose] def frame (s : CallSpec) (R : SepProp) : CallSpec where
  sig  := s.sig
  pre  := fun args => s.pre args ∗ R
  post := fun args rets => s.post args rets ∗ R

/-- Wrap any V1 `AtomSep.AbiSpec` into a calling-convention-abstract `CallSpec` under `sig`
    (inheriting `abi.stackNeed`).
    When `abi.pre` inspects only `sig.argLocs` and `abi.post` inspects only `sig.argLocs` and
    `sig.retLocs`, `fnSpecAt_of_abiCallOk_ofAbiSpec` lifts an existing `AbiCallOk` proof into
    `FnSpecAt` in one line with automatic `rfl` discharge. -/
@[expose] def ofAbiSpec (sig : CallSig) (abi : AbiSpec) : CallSpec where
  sig  := { sig with stackNeed := abi.stackNeed }
  pre  := fun args => abi.pre (CallSig.regsOfVals sig.argLocs args)
  post := fun args rets =>
    abi.post (CallSig.regsOfVals sig.argLocs args) (CallSig.regsOfVals sig.retLocs rets)

/-! ### Ergonomic Typed Constructors (`fn0`..`fn8`, `fn*_void`, `fn*_pair`, `sret*`, FP/SIMD) -/

/-- `() → u64` C/Rust specification. -/
@[expose] def fn0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : SepProp) (post : BitVec 64 → SepProp) : CallSpec where
  sig  := .c 0 1 stackNeed flavor
  pre  := fun _ => pre
  post := fun _ rets => post (a64 rets 0)

/-- `() → ()` void C/Rust specification. -/
@[expose] def fn0_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : SepProp) (post : SepProp) : CallSpec where
  sig  := .c 0 0 stackNeed flavor
  pre  := fun _ => pre
  post := fun _ _ => post

/-- `() → (x0, x1)` pair-return C/Rust specification. -/
@[expose] def fn0_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : SepProp) (post : BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 0 2 stackNeed flavor
  pre  := fun _ => pre
  post := fun _ rets => post (a64 rets 0) (a64 rets 1)

/-- `(x0) → x0` specification. -/
@[expose] def fn1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → SepProp) (post : BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 1 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0)
  post := fun args rets => post (a64 args 0) (a64 rets 0)

/-- `(x0) → ()` void specification. -/
@[expose] def fn1_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → SepProp) (post : BitVec 64 → SepProp) : CallSpec where
  sig  := .c 1 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0)
  post := fun args _ => post (a64 args 0)

/-- `(x0) → (x0, x1)` pair-return specification. -/
@[expose] def fn1_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 1 2 stackNeed flavor
  pre  := fun args => pre (a64 args 0)
  post := fun args rets => post (a64 args 0) (a64 rets 0) (a64 rets 1)

/-- `(x0, x1) → x0` specification. -/
@[expose] def fn2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 2 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 rets 0)

/-- `(x0, x1) → ()` void specification. -/
@[expose] def fn2_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 2 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args _ => post (a64 args 0) (a64 args 1)

/-- `(x0, x1) → (x0, x1)` pair-return specification. -/
@[expose] def fn2_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 2 2 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 rets 0) (a64 rets 1)

/-- `(x0, x1, x2) → x0` specification. -/
@[expose] def fn3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 3 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 rets 0)

/-- `(x0, x1, x2) → ()` void specification. -/
@[expose] def fn3_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 3 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2)

/-- `(x0, x1, x2) → (x0, x1)` pair-return specification. -/
@[expose] def fn3_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 3 2 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 rets 0) (a64 rets 1)

/-- `(x0, x1, x2, x3) → x0` specification. -/
@[expose] def fn4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 4 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 rets 0)

/-- `(x0, x1, x2, x3) → ()` void specification. -/
@[expose] def fn4_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 4 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)

/-- `(x0, x1, x2, x3) → (x0, x1)` pair-return specification. -/
@[expose] def fn4_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) :
    CallSpec where
  sig  := .c 4 2 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 rets 0) (a64 rets 1)

/-- `(x0, x1, x2, x3, x4) → x0` specification. -/
@[expose] def fn5 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) :
    CallSpec where
  sig  := .c 5 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 rets 0)

/-- `(x0, x1, x2, x3, x4) → ()` void specification. -/
@[expose] def fn5_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) :
    CallSpec where
  sig  := .c 5 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)

/-- `(x0, x1, x2, x3, x4, x5) → x0` specification. -/
@[expose] def fn6 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      SepProp) : CallSpec where
  sig  := .c 6 1 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)
      (a64 rets 0)

/-- `(x0, x1, x2, x3, x4, x5) → ()` void specification. -/
@[expose] def fn6_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) :
    CallSpec where
  sig  := .c 6 0 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)

/-- `(x0..x6) → x0` specification. -/
@[expose] def fn7 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → SepProp) : CallSpec where
  sig  := .c 7 1 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
      (a64 rets 0)

/-- `(x0..x6) → ()` void specification. -/
@[expose] def fn7_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      SepProp) : CallSpec where
  sig  := .c 7 0 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)

/-- `(x0..x7) → x0` specification. -/
@[expose] def fn8 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .c 8 1 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
      (a64 args 7)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
      (a64 args 7) (a64 rets 0)

/-- `(x0..x7) → ()` void specification. -/
@[expose] def fn8_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → SepProp) : CallSpec where
  sig  := .c 8 0 stackNeed flavor
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
      (a64 args 7)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
      (a64 args 7)

/-- `(x8=sret) → ()` zero-GPR-arg indirect-return specification. -/
@[expose] def sret0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → SepProp)
    (post : BitVec 64 → SepProp) : CallSpec where
  sig  := .sret 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0)
  post := fun args _ => post (a64 args 0)

/-- `(x8=sret, x0) → ()` indirect-return specification. -/
@[expose] def sret1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .sret 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args _ => post (a64 args 0) (a64 args 1)

/-- `(x8=sret, x0, x1) → ()` indirect-return specification. -/
@[expose] def sret2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .sret 2 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2)

/-- `(x8=sret, x0, x1, x2) → ()` indirect-return specification. -/
@[expose] def sret3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .sret 3 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)

/-- `(x8=sret, x0, x1, x2, x3) → ()` indirect-return specification. -/
@[expose] def sret4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .sret 4 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)

/-! ### FP / SIMD Typed Constructors (`v0..v7` via `a128`) -/

/-- `(v0) → x0` specification. -/
@[expose] def fn_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 128 → SepProp)
    (post : BitVec 128 → BitVec 64 → SepProp) : CallSpec where
  sig  := .mixed 0 1 1 0 stackNeed flavor
  pre  := fun args => pre (a128 args 0)
  post := fun args rets => post (a128 args 0) (a64 rets 0)

/-- `(v0, v1) → x0` specification. -/
@[expose] def fn_v2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 128 → BitVec 128 → SepProp)
    (post : BitVec 128 → BitVec 128 → BitVec 64 → SepProp) : CallSpec where
  sig  := .mixed 0 2 1 0 stackNeed flavor
  pre  := fun args => pre (a128 args 0) (a128 args 1)
  post := fun args rets => post (a128 args 0) (a128 args 1) (a64 rets 0)

/-- `(x0, v0) → x0` specification. -/
@[expose] def fn_x1_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 128 → SepProp)
    (post : BitVec 64 → BitVec 128 → BitVec 64 → SepProp) : CallSpec where
  sig  := .mixed 1 1 1 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a128 args 1)
  post := fun args rets => post (a64 args 0) (a128 args 1) (a64 rets 0)

/-- `(x0, x1, v0) → x0` specification. -/
@[expose] def fn_x2_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 64 → BitVec 128 → SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 128 → BitVec 64 → SepProp) : CallSpec where
  sig  := .mixed 2 1 1 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a128 args 2)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a128 args 2) (a64 rets 0)

/-- `(x0, v0) → (x0, x1)` pair-return specification. -/
@[expose] def fn_x1_v1_pair (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 128 → SepProp)
    (post : BitVec 64 → BitVec 128 → BitVec 64 → BitVec 64 → SepProp) : CallSpec where
  sig  := .mixed 1 1 2 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a128 args 1)
  post := fun args rets => post (a64 args 0) (a128 args 1) (a64 rets 0) (a64 rets 1)

/-- `(v0) → v0` specification. -/
@[expose] def fn_v1_ret_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 128 → SepProp)
    (post : BitVec 128 → BitVec 128 → SepProp) : CallSpec where
  sig  := .mixed 0 1 0 1 stackNeed flavor
  pre  := fun args => pre (a128 args 0)
  post := fun args rets => post (a128 args 0) (a128 rets 0)

/-- `(v0, v1) → v0` specification. -/
@[expose] def fn_v2_ret_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 128 → BitVec 128 → SepProp)
    (post : BitVec 128 → BitVec 128 → BitVec 128 → SepProp) : CallSpec where
  sig  := .mixed 0 2 0 1 stackNeed flavor
  pre  := fun args => pre (a128 args 0) (a128 args 1)
  post := fun args rets => post (a128 args 0) (a128 args 1) (a128 rets 0)

/-- `(x0, v0) → v0` specification. -/
@[expose] def fn_x1_v1_ret_v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 128 → SepProp)
    (post : BitVec 64 → BitVec 128 → BitVec 128 → SepProp) : CallSpec where
  sig  := .mixed 1 1 0 1 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a128 args 1)
  post := fun args rets => post (a64 args 0) (a128 args 1) (a128 rets 0)

/-- `(v0) → ()` void specification. -/
@[expose] def fn_v1_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 128 → SepProp)
    (post : BitVec 128 → SepProp) : CallSpec where
  sig  := .mixed 0 1 0 0 stackNeed flavor
  pre  := fun args => pre (a128 args 0)
  post := fun args _ => post (a128 args 0)

/-- `(x0, v0) → ()` void specification. -/
@[expose] def fn_x1_v1_void (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv)
    (pre : BitVec 64 → BitVec 128 → SepProp)
    (post : BitVec 64 → BitVec 128 → SepProp) : CallSpec where
  sig  := .mixed 1 1 0 0 stackNeed flavor
  pre  := fun args => pre (a64 args 0) (a128 args 1)
  post := fun args _ => post (a64 args 0) (a128 args 1)

end CallSpec

end AtomSep.ABI.V2
