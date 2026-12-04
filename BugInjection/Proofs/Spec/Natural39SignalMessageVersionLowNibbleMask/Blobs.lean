/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Natural.Bug39.Witness

/-!
# Fast Precomputed Witness Byte Blobs (`Blobs.lean`)

Isolates the WHNF-precomputed byte lists (`leakCk1Fast`, `leakSpqr1Fast`, `in3Fast`, `coins3Fast`,
`out3Fast`) and their `hexBytes "<str>" = *Fast` bridges from
`N39SignalMessageVersionLowNibbleMaskCli.trace` without intermediate `match` wrapper definitions.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open Symbolic.BugInjection (hexBytes)

section HexElab
open Lean (Expr MetaM getConstInfo mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (b : UInt8) : MetaM Nat := do
  let n := b.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then return n - '0'.toNat
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then return n - 'a'.toNat + 10
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then return n - 'A'.toNat + 10
  else Lean.throwError "invalid ASCII hex byte 0x{String.ofList (Nat.toDigits 16 n)}"

private meta def mkBVExpr (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

private meta def mkByteListFromHex (s : String) : MetaM Expr := do
  let arr := s.toByteArray
  if arr.size % 2 != 0 then
    Lean.throwError "hex string has odd byte length {arr.size}"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi ← hexNib (arr.get! (2 * revIdx))
    let lo ← hexNib (arr.get! (2 * revIdx + 1))
    let v := 16 * hi + lo
    acc := mkApp3 (mkConst ``List.cons [0]) bv8 (mkBVExpr 8 v) acc
  return acc

private meta def traceElemAt (idx : Nat) : MetaM Expr := do
  let c ← getConstInfo ``Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli.trace
  let mut cur := c.value!
  for _ in [0:idx] do
    cur := cur.getAppArgs[2]!
  return cur.getAppArgs[1]!

private meta def extractTraceHexStr (kind : Nat) : MetaM String := do
  let e ← match kind with
    | 0 => do
      let el ← traceElemAt 3
      pure el.getAppArgs[0]!.getAppArgs[1]!.getAppArgs[0]!
    | 1 => do
      let el ← traceElemAt 4
      pure el.getAppArgs[0]!.getAppArgs[1]!.getAppArgs[0]!
    | 2 => do
      let el ← traceElemAt 5
      let rev := el.getAppArgs[0]!
      pure rev.getAppArgs[2]!.getAppArgs[0]!
    | 3 => do
      let el ← traceElemAt 5
      let rev := el.getAppArgs[0]!
      pure rev.getAppArgs[3]!.getAppArgs[0]!
    | _ => do
      let el ← traceElemAt 5
      let rev := el.getAppArgs[0]!
      let somePair := rev.getAppArgs[4]!.getAppArgs[1]!
      pure somePair.getAppArgs[3]!.getAppArgs[0]!
  match e with
  | .lit (.strVal s) => return s
  | _ => throwError "expected strVal literal, got {e}"

end HexElab

local elab "trace_hex_str " k:num : term => do
  let s ← extractTraceHexStr k.getNat
  return Lean.mkStrLit s

local elab "trace_hex_chars " k:num : term => do
  let s ← extractTraceHexStr k.getNat
  return Lean.toExpr s.toList

local elab "trace_hex_fast " k:num : term => do
  let s ← extractTraceHexStr k.getNat
  mkByteListFromHex s

abbrev n39WitnessTrace : List CliEvent :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli.trace

abbrev leakCk1HexStr : String := trace_hex_str 0
abbrev leakSpqr1HexStr : String := trace_hex_str 1
abbrev in3HexStr : String := trace_hex_str 2
abbrev coins3HexStr : String := trace_hex_str 3
abbrev out3HexStr : String := trace_hex_str 4

@[expose] def leakCk1Fast : HwBytes := trace_hex_fast 0
@[expose] def leakSpqr1Fast : HwBytes := trace_hex_fast 1
@[expose] def in3Fast : HwBytes := trace_hex_fast 2
@[expose] def coins3Fast : HwBytes := trace_hex_fast 3
@[expose] def out3Fast : HwBytes := trace_hex_fast 4

private def n39HexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private theorem n39HexBytes_ofList (cs : List Char) :
    hexBytes (String.ofList cs) = hexBytes.go n39HexDigit cs := by
  unfold hexBytes n39HexDigit
  rw [String.toList_ofList]

section FastBridges
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def leakCk1Chars : List Char := trace_hex_chars 0
private def leakSpqr1Chars : List Char := trace_hex_chars 1
private def in3Chars : List Char := trace_hex_chars 2
private def coins3Chars : List Char := trace_hex_chars 3
private def out3Chars : List Char := trace_hex_chars 4

private theorem leakCk1Str_eq : leakCk1HexStr = String.ofList leakCk1Chars := rfl
private theorem leakSpqr1Str_eq : leakSpqr1HexStr = String.ofList leakSpqr1Chars := rfl
private theorem in3Str_eq : in3HexStr = String.ofList in3Chars := rfl
private theorem coins3Str_eq : coins3HexStr = String.ofList coins3Chars := rfl
private theorem out3Str_eq : out3HexStr = String.ofList out3Chars := rfl

private theorem leakCk1Go_eq : hexBytes.go n39HexDigit leakCk1Chars = leakCk1Fast :=
  beq_iff_eq.mp (by decide +kernel)
private theorem leakSpqr1Go_eq : hexBytes.go n39HexDigit leakSpqr1Chars = leakSpqr1Fast :=
  beq_iff_eq.mp (by decide +kernel)
private theorem in3Go_eq : hexBytes.go n39HexDigit in3Chars = in3Fast :=
  beq_iff_eq.mp (by decide +kernel)
private theorem coins3Go_eq : hexBytes.go n39HexDigit coins3Chars = coins3Fast :=
  beq_iff_eq.mp (by decide +kernel)
private theorem out3Go_eq : hexBytes.go n39HexDigit out3Chars = out3Fast :=
  beq_iff_eq.mp (by decide +kernel)

theorem leakCk1Hex_eq : hexBytes leakCk1HexStr = leakCk1Fast := by
  rw [leakCk1Str_eq, n39HexBytes_ofList, leakCk1Go_eq]

theorem leakSpqr1Hex_eq : hexBytes leakSpqr1HexStr = leakSpqr1Fast := by
  rw [leakSpqr1Str_eq, n39HexBytes_ofList, leakSpqr1Go_eq]

theorem in3Hex_eq : hexBytes in3HexStr = in3Fast := by
  rw [in3Str_eq, n39HexBytes_ofList, in3Go_eq]

theorem coins3Hex_eq : hexBytes coins3HexStr = coins3Fast := by
  rw [coins3Str_eq, n39HexBytes_ofList, coins3Go_eq]

theorem out3Hex_eq : hexBytes out3HexStr = out3Fast := by
  rw [out3Str_eq, n39HexBytes_ofList, out3Go_eq]

end FastBridges

theorem leakSpqr1Fast_length : leakSpqr1Fast.length = 3926 := by decide +kernel
theorem leakCk1Fast_length : leakCk1Fast.length = 32 := by decide +kernel
theorem coins3Fast_length : coins3Fast.length = 32 := by decide +kernel

end Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
