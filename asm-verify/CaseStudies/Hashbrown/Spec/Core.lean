/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import AsmCore.Spec.AsciiNum

/-!
# ISA-Agnostic Whole-Binary CLI Specification for `hashbrown` v0.17.1 (`CaseStudies.Hashbrown.Spec.Core`)

- **Role:** `Role::Spec` (trusted ISA-agnostic specification, `0` theorems; imports **only**
  `AsmCore.Process.Semantics` and `AsmCore.Spec.AsciiNum` — zero `Arm64` and zero `X86` imports).
- **Observable Contract (`HashbrownCliUniversalStmtFor`):** Parameterized by
  `(M : AsmCore.Process.Machine)` and raw ELF64 bytes `elf`. For every valid Linux `execve(2)`
  input satisfying `HashbrownStdinBudget`, the process parses and loads cleanly, never faults,
  panics, or OOMs (`oom := fun _ _ => False`), and terminates in a state satisfying
  `HashbrownCliPost inputs.stdin` with zero external hooks or instruction overrides.

## Summary of CLI Behaviour

For every `inputs : ProcessInputs` satisfying `M.inputsValid inputs` and `HashbrownStdinBudget inputs`
(`inputs.stdin.length ≤ HashbrownCliMaxStdin`, `10 GiB`, and
`8 * 2 ^ 20 + 8 * inputs.stdin.length ≤ inputs.init.physMemAvail`):

| Input | Behaviour | `stdout` | `stderr` | Exit |
|---|---|---|---|---:|
| Empty `stdin` (`[]`) | nothing to do | `""` | `""` | `0` |
| `insert <k> <v>` | insert or overwrite `(k, v)` | `""` | `""` | `0` |
| `get <k>` | look up `k` | `"<v>\n"` or `"none\n"` | `""` | `0` |
| `remove <k>` | erase `k` (missing key is a no-op) | `""` | `""` | `0` |
| `contains <k>` | membership query | `"true\n"` or `"false\n"` | `""` | `0` |
| `with_capacity <n>` (`n ≤ MaxWithCapacity = 4096`) | reset to an empty map | `""` | `""` | `0` |
| `len` | current key count | `"<n>\n"` | `""` | `0` |
| `is_empty` | emptiness query | `"true\n"` or `"false\n"` | `""` | `0` |
| `clear` | erase all entries | `""` | `""` | `0` |
| Malformed line (unknown verb, wrong arity, non-digit, empty number, value `≥ 2^64`, `with_capacity` `> 4096`, stray spaces, `\r`, blank line) | skip line and continue | `""` | `"error: invalid command\n"` | `0` |
| Any line strictly longer than `MaxLineLen` (`4096` bytes) | reject entire input before executing any command | `""` | `"error: line too long\n"` | `1` |
-/

@[expose] public section

namespace CaseStudies.Hashbrown

open AsmCore AsmCore.Process

/-! ## 1. Input Bounds -/

/-- `10 GiB` maximum `stdin` length (`10 * 2 ^ 30 = 10,737,418,240` bytes). -/
def HashbrownCliMaxStdin : Nat := 10 * 2 ^ 30

/-- Maximum byte length of a single `\n`-stripped line in `stdin` (`4096` bytes). If any line is
    strictly longer than `MaxLineLen`, the binary rejects the whole run with exit code `1` before
    executing any command. -/
def MaxLineLen : Nat := 4096

/-- Maximum requested element capacity accepted by `with_capacity <n>` (`4096`, allocating up to
    `8192` SwissTable buckets). Larger values are rejected as invalid commands. -/
def MaxWithCapacity : Nat := 4096

/-! ## 2. Command Syntax & Line Splitting -/

/-- Parsed CLI command on 64-bit unsigned keys, values, and bounded initial capacities. -/
inductive CliCmd where
  | insert       (k v : BitVec 64)
  | get          (k : BitVec 64)
  | remove       (k : BitVec 64)
  | contains     (k : BitVec 64)
  | withCapacity (cap : BitVec 64)
  | len
  | isEmpty
  | clear
  deriving DecidableEq, Repr

/-- Strip an exact byte prefix `pfx` from `bs`, returning the remaining suffix when it matches. -/
def stripBytePrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | [], bs => some bs
  | p :: ps, b :: bs => if p == b then stripBytePrefix ps bs else none
  | _ :: _, [] => none

/-- Split `bs` at the first occurrence of byte `sep`, returning `(before, after)`. -/
def splitFirstByte (sep : BitVec 8) : List (BitVec 8) → Option (List (BitVec 8) × List (BitVec 8))
  | [] => none
  | b :: bs =>
    if b == sep then some ([], bs)
    else (splitFirstByte sep bs).map fun (lhs, rhs) => (b :: lhs, rhs)

/-- Parse one `\n`-stripped line:
    `insert <u64> <u64>` | `get <u64>` | `remove <u64>` | `contains <u64>` |
    `with_capacity <u64>` (`≤ MaxWithCapacity`) | `len` | `is_empty` | `clear`,
    separated by single ASCII spaces (`0x20`). -/
def parseCommand (line : List (BitVec 8)) : Option CliCmd := do
  if let some rest := stripBytePrefix (bytesOfString "insert ") line then
    let (ks, vs) ← splitFirstByte 0x20#8 rest
    return .insert (← parseDecimalU64 ks) (← parseDecimalU64 vs)
  if let some rest := stripBytePrefix (bytesOfString "remove ") line then
    return .remove (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "get ") line then
    return .get (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "contains ") line then
    return .contains (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "with_capacity ") line then
    let cap ← parseDecimalU64 rest
    guard (cap.toNat ≤ MaxWithCapacity)
    return .withCapacity cap
  if line == bytesOfString "len" then return .len
  if line == bytesOfString "is_empty" then return .isEmpty
  if line == bytesOfString "clear" then return .clear
  none

/-- Split a byte list on every occurrence of `sep` (`splitOnByte sep [] = [[]]`). -/
def splitOnByte (sep : BitVec 8) : List (BitVec 8) → List (List (BitVec 8))
  | [] => [[]]
  | b :: bs =>
    if b == sep then
      [] :: splitOnByte sep bs
    else
      match splitOnByte sep bs with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls

/-- Split `stdin` on `\n` (`0x0a`), ignoring one optional trailing `\n`; returns `[]` on `[]`. -/
def splitLines (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  if bs.isEmpty then []
  else
    let core := if bs.getLast? == some 0x0a#8 then bs.dropLast else bs
    splitOnByte 0x0a#8 core

/-! ## 3. Pure Finite-Map Semantics & Output Specification -/

/-- Pure association-list finite map reference model for the stock-linked `hashbrown_cli` ELF. -/
abbrev CliMap := List (BitVec 64 × BitVec 64)

/-- Look up key `k` in `CliMap`. -/
def cliMapLookup (k : BitVec 64) : CliMap → Option (BitVec 64)
  | [] => none
  | (k', v') :: rest => if k' == k then some v' else cliMapLookup k rest

/-- Erase all entries with key `k` from `CliMap`. -/
def cliMapErase (k : BitVec 64) : CliMap → CliMap
  | [] => []
  | (k', v') :: rest => if k' == k then cliMapErase k rest else (k', v') :: cliMapErase k rest

/-- Insert or overwrite `(k, v)` in `CliMap`. -/
def cliMapInsert (k v : BitVec 64) (m : CliMap) : CliMap :=
  (k, v) :: cliMapErase k m

/-- Format the output of `get <k>` as `"<v>\n"` (decimal) if found, or `"none\n"` if absent. -/
def formatGetResult : Option (BitVec 64) → List (BitVec 8)
  | some v => formatDecimalNat v.toNat ++ bytesOfString "\n"
  | none   => bytesOfString "none\n"

/-- Format the output of a boolean query (`contains <k>` or `is_empty`) as `"true\n"` or `"false\n"`. -/
def formatBoolResult (b : Bool) : List (BitVec 8) :=
  bytesOfString (if b then "true\n" else "false\n")

/-- Pure left fold over `lines` starting from an empty map, accumulating `(stdout, stderr)`. -/
def evalLines (lines : List (List (BitVec 8))) : List (BitVec 8) × List (BitVec 8) :=
  let step := fun ((m, o, e) : CliMap × List (BitVec 8) × List (BitVec 8)) line =>
    match parseCommand line with
    | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
    | some (.insert k v)     => (cliMapInsert k v m, o, e)
    | some (.remove k)       => (cliMapErase k m, o, e)
    | some (.get k)          => (m, o ++ formatGetResult (cliMapLookup k m), e)
    | some (.contains k)     => (m, o ++ formatBoolResult (cliMapLookup k m).isSome, e)
    | some (.withCapacity _) => ([], o, e)
    | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
    | some .isEmpty          => (m, o ++ formatBoolResult m.isEmpty, e)
    | some .clear            => ([], o, e)
  let (_, o, e) := lines.foldl step ([], [], [])
  (o, e)

/-- Observable termination postcondition for `hashbrown_cli` on `stdin`:
    - if any line in `splitLines stdin` has byte length `> MaxLineLen` (`4096`), rejects the entire
      input before executing any command (`exitCode = 1#64`, `signal = none`, `stdout = []`,
      `stderr = "error: line too long\n"`);
    - otherwise runs `evalLines (splitLines stdin)` and exits cleanly (`exitCode = 0#64`,
      `signal = none`, `stdout = o`, `stderr = e`). -/
def HashbrownCliPost (stdin : List (BitVec 8)) (out : ProcessOutcome) : Prop :=
  if (splitLines stdin).any (·.length > MaxLineLen) then
    out.exitCode = 1#64 ∧ out.signal = none ∧
    out.stdout = [] ∧ out.stderr = bytesOfString "error: line too long\n"
  else
    let (o, e) := evalLines (splitLines stdin)
    out.exitCode = 0#64 ∧ out.signal = none ∧ out.stdout = o ∧ out.stderr = e

/-! ## 4. ISA-Agnostic Whole-Binary Verification Statement -/

/-- Input-size and physical-memory budget for the stock-linked `hashbrown_cli` binary:
    `inputs.stdin` is at most `HashbrownCliMaxStdin` (`10 GiB`) and at least
    `8 MiB + 8 * inputs.stdin.length` (`8 * 2 ^ 20 + 8 * inputs.stdin.length`) of physical
    memory is available for the `mallocng` allocator. -/
def HashbrownStdinBudget (inputs : ProcessInputs) : Prop :=
  inputs.stdin.length ≤ HashbrownCliMaxStdin ∧
  8 * 2 ^ 20 + 8 * inputs.stdin.length ≤ inputs.init.physMemAvail

/-- ISA-agnostic headline end-to-end theorem statement for `hashbrown_cli` on machine `M`: the
    binary parses, and for every `inputs : ProcessInputs` satisfying `M.inputsValid inputs` and
    `HashbrownStdinBudget inputs`, the static safe-Rust `std` + stock `musl` `mallocng` binary
    parses and loads cleanly, never faults, panics, or OOMs (`oom := fun _ _ => False`), and
    terminates in a state satisfying `HashbrownCliPost inputs.stdin` with zero external hooks or
    instruction overrides. -/
def HashbrownCliUniversalStmtFor (M : Machine) (elf : List (BitVec 8)) : Prop :=
  AsmCore.Process.ElfRunsTo M elf
    (fun inputs => M.inputsValid inputs ∧ HashbrownStdinBudget inputs)
    (fun inputs => HashbrownCliPost inputs.stdin)
    (fun _ _ => False)
    M.defaultProg

end CaseStudies.Hashbrown
