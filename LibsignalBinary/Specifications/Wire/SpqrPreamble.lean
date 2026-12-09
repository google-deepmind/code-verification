/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Shared SPQR Message Preamble & Varint Specification

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Single source of truth for SPQR's 10-byte
overflow-dropping LEB128 varint decoder (`maxVarintBytes`, `spqrVarintAux`, `spqrDecodeVarint`) and
`MsgPreamble` parser (`MsgPreamble`, `msgPreamble?`, `msgPreambleOk`, `spqr/src/lib.rs:507–590`).

Shared by `Symbolic/Specifications/Refinement/WireFormat.lean` and
`LibsignalBinary/Specifications/LibsignalSpqr.lean` with zero `CryptoGames` imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.LibsignalSpqr

/-- `MAX_VARINT_BYTES_LEN` (`src/lib.rs:507`). -/
abbrev maxVarintBytes : Nat := 10

/-- The loop of spqr's `decode_varint` (`src/lib.rs:537–553`) at iteration `i` (`i < 10`), with
`out` the bits decoded so far and `bs` the bytes from `start_at + i` on: the value and the bytes
after the terminating byte, or `none` (`Err(MsgDecode)`). The loop runs while
`i < max_i = min(10, len − start_at)`: running out of bytes (`[]`) or reaching `i = 10` without a
byte `< 0x80` is an error. `out` is a `u64`: the shift drops bits past 63, with no overflow check. -/
def spqrVarintAux : Nat → BitVec 64 → List (BitVec 8) → Option (BitVec 64 × List (BitVec 8))
  | _, _, [] => none
  | i, out, b :: rest =>
    let out := out ||| ((b &&& 0x7F#8).zeroExtend 64 <<< (7 * i))
    if b &&& 0x80#8 = 0#8 then some (out, rest)
    else if i + 1 = maxVarintBytes then none
    else spqrVarintAux (i + 1) out rest

/-- `decode_varint(msg, at)` (`src/lib.rs:536–554`): the decoded `u64` and the bytes remaining at
the advanced `at'`. -/
def spqrDecodeVarint (bs : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  spqrVarintAux 0 0#64 bs

/-- `MsgPreamble` (`src/lib.rs:556–561`): version byte, epoch, index, remaining bytes. -/
structure MsgPreamble where
  /-- Wire version byte. -/
  version : BitVec 8
  /-- Non-zero SPQR epoch number (0 only for empty preambles). -/
  epoch : BitVec 64
  /-- Message index within the epoch (`< 2 ^ 32`). -/
  index : BitVec 32
  /-- Unconsumed trailing payload bytes. -/
  remaining : List (BitVec 8)
  deriving DecidableEq

/-- **`msg_preamble(msg)`** (`src/lib.rs:563–590`): `some` = `Ok`, `none` = `Err(MsgDecode)`.
* empty message: `Ok { version: 0, epoch: 0, index: 0, remaining: [] }` (`:564–571`);
* else `version = msg[0]` (`:572`), `epoch = decode_varint(msg, 1)` (`:574`), rejected if `0`
  (`:575–577`); `index = decode_varint(..)` converted with `u32::try_from`, rejected if
  `≥ 2^32` (`:578–580`); the `at > len` test (`:581–583`) cannot fire after a successful
  `decode_varint`; `remaining = msg[at..]` (`:588`). -/
def msgPreamble? : List (BitVec 8) → Option MsgPreamble
  | [] => some ⟨0#8, 0#64, 0#32, []⟩
  | version :: rest =>
    match spqrDecodeVarint rest with
    | none => none
    | some (epoch, rest) =>
      if epoch = 0#64 then none
      else match spqrDecodeVarint rest with
        | none => none
        | some (index, rest) =>
          if index.toNat < 2 ^ 32 then some ⟨version, epoch, index.setWidth 32, rest⟩
          else none

/-- `msg_preamble(msg)` is `Ok`. -/
def msgPreambleOk (msg : List (BitVec 8)) : Bool := (msgPreamble? msg).isSome

end CryptoVerification.LibsignalSpqr
