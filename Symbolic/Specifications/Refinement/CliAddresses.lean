/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ModelTraces

/-!
# CLI Protocol Addresses, Serialization, and Directory Snapshots

**Trusted: definitions used by the statement.**

Factors protocol-address validation (`ValidCliAddress`, `ValidAddressPair`), binary address
serialization (`serializeAddress`, `serializeAddresses`), and directory-snapshot types
(`DirectorySnapshot`, `emptyDir`, `emptyDirs`) out of `CliSetup.lean` with zero dependency on
`RecordCodecs/Proto.lean`, `PqDir.lean`, or `CryptoGames.*`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ProtocolSetup)
open CryptoVerification.SignalSession (Address sessionFile)

/-- Default Alice ACI UUID used by legacy `FromInit` setups. -/
@[expose] def aliceUuid : String := "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b"

/-- Default Bob ACI UUID used by legacy `FromInit` setups. -/
@[expose] def bobUuid : String := "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6"

/-- Whether `c` is a canonical lowercase hexadecimal digit (`0-9` or `a-f`). -/
@[expose] def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Whether `s` is a canonical lowercase hyphenated 36-character UUID (`8-4-4-4-12`), accepted as
an ACI `ServiceId` by `libsignal-cli` (`cli/src/lib.rs:137-142`) and round-tripped identically by
`ServiceId::service_id_string`. -/
@[expose] def isAciUuid (s : String) : Bool :=
  let cs := s.toList
  cs.length == 36 &&
    (List.range 36).all fun i =>
      let c := cs.getD i ' '
      if i == 8 || i == 13 || i == 18 || i == 23 then c == '-'
      else isLowerHexChar c

/-- Valid CLI ACI protocol address: canonical hyphenated lowercase UUID and `DeviceId ∈ 1..=127`. -/
@[expose] def ValidCliAddress (a : Address) : Prop :=
  isAciUuid a.name = true ∧ 1 ≤ a.device ∧ a.device ≤ 127

/-- Pair of valid CLI protocol addresses belonging to distinct accounts (`aliceAddr.name ≠ bobAddr.name`,
ensuring distinct pinned `identities/<service_id>` paths and allowing arbitrary `DeviceId ∈ 1..=127`). -/
@[expose] def ValidAddressPair (aliceAddr bobAddr : Address) : Prop :=
  ValidCliAddress aliceAddr ∧ ValidCliAddress bobAddr ∧ aliceAddr.name ≠ bobAddr.name

/-- Address of participant `p` in a two-party `(alice, bob)` pair with arbitrary valid addresses. -/
@[expose] def addrOfPair (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) : Address :=
  if p = alice then aliceAddr else bobAddr

/-- Peer address of participant `p` in a two-party `(alice, bob)` pair. -/
@[expose] def peerOfPair (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) : Address :=
  if p = alice then bobAddr else aliceAddr

/-- Peer account name (`ServiceId`) of participant `p` in a two-party `(alice, bob)` pair. -/
@[expose] def peerNameOfPair (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) : String :=
  (peerOfPair alice aliceAddr bobAddr p).name

/-- Session file path (`sessions/<peer.text>`) of participant `p` in a two-party pair. -/
@[expose] def sessionPathOfPair (alice : Participant) (aliceAddr bobAddr : Address)
    (p : Participant) : String :=
  sessionFile (peerOfPair alice aliceAddr bobAddr p)

@[expose] def nameOf (r : ProtocolSetup) (p : Participant) : String :=
  if p = r.alice then aliceUuid else bobUuid

@[expose] def peerNameOf (r : ProtocolSetup) (p : Participant) : String :=
  if p = r.alice then bobUuid else aliceUuid

@[expose] def addrOf (r : ProtocolSetup) (p : Participant) : Address := ⟨nameOf r p, 1⟩

@[expose] def peerOf (r : ProtocolSetup) (p : Participant) : Address := ⟨peerNameOf r p, 1⟩

@[expose] def sessionPathOf (r : ProtocolSetup) (p : Participant) : String :=
  sessionFile (peerOf r p)

/-- UTF-8 byte encoding of `s`. -/
@[expose] def textBytes (s : String) : HwBytes :=
  s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat

/-- Decode hexadecimal byte pairs from a hyphenated UUID string. -/
@[expose] def parseUuidBytes (s : String) : HwBytes :=
  let hexVal (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec pairs : List Char → HwBytes
    | a :: b :: rest => BitVec.ofNat 8 (16 * hexVal a + hexVal b) :: pairs rest
    | _ => []
  pairs (s.toList.filter (· != '-'))

/-- Binary `ProtocolAddress` encoding (`0x00` ACI tag || 16-byte UUID || 1-byte device ID). -/
@[expose] def serializeAddress (a : Address) : HwBytes :=
  0x00#8 :: parseUuidBytes a.name ++ [BitVec.ofNat 8 a.device]

/-- Concatenated `(sender, recipient)` binary addresses written into `SignalMessage` field 6. -/
@[expose] def serializeAddresses (sender recipient : Address) : HwBytes :=
  serializeAddress sender ++ serializeAddress recipient

/-- Regular files in a participant's working directory (`none` when absent). -/
abbrev DirectorySnapshot := String → Option HwBytes

/-- Empty working directory with no regular files. -/
@[expose] def emptyDir : DirectorySnapshot := fun _ => none

/-- Empty working directories for every participant. -/
@[expose] def emptyDirs : Participant → DirectorySnapshot := fun _ => emptyDir

/-- Non-vacuity check: the default `(aliceUuid.1, bobUuid.1)` pair satisfies `ValidAddressPair`. -/
theorem validAddressPair_default : ValidAddressPair ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ := by
  unfold ValidAddressPair ValidCliAddress
  decide

end DY.Libsignal.Composed.Refinement.Cli
