/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.PureCRel -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.BobKyberNone
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.P3Reach
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import

/-!
# `PureBobKyberNone` Record-Encoding Bridge and `hp3_of_bobKyberNone`

Proves `recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩` under `< 2 ^ 63`,
`pendingKyberPreKey_eq_none_of_encodeRecord_lt`, and `hp3_of_bobKyberNone` discharging
`rr.current.receiverChains ≠ [] ∧ rr.current.pendingKyberPreKey = none` from `PureBobKyberNone` and
`TR.StateRel`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.RpkCli

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E.Record (encodeRecord encPendingPreKey encPendingKyber)
open CryptoProofLib.Refinement (ExternInterpretation)

/-- Converts a `Session HwBytes` (including `pendingPreKey` and `pendingKyberPreKey` payloads) into
a `RecordRec` with `previous = []`. -/
@[expose] def sessionToRecordRecPending (s : Session HwBytes) : RecordRec where
  current :=
    { Swarm.Phase0WholeFunctionBridge.sessionToSessionRec s with
      pendingPreKey := s.pendingPreKey.map fun p => (encPendingPreKey p, [])
      pendingKyberPreKey := s.pendingKyberPreKey.map fun p => (encPendingKyber p, []) }
  previous := []

/-- Any session `s` whose encoded record has length `< 2 ^ 63` satisfies
`recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩`. -/
theorem recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
    (s : Session HwBytes) (hlen : (encodeRecord ⟨some s⟩).length < 2 ^ 63) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ :=
  Symbolic.Swarm.CREF.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s hlen

/-- `recordBytes` uniquely determines whether `current.pendingKyberPreKey` is `none`. -/
theorem recordBytes_pendingKyberPreKey_eq_none_iff {r₁ r₂ : RecordRec} (h : recordBytes r₁ = recordBytes r₂) :
    r₁.current.pendingKyberPreKey = none ↔ r₂.current.pendingKyberPreKey = none :=
  Symbolic.Swarm.CREF.recordBytes_pendingKyberPreKey_eq_none_iff h

@[simp] theorem sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff (s : Session HwBytes) :
    (sessionToRecordRecPending s).current.pendingKyberPreKey = none ↔ s.pendingKyberPreKey = none :=
  Symbolic.Swarm.CREF.sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff s

/-- Post-state bridge: if `bs = encodeRecord ⟨some s'⟩`, `bs.length < 2 ^ 63`, and
`s'.pendingKyberPreKey = none`, then every `rr : RecordRec` with `bs = recordBytes rr` has
`rr.current.pendingKyberPreKey = none`. -/
theorem pendingKyberPreKey_eq_none_of_encodeRecord_lt
    {bs : HwBytes} {s' : Session HwBytes} {rr : RecordRec} (henc : bs = encodeRecord ⟨some s'⟩)
    (hlen : bs.length < 2 ^ 63) (hkyb : s'.pendingKyberPreKey = none) (hrr : bs = recordBytes rr) :
    rr.current.pendingKyberPreKey = none :=
  Symbolic.Swarm.CREF.pendingKyberPreKey_eq_none_of_encodeRecord_lt henc hlen hkyb hrr

/-- Discharges `rr.current.receiverChains ≠ [] ∧ rr.current.pendingKyberPreKey = none` from
`PureBobKyberNone`, a stored `TRState` snapshot for Bob, and `TR.StateRel`. -/
theorem hp3_of_bobKyberNone
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {records : Participant → Option HwBytes}
    {rec : HwBytes} {rr : RecordRec} {stateIdx : Nat} {st : DY.Libsignal.TripleRatchet.TRState}
    (hbob : PureBobKyberNone r records) (hrec : records r.bob = some rec) (hrr : rec = recordBytes rr)
    (hloc : ((PersistentLocalState.getLocalState r.bob stateIdx :
      Traceful DY.Libsignal.TripleRatchet.TRState).run (runTraceMoves r ms)).1 = some st)
    (hrel : TR.StateRel interpretation S g st rr) :
    rr.current.receiverChains ≠ [] ∧ rr.current.pendingKyberPreKey = none := by
  refine ⟨receiverChains_ne_nil_of_getLocalState_length hloc ?_, hbob rr (hrr ▸ hrec)⟩
  have hlen := congrArg (fun s => s.receiverChains.length) hrel.2
  simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using hlen

end Symbolic.Swarm.CREF.CliPure.RpkCli
