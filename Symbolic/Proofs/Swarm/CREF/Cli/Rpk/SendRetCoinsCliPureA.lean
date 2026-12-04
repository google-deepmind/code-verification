/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.PureCanon
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- shake: keep
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDecDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.MachineEvents
public import Symbolic.Specifications.Concrete.SessionRecord
public import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA

/-!
# Send-Wire Coin Roundtrips and Pending-Record Encoding

Proves 32-byte key and 16-byte block roundtrips, re-exports send-wire ghost
helpers, and relates `recordBytes (sessionToRecordRecPending s)` to `encodeRecord`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr newRandoms_append_rnd runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

cref_open
open DY.Libsignal.Refinement (PbValue encodeField)
open DY.Libsignal.TripleRatchet
open CryptoVerification
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalTripleRatchet

abbrev SpqrSem := OpaqueSymbolSemantics
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Record (encSession encSenderChain encReceiverChain encChainKey
  encPendingPreKey encPendingKyber)
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR

/-! ## Byte and block roundtrips -/

theorem keyToBytes32_bytesToKey32_c (bs : List (BitVec 8)) (h : bs.length = 32) :
    CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.keyToBytes32_bytesToKey32_c bs h

theorem blockToBytesLE_bytesToBlock_c (bs : List (BitVec 8)) (h : bs.length = 16) :
    CryptoGames.CBC.blockToBytesLE (CryptoGames.CBC.bytesToBlock bs) = bs :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.blockToBytesLE_bytesToBlock_c bs h

/-! ## Record byte encoding for `sessionToRecordRecPending` -/

open Swarm.Phase0WholeFunctionBridge

@[expose] def sessionToRecordRecPending (s : Session (List (BitVec 8))) : RecordRec :=
  { current :=
      { (Swarm.Phase0WholeFunctionBridge.sessionToSessionRec s) with
        pendingPreKey := s.pendingPreKey.map fun p => (CryptoVerification.E2E.Record.encPendingPreKey p, []),
        pendingKyberPreKey := s.pendingKyberPreKey.map fun p => (CryptoVerification.E2E.Record.encPendingKyber p, []) },
    previous := [] }

theorem recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    (s : Session (List (BitVec 8))) (halice : s.aliceBaseKey.length < 2 ^ 64)
    (hpq : s.state.pqRatchetState.length < 2 ^ 64)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (hsess_len : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) = CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩ :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 s halice hpq hseeds hsess_len

theorem encSession_length_le_encodeRecord (s : Session (List (BitVec 8))) :
    (encSession s).length ≤ (CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩).length := by
  unfold CryptoVerification.E2E.Record.encodeRecord CryptoVerification.E2E.Record.msgField CryptoVerification.E2E.Record.lenField
  simp only [Option.map_some, List.length_append]; omega

theorem pqRatchetState_length_le_encSession (s : Session (List (BitVec 8))) :
    s.state.pqRatchetState.length ≤ (encSession s).length := by
  unfold encSession
  have : s.state.pqRatchetState.length ≤ (CryptoVerification.E2E.Record.bytesField 15 s.state.pqRatchetState).length := by
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField; split_ifs with h <;> simp [h]; omega
  simp only [List.length_append]; omega

end Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
