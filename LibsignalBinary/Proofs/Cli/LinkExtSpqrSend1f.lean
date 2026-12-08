/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b

/-!
# SPQR ↔ `Cli.SpqrSend` Ownership Bridges & `decode_state` (`Cli.LinkExtSpqrSend1f`)

Part of [LibsignalBinary](../../../README.md).

Proves `Spqr.*` ↔ `Cli.SpqrSend*` ownership equality bridges (`Chain`, `V1State`, `PqRatchetState`,
`States`, `Message`) and the `.gib2` contract `cli_spqr_send_decode_state_ok` matching
`CliSpqrSendExtDeps.decode_state_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac GName Entails ptsToU8 sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error ChainEpoch ChainEpochPB Chain ChainPB
  VersionNegotiationPB Message V1State PqRatchetState States StatesResult spqrPolyApi spqrAuthApi)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Spqr.Defs (spqrDecodeStateSym)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full nonProtocol_to_noMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (cli_spqr_decode_state_pool_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b (polyEncoderOwn_eq polyEncoderTag64Own_eq
  polyDecoderOwn_eq)

/-! ## 1. `Spqr.*` ↔ `Cli.SpqrSend*` Ownership Equality Bridges -/

theorem spqrByteVecOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn block p dq bs =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block p dq bs := rfl

private theorem spqrByteVecSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vs : List (List (BitVec 8))) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn block p dq vs =
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn block p dq vs
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn, RustVecU8SliceOwn]
    rw [spqrByteVecSliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem spqrErrorOwn_eq (ptr : BitVec 64) (dq : Dfrac) (err : Error) :
    LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorOwn ptr dq err =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorOwn ptr dq err := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorOwn
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorOwn
    LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorBytesMatch
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrErrorBytesMatch
  cases err <;> rfl

theorem messageOwn_eq (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    LibsignalBinary.Proofs.Spqr.Defs.MessageOwn ptr dq msg =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.MessageOwn ptr dq msg := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.MessageOwn LibsignalBinary.Proofs.Cli.SpqrSendDefs.MessageOwn
  cases msg.payload <;> rfl

private theorem chainEpochSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (es : List ChainEpoch) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochSliceOwn block p dq es =
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochSliceOwn block p dq es
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ChainEpochSliceOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochSliceOwn]
    rw [chainEpochSliceOwn_eq block dq rest (p + 0x70#64)]; rfl

theorem chainOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : Chain) :
    LibsignalBinary.Proofs.Spqr.Defs.ChainOwn block p dq ch =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainOwn block p dq ch := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.ChainOwn LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainOwn
    LibsignalBinary.Proofs.Spqr.Defs.VecDequeChainEpochOwn
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.VecDequeChainEpochOwn
  simp only [chainEpochSliceOwn_eq]; rfl

theorem chainResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (res : Except Error Chain) :
    LibsignalBinary.Proofs.Spqr.Defs.ChainResultOwn block p dq res =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainResultOwn block p dq res := by
  cases res with
  | ok ch => exact chainOwn_eq block p dq ch
  | error err =>
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ChainResultOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainResultOwn]
    simp only [show LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord =
      LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord from rfl, spqrErrorOwn_eq]

theorem sendKeyResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (res : Except Error (BitVec 32 × List (BitVec 8))) :
    LibsignalBinary.Proofs.Spqr.ChainDefs.SendKeyResultOwn block p dq res =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SendKeyResultOwn block p dq res := by
  cases res with
  | ok _ => rfl
  | error err =>
    dsimp only [LibsignalBinary.Proofs.Spqr.ChainDefs.SendKeyResultOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SendKeyResultOwn]
    simp only [spqrErrorOwn_eq]

private theorem chainEpochPBSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (es : List ChainEpochPB) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn block p dq es =
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn block p dq es
  | [], _ => rfl
  | e :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn,
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBOwn]
    rw [chainEpochPBSliceOwn_eq block dq rest (p + 0x70#64)]
    cases e.send <;> cases e.recv <;> rfl

theorem chainPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (pb : ChainPB) :
    LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn block p dq pb =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainPBOwn block p dq pb := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainPBOwn
  simp only [chainEpochPBSliceOwn_eq]; cases pb.params <;> rfl

theorem versionNegotiationPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (vn : VersionNegotiationPB) :
    LibsignalBinary.Proofs.Spqr.Defs.VersionNegotiationPBOwn block p dq vn =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.VersionNegotiationPBOwn block p dq vn := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.VersionNegotiationPBOwn
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.VersionNegotiationPBOwn
  cases vn.chainParams <;> rfl

private theorem optPolyEncPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (opt : Option CryptoVerification.LibsignalSpqrV1.PolynomialEncoder) :
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn block p dq opt =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn block p dq opt := by
  cases opt with
  | none => rfl
  | some _ =>
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PolynomialEncoderPBOwn,
      LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ProtoPolyEncoderOwn,
      LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn]
    simp only [spqrByteVecSliceOwn_eq]

private theorem optPolyDecPBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (opt : Option CryptoVerification.LibsignalSpqrV1.PolynomialDecoder) :
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn block p dq opt =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn block p dq opt := by
  cases opt with
  | none => rfl
  | some _ =>
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PolynomialDecoderPBOwn,
      LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyDecoderOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.ProtoPolyDecoderOwn,
      LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn]
    simp only [spqrByteVecSliceOwn_eq]

theorem v1StatePBOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (pb : V1State) :
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn block p dq pb =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.V1StatePBOwn block p dq pb := by
  unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.V1StatePBOwn
  cases pb.innerState with
  | none => rfl
  | some s =>
    cases s with
    | keysUnsampled st =>
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysUnsampledPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysUnsampledPBOwn]
      cases st.uc with | none => rfl | some u => cases u.auth <;> rfl
    | keysSampled st | ct1Received st | ekReceivedCt1Sampled st | ct2Sampled st =>
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysSampledPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysSampledPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1ReceivedPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1ReceivedPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkReceivedCt1SampledPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt2SampledPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt2SampledPBOwn]
      rw [optPolyEncPBOwn_eq]; cases st.uc with | none => rfl | some u => cases u.auth <;> rfl
    | headerSent st | ct1Sampled st =>
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedHeaderSentPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1SampledPBOwn]
      rw [optPolyEncPBOwn_eq, optPolyDecPBOwn_eq]; cases st.uc with | none => rfl | some u => cases u.auth <;> rfl
    | ekSentCt1Received st | noHeaderReceived st | headerReceived st | ct1Acknowledged st =>
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkSentCt1ReceivedPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedNoHeaderReceivedPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderReceivedPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedHeaderReceivedPBOwn,
        LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1AcknowledgedPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn]
      rw [optPolyDecPBOwn_eq]; cases st.uc with | none => rfl | some u => cases u.auth <;> rfl

theorem pqRatchetStateResultOwn_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (res : Except Error PqRatchetState) :
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PqRatchetStateResultOwn block p dq res =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PqRatchetStateResultOwn block p dq res := by
  cases res with
  | error err =>
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PqRatchetStateResultOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PqRatchetStateResultOwn]
    simp only [show LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.nicheMinus2Word from rfl, spqrErrorOwn_eq]
  | ok st =>
    dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PqRatchetStateResultOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PqRatchetStateResultOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PqRatchetStatePBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PqRatchetStatePBOwn]
    have hvn : LibsignalBinary.Proofs.Spqr.Defs.OptVersionNegotiationPBOwn block p dq st.versionNegotiation =
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.OptVersionNegotiationPBOwn block p dq st.versionNegotiation := by
      cases st.versionNegotiation with | none => rfl | some vn => exact versionNegotiationPBOwn_eq ..
    have hch : LibsignalBinary.Proofs.Spqr.Defs.OptChainPBOwn block (p + 48#64) dq st.chain =
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.OptChainPBOwn block (p + 48#64) dq st.chain := by
      cases st.chain with | none => rfl | some ch => exact chainPBOwn_eq ..
    rw [hvn, hch]
    cases st.inner with
    | none => rfl
    | some s =>
      cases s
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPqRatchetInnerPBOwn]
      rw [v1StatePBOwn_eq]

private theorem apiPolyEncOwn_eq (b : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (enc : spqrPolyApi.PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyEncoderOwn b p dq enc =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolyEncoderOwn b p dq enc := polyEncoderOwn_eq b p dq enc

private theorem apiPolyEncTag64Own_eq (b : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (enc : spqrPolyApi.PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own b p dq enc =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.PolyEncoderTag64Own b p dq enc := polyEncoderTag64Own_eq b p dq enc

private theorem apiPolyDecOwn_eq (b : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (dec : spqrPolyApi.PolyDecoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn b p dq dec =
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.PolyDecoderOwn b p dq dec := polyDecoderOwn_eq b p dq dec

theorem statesOwn_eq {F : ShaCompress} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) :
    LibsignalBinary.Proofs.Spqr.StatesDefs.StatesOwn block p dq st =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn block p dq st := by
  unfold LibsignalBinary.Proofs.Spqr.StatesDefs.StatesOwn
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn
  cases st with
  | keysUnsampled _ => rfl
  | ct1Sampled _ =>
    dsimp only; rw [apiPolyEncTag64Own_eq, apiPolyDecOwn_eq]; rfl
  | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | noHeaderReceived _
  | headerReceived _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
    dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedHeaderSentOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedHeaderSentOwn,
      LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedCt1ReceivedOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1ReceivedOwn,
      LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedEkSentCt1ReceivedOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkSentCt1ReceivedOwn,
      LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedEkReceivedCt1SampledOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkReceivedCt1SampledOwn,
      LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedCt2SampledOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt2SampledOwn]
    congr 1; funext _; simp only [apiPolyEncOwn_eq, apiPolyDecOwn_eq]; rfl

theorem statesResultOwn_eq {F : ShaCompress} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (res : StatesResult (States spqrPolyApi (spqrAuthApi F))) :
    LibsignalBinary.Proofs.Spqr.StatesDefs.StatesResultOwn block p dq res =
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesResultOwn block p dq res := by
  cases res with
  | ok st => exact statesOwn_eq block p dq st
  | error e =>
    cases e with
    | panic _ => rfl
    | err err =>
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.StatesResultOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesResultOwn]
      simp only [show LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord =
        LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord from rfl, spqrErrorOwn_eq]

/-! ## 2. `cli_spqr_send_decode_state_ok` -/

/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.decode_state_ok`
over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_send_decode_state_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hbs : bs.length ≤ 300000) (htight : TopStateTight realCrypto.F realPqxdhPrims.K bs) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (cliSpqrSendBudgets.decodeStatePhys bs.length)
        (cliSpqrSendBudgets.decodeStateSlots bs.length)
        cliSpqrSendBudgets.decodeStateStack) := by
  intro m
  have hp : cliSpqrSendBudgets.decodeStatePhys bs.length = SPQR_DECODE_POOL_PHYS := by
    dsimp only [cliSpqrSendBudgets, SPQR_DECODE_POOL_PHYS]; simp [hbs]
  have hs : cliSpqrSendBudgets.decodeStateSlots bs.length = SPQR_DECODE_POOL_SLOTS := by
    dsimp only [cliSpqrSendBudgets, SPQR_DECODE_POOL_SLOTS]; simp [hbs]
  refine AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec m.Heap m.Block
      vecHdrPtr sretPtr dq bs pa sa
      (cliSpqrSendBudgets.decodeStatePhys bs.length)
      (cliSpqrSendBudgets.decodeStateSlots bs.length)
      cliSpqrSendBudgets.decodeStateStack)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.spqrDecodeStateSpec, spqrDecodeStateSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      rw [pqRatchetStateResultOwn_eq]; exact Entails.rfl)
    (cli_spqr_decode_state_pool_of_nonProtocolNoMlKem hfull i sp0 γ lseFlag hstat hlse hm
      vecHdrPtr sretPtr dq bs pa sa _ _ _ htight (by rw [hp]) (by rw [hs])
      (by dsimp [cliSpqrSendBudgets]; decide))

/-- `.gib2` contract matching `CliSpqrSendExtDeps.decode_state_ok`. -/
theorem cli_spqr_send_decode_state_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hbs : bs.length ≤ 300000) (htight : TopStateTight realCrypto.F realPqxdhPrims.K bs) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (cliSpqrSendBudgets.decodeStatePhys bs.length)
        (cliSpqrSendBudgets.decodeStateSlots bs.length)
        cliSpqrSendBudgets.decodeStateStack) :=
  cli_spqr_send_decode_state_of_nonProtocolNoMlKem hfull i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm vecHdrPtr sretPtr dq bs pa sa hbs htight

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f
