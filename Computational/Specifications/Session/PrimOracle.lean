/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
public import Computational.Specifications.MainSecurity.SessionCodecs
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Session primitive oracle (DSL-free)

**Trusted: the statement.** See `Computational/docs/TRUSTED_BASE.md`. Its import
closure contains nothing from `Proofs/ReductionDsl/`.

1. In namespace `ReductionDsl`: primitive operation enums (`AtomicSymOp`, `AtomicGroupOp`,
   `AtomicSpqrKemOp`, `AtomicCurveCheckOp`, `AtomicPtEncOp`, `AtomicPtDecOp`), SPQR V1 helpers
   (`e2eReadU32BE`, `splitSpqrPrev`, `joinSpqrPrev`, `spqrMsgPayloadSuffix`), and concrete tuple
   abbreviations (`SpqrChainV`, ...) for SPQR state values.
2. In namespace `SessionPrim`: concrete-typed SPQR conversion and transition helpers (`spqr*ToV`,
   `spqr*OfV`, `spqr*Eval`), the session primitive oracle `sessPrimSpec ℓ Pt` over `SessOp` with
   query/answer types `SessOp.Dom` / `SessOp.Cod`, and its implementation `sessPrimImpl` (including
   the uniform group-element sampler `samplePt`).
3. Canonical `BitCodec` instances on `SessOp`, its query/answer types, and the query/answer sigma
   type.
-/

@[expose] public section

set_option autoImplicit false

namespace ReductionDsl

open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA

/-! ## Primitive operation enums -/

/-- Curve25519 point canonicality checks on `PublicKey` values and serialized `SignalMessage` headers. -/
inductive AtomicCurveCheckOp where
  | decEncCheck | checkRatchetKeyOnCurve
  deriving DecidableEq, Repr

/-- Point serialization operation `encT : Pt → PublicKey`. -/
inductive AtomicPtEncOp where | ptEncPk deriving DecidableEq, Repr

/-- Point deserialization operation `decT : PublicKey → Option Pt`. -/
inductive AtomicPtDecOp where | ptDecPk deriving DecidableEq, Repr

/-- Session symmetric, HMAC-SHA256, AES-256, and Curve25519 operations over `C : Crypto`. -/
inductive AtomicSymOp where
  | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
  | aes256CbcEnc | aes256CbcDec | signalMsgEncode | signalMsgVerifyMac
  | hmacSha256Op (w : ℕ+) | aes256EncBlock | aes256DecBlock
  deriving DecidableEq, Repr

/-- Abstract group and root-chain KDF operations over `Dh : DHFun (BitVec 256) Pt`. -/
inductive AtomicGroupOp where
  | ptBase | ptLam | ptDh | ptIsZero | ptEq | ptEncBytes | extractPrfTag | rootExpandPrg
  deriving DecidableEq, Repr

/-- Single-step SPQR V1 transition and five-part ML-KEM-768 operations over `(C, K)`. -/
inductive AtomicSpqrKemOp where
  | spqrV1InitOp | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv
  | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey
  | kem768FromSeed | kem768Encaps1 | kem768Encaps2 | kem768Decaps | kem768ValidPk
  deriving DecidableEq, Repr

section SpqrHelpers

open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames HMAC HKDF

/-- Big-endian `u32` from the first four bytes (`0` if shorter). -/
def e2eReadU32BE : Bytes → BitVec 32
  | b0 :: b1 :: b2 :: b3 :: _ =>
    (b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
      (b2.zeroExtend 32 <<< 8) ||| b3.zeroExtend 32
  | _ => 0#32

/-- Split SPQR `prev` bytes into 36-byte `(index, key)` entries and a tail, with fuel. -/
def splitSpqrPrev : ℕ → Bytes → List (BitVec 32 × BitVec 256) × Bytes
  | 0, bs => ([], bs.take 35)
  | fuel + 1, bs =>
    if bs.length < 36 then ([], bs)
    else
      let (rest, tail) := splitSpqrPrev fuel (bs.drop 36)
      ((e2eReadU32BE (bs.take 4), HKDF.bytesToKey32 ((bs.drop 4).take 32)) :: rest, tail)

/-- Inverse of `splitSpqrPrev`. -/
def joinSpqrPrev (entries : List (BitVec 32 × BitVec 256)) (tail : Bytes) : Bytes :=
  (entries.flatMap fun (idx, key) => HMAC.toBEBytes 4 idx ++ HMAC.keyToBytes32 key) ++ tail.take 35

/-- Serializes the SPQR V1 message-type byte and chunk payload suffix (capped at 64 bytes). -/
def spqrMsgPayloadSuffix {P : LibsignalSpqrV1.PolyApi}
    (m : LibsignalSpqrV1.Message P) : Bytes :=
  let tByte := [(LibsignalSpqrV1.MessageType.from_payload m.payload).toU8]
  let body :=
    match m.payload with
    | .hdr c | .ek c | .ekCt1Ack c | .ct1 c | .ct2 c => LibsignalSpqrV1.encode_chunk c []
    | .none | .ct1Ack _ => []
  (tByte ++ body).take 64

end SpqrHelpers

end ReductionDsl

namespace SessionPrim

open OracleSpec OracleComp
open MainSecurity (BitCodec)
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA

export ReductionDsl (
  AtomicCurveCheckOp AtomicPtEncOp AtomicPtDecOp AtomicSymOp AtomicGroupOp AtomicSpqrKemOp
  e2eReadU32BE splitSpqrPrev joinSpqrPrev spqrMsgPayloadSuffix
)

/-! ## SPQR V1 structured values -/

/-- `ChainParamsPB` as `(maxJump, maxOooKeys)`. -/
abbrev SpqrParamsV := BitVec 32 × BitVec 32
/-- `VersionNegotiationPB` as `(authKey, direction, minVersion, chainParams?)`. -/
abbrev SpqrVnV := Bytes × BitVec 32 × BitVec 32 × Option SpqrParamsV
/-- One previous-key entry `(index, key)` of an epoch direction. -/
abbrev SpqrPrevEntryV := BitVec 32 × BitVec 256
/-- `EpochDirectionPB` as `(ctr, next, prevEntries, prevTail)`. -/
abbrev SpqrDirV := BitVec 32 × Bytes × List SpqrPrevEntryV × Bytes
/-- `ChainEpochPB` as `(send?, recv?)`. -/
abbrev SpqrEpochLinkV := Option SpqrDirV × Option SpqrDirV
/-- `ChainPB` as `(direction, currentEpoch, links, nextRoot, sendEpoch, params?)`. -/
abbrev SpqrChainV := BitVec 32 × BitVec 64 × List SpqrEpochLinkV × Bytes × BitVec 64 × Option SpqrParamsV

/-! ## SPQR V1 conversion and transition helpers -/

section SpqrHelpers

/-- Converts `ChainParamsPB` into its flat tuple representation `SpqrParamsV`. -/
def spqrParamsToV (p : LibsignalSpqrV1.ChainParamsPB) : SpqrParamsV :=
  (p.maxJump, p.maxOooKeys)

/-- Reconstructs `ChainParamsPB` from its flat tuple representation `SpqrParamsV`. -/
def spqrParamsOfV (v : SpqrParamsV) : LibsignalSpqrV1.ChainParamsPB :=
  { maxJump := v.1, maxOooKeys := v.2 }

/-- Converts `VersionNegotiationPB` into its flat tuple representation `SpqrVnV`. -/
def spqrVnToV (vn : LibsignalSpqrV1.VersionNegotiationPB) : SpqrVnV :=
  (vn.authKey.take 64, (vn.direction, (vn.minVersion,
    vn.chainParams.map (spqrParamsToV))))

/-- Reconstructs `VersionNegotiationPB` from its flat tuple representation `SpqrVnV`. -/
def spqrVnOfV (v : SpqrVnV) : LibsignalSpqrV1.VersionNegotiationPB :=
  { authKey := v.1, direction := v.2.1, minVersion := v.2.2.1,
    chainParams := v.2.2.2.map (spqrParamsOfV) }

/-- Converts `EpochDirectionPB` into its flat tuple representation `SpqrDirV`. -/
def spqrDirToV (d : LibsignalSpqrV1.EpochDirectionPB) : SpqrDirV :=
  let (entries, tail) := splitSpqrPrev 2201 d.prev
  (d.ctr, (d.next.take 64, (entries, tail)))

/-- Reconstructs `EpochDirectionPB` from its flat tuple representation `SpqrDirV`. -/
def spqrDirOfV (v : SpqrDirV) : LibsignalSpqrV1.EpochDirectionPB :=
  { ctr := v.1, next := v.2.1, prev := joinSpqrPrev v.2.2.1 v.2.2.2 }

/-- Converts `ChainPB` into its flat tuple representation `SpqrChainV`. -/
def spqrChainToV (c : LibsignalSpqrV1.ChainPB) : SpqrChainV :=
  let links := (c.links.take 4).map fun lk =>
    (lk.send.map (spqrDirToV), lk.recv.map (spqrDirToV))
  (c.direction, (c.currentEpoch, (links, (c.nextRoot.take 64, (c.sendEpoch,
    c.params.map (spqrParamsToV))))))

/-- Reconstructs `ChainPB` from its flat tuple representation `SpqrChainV`. -/
def spqrChainOfV (v : SpqrChainV) : LibsignalSpqrV1.ChainPB :=
  let links := v.2.2.1.map fun (s?, r?) =>
    ({ send := s?.map (spqrDirOfV),
       recv := r?.map (spqrDirOfV) } : LibsignalSpqrV1.ChainEpochPB)
  { direction := v.1, currentEpoch := v.2.1, links := links,
    nextRoot := v.2.2.2.1, sendEpoch := v.2.2.2.2.1,
    params := v.2.2.2.2.2.map (spqrParamsOfV) }

/-- Evaluates one SPQR V1 braid `send` step on serialized `V1State` bytes and 512-bit coins,
returning `(panicked, some (newV1, msgEpoch, epochSecret?, payloadSuffix))`. -/
def spqrBraidSendEval (F : ShaCompress) (K : LibsignalSpqrV1.MlKem)
    (v1Raw : Bytes) (coins : BitVec 512) :
    Bool × Option (Bytes × BitVec 64 × Option (BitVec 64 × BitVec 256) × Bytes) :=
  match LibsignalSpqrV1.V1State.decode v1Raw with
  | .error _ => (false, none)
  | .ok pb =>
    match LibsignalSpqrV1.States.from_pb LibsignalSpqrV1.spqrPolyApi
        (LibsignalSpqrV1.spqrAuthApi F) pb with
    | .error (.panic _) => (true, none)
    | .error (.err _) => (false, none)
    | .ok st0 =>
      match st0.send K (LibsignalSpqrV1.coinBytes coins) with
      | .error (.panic _) => (true, none)
      | .error (.err _) => (false, none)
      | .ok (sOut, _) =>
        let newV1 := (LibsignalSpqrV1.V1State.encodeRaw sOut.state.into_pb).take 64000
        let epSec? := sOut.key.map fun es => (es.epoch, HKDF.bytesToKey32 es.secret)
        (false, some (newV1, (sOut.msg.epoch, (epSec?, spqrMsgPayloadSuffix sOut.msg))))

/-- Evaluates one SPQR V1 braid `recv` step on serialized `V1State` bytes and incoming message
payload, returning `(panicked, isStateDecodeErr, some (epochSecret?, newV1))`. -/
def spqrBraidRecvEval (F : ShaCompress) (K : LibsignalSpqrV1.MlKem)
    (v1Raw : Bytes) (msgEpoch : BitVec 64) (remaining : Bytes) :
    Bool × Bool × Option (Option (BitVec 64 × BitVec 256) × Bytes) :=
  match LibsignalSpqrV1.Message.deserialize LibsignalSpqrV1.spqrPolyApi msgEpoch remaining with
  | .error e => (false, e.isStateDecode, none)
  | .ok sckaMsg =>
    match LibsignalSpqrV1.V1State.decode v1Raw with
    | .error _ => (false, true, none)
    | .ok pb =>
      match LibsignalSpqrV1.States.from_pb LibsignalSpqrV1.spqrPolyApi
          (LibsignalSpqrV1.spqrAuthApi F) pb with
      | .error (.panic _) => (true, false, none)
      | .error (.err e) => (false, e.isStateDecode, none)
      | .ok st0 =>
        match st0.recv K sckaMsg with
        | .error (.panic _) => (true, false, none)
        | .error (.err e) => (false, e.isStateDecode, none)
        | .ok rOut =>
          let newV1 := (LibsignalSpqrV1.V1State.encodeRaw rOut.state.into_pb).take 64000
          let epSec? := rOut.key.map fun es => (es.epoch, HKDF.bytesToKey32 es.secret)
          (false, false, some (epSec?, newV1))

/-- Evaluates SPQR V1 version-negotiation initialization (`initInner`), returning
`(panicked, some v1Raw?)`. -/
def spqrNegotiateInitEval (F : ShaCompress) (K : LibsignalSpqrV1.MlKem)
    (verByte : BitVec 8) (dirI32 : BitVec 32) (authKey : Bytes) :
    Bool × Option (Option Bytes) :=
  match LibsignalSpqrV1.Version.fromU8? verByte with
  | none => (true, none)
  | some v =>
    match LibsignalSpqrV1.Direction.fromI32? dirI32 with
    | none => (false, none)
    | some dir =>
      match LibsignalSpqrV1.initInner (LibsignalSpqrV1.spqrDeps F K) v dir authKey with
      | .error _ => (true, none)
      | .ok pb? =>
        (false, some (pb?.map fun pb => (LibsignalSpqrV1.V1State.encodeRaw pb).take 48000))

/-- Evaluates `chainFromVersionNegotiation` over flat tuple representations `SpqrVnV → Option SpqrChainV`. -/
def spqrChainFromVnEval (F : ShaCompress) (vn : SpqrVnV) :
    Option SpqrChainV :=
  match LibsignalSpqrV1.chainFromVersionNegotiation
      (LibsignalSpqrV1.spqrHkdfWith F) (spqrVnOfV vn) with
  | .ok c => some (spqrChainToV c.intoPb)
  | .error _ => none

/-- Evaluates `Chain.addEpoch` on a flat `SpqrChainV`, returning `(panicked, some newChain)`. -/
def spqrChainAddEpochEval (F : ShaCompress)
    (ch : SpqrChainV) (ep : BitVec 64) (sec : BitVec 256) :
    Bool × Option SpqrChainV :=
  match LibsignalSpqrV1.Chain.fromPb (spqrChainOfV ch) with
  | .error _ => (false, none)
  | .ok c0 =>
    match c0.addEpoch (LibsignalSpqrV1.spqrHkdfWith F) ⟨ep, HMAC.keyToBytes32 sec⟩ with
    | .error _ => (true, none)
    | .ok c1 => (false, some (spqrChainToV c1.intoPb))

/-- Evaluates `ChainEpochDirection.nextKeyInternal`, returning `(panicked, some (next', idx, key))`. -/
def spqrChainNextKeyEval (F : ShaCompress) (next : Bytes) (ctr : BitVec 32) :
    Bool × Option (Bytes × BitVec 32 × BitVec 256) :=
  match LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
      (LibsignalSpqrV1.spqrHkdfWith F) next ctr with
  | .error _ => (true, none)
  | .ok (next', _, (idx, mkBytes)) =>
    (false, some (next'.take 32, (idx, HKDF.bytesToKey32 mkBytes)))

end SpqrHelpers

/-! ## Operation signatures (denotations of the `AtomicOps` signatures) -/

/-- Argument type of each `AtomicSymOp` (denotation of `AtomicSymOp.dom`). -/
@[reducible] def symDom (ℓ : ℕ) : AtomicSymOp → Type
  | .sessionKeyPairGen => BitVec 256
  | .sessionRootCreateChain => BitVec 256 × PublicKey × BitVec 256
  | .chainStep => BitVec 256 × BitVec 32
  | .deriveMsgKeys => BitVec 256 × BitVec 32 × Option (BitVec 256)
  | .aes256CbcEnc => BitVec 256 × BitVec 128 × Plain ℓ
  | .aes256CbcDec => BitVec 256 × BitVec 128 × Bytes
  | .signalMsgEncode =>
    (BitVec 8 × PublicKey × BitVec 32 × BitVec 32) ×
      Bytes × Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256
  | .signalMsgVerifyMac => Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256
  | .hmacSha256Op _ => BitVec 256 × Bytes
  | .aes256EncBlock | .aes256DecBlock => BitVec 256 × BitVec 128

/-- Result type of each `AtomicSymOp` (denotation of `AtomicSymOp.cod`). -/
@[reducible] def symCod (ℓ : ℕ) : AtomicSymOp → Type
  | .sessionKeyPairGen => PublicKey × BitVec 256
  | .sessionRootCreateChain => Option (BitVec 256 × BitVec 256)
  | .chainStep => Option ((BitVec 256 × BitVec 32) × BitVec 256)
  | .deriveMsgKeys => BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32
  | .aes256CbcEnc | .signalMsgEncode => Bytes
  | .aes256CbcDec => Option (Plain ℓ)
  | .signalMsgVerifyMac => Bool
  | .hmacSha256Op _ => BitVec 256
  | .aes256EncBlock | .aes256DecBlock => BitVec 128

/-- Argument type of each `AtomicGroupOp` (denotation of `AtomicGroupOp.dom`). -/
@[reducible] def grpDom (Pt : Type) : AtomicGroupOp → Type
  | .ptBase | .ptLam => Unit
  | .ptDh | .extractPrfTag => BitVec 256 × Pt
  | .ptIsZero | .ptEncBytes => Pt
  | .ptEq => Pt × Pt
  | .rootExpandPrg => BitVec 256

/-- Result type of each `AtomicGroupOp` (denotation of `AtomicGroupOp.cod`). -/
@[reducible] def grpCod (Pt : Type) : AtomicGroupOp → Type
  | .ptBase | .ptLam | .ptDh => Pt
  | .ptIsZero | .ptEq => Bool
  | .ptEncBytes => Bytes
  | .extractPrfTag => BitVec 256
  | .rootExpandPrg => BitVec 256 × BitVec 256

/-- Argument type of each `AtomicSpqrKemOp` (denotation of `AtomicSpqrKemOp.dom`). -/
@[reducible] def spqrDom : AtomicSpqrKemOp → Type
  | .spqrV1InitOp => Bool × BitVec 256
  | .spqrNegotiateInit => BitVec 8 × BitVec 32 × Bytes
  | .spqrBraidSend => Bytes × BitVec 512
  | .spqrBraidRecv => Bytes × BitVec 64 × Bytes
  | .spqrChainFromVn => SpqrVnV
  | .spqrChainAddEpoch => SpqrChainV × BitVec 64 × BitVec 256
  | .spqrChainNextKey => Bytes × BitVec 32
  | .kem768FromSeed => BitVec 512
  | .kem768Encaps1 => Bytes × BitVec 256
  | .kem768Encaps2 => Bytes × Bytes
  | .kem768Decaps => Bytes × Bytes × Bytes
  | .kem768ValidPk => Bytes × Bytes

/-- Result type of each `AtomicSpqrKemOp` (denotation of `AtomicSpqrKemOp.cod`). -/
@[reducible] def spqrCod : AtomicSpqrKemOp → Type
  | .spqrV1InitOp => Bytes
  | .spqrNegotiateInit => Bool × Option (Option Bytes)
  | .spqrBraidSend => Bool × Option (Bytes × BitVec 64 × Option (BitVec 64 × BitVec 256) × Bytes)
  | .spqrBraidRecv => Bool × Bool × Option (Option (BitVec 64 × BitVec 256) × Bytes)
  | .spqrChainFromVn => Option SpqrChainV
  | .spqrChainAddEpoch => Bool × Option SpqrChainV
  | .spqrChainNextKey => Bool × Option (Bytes × BitVec 32 × BitVec 256)
  | .kem768FromSeed => Bytes × Bytes × Bytes
  | .kem768Encaps1 => Option (Bytes × Bytes × BitVec 256)
  | .kem768Encaps2 => Option Bytes
  | .kem768Decaps => Option (BitVec 256)
  | .kem768ValidPk => Bool

/-- Argument type of each `AtomicCurveCheckOp`. -/
@[reducible] def curveDom : AtomicCurveCheckOp → Type
  | .decEncCheck => PublicKey
  | .checkRatchetKeyOnCurve => Bytes

/-! ## Operation semantics -/

/-- `AtomicSymOp.eval`. -/
def symEval (ℓ : ℕ) (C : Crypto) : (o : AtomicSymOp) → symDom ℓ o → symCod ℓ o
  | .sessionKeyPairGen, coins =>
    let kp := KeyPair.generate C coins
    (kp.publicKey, HKDF.bytesToKey32 kp.privateKey.bytes.toList)
  | .sessionRootCreateChain, (rk, (theirPk, ourPriv)) =>
    match LibsignalSession.rootCreateChain C rk theirPk ⟨Ratchet.keyToBytesVec32 ourPriv⟩ with
    | .ok (rk', ck) => some (rk', ck.key)
    | .error _ => none
  | .chainStep, (ck, idx) =>
    let ckObj : LibsignalSession.ChainKey := { key := ck, index := idx }
    match LibsignalSession.ChainKey.nextChainKey C.F ckObj with
    | .ok ckNext =>
      let mkGen := LibsignalSession.ChainKey.messageKeys C.F ckObj
      some ((ckNext.key, ckNext.index), HKDF.bytesToKey32 mkGen.seed)
    | .error _ => none
  | .deriveMsgKeys, (seed, (ctr, salt?)) =>
    let saltVec? : HKDF.Salt := salt?.map Ratchet.keyToBytesVec32
    let mks := MessageKeyGenerator.generateKeys C.F ⟨HMAC.keyToBytes32 seed, ctr⟩ saltVec?
    (mks.cipherKey, (mks.macKey, (mks.iv, mks.counter)))
  | .aes256CbcEnc, (k, (iv, pt)) => (aesCbcEncrypt C.E k iv pt.toList).take (32 * (ℓ / 32 + 2))
  | .aes256CbcDec, (k, (iv, ct)) => (aesCbcDecrypt C.D k iv ct).map (Ratchet.padOrTruncatePlain ℓ)
  | .signalMsgEncode,
      ((msgVer, (senderRk, (ctr, prevCtr))), (ct, (pqMsg, (addr?, (idS, (idR, macKey)))))) =>
    (SignalMessage.new C.F protoSignalCodec msgVer macKey addr? senderRk ctr prevCtr ct
      idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24))
  | .signalMsgVerifyMac, (body, (expectedAddr?, (idS, (idR, macKey)))) =>
    match SignalMessage.tryFrom protoSignalCodec body with
    | .ok m => m.verifyMacWithAddresses C.F expectedAddr? idS idR macKey
    | .error _ => false
  | .hmacSha256Op _, (k, msg) => HKDF.bytesToKey32 (HMAC.hmacWith C.F (HMAC.keyToBytes32 k) msg)
  | .aes256EncBlock, (k, blk) => C.E k blk
  | .aes256DecBlock, (k, blk) => C.D k blk

/-- `AtomicGroupOp.eval`. -/
def grpEval (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt) :
    (o : AtomicGroupOp) → grpDom Pt o → grpCod Pt o
  | .ptBase, _ => Dh.base
  | .ptLam, _ => lam
  | .ptDh, (x, Q) => Dh.dh x Q
  | .ptIsZero, Q => decide (Q = 0)
  | .ptEq, (Q₁, Q₂) => decide (Q₁ = Q₂)
  | .ptEncBytes, Q => (encPt Q).take 32
  | .extractPrfTag, (rk, Q) => (Ratchet.extractPRF C.F encPt).tag rk Q
  | .rootExpandPrg, prk => (Ratchet.expandPRG C.F).gen prk

/-- `AtomicSpqrKemOp.eval`. -/
def spqrEval (C : Crypto) (K : LibsignalSpqrV1.MlKem) :
    (o : AtomicSpqrKemOp) → spqrDom o → spqrCod o
  | .spqrV1InitOp, (isAlice, pqrKey) =>
    (LibsignalSpqrV1.spqrV1Init C.F K (if isAlice then .a2b else .b2a) pqrKey).take 512
  | .spqrNegotiateInit, (verByte, (dirI32, authKey)) =>
    spqrNegotiateInitEval C.F K verByte dirI32 authKey
  | .spqrBraidSend, (v1Raw, coins) => spqrBraidSendEval C.F K v1Raw coins
  | .spqrBraidRecv, (v1Raw, (msgEpoch, rem)) =>
    spqrBraidRecvEval C.F K v1Raw msgEpoch rem
  | .spqrChainFromVn, vn => spqrChainFromVnEval C.F vn
  | .spqrChainAddEpoch, (ch, (ep, sec)) => spqrChainAddEpochEval C.F ch ep sec
  | .spqrChainNextKey, (next, ctr) => spqrChainNextKeyEval C.F next ctr
  | .kem768FromSeed, seed =>
    let (hdr, ek, dk) := K.fromSeed ⟨LibsignalSpqrV1.coinBytes seed, LibsignalSpqrV1.coinBytes_length seed⟩
    (hdr.toList, (ek.toList, dk.toList))
  | .kem768Encaps1, (hdr, rand) =>
    (K.encaps1 hdr (Ratchet.keyToBytesVec32 rand)).map fun (ct1, es, ss) =>
      (ct1.toList, (es.toList, HKDF.bytesToKey32 ss.toList))
  | .kem768Encaps2, (es, ek) =>
    if hes : es.length = 2080 then
      if hek : ek.length = 1152 then some (K.encaps2 ⟨es, hes⟩ ⟨ek, hek⟩).toList else none
    else none
  | .kem768Decaps, (dk, (ct1, ct2)) =>
    if hdk : dk.length = 2400 then
      if h1 : ct1.length = 960 then
        if h2 : ct2.length = 128 then
          some (HKDF.bytesToKey32 (K.decaps ⟨dk, hdk⟩ ⟨ct1, h1⟩ ⟨ct2, h2⟩).toList)
        else none
      else none
    else none
  | .kem768ValidPk, (hdr, ek) => K.validPkBytes hdr ek

/-- `atomicCurveCheckOps` evaluation. -/
def curveEval {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    (o : AtomicCurveCheckOp) → curveDom o → Bool
  | .decEncCheck, pk => match decT pk with | some T => decide (encT T = pk) | none => false
  | .checkRatchetKeyOnCurve, body => ratchetKeyAdmissible protoSignalCodec decT encT body

/-! ## The session primitive oracle -/

/-- Session primitive operations: the `AtomicOps` primitive tables plus a uniform point sampler. -/
inductive SessOp where
  | sym (o : AtomicSymOp) | grp (o : AtomicGroupOp) | spqr (o : AtomicSpqrKemOp)
  | ptEnc | ptDec | curve (o : AtomicCurveCheckOp) | samplePt
  deriving DecidableEq

/-- Query argument type of each `SessOp`. -/
@[reducible] def SessOp.Dom (ℓ : ℕ) (Pt : Type) : SessOp → Type
  | .sym o => symDom ℓ o
  | .grp o => grpDom Pt o
  | .spqr o => spqrDom o
  | .ptEnc => Pt
  | .ptDec => PublicKey
  | .curve o => curveDom o
  | .samplePt => Unit

/-- Answer type of each `SessOp`. -/
@[reducible] def SessOp.Cod (ℓ : ℕ) (Pt : Type) : SessOp → Type
  | .sym o => symCod ℓ o
  | .grp o => grpCod Pt o
  | .spqr o => spqrCod o
  | .ptEnc => PublicKey
  | .ptDec => Option Pt
  | .curve _ => Bool
  | .samplePt => Pt

/-- Deterministic semantics of each `SessOp`; `samplePt` (sampled by `sessPrimImpl`, never
evaluated) is given the placeholder `lam`. -/
def SessOp.eval (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (o : SessOp) → SessOp.Dom ℓ Pt o → SessOp.Cod ℓ Pt o
  | .sym o, x => symEval ℓ C o x
  | .grp o, x => grpEval Pt C Dh encPt lam o x
  | .spqr o, x => spqrEval C K o x
  | .ptEnc, Q => encT Q
  | .ptDec, pk => decT pk
  | .curve o, x => curveEval decT encT o x
  | .samplePt, _ => lam

/-- Session primitive queries: an operation and its argument. -/
abbrev SessPrimQuery (ℓ : ℕ) (Pt : Type) := Σ o : SessOp, SessOp.Dom ℓ Pt o

/-- Session primitive oracle: query `⟨o, x⟩` is answered in `SessOp.Cod ℓ Pt o`. -/
@[reducible] def sessPrimSpec (ℓ : ℕ) (Pt : Type) : OracleSpec (SessPrimQuery ℓ Pt) :=
  fun q => SessOp.Cod ℓ Pt q.1

/-- Default public key (all-zero key bytes), for default answers. -/
instance instInhabitedPublicKey : Inhabited PublicKey := ⟨⟨default⟩⟩

/-- Default answers (used by query caps): every answer type is inhabited given `Pt` is. -/
instance instInhabitedSessCod (ℓ : ℕ) (Pt : Type) [Inhabited Pt] (o : SessOp) :
    Inhabited (SessOp.Cod ℓ Pt o) := by
  rcases o with o | o | o | _ | _ | o | _ <;> (try cases o) <;>
    dsimp only [SessOp.Cod, symCod, grpCod, spqrCod, SpqrChainV] <;> infer_instance

/-- Default answer of each `sessPrimSpec` query. -/
instance instInhabitedSessPrimRange (ℓ : ℕ) (Pt : Type) [Inhabited Pt] (q : SessPrimQuery ℓ Pt) :
    Inhabited ((sessPrimSpec ℓ Pt).Range q) :=
  inferInstanceAs (Inhabited (SessOp.Cod ℓ Pt q.1))

/-- Whether a query is a uniform point draw. -/
def isSessPrimSample {ℓ : ℕ} {Pt : Type} (q : SessPrimQuery ℓ Pt) : Bool :=
  match q.1 with | .samplePt => true | _ => false

/-- Implementation of `sessPrimSpec`: `samplePt` draws `$ᵗ Pt`, every other query is answered
deterministically by `SessOp.eval`. -/
def sessPrimImpl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    QueryImpl (sessPrimSpec ℓ Pt) ProbComp where
  toFun
  | ⟨.samplePt, _⟩ => ($ᵗ Pt : ProbComp Pt)
  | ⟨o, x⟩ => pure (SessOp.eval ℓ Pt C K Dh encPt encT decT lam o x)

/-! ## Bit codecs -/

/-- `AtomicSymOp` without its parametric constructor `hmacSha256Op`, in declaration order. -/
def symOpList : List AtomicSymOp :=
  [.sessionKeyPairGen, .sessionRootCreateChain, .chainStep, .deriveMsgKeys, .aes256CbcEnc,
   .aes256CbcDec, .signalMsgEncode, .signalMsgVerifyMac, .aes256EncBlock, .aes256DecBlock]

/-- `AtomicGroupOp` constructors in declaration order. -/
def grpOpList : List AtomicGroupOp :=
  [.ptBase, .ptLam, .ptDh, .ptIsZero, .ptEq, .ptEncBytes, .extractPrfTag, .rootExpandPrg]

/-- `AtomicSpqrKemOp` constructors in declaration order. -/
def spqrOpList : List AtomicSpqrKemOp :=
  [.spqrV1InitOp, .spqrNegotiateInit, .spqrBraidSend, .spqrBraidRecv, .spqrChainFromVn,
   .spqrChainAddEpoch, .spqrChainNextKey, .kem768FromSeed, .kem768Encaps1, .kem768Encaps2,
   .kem768Decaps, .kem768ValidPk]

/-- `AtomicCurveCheckOp` constructors in declaration order. -/
def curveOpList : List AtomicCurveCheckOp := [.decEncCheck, .checkRatchetKeyOnCurve]

/-- Codec of a finite enum as its `Nat` index in the duplicate-free list `l` of its values. -/
@[reducible] def listIdxCodec {α : Type} [DecidableEq α] (l : List α) : BitCodec α where
  encode a := BitCodec.encode (l.idxOf a)
  decode bs := (BitCodec.decode (α := Nat) bs).bind fun (n, r) => l[n]?.map (·, r)

/-- `AtomicSymOp`: `hmacSha256Op w` as `0` then `w`; any other op as `1 +` its `symOpList` index. -/
instance instBitCodecAtomicSymOp : BitCodec AtomicSymOp where
  encode
    | .hmacSha256Op w => BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat)
    | o => BitCodec.encode (symOpList.idxOf o + 1)
  decode bs := do
    let (t, r) ← BitCodec.decode (α := Nat) bs
    match t with
    | 0 => do
        let (w, r) ← BitCodec.decode (α := Nat) r
        if h : 0 < w then some (.hmacSha256Op ⟨w, h⟩, r) else none
    | t + 1 => symOpList[t]?.map (·, r)

instance instBitCodecAtomicGroupOp : BitCodec AtomicGroupOp := listIdxCodec grpOpList
instance instBitCodecAtomicSpqrKemOp : BitCodec AtomicSpqrKemOp := listIdxCodec spqrOpList
instance instBitCodecAtomicCurveCheckOp : BitCodec AtomicCurveCheckOp := listIdxCodec curveOpList

/-- `SessOp`: constructor tag `0..6` (declaration order), then the sub-operation if any. -/
instance instBitCodecSessOp : BitCodec SessOp where
  encode
    | .sym o => BitCodec.encode (0 : Nat) ++ BitCodec.encode o
    | .grp o => BitCodec.encode (1 : Nat) ++ BitCodec.encode o
    | .spqr o => BitCodec.encode (2 : Nat) ++ BitCodec.encode o
    | .ptEnc => BitCodec.encode (3 : Nat)
    | .ptDec => BitCodec.encode (4 : Nat)
    | .curve o => BitCodec.encode (5 : Nat) ++ BitCodec.encode o
    | .samplePt => BitCodec.encode (6 : Nat)
  decode bs := do
    let (t, r) ← BitCodec.decode (α := Nat) bs
    match t with
    | 0 => (BitCodec.decode (α := AtomicSymOp) r).map fun (o, r) => (.sym o, r)
    | 1 => (BitCodec.decode (α := AtomicGroupOp) r).map fun (o, r) => (.grp o, r)
    | 2 => (BitCodec.decode (α := AtomicSpqrKemOp) r).map fun (o, r) => (.spqr o, r)
    | 3 => some (.ptEnc, r)
    | 4 => some (.ptDec, r)
    | 5 => (BitCodec.decode (α := AtomicCurveCheckOp) r).map fun (o, r) => (.curve o, r)
    | 6 => some (.samplePt, r)
    | _ => none

section Codecs

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

-- Argument and answer codecs: the structural (product / option / list / vector) codec of the type.
instance instBitCodecSymDom (o : AtomicSymOp) : BitCodec (symDom ℓ o) := by
  cases o <;> dsimp only [symDom] <;> infer_instance
instance instBitCodecSymCod (o : AtomicSymOp) : BitCodec (symCod ℓ o) := by
  cases o <;> dsimp only [symCod] <;> infer_instance
instance instBitCodecGrpDom (o : AtomicGroupOp) : BitCodec (grpDom Pt o) := by
  cases o <;> dsimp only [grpDom] <;> infer_instance
instance instBitCodecGrpCod (o : AtomicGroupOp) : BitCodec (grpCod Pt o) := by
  cases o <;> dsimp only [grpCod] <;> infer_instance
instance instBitCodecSpqrDom (o : AtomicSpqrKemOp) : BitCodec (spqrDom o) := by
  cases o <;> dsimp only [spqrDom, SpqrVnV, SpqrChainV, SpqrEpochLinkV, SpqrDirV, SpqrPrevEntryV,
    SpqrParamsV] <;> infer_instance
instance instBitCodecSpqrCod (o : AtomicSpqrKemOp) : BitCodec (spqrCod o) := by
  cases o <;> dsimp only [spqrCod, SpqrChainV, SpqrEpochLinkV, SpqrDirV, SpqrPrevEntryV,
    SpqrParamsV] <;> infer_instance
instance instBitCodecCurveDom (o : AtomicCurveCheckOp) : BitCodec (curveDom o) := by
  cases o <;> dsimp only [curveDom] <;> infer_instance

/-- Codec of the argument of `o`. -/
instance instBitCodecSessDom (o : SessOp) : BitCodec (SessOp.Dom ℓ Pt o) :=
  match o with
  | .sym o => inferInstanceAs (BitCodec (symDom ℓ o))
  | .grp o => inferInstanceAs (BitCodec (grpDom Pt o))
  | .spqr o => inferInstanceAs (BitCodec (spqrDom o))
  | .ptEnc => inferInstanceAs (BitCodec Pt)
  | .ptDec => inferInstanceAs (BitCodec PublicKey)
  | .curve o => inferInstanceAs (BitCodec (curveDom o))
  | .samplePt => inferInstanceAs (BitCodec Unit)

/-- Codec of the answer of `o`. -/
instance instBitCodecSessCod (o : SessOp) : BitCodec (SessOp.Cod ℓ Pt o) :=
  match o with
  | .sym o => inferInstanceAs (BitCodec (symCod ℓ o))
  | .grp o => inferInstanceAs (BitCodec (grpCod Pt o))
  | .spqr o => inferInstanceAs (BitCodec (spqrCod o))
  | .ptEnc => inferInstanceAs (BitCodec PublicKey)
  | .ptDec => inferInstanceAs (BitCodec (Option Pt))
  | .curve _ => inferInstanceAs (BitCodec Bool)
  | .samplePt => inferInstanceAs (BitCodec Pt)

/-- Query codec: the operation, then its argument. -/
instance instBitCodecSessPrimQuery : BitCodec (SessPrimQuery ℓ Pt) where
  encode q := BitCodec.encode q.1 ++ BitCodec.encode (α := SessOp.Dom ℓ Pt q.1) q.2
  decode bs := do
    let (o, r) ← BitCodec.decode (α := SessOp) bs
    let (x, r) ← BitCodec.decode (α := SessOp.Dom ℓ Pt o) r
    some (⟨o, x⟩, r)

/-- Answer codec of query `q`. -/
instance instBitCodecSessPrimAnswer (q : SessPrimQuery ℓ Pt) : BitCodec ((sessPrimSpec ℓ Pt) q) :=
  inferInstanceAs (BitCodec (SessOp.Cod ℓ Pt q.1))

/-- Query/answer pair codec: the query, then the answer. -/
instance instBitCodecSessPrimSigma :
    BitCodec (Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) where
  encode qa := BitCodec.encode (α := SessPrimQuery ℓ Pt) qa.1 ++
    BitCodec.encode (α := SessOp.Cod ℓ Pt qa.1.1) qa.2
  decode bs := do
    let (q, r) ← BitCodec.decode (α := SessPrimQuery ℓ Pt) bs
    let (a, r) ← BitCodec.decode (α := SessOp.Cod ℓ Pt q.1) r
    some (⟨q, a⟩, r)

end Codecs

end SessionPrim

namespace ReductionDsl
-- Backward-compatibility aliases of SPQR tuple abbreviations moved to `SessionPrim`
-- for proof-side `ReductionDsl` / `WordRAM` modules.
abbrev SpqrParamsV := SessionPrim.SpqrParamsV
abbrev SpqrVnV := SessionPrim.SpqrVnV
abbrev SpqrPrevEntryV := SessionPrim.SpqrPrevEntryV
abbrev SpqrDirV := SessionPrim.SpqrDirV
abbrev SpqrEpochLinkV := SessionPrim.SpqrEpochLinkV
abbrev SpqrChainV := SessionPrim.SpqrChainV
end ReductionDsl
