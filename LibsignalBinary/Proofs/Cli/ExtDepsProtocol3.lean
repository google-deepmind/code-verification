/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import

/-!
# External `Protocol`, `Crypto`, & `Spqr` Callee `AbiSpec`s — Part 3 (`Cli.ExtDepsProtocol3`)

Layout-independent (`pl : LinkPlacement`) AArch64 `AbiSpec` and `SampleNTT` divergence contracts
for PQXDH, Double/Triple Ratchet, `RawVec::grow_one`, `alloc::fmt::format::format_inner`,
`libcrux-ml-kem`, `x25519-dalek`, and `spqr` callees invoked by `Cli/Handshake*.lean` and
`Cli/Ratchet*.lean` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsProtocol3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails MachineRegs AbiSpec Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HKDF (Salt)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair ChainKey
  MessageType MessageKeys RatchetState OutgoingTripleRatchet TripleRatchet
)
open CryptoVerification.LibsignalSpqrV1 (
  Params Error MlKem spqrDeps spqrHkdfWith initialState recv recvKeyToSalt?
)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustBoxSliceOwn RustVecU8Own OptVecU8Own
  PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt OptProtoChainKeyOwn
  ProtoChainData ProtoSessionData
  SessionStructureOwn RatchetStateOwn OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn
  TripleRatchetOwn TripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  HandshakeKeysAt RecipientParamsOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  spqrErrorFmtSym
  FindRecvChainKeyResultOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn
  ConsumeMessageKeyResultOwn CreateChainResultOwn SessionStructureResultOwn
  SpqrParamsOwn SpqrErrorOwn SpqrByteVecResultOwn SpqrRecvResultOwn
)
open LibsignalBinary.Generated.Cli (
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
)

/-! ## 1. PQXDH & Double/Triple Ratchet `AbiSpec`s -/

/-- `HandshakeKeys::derive(secrets @ x0/x1, sret @ x8 : 100 B)`. -/
@[expose] def handshakeKeysDeriveSpec
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8))
    (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = secretsPtr ∧ rb.x1 = BitVec.ofNat 64 secretsBs.length ∧
      secretsBs.length < 2 ^ 61 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 100 ≤ 2 ^ 64 ∧
      secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa
  post := fun _ _ =>
    let (rk, ck, pqrKey) := deriveKeys secretsBs
    HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa

@[simp] theorem handshakeKeysDeriveSpec_frameX16
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8))
    (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (handshakeKeysDeriveSpec deriveKeys heap sretPtr secretsPtr dq bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem handshakeKeysDeriveSpec_frameX30
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8))
    (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (handshakeKeysDeriveSpec deriveKeys heap sretPtr secretsPtr dq bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `ratchet::spqr_chain_params` (`rfl`-aligned with `Protocol.SessionMutators.spqrChainParamsSpec`). -/
@[expose] def spqrChainParamsSpec (selfConn : Bool) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb => ⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝
    post := fun _ rb' =>
      ⌜rb'.x0 = (if selfConn then 0xffffffff#64 else 25000#64) ∧ rb'.x1 = 2000#64⌝ }

@[simp] theorem spqrChainParamsSpec_frameX16 (selfConn : Bool) :
    (spqrChainParamsSpec selfConn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrChainParamsSpec_frameX30 (selfConn : Bool) :
    (spqrChainParamsSpec selfConn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Terminating `AbiSpec` for `ratchet::initialize_bob_session(params @ x0, ourRatchetKp @ x1, sret @ x8 : 344 B)`
when `Kyber1024DecapsTerminates kpkSec` (or pre-decaps validation fails before calling `decapsulate`). -/
@[expose] def initializeBobSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧ rb.x1 = ourRatchetKpPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      (bobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureResultOwn block sretPtr .full
        (bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
      heap pa sa

@[simp] theorem initializeBobSessionSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair → Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (pa sa pn sln sn : Nat) :
    (initializeBobSessionSpec heap block bobPreDecapsOk bobEval sretPtr paramsPtr ctBoxPtr
      ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem initializeBobSessionSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair → Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (pa sa pn sln sn : Nat) :
    (initializeBobSessionSpec heap block bobPreDecapsOk bobEval sretPtr paramsPtr ctBoxPtr
      ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `RootKey::create_chain(rkPtr @ x0 : 32 B, theirRk @ x1, ourPriv @ x2, sret @ x8 : 72 B)`. -/
@[expose] def rootKeyCreateChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rkPtr ∧ rb.x1 = theirRkPtr ∧ rb.x2 = ourPrivPtr ∧
      rkPtr ≠ 0#64 ∧ rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt theirRkPtr dqTrk theirRk ∗
    PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      CreateChainResultOwn block sretPtr .full (createChainEval rk theirRk ourPriv) ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt theirRkPtr dqTrk theirRk ∗
      PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
      heap pa sa

@[simp] theorem rootKeyCreateChainSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey → Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) (pa sa pn sln sn : Nat) :
    (rootKeyCreateChainSpec heap block createChainEval sretPtr rkPtr theirRkPtr ourPrivPtr
      dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rootKeyCreateChainSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey → Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) (pa sa pn sln sn : Nat) :
    (rootKeyCreateChainSpec heap block createChainEval sretPtr rkPtr theirRkPtr ourPrivPtr
      dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `ChainKey::to_pb` (`rfl`-aligned with `Protocol.SessionMutators.chainKeyToPbSpec`). -/
@[expose] def chainKeyToPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = ckPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
        mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 32 ∗ ChainKeyAt ckPtr dq ck ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      OptProtoChainKeyOwn block sretPtr .full (some (.ofChainKey ck)) ∗
      ChainKeyAt ckPtr dq ck ∗
      heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }

@[simp] theorem chainKeyToPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac)
    (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyToPbSpec heap block sretPtr ckPtr dq ck pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainKeyToPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac)
    (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyToPbSpec heap block sretPtr ckPtr dq ck pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure `MessageKeyGenerator::generate_keys` across both `Keys` and `Seed` variants. -/
@[expose] def evalMkgGenerateKeys (F : ShaCompress) (v : MessageKeyGenVal)
    (salt : Salt) : MessageKeys :=
  match v with
  | .keys mk => mk
  | .seed g => g.generateKeys F salt

/-- `MessageKeyGenerator::generate_keys(self @ x0 : 88 B, pqKeyOpt @ x1 : 24 B, sret @ x8 : 84 B)`. -/
@[expose] def mkgGenerateKeysSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (pqKey : Option (List (BitVec 8))) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = pqOptPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      pqOptPtr.toNat % 8 = 0 ∧ pqOptPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64 ∧
      recvKeyToSalt? pqKey = some salt ∧
      (∀ mk, v = .keys mk → pqKey = none) ∧
      (∀ g, v = .seed g → g.seed.length < 2 ^ 61)⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGenValOwn block selfPtr .full v ∗
    OptVecU8Own block pqOptPtr .full pqKey ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
      MessageKeysAt sretPtr .full (evalMkgGenerateKeys F v salt) ∗
      ptsToUninit selfPtr 0x58 ∗ ptsToUninit pqOptPtr 24 ∗ heap pa sa

@[simp] theorem mkgGenerateKeysSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : Salt) (pa sa sn : Nat) :
    (mkgGenerateKeysSpec F heap block selfPtr pqOptPtr sretPtr v pqKey salt pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mkgGenerateKeysSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : Salt) (pa sa sn : Nat) :
    (mkgGenerateKeysSpec F heap block selfPtr pqOptPtr sretPtr v pqKey salt pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `RatchetState::find_receiver_chain_key(rs @ x0, theirEk @ x1, sret @ x8 : 40 B)`. -/
@[expose] def ratchetFindRecvChainKeySpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 40 ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ _ =>
    FindRecvChainKeyResultOwn sretPtr (rs.findReceiverChainKey theirEk).toOption ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

@[simp] theorem ratchetFindRecvChainKeySpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (sn : Nat) :
    (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ratchetFindRecvChainKeySpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (sn : Nat) :
    (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `RatchetState::consume_message_key(rs @ x0, theirEk @ x1, ck @ x2, counter @ w3,
msgType @ w4, addr @ x5/x6, sret @ x8 : 88 B)`. -/
@[expose] def ratchetConsumeMessageKeySpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      dqCk = .full ∧ ChainsOk rs ∧ rs.maxForwardJumps ≤ 25000 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail ∗
    (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
       abortPre else emp)
  post := fun _ _ =>
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    if res = .error .panic then ⌜False⌝
    else
      ∃ₛ pa sa : Nat,
        ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        ConsumeMessageKeyResultOwn block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
        RatchetStateOwn block rsPtr .full rs' ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsToUninit ckPtr 36 ∗
        ptsTo addrStrPtr dqAddr addrStr ∗
        heap pa sa

@[simp] theorem ratchetConsumeMessageKeySpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (ratchetConsumeMessageKeySpec F heap block abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ratchetConsumeMessageKeySpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (ratchetConsumeMessageKeySpec F heap block abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `OutgoingTripleRatchet::from_session_state(statePtr @ x0, sret @ x8 : 200 B)`. -/
@[expose] def otrFromSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (otrSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = statePtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 200 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 200 ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      OutgoingTripleRatchetResultOwn block sretPtr .full (otrExtract sd) ∗
      SessionStructureOwn block statePtr .full (otrSessionAfter sd) ∗ heap pa sa

@[simp] theorem otrFromSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (otrSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (otrFromSessionStateSpec heap block otrExtract otrSessionAfter sretPtr statePtr sd pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem otrFromSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (otrSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (otrFromSessionStateSpec heap block otrExtract otrSessionAfter sretPtr statePtr sd pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `applyOtrChain` (`rfl`-aligned with `Protocol.SessionMutators.applyOtrChain`). -/
@[expose] def applyOtrChain (ck : ChainKey) (oldSc : Option ProtoChainData) : ProtoChainData :=
  match oldSc with
  | some ch => { ch with chainKey := some (.ofChainKey ck) }
  | none =>
    { senderRatchetKey := []
      senderRatchetKeyPrivate := []
      messageKeys := []
      chainKey := some (.ofChainKey ck) }

/-- `applyOtrProto` (`rfl`-aligned with `Protocol.SessionMutators.applyOtrProto`). -/
@[expose] def applyOtrProto (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) : ProtoSessionData :=
  { sd with
    pqRatchetState := otr.pqrState
    senderChain := some (applyOtrChain otr.senderChainKey sd.senderChain) }

/-- `OutgoingTripleRatchet::apply_to_session_state`
(`rfl`-aligned with `Protocol.SessionMutators.otrApplyToSessionStateSpec`). -/
@[expose] def otrApplyToSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 128 + max allocStackNeed freeStackNeed
    pre := fun rb =>
      ⌜rb.x0 = otrPtr ∧ rb.x1 = statePtr ∧
        mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
      OutgoingTripleRatchetOwn block otrPtr .full otr ∗
      SessionStructureOwn block statePtr .full sd ∗
      heap physAvail slotsAvail
    post := fun _ _ =>
      ptsToUninit otrPtr 200 ∗
      SessionStructureOwn block statePtr .full (applyOtrProto otr sd) ∗
      heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }

@[simp] theorem otrApplyToSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (pa sa an fn : Nat) :
    (otrApplyToSessionStateSpec heap block otrPtr statePtr otr sd pa sa an fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem otrApplyToSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (pa sa an fn : Nat) :
    (otrApplyToSessionStateSpec heap block otrPtr statePtr otr sd pa sa an fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `TripleRatchet::from_session_state(statePtr @ x0, selfSession @ w1, sret @ x8 : 264 B)`. -/
@[expose] def trFromSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (trExtract : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (trSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = statePtr ∧
      (rb.x1.truncate 32 != 0#32) = selfSession ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 264 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 264 ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      TripleRatchetResultOwn block sretPtr .full (trExtract sd selfSession) ∗
      SessionStructureOwn block statePtr .full (trSessionAfter sd) ∗ heap pa sa

@[simp] theorem trFromSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (trExtract : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (trSessionAfter : ProtoSessionData → ProtoSessionData) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool) (pa sa pn sln sn : Nat) :
    (trFromSessionStateSpec heap block trExtract trSessionAfter sretPtr statePtr sd selfSession pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem trFromSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (trExtract : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (trSessionAfter : ProtoSessionData → ProtoSessionData) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool) (pa sa pn sln sn : Nat) :
    (trFromSessionStateSpec heap block trExtract trSessionAfter sretPtr statePtr sd selfSession pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure update of `ProtoSessionData` by `TripleRatchet::apply_to_session_state`. -/
@[expose] def applyTrProto (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) : ProtoSessionData :=
  { sd with
    rootKey := CryptoGames.HMAC.keyToBytes32 tr.ratchet.rootKey
    receiverChains := tr.ratchet.receiverChains.map .ofReceiverChain
    pqRatchetState := tr.pqrState
    senderChain := tr.ratchet.senderChain.map .ofSenderChain
    previousCounter := tr.ratchet.previousCounter }

/-- `TripleRatchet::apply_to_session_state(trPtr @ x0 : 264 B, statePtr @ x1 : 344 B)`. -/
@[expose] def trApplyToSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwn block trPtr .full tr ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗ SessionStructureOwn block statePtr .full (applyTrProto tr sd) ∗ heap pa sa

@[simp] theorem trApplyToSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (trApplyToSessionStateSpec heap block trPtr statePtr tr sd pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem trApplyToSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (trApplyToSessionStateSpec heap block trPtr statePtr tr sd pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `RawVec::grow_one`, `format_inner`, `Crypto`, & `Spqr` `AbiSpec`s -/

/-- Generic `RawVec<T>::grow_one(hdrPtr @ x0)`. -/
@[expose] def rawVecGrowOneSpec (elemSize : Nat)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr oldBufPtr : BitVec 64) (cap : Nat) (usedBytes : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ elemSize ∧ usedBytes.length ≤ elemSize * cap ∧ elemSize * (max 4 (2 * cap)) < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full oldBufPtr ∗
    (if cap = 0 then emp
     else ptsTo oldBufPtr .full usedBytes ∗
       ptsToUninit (oldBufPtr + BitVec.ofNat 64 usedBytes.length) (elemSize * cap - usedBytes.length) ∗
       block oldBufPtr (elemSize * cap)) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newBufPtr : BitVec 64, ∃ₛ pa sa : Nat,
      ⌜cap < newCap ∧ newCap < 2 ^ 63 ∧ elemSize * newCap < 2 ^ 63 ∧
        newBufPtr ≠ 0#64 ∧ newBufPtr.toNat % 8 = 0 ∧ newBufPtr.toNat + elemSize * newCap ≤ 2 ^ 64 ∧
        physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newBufPtr ∗
      ptsTo newBufPtr .full usedBytes ∗
      ptsToUninit (newBufPtr + BitVec.ofNat 64 usedBytes.length) (elemSize * newCap - usedBytes.length) ∗
      block newBufPtr (elemSize * newCap) ∗ heap pa sa

@[simp] theorem rawVecGrowOneSpec_frameX16 (elemSize : Nat) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr oldBufPtr : BitVec 64) (cap : Nat)
    (usedBytes : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (rawVecGrowOneSpec elemSize heap block hdrPtr oldBufPtr cap usedBytes pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rawVecGrowOneSpec_frameX30 (elemSize : Nat) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr oldBufPtr : BitVec 64) (cap : Nat)
    (usedBytes : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (rawVecGrowOneSpec elemSize heap block hdrPtr oldBufPtr cap usedBytes pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `alloc::fmt::format::format_inner` on `SpqrError` (`rfl`-aligned with `SpqrSendExtDeps`). -/
@[expose] def allocFmtFormatInnerErrSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = piecesPtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo argsPtr .full (leBytes64 errPtr ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) ∗
    SpqrErrorOwn errPtr dqErr err ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      RustVecU8Own block sretPtr .full fmtBytes ∗
      ptsTo argsPtr .full (leBytes64 errPtr ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) ∗
      SpqrErrorOwn errPtr dqErr err ∗ heap physAfter slotsAfter

@[simp] theorem allocFmtFormatInnerErrSpec_frameX16 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (piecesPtr argsPtr errPtr sretPtr : BitVec 64)
    (dqErr : Dfrac) (err : Error) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerErrSpec pl heap block piecesPtr argsPtr errPtr sretPtr dqErr err pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem allocFmtFormatInnerErrSpec_frameX30 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (piecesPtr argsPtr errPtr sretPtr : BitVec 64)
    (dqErr : Dfrac) (err : Error) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerErrSpec pl heap block piecesPtr argsPtr errPtr sretPtr dqErr err pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `alloc::fmt::format::format_inner` on `<&str as core::fmt::Display>::fmt`. -/
@[expose] def allocFmtFormatInnerStrSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr : BitVec 64)
    (dqVal dqStr : Dfrac) (strBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = piecesPtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      valPtr.toNat % 8 = 0 ∧ valPtr.toNat + 16 ≤ 2 ^ 64 ∧
      strPtr ≠ 0#64 ∧ strPtr.toNat + strBs.length ≤ 2 ^ 64 ∧ strBs.length ≤ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (fmtFnPtr = pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id ∨
       fmtFnPtr = pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFnPtr) ∗
    ptsTo valPtr dqVal (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 strBs.length)) ∗
    ptsTo strPtr dqStr strBs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      RustVecU8Own block sretPtr .full fmtBytes ∗
      ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 fmtFnPtr) ∗
      ptsTo valPtr dqVal (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 strBs.length)) ∗
      ptsTo strPtr dqStr strBs ∗ heap physAfter slotsAfter

@[simp] theorem allocFmtFormatInnerStrSpec_frameX16 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pp ap vp sp fp sr : BitVec 64)
    (dv ds : Dfrac) (sb : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerStrSpec pl heap block pp ap vp sp fp sr dv ds sb pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem allocFmtFormatInnerStrSpec_frameX30 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pp ap vp sp fp sr : BitVec 64)
    (dv ds : Dfrac) (sb : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerStrSpec pl heap block pp ap vp sp fp sr dv ds sb pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_ml_kem::mlkem1024::kyber::encapsulate(pk @ x0 : 1568 B, coins @ x1 : 32 B, sret @ x8 : 1600 B)`
when `Kyber1024EncapsTerminates pkBs`. -/
@[expose] def kyber1024EncapsulateSpec
    (kyberEncaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) × List (BitVec 8))
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ Kyber1024EncapsTerminates pkBs ∧
      pkPtr.toNat + 1568 ≤ 2 ^ 64 ∧ coinsPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 1600 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ =>
    let (ctBs, ssBs) := kyberEncaps pkBs coinsBs
    ptsTo sretPtr .full (ctBs ++ ssBs) ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs

@[simp] theorem kyber1024EncapsulateSpec_frameX16
    (kyberEncaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) × List (BitVec 8))
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateSpec kyberEncaps sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyber1024EncapsulateSpec_frameX30
    (kyberEncaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) × List (BitVec 8))
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsulateSpec kyberEncaps sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `libcrux_ml_kem::mlkem1024::kyber::encapsulate(pk @ x0 : 1568 B, coins @ x1 : 32 B, sret @ x8 : 1600 B)`
when `¬ Kyber1024EncapsTerminates pkBs` (`rfl`-aligned with `SampleNttDivKyber.kyber1024EncapsulateStuckSpec`). -/
@[expose] def kyber1024EncapsStuckSpec
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ ¬ Kyber1024EncapsTerminates pkBs⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => ⌜False⌝

@[simp] theorem kyber1024EncapsStuckSpec_frameX16
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsStuckSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem kyber1024EncapsStuckSpec_frameX30
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac) (pkBs coinsBs : List (BitVec 8)) (sn : Nat) :
    (kyber1024EncapsStuckSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `x25519_dalek::StaticSecret::drop` (`rfl`-aligned with `Protocol.DefsSpecsCrypto.x25519Drop32CallSpec`). -/
@[expose] def x25519Drop32CallSpec (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsToUninit ptr 32

@[simp] theorem x25519Drop32CallSpec_frameX16 (sn : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec sn ptr bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem x25519Drop32CallSpec_frameX30 (sn : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec sn ptr bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure `spqr::initial_state` result (`rfl`-aligned with `Spqr.StatesRecvDefs.initialStateRes`). -/
@[expose] def spqrInitialStateRes (F : ShaCompress) (K : MlKem) (params : Params) :
    Except Error (List (BitVec 8)) :=
  match initialState (spqrDeps F K) params with
  | .ok st => .ok st
  | .error (.err e) => .error e
  | .error (.panic _) => .error .stateDecode

/-- `spqr::initial_state` (`rfl`-aligned with `Spqr.StatesRecvDefs.spqrInitialStateSpec`). -/
@[expose] def spqrInitialStateSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (extraPre extraPost : SepProp) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧ paramsPtr ≠ 0#64 ∧ paramsPtr.toNat % 8 = 0 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      params.authKey.length ≤ 1024 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x20 ∗ SpqrParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
    heap physAvail slotsAvail ∗ extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecResultOwn block sretPtr .full (spqrInitialStateRes F K params) ∗
      SpqrParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
      heap physAfter slotsAfter ∗ extraPost

@[simp] theorem spqrInitialStateSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
    (ePre ePost : SepProp) (pa sa pn sln sn : Nat) :
    (spqrInitialStateSpec F K heap block paramsPtr authKeyPtr sretPtr dqP dqK params
      ePre ePost pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrInitialStateSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqP dqK : Dfrac) (params : Params)
    (ePre ePost : SepProp) (pa sa pn sln sn : Nat) :
    (spqrInitialStateSpec F K heap block paramsPtr authKeyPtr sretPtr dqP dqK params
      ePre ePost pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `spqr::recv` (tightened to `stateBs.length ≤ 300000`, `stateValid stateBs`, and `msgBs.length ≤ 2097152`). -/
@[expose] def spqrRecvSpec (F : ShaCompress) (K : MlKem)
    (stateValid : List (BitVec 8) → Prop)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let res := recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs
    ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
      stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧ stateValid stateBs ∧ msgBs.length ≤ 2097152 ∧
      !res.isPanic ∧ recvTerminates stateBs msgBs ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x30 ∗ RustVecU8Own block stateVecPtr dqSt stateBs ∗
    RustVecU8Own block msgVecPtr dqMsg msgBs ∗ heap physAvail slotsAvail ∗ extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrRecvResultOwn block sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs) ∗
      RustVecU8Own block stateVecPtr dqSt stateBs ∗ RustVecU8Own block msgVecPtr dqMsg msgBs ∗
      heap physAfter slotsAfter ∗ extraPost

@[simp] theorem spqrRecvSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (stateValid : List (BitVec 8) → Prop)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (ePre ePost : SepProp) (pa sa pn sln sn : Nat) :
    (spqrRecvSpec F K stateValid recvTerminates heap block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
      stateBs msgBs ePre ePost pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrRecvSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (stateValid : List (BitVec 8) → Prop)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (ePre ePost : SepProp) (pa sa pn sln sn : Nat) :
    (spqrRecvSpec F K stateValid recvTerminates heap block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
      stateBs msgBs ePre ePost pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
