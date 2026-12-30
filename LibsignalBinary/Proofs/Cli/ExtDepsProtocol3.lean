/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
open AtomSep (
  SepProp Dfrac Entails MachineRegs AbiSpec Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HKDF (Salt)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair ChainKey
  MessageType MessageKeys MessageKeyGenerator RatchetState OutgoingTripleRatchet TripleRatchet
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

#derive_abi_frames handshakeKeysDeriveSpec

/-- `ratchet::spqr_chain_params` (`rfl`-aligned with `Protocol.SessionMutators.spqrChainParamsSpec`). -/
@[expose] def spqrChainParamsSpec (selfConn : Bool) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb => ⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝
    post := fun _ rb' =>
      ⌜rb'.x0 = (if selfConn then 0xffffffff#64 else 25000#64) ∧ rb'.x1 = 2000#64⌝ }

#derive_abi_frames spqrChainParamsSpec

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
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧ rb.x1 = ourRatchetKpPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      (bobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      bobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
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

#derive_abi_frames initializeBobSessionSpec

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

#derive_abi_frames rootKeyCreateChainSpec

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

#derive_abi_frames chainKeyToPbSpec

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

#derive_abi_frames mkgGenerateKeysSpec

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

#derive_abi_frames ratchetFindRecvChainKeySpec

/-- `RatchetState::consume_message_key(rs @ x0, theirEk @ x1, ck @ x2, counter @ w3,
msgType @ w4, addr @ x5/x6, sret @ x8 : 88 B)`. -/
@[expose] def ratchetConsumeMessageKeySpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (consumeMk : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState →
      Except SignalProtocolError MessageKeyGenerator × RatchetState :=
      RatchetState.consumeMessageKey)
    (consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop :=
      fun _ _ _ _ _ => True) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      dqCk = .full ∧ ChainsOk rs ∧ rs.maxForwardJumps ≤ 25000 ∧
      consumeMkDom theirEk ck counter msgType rs ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail ∗
    (if (consumeMk F theirEk ck counter msgType rs).1 = .error .panic then
       abortPre else emp)
  post := fun _ _ =>
    let (res, rs') := consumeMk F theirEk ck counter msgType rs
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

#derive_abi_frames ratchetConsumeMessageKeySpec

private theorem rt3_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (pure a : CryptoGames.LibsignalSession.Mut σ α) s = (.ok a, s) := rfl

private theorem rt3_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (throw e : CryptoGames.LibsignalSession.Mut σ α) s = (.error e, s) := rfl

private theorem rt3_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (get : CryptoGames.LibsignalSession.Mut σ σ) s = (.ok s, s) := rfl

private theorem rt3_exec_set {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (set s' : CryptoGames.LibsignalSession.Mut σ Unit) s = (.ok (), s') := rfl

private theorem rt3_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.liftE r : CryptoGames.LibsignalSession.Mut σ α) s =
      (r, s) := by
  cases r <;> rfl

private theorem rt3_exec_bind {σ α β : Type}
    (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk]
  unfold ExceptT.run StateT.run StateT.bind ExceptT.bindCont
  rcases m s with ⟨res, s'⟩
  cases res <;> rfl

private theorem takeSkippedKey_seed_len_lt {their : PublicKey} {ctr : BitVec 32}
    {rs : RatchetState} {mkg : MessageKeyGenerator} {rs' : RatchetState}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : CryptoGames.LibsignalSession.Mut.exec
      (RatchetState.takeSkippedKey their ctr) rs = (.ok (some mkg), rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold RatchetState.takeSkippedKey at hok
  rw [rt3_exec_bind, rt3_exec_get] at hok; dsimp only at hok
  cases hci : rs.findReceiverChainIndex their <;> rw [hci] at hok <;> dsimp only at hok
  · rw [rt3_exec_pure] at hok; nomatch hok
  · rename_i ci
    cases hch : rs.receiverChains[ci]? <;> rw [hch] at hok <;> dsimp only at hok
    · rw [rt3_exec_throw] at hok; nomatch hok
    · rename_i ch
      cases hpos : ch.messageKeys.findIdx? (fun mk => mk.counter == ctr) <;>
        rw [hpos] at hok <;> dsimp only at hok
      · rw [rt3_exec_pure] at hok; nomatch hok
      · rename_i pos
        cases hkey : ch.messageKeys[pos]? <;> rw [hkey] at hok <;> dsimp only at hok
        · rw [rt3_exec_throw] at hok; nomatch hok
        · rename_i key
          rw [rt3_exec_bind, rt3_exec_set] at hok; dsimp only at hok
          rw [rt3_exec_pure] at hok
          injection hok with h1 _
          injection h1 with h2
          injection h2 with hmkg
          subst hmkg
          exact hseed ch (List.mem_of_getElem? hch) key (List.mem_of_getElem? hkey)

private theorem rt3_flatMap_toBEBytes4_length :
    ∀ l : List (BitVec 32), (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | hd :: tl => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      rt3_flatMap_toBEBytes4_length tl]
    have h4 : (CryptoGames.HMAC.toBEBytes 4 hd).length = 4 := rfl
    omega

theorem consumeMessageKey_seed_len_lt (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) {rs rs' : RatchetState}
    {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : RatchetState.consumeMessageKey F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  change CryptoGames.LibsignalSession.Mut.exec
    (RatchetState.consumeMessageKey F theirEk ck counter msgType) rs = (.ok mkg, rs') at hok
  unfold RatchetState.consumeMessageKey at hok
  dsimp only at hok
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte] at hok; rw [rt3_exec_bind] at hok
    cases hts : CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.takeSkippedKey theirEk counter) rs with
    | mk res st1 =>
      rw [hts] at hok
      cases res with
      | error _ => nomatch hok
      | ok opt =>
        cases opt with
        | none => dsimp only at hok; rw [rt3_exec_bind, rt3_exec_throw] at hok; nomatch hok
        | some k =>
          dsimp only at hok; rw [rt3_exec_pure] at hok
          injection hok with h1 _
          injection h1 with hk
          subst hk
          exact takeSkippedKey_seed_len_lt hseed hts
  · simp only [hlt, ↓reduceIte] at hok; rw [rt3_exec_bind, rt3_exec_get] at hok; dsimp only at hok
    by_cases hj : rs.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte] at hok; rw [rt3_exec_bind, rt3_exec_throw] at hok; nomatch hok
    · simp only [hj, ↓reduceIte] at hok; rw [rt3_exec_bind] at hok
      cases hadv : CryptoGames.LibsignalSession.Mut.exec
          (RatchetState.advanceChain F theirEk counter (counter - ck.index).toNat ck) rs with
      | mk ares st1 =>
        rw [hadv] at hok
        cases ares with
        | error _ => nomatch hok
        | ok ck' =>
          dsimp only at hok; rw [rt3_exec_bind, rt3_exec_liftE] at hok
          cases hnxt : ck'.nextChainKey F with
          | error _ => rw [hnxt] at hok; nomatch hok
          | ok nck =>
            rw [hnxt] at hok; dsimp only at hok; rw [rt3_exec_bind] at hok
            cases hset : CryptoGames.LibsignalSession.Mut.exec
                (RatchetState.setReceiverChainKey theirEk nck) st1 with
            | mk sres st2 =>
              rw [hset] at hok
              cases sres with
              | error _ => nomatch hok
              | ok _ =>
                dsimp only at hok; rw [rt3_exec_pure] at hok
                injection hok with h1 _
                injection h1 with hk
                subst hk
                have hlen32 : (ck'.messageKeys F).seed.length = 32 := by
                  unfold ChainKey.messageKeys CryptoGames.Ratchet.chainHmac
                    CryptoGames.HMAC.hmacWith
                  dsimp only
                  unfold CryptoGames.HMAC.sha256With
                  rw [rt3_flatMap_toBEBytes4_length, List.Vector.toList_length]
                rw [hlen32]; decide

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

#derive_abi_frames otrFromSessionStateSpec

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

#derive_abi_frames otrApplyToSessionStateSpec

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

#derive_abi_frames trFromSessionStateSpec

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

#derive_abi_frames trApplyToSessionStateSpec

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

#derive_abi_frames rawVecGrowOneSpec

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

#derive_abi_frames allocFmtFormatInnerErrSpec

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

#derive_abi_frames allocFmtFormatInnerStrSpec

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

#derive_abi_frames kyber1024EncapsulateSpec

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

#derive_abi_frames kyber1024EncapsStuckSpec

/-- `x25519_dalek::StaticSecret::drop` (`rfl`-aligned with `Protocol.DefsSpecsCrypto.x25519Drop32CallSpec`). -/
@[expose] def x25519Drop32CallSpec (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsToUninit ptr 32

#derive_abi_frames x25519Drop32CallSpec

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

#derive_abi_frames spqrInitialStateSpec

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

#derive_abi_frames spqrRecvSpec

end LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
