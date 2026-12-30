/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# `libsignal_cli::run` `Call::Keygen` Pure Models, `CliAtoms` `AbiSpec`s, & Loop Invariants (`Cli.MainRunKeygenBase`)

Defines:
1. Exact pure models for `keygen` (`keygenCoinsSlice`, `keygenStoresAfterPrelude`,
   `keygenStoresPrefix`, `keygenStoresFinal`) and Rust `u32::from_str` (`parseDecimalU32Digits`,
   `parseU32DecimalBytes`, handling `"+5"`, `"007"`, `u32` overflow, and `≤ 100`).
2. Pooled `DeserHeap0` `AbiSpec`s and `CliKeygenAtomContracts` for all 8 new non-crypto
   `CliAtoms` (`C07`–`C11`).
3. Crypto callee interface (`KeygenCryptoCallees`) and combined `KeygenRunDeps`.
4. Named-field loop invariant structures `KeygenLoopInv` (at `cliRunAtom + 0x1c70`, `0 ≤ k < n`)
   and `KeygenMidLoopInv` (at `cliRunAtom + 0x1cd8`, preserving the live `PreKeyRecordOwn` at
   `spF + 0x380` across the Kyber half of the loop body and carrying `preludeLiveFrame` across
   all iterations to the post-loop drops at `cliRunAtom + 0x233c`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName AbiSpec AbiCallOk MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoGames.LibsignalSession (PublicKey PrivateKey IdentityKey KeyPair)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.E2E (keyPairOf)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (
  realPEParams keygenTapeLen stride4Bytes64 le32Val le32
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own ResultNeg2AnyErrOwn
  PrivateKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.Placement (x25519StaticSecretDropSym)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derivePublicKeyBytesSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeyDeserializeSym publicKeyDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (ProtocolKeygenContracts)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes
  SignedPreKeyRecordStructureOwn DirOwn StoresState StoresOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirUpsert regIdFileBytes idKeyPairFileBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  cliEncodeVarintAtom cliSpkEncodeToVecAtom cliKyberPreKeyNewAtom
  cliOneTimePreKeyFilesSaveAtom cliKyberPreKeyFilesSaveOneTimeAtom
  cliKyberPreKeyFilesSaveLastResortAtom
  cliPublicFilesOneTimePreKeyAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Generated.Cli (
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  pathPoolPhys pathPoolSlots6400
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  KeygenPoolContracts
)

/-! ## 1. Pure `keygen` Step Models & Rust `u32::from_str` (`≤ 100`) Model -/

/-- Exact byte offset into the coin tape after the prelude and `k` completed loop iterations
(`452 + 352 * k`, matching `keygenTapeLen`). -/
@[expose] def keygenCoinsOff (k : Nat) : Nat := 452 + 352 * k

/-- Zero-padded byte vector slice of length `len` at offset `off` from `tape`. -/
@[expose] def tapeSliceVec (tape : List (BitVec 8)) (off len : Nat) : List.Vector (BitVec 8) len :=
  toByteVec len ((tape.drop off).take len)

/-- Clamped Curve25519 `KeyPair` drawn from `tape[off .. off + 32)`. -/
@[expose] noncomputable def keygenCurveKeyPair (tape : List (BitVec 8)) (off : Nat) : KeyPair :=
  keyPairOf realPEParams.C (clampScalar (tapeSliceVec tape off 32))

/-- Registration ID drawn from `tape[32 .. 36)` via `Coins::next_u32`. -/
@[expose] def keygenRegId (tape : List (BitVec 8)) : BitVec 32 :=
  le32Val ((tape.drop 32).take 4)

/-- Round-3 Kyber-1024 `(ek1568, dk3168)` generated from the stride-4 64-byte seed at `off`. -/
@[expose] noncomputable def keygenKyberPair (tape : List (BitVec 8)) (off : Nat) :
    List (BitVec 8) × List (BitVec 8) :=
  let (ek, dk) := kyber1024KeyPair (stride4Bytes64 tape off).toList
  ((toByteVec 1568 ek).toList, (toByteVec 3168 dk).toList)

/-- `SignedPreKeyRecordStructure` constructed for the last-resort (`id = 1`, `seedOff = 132`,
`sigOff = 388`) or one-time (`id = k + 2`, `seedOff = 452 + 352*k + 32`, `sigOff = 452 + 352*k + 288`)
Kyber pre-key. -/
@[expose] noncomputable def keygenKyberRecord (idPriv : PrivateKey) (tape : List (BitVec 8))
    (id : BitVec 32) (seedOff sigOff : Nat) : SignedPreKeyRecordStructure :=
  let (ek, dk) := keygenKyberPair tape seedOff
  let pubSer := 8#8 :: ek
  let sig := (realXeddsaSignVec idPriv.bytes pubSer (tapeSliceVec tape sigOff 64)).toList
  { id := id, publicKey := pubSer, privateKey := 8#8 :: dk, signature := sig, timestamp := 0#64 }

/-- ASCII bytes of `"address"` (`7` B). -/
@[expose] def keygenAddressFileBytes : List (BitVec 8) :=
  [0x61#8, 0x64#8, 0x64#8, 0x72#8, 0x65#8, 0x73#8, 0x73#8]

/-- ASCII bytes of `"identity-key"` (`12` B). -/
@[expose] def keygenPubIdentityKeyFileBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x79#8,
   0x2d#8, 0x6b#8, 0x65#8, 0x79#8]

/-- ASCII bytes of `"signed-pre-keys"` (`15` B). -/
@[expose] def keygenSignedPreKeysSubdirBytes : List (BitVec 8) :=
  [0x73#8, 0x69#8, 0x67#8, 0x6e#8, 0x65#8, 0x64#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

/-- Pure `StoresState` produced by the `keygen` prelude (`cliRunAtom + 0x220..+0x1c60`) before
entering the `for i in 1..=n` loop. -/
@[expose] noncomputable def keygenStoresAfterPrelude
    (meName : List (BitVec 8)) (meDev : BitVec 8) (tape : List (BitVec 8)) : StoresState :=
  let idKp := keygenCurveKeyPair tape 0
  let regId := keygenRegId tape
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
      signature := spkSig, timestamp := 0#64 }
  let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  { identityOwn :=
      [(keygenAddressFileBytes, addressTextBytes meName meDev),
       (idKeyPairFileBytes,
         IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
       (regIdFileBytes, le32 regId)]
    identityPeers := []
    signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
    kyberOneTime := []
    kyberLastResort := [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)]
    oneTime := []
    sessions := []
    pubDir :=
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
       (regIdFileBytes, le32 regId),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig),
       (pathBytes lastResortKyberDirBytes (decimalBytes 1),
         le32 1#32 ++ lrRec.publicKey ++ lrRec.signature)] }

/-- Single-iteration OPK (`k`-th iteration, `id = k + 1`) state update on `StoresState`. -/
@[expose] noncomputable def keygenStepOpkStores (tape : List (BitVec 8)) (k : Nat) (st : StoresState) :
    StoresState :=
  let opkId := BitVec.ofNat 32 (k + 1)
  let opkKp := keygenCurveKeyPair tape (keygenCoinsOff k)
  let opkSer :=
    PreKeyRecordStructure.encode ⟨opkId, opkKp.publicKey.serialize, opkKp.privateKey.bytes.toList⟩
  let pubKeyPath := pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat)
  let pubKeyVal := le32 opkId ++ opkKp.publicKey.serialize
  { st with
    oneTime := dirUpsert st.oneTime (decimalBytes opkId.toNat) opkSer
    pubDir := dirUpsert st.pubDir pubKeyPath pubKeyVal }

/-- Single-iteration Kyber one-time (`k`-th iteration, `id = k + 2`) state update on `StoresState`. -/
@[expose] noncomputable def keygenStepKyberStores (idPriv : PrivateKey) (tape : List (BitVec 8))
    (k : Nat) (st : StoresState) : StoresState :=
  let off := keygenCoinsOff k
  let kotId := BitVec.ofNat 32 (k + 2)
  let kotRec := keygenKyberRecord idPriv tape kotId (off + 32) (off + 288)
  let pubKeyPath := pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat)
  let pubKeyVal := le32 kotId ++ kotRec.publicKey ++ kotRec.signature
  { st with
    kyberOneTime := dirUpsert st.kyberOneTime (decimalBytes kotId.toNat)
      (SignedPreKeyRecordStructure.encode kotRec)
    pubDir := dirUpsert st.pubDir pubKeyPath pubKeyVal }

/-- Exact `StoresState` after the prelude plus `k` completed iterations of `for i in 1..=n`. -/
@[expose] noncomputable def keygenStoresPrefix
    (meName : List (BitVec 8)) (meDev : BitVec 8) (tape : List (BitVec 8)) : Nat → StoresState
  | 0 => keygenStoresAfterPrelude meName meDev tape
  | k + 1 =>
    let idPriv := (keygenCurveKeyPair tape 0).privateKey
    keygenStepKyberStores idPriv tape k
      (keygenStepOpkStores tape k (keygenStoresPrefix meName meDev tape k))

/-- Final `StoresState` returned by `libsignal_cli::run` for `Call::Keygen me n`. -/
@[expose] noncomputable def keygenStoresFinal
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat) (tape : List (BitVec 8)) :
    StoresState :=
  keygenStoresPrefix meName meDev tape n

/-- Exact `SampleNTT` termination guard for all `n + 1` Kyber-1024 keygens (last-resort + `n`
one-time) in `keygen <me> <n>`. -/
@[expose] def KeygenAllKyberTerminates (tape : List (BitVec 8)) (n : Nat) : Prop :=
  Kyber1024KeyGenTerminates (stride4Bytes64 tape 132) ∧
  ∀ k : Nat, k < n → Kyber1024KeyGenTerminates (stride4Bytes64 tape (keygenCoinsOff k + 32))

/-- Accumulator loop of Rust `u32::from_str_radix(digits, 10)` checking `acc < 2^32` at each step. -/
@[expose] def parseDecimalU32Digits : Nat → List (BitVec 8) → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    let d := b - 0x30#8
    if 9 < d.toNat then none
    else
      let acc' := acc * 10 + d.toNat
      if 2 ^ 32 ≤ acc' then none
      else parseDecimalU32Digits acc' rest

/-- Exact model of `s.parse::<u32>().ok().filter(|n| *n <= 100)` inlined in `mainAtom`
(accepts optional single leading `'+'`, arbitrary leading `'0'`s, checks `u32` overflow before
comparing `≤ 100`, rejects `""`, `"+"`, `"-0"`, non-digits, and values `> 100`). -/
@[expose] def parseU32DecimalBytes (bs : List (BitVec 8)) : Option (BitVec 32) :=
  match bs with
  | [] => none
  | [0x2b#8] => none
  | b0 :: rest =>
    let digits := if b0 = 0x2b#8 then rest else bs
    match digits with
    | [] => none
    | _ :: _ =>
      match parseDecimalU32Digits 0 digits with
      | none => none
      | some v => if v ≤ 100 then some (BitVec.ofNat 32 v) else none

/-! ## 2. Pooled `DeserHeap0` `AbiSpec`s for the 8 New `CliAtoms` (`C07`–`C11`) -/

/-- Amortized physical-byte charge of `<SignedPreKeyRecordStructure as Message>::encode_to_vec`
(`C001`). -/
@[expose] def spkEncodeToVecPoolPhys (rec : SignedPreKeyRecordStructure) : Nat :=
  let outLen := (SignedPreKeyRecordStructure.encode rec).length
  poolAllocPhys outLen + 1024

/-- Amortized `1/6400`-slot charge of `C001`. -/
@[expose] def spkEncodeToVecPoolSlots6400 (rec : SignedPreKeyRecordStructure) : Nat :=
  let outLen := (SignedPreKeyRecordStructure.encode rec).length
  poolAllocSlots6400 outLen + 1024

/-- Amortized physical-byte charge of `<KyberPreKeyRecord as GenericSignedPreKey>::new`
(covers `PublicKey::serialize`, `SecretKey::serialize`, intermediate `Vec` copies, and `sig.to_vec`
without dealloc refund). -/
@[expose] def kyberPreKeyNewPoolPhys (ekLen dkLen sigLen : Nat) : Nat :=
  2 * poolAllocPhys (1 + ekLen) + 2 * poolAllocPhys (1 + dkLen) + 2 * poolAllocPhys sigLen + 2048

/-- Amortized `1/6400`-slot charge of `<KyberPreKeyRecord as GenericSignedPreKey>::new`. -/
@[expose] def kyberPreKeyNewPoolSlots6400 (ekLen dkLen sigLen : Nat) : Nat :=
  2 * poolAllocSlots6400 (1 + ekLen) + 2 * poolAllocSlots6400 (1 + dkLen) +
    2 * poolAllocSlots6400 sigLen + 2048

/-- Amortized physical-byte charge of `OneTimePreKeyFiles::save`. -/
@[expose] def opkSavePoolPhys (pubLen privLen changedLen : Nat) : Nat :=
  poolAllocPhys (pubLen + privLen + 32) + DECIMAL_POOL_PHYS +
    dirPutStringPoolPhys changedLen + 2048

/-- Amortized `1/6400`-slot charge of `OneTimePreKeyFiles::save`. -/
@[expose] def opkSavePoolSlots6400 (pubLen privLen changedLen : Nat) : Nat :=
  poolAllocSlots6400 (pubLen + privLen + 32) + DECIMAL_POOL_SLOTS6400 +
    dirPutStringPoolSlots6400 changedLen + 2048

/-- Amortized physical-byte charge of `KyberPreKeyFiles::save_one_time`. -/
@[expose] def kpkSaveOtPoolPhys (rec : SignedPreKeyRecordStructure) (changedLen : Nat) : Nat :=
  spkEncodeToVecPoolPhys rec + DECIMAL_POOL_PHYS + dirPutStringPoolPhys changedLen + 1024

/-- Amortized `1/6400`-slot charge of `KyberPreKeyFiles::save_one_time`. -/
@[expose] def kpkSaveOtPoolSlots6400 (rec : SignedPreKeyRecordStructure) (changedLen : Nat) : Nat :=
  spkEncodeToVecPoolSlots6400 rec + DECIMAL_POOL_SLOTS6400 +
    dirPutStringPoolSlots6400 changedLen + 1024

/-- Amortized physical-byte charge of `KyberPreKeyFiles::save_last_resort` (hardcoded key `"1"`). -/
@[expose] def kpkSaveLrPoolPhys (rec : SignedPreKeyRecordStructure) (changedLen : Nat) : Nat :=
  spkEncodeToVecPoolPhys rec + dirPutStrPoolPhys 1 changedLen + 1024

/-- Amortized `1/6400`-slot charge of `KyberPreKeyFiles::save_last_resort`. -/
@[expose] def kpkSaveLrPoolSlots6400 (rec : SignedPreKeyRecordStructure) (changedLen : Nat) : Nat :=
  spkEncodeToVecPoolSlots6400 rec + dirPutStrPoolSlots6400 1 changedLen + 1024

/-- Amortized physical-byte charge of `PublicFiles::one_time_pre_key`. -/
@[expose] def pubOpkPoolPhys (changedLen : Nat) : Nat :=
  poolAllocPhys 33 + poolAllocPhys 37 + DECIMAL_POOL_PHYS +
    pathPoolPhys oneTimePreKeysDirBytes.length 10 + dirPutStringPoolPhys changedLen + 2048

/-- Amortized `1/6400`-slot charge of `PublicFiles::one_time_pre_key`. -/
@[expose] def pubOpkPoolSlots6400 (changedLen : Nat) : Nat :=
  poolAllocSlots6400 33 + poolAllocSlots6400 37 + DECIMAL_POOL_SLOTS6400 +
    pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 + dirPutStringPoolSlots6400 changedLen + 2048

/-- Amortized physical-byte charge of `PublicFiles::kyber_pre_key`. -/
@[expose] def pubKyberPoolPhys (subdirLen changedLen : Nat) : Nat :=
  poolAllocPhys 1568 + poolAllocPhys 1569 + poolAllocPhys 64 + poolAllocPhys 1637 +
    DECIMAL_POOL_PHYS + pathPoolPhys subdirLen 10 + dirPutStringPoolPhys changedLen + 4096

/-- Amortized `1/6400`-slot charge of `PublicFiles::kyber_pre_key`. -/
@[expose] def pubKyberPoolSlots6400 (subdirLen changedLen : Nat) : Nat :=
  poolAllocSlots6400 1568 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
    poolAllocSlots6400 1637 + DECIMAL_POOL_SLOTS6400 +
    pathPoolSlots6400 subdirLen 10 + dirPutStringPoolSlots6400 changedLen + 4096

/-- `<SignedPreKeyRecordStructure as prost::Message>::encode_to_vec(sretPtr @ x0, recPtr @ x1)`
(`C001`, crate-local ABI `x0 = sretPtr`) on `DeserHeap0` (`C08`). -/
@[expose] def cliSpkEncodeToVecDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 192 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = recPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      spkEncodeToVecPoolPhys rec ≤ remPhys ∧
      spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - spkEncodeToVecPoolPhys rec)
      (remSlots6400 - spkEncodeToVecPoolSlots6400 rec)

#derive_abi_frames cliSpkEncodeToVecDeserSpec

/-- `<KyberPreKeyRecord as GenericSignedPreKey>::new(sretPtr @ x0, id @ w1, kpPtr @ x2,
sigPtr @ x3, sigLen @ x4)` (`88` B `SignedPreKeyRecordStructureOwn` with `timestamp = 0#64`)
on `DeserHeap0` (`C08`). -/
@[expose] def cliKyberPreKeyNewDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr kpPtr sigPtr : BitVec 64) (dqKp dqSig : Dfrac)
    (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 240 + 4880
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ rb.x2 = kpPtr ∧
      rb.x3 = sigPtr ∧ rb.x4 = BitVec.ofNat 64 sig.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ sigPtr.toNat + sig.length ≤ 2 ^ 64 ∧
      sig.length ≤ 2 ^ 30 ∧
      kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remPhys ∧
      kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 88 ∗
    KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
    ptsTo sigPtr dqSig sig ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
      { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk,
        signature := sig, timestamp := 0#64 } ∗
    KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗
    ptsTo sigPtr dqSig sig ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
      (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length)

#derive_abi_frames cliKyberPreKeyNewDeserSpec

/-- `OneTimePreKeyFiles::save(sretPtr @ x0, dirPtr @ x1, id @ w2, recPtr @ x3)` on `DeserHeap0`
(`C09`). -/
@[expose] def cliOneTimePreKeyFilesSaveDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr dirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id recId : BitVec 32) (pubBytes privBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1200 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2.truncate 32 = id ∧ rb.x3 = recPtr ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
      pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
      opkSavePoolPhys pubBytes.length privBytes.length changed.length ≤ remPhys ∧
      opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let ser := PreKeyRecordStructure.encode ⟨recId, pubBytes, privBytes⟩
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full
      (dirUpsert changed (decimalBytes id.toNat) ser) ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - opkSavePoolPhys pubBytes.length privBytes.length changed.length)
      (remSlots6400 - opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length)

#derive_abi_frames cliOneTimePreKeyFilesSaveDeserSpec

/-- `KyberPreKeyFiles::save_one_time(sretPtr @ x0, kyberFilesPtr @ x1, id @ w2, recPtr @ x3)`
(updates `one_time` `DirOwn` at `kyberFilesPtr + 0`) on `DeserHeap0` (`C09`). -/
@[expose] def cliKyberPreKeyFilesSaveOneTimeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1200 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = kyberFilesPtr ∧ rb.x2.truncate 32 = id ∧ rb.x3 = recPtr ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      kpkSaveOtPoolPhys rec changed.length ≤ remPhys ∧
      kpkSaveOtPoolSlots6400 rec changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full changed ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full
      (dirUpsert changed (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)) ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - kpkSaveOtPoolPhys rec changed.length)
      (remSlots6400 - kpkSaveOtPoolSlots6400 rec changed.length)

#derive_abi_frames cliKyberPreKeyFilesSaveOneTimeDeserSpec

/-- `KyberPreKeyFiles::save_last_resort(sretPtr @ x0, kyberFilesPtr @ x1, recPtr @ x2)`
(updates `last_resort` `DirOwn` at `kyberFilesPtr + 40#64` under hardcoded filename `"1"`)
on `DeserHeap0` (`C09`). -/
@[expose] def cliKyberPreKeyFilesSaveLastResortDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1200 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = kyberFilesPtr ∧ rb.x2 = recPtr ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ kyberFilesPtr.toNat + 80 ≤ 2 ^ 64 ∧
      changed.length ≤ 256 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      kpkSaveLrPoolPhys rec changed.length ≤ remPhys ∧
      kpkSaveLrPoolSlots6400 rec changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full changed ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full
      (dirUpsert changed (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)) ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - kpkSaveLrPoolPhys rec changed.length)
      (remSlots6400 - kpkSaveLrPoolSlots6400 rec changed.length)

#derive_abi_frames cliKyberPreKeyFilesSaveLastResortDeserSpec

/-- `PublicFiles::one_time_pre_key(sretPtr @ x0, pubDirPtr @ x1, recPtr @ x2)` on `DeserHeap0`
(`C10`). -/
@[expose] def cliPublicFilesOneTimePreKeyDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr pubDirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (pk : PublicKey) (privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1400 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = pubDirPtr ∧ rb.x2 = recPtr ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
      pubOpkPoolPhys changed.length ≤ remPhys ∧
      pubOpkPoolSlots6400 changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let keyName := pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)
    let fileVal := le32 preKeyId ++ pk.serialize
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
      (dirUpsert changed keyName fileVal) ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - pubOpkPoolPhys changed.length)
      (remSlots6400 - pubOpkPoolSlots6400 changed.length)

#derive_abi_frames cliPublicFilesOneTimePreKeyDeserSpec

/-- `PublicFiles::kyber_pre_key(sretPtr @ x0, pubDirPtr @ x1, subdirPtr @ x2, subdirLen @ x3,
recPtr @ x4)` on `DeserHeap0` (`C11`). -/
@[expose] def cliPublicFilesKyberPreKeyDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1400 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = pubDirPtr ∧ rb.x2 = subdirPtr ∧
      rb.x3 = BitVec.ofNat 64 subdirBytes.length ∧ rb.x4 = recPtr ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ subdirPtr.toNat + subdirBytes.length ≤ 2 ^ 64 ∧
      subdirBytes.length ≤ 64 ∧ changed.length ≤ 256 ∧
      (∃ ekRaw, rec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568) ∧
      rec.signature.length = 64 ∧
      pubKyberPoolPhys subdirBytes.length changed.length ≤ remPhys ∧
      pubKyberPoolSlots6400 subdirBytes.length changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
    ptsTo subdirPtr dqSub subdirBytes ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let keyName := pathBytes subdirBytes (decimalBytes rec.id.toNat)
    let fileVal := le32 rec.id ++ rec.publicKey ++ rec.signature
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
      (dirUpsert changed keyName fileVal) ∗
    ptsTo subdirPtr dqSub subdirBytes ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
      (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length)

#derive_abi_frames cliPublicFilesKyberPreKeyDeserSpec

/-- Named-field contract bundle for all 8 new non-crypto `CliAtoms` (`C07`–`C11`). -/
structure CliKeygenAtomContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) : Prop where
  encode_varint_ok :
    ∀ val vecPtr bufPtr cap bs,
      val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)
  spk_encode_to_vec_ok :
    ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs)
  kyber_pre_key_new_ok :
    ∀ sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyNewAtom.id) ctx
        (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
          gid0 ma0 m0 paF saF rp rs)
  opk_save_ok :
    ∀ sretPtr dirPtr pathPtr recPtr pathLen dqRec ch id recId pubB privB
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id) ctx
        (cliOneTimePreKeyFilesSaveDeserSpec γ pl sretPtr dirPtr pathPtr recPtr pathLen dqRec
          ch id recId pubB privB gid0 ma0 m0 paF saF rp rs)
  kpk_save_one_time_ok :
    ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch id rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id) ctx
        (cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch id rec gid0 ma0 m0 paF saF rp rs)
  kpk_save_last_resort_ok :
    ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id) ctx
        (cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch rec gid0 ma0 m0 paF saF rp rs)
  pub_one_time_pre_key_ok :
    ∀ sretPtr pubDirPtr pathPtr recPtr pathLen dqRec ch pk privB id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id) ctx
        (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
          ch pk privB id gid0 ma0 m0 paF saF rp rs)
  pub_kyber_pre_key_ok :
    ∀ sretPtr pubDirPtr pathPtr subdirPtr recPtr pathLen dqSub dqRec ch sub rec
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id) ctx
        (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
          pathLen dqSub dqRec ch sub rec gid0 ma0 m0 paF saF rp rs)

/-! ## 3. Crypto Callee Seam (`KeygenCryptoCallees`) & Combined `KeygenRunDeps` -/

/-- Mangled symbol for `curve::KeyPair::generate::<Coins>`. -/
@[expose] def curveKeyPairGenerateSym : String :=
  "_RINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `curve::PrivateKey::calculate_signature_for_multipart_message::<Coins>`. -/
@[expose] def curveXeddsaSignSym : String :=
  "_RINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `libcrux_ml_kem::mlkem1024::kyber::generate_key_pair`. -/
@[expose] def mlkemKyberGenerateKeyPairSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair"

/-- `24`-byte `Result<Box<[u8]>, SignalProtocolError>` `Ok` layout returned by
`calculate_signature_for_multipart_message` (`0#8` tag at `+0`, `7` B pad, `RustBoxSliceOwn` at `+8`). -/
@[expose] def XeddsaSigResultOkOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (sig : List (BitVec 8)) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ sig.length = 64⌝ ∗
    ptsToU8 sretPtr .full 0#8 ∗
    ptsTo (sretPtr + 1#64) .full pad7 ∗
    RustBoxSliceOwn block (sretPtr + 8#64) .full sig

/-- `curve::KeyPair::generate::<Coins>(sretPtr @ x0, rngPtr @ x1)` (`64` B `KeyPairAt`, zero
heap allocations, consumes `32` bytes from `CoinsState`, aligned with `KeygenCryptoDefs`). -/
@[expose] noncomputable def keyPairGenerateSpec (pl : LinkPlacement)
    (sretPtr rngPtr nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 2048
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = rngPtr ∧ sretPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 64 ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := Nat.min tape.length 32
    KeyPairAt sretPtr .full (keygenCurveKeyPair tape 0) ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames keyPairGenerateSpec

/-- `PrivateKey::calculate_signature_for_multipart_message::<Coins>(sretPtr @ x0, skPtr @ x1,
msgPtr @ x2, msgLen @ x3, rngPtr @ x4)` on `DeserHeap0` (allocates `64` B `Box<[u8]>`, consumes
`64` bytes from `CoinsState`, aligned with `KeygenCryptoDefs.xeddsaSignMultipartSpec`). -/
@[expose] def xeddsaSignDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr skPtr msgPtr rngPtr nextPtr : BitVec 64) (dqSk dqMsg dqTape : Dfrac)
    (sk : PrivateKey) (msg tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 8192
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = skPtr ∧ rb.x2 = msgPtr ∧
      rb.x3 = BitVec.ofNat 64 msg.length ∧ rb.x4 = rngPtr ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      msg.length ≤ 4096 ∧
      poolAllocPhys 64 ≤ remPhys ∧ poolAllocSlots6400 64 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
    CoinsState pl dqTape nextPtr tape ∗
    Sha512HwStorageInv pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let nowLen := Nat.min tape.length 64
    let sig := (realXeddsaSignVec sk.bytes msg (tapeSliceVec tape 0 64)).toList
    ptsToU64 sretPtr .full 0#64 ∗
    RustBoxSliceOwn (MallocngBlock γ) (sretPtr + 8#64) .full sig ∗
    PrivateKeyAt skPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
    Sha512HwStorageInv pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64) (remSlots6400 - poolAllocSlots6400 64)

#derive_abi_frames xeddsaSignDeserSpec

/-- Unconditional `mlkem1024::kyber::generate_key_pair(outPtr @ x8, seedPtr @ x0)` specification
under `SampleNttExcuseCtx` (`4,736` B indirect output `[dk(3168) ‖ ek(1568)]` matching
`KyberKeyGenDefs.kyberKeyGenCallSpec`, zero heap allocations; when
`¬ Kyber1024KeyGenTerminates seed`, exits via `SampleNttExcuseCtx`). -/
@[expose] noncomputable def kyberGenerateKeyPairUncondSpec
    (outPtr seedPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 26736
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = seedPtr ∧
      outPtr.toNat + 4736 ≤ 2 ^ 64 ∧ seedPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    let (ek, dk) := kyber1024KeyPair seed.toList
    ⌜Kyber1024KeyGenTerminates seed⌝ ∗
    ptsTo outPtr .full (dk ++ ek) ∗
    ptsTo seedPtr dqSeed seed.toList

set_option maxRecDepth 4096 in
#derive_abi_frames kyberGenerateKeyPairUncondSpec

/-- Named-field crypto callee bundle consumed by `MainRunKeygen*` (populated by `S0-2`
`KeygenCryptoDefs` and `KyberKeyGenTop`/`KyberKeyGenSampleDiv`). -/
structure KeygenCryptoCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) : Prop where
  sym_keypair_generate :
    pl.symAddr curveKeyPairGenerateSym =
      pl.atomAddr rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id
  sym_xeddsa_sign :
    pl.symAddr curveXeddsaSignSym =
      pl.atomAddr rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id
  key_pair_generate_ok :
    ∀ sretPtr rngPtr nextPtr dqTape tape,
      AbiCallOk onExit (pl.symAddr curveKeyPairGenerateSym) ctx
        (keyPairGenerateSpec pl sretPtr rngPtr nextPtr dqTape tape)
  xeddsa_sign_ok :
    ∀ sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr curveXeddsaSignSym) ctx
        (xeddsaSignDeserSpec γ pl sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
          gid0 ma0 m0 paF saF rp rs)
  kyber_generate_keypair_uncond_ok :
    ∀ outPtr seedPtr dqSeed seed,
      (ctx ⊢ SampleNttExcuseCtxKeygen onExit pl) →
      AbiCallOk onExit (pl.symAddr mlkemKyberGenerateKeyPairSym) ctx
        (kyberGenerateKeyPairUncondSpec outPtr seedPtr dqSeed seed)
  derive_public_key_bytes_ok :
    ∀ sretPtr skPtr dqSk skBs,
      AbiCallOk onExit (pl.symAddr derivePublicKeyBytesSym) ctx
        (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs 1920)
  static_secret_drop_ok :
    ∀ ptr bs,
      AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
        (x25519Drop32CallSpec 512 ptr bs)
  public_key_deserialize_ok :
    ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)

/-- Master named-field dependency bundle for `MainRunKeygen{Prelude,LoopOpk,LoopKyber,Top}`. -/
structure KeygenRunDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) : Prop where
  pool : KeygenPoolContracts onExit pl ctx γ
  proto : ProtocolKeygenContracts onExit pl ctx γ
  cli : CliKeygenAtomContracts onExit pl ctx γ
  crypto : KeygenCryptoCallees onExit pl ctx γ

/-! ## 4. Concrete Frame Partitions & Named-Field Loop Invariant Structures (`cliRunAtom + 0x1c70` & `+0x1cd8`) -/

/-- Exact relative code offsets of the `Call::Keygen` sections inside `cliRunAtom`. -/
@[expose] def CLI_RUN_KEYGEN_ENTRY_OFF : BitVec 64 := 0x0220#64
@[expose] def CLI_RUN_KEYGEN_LOOP_HDR_OFF : BitVec 64 := 0x1c70#64
@[expose] def CLI_RUN_KEYGEN_MID_LOOP_OFF : BitVec 64 := 0x1cd8#64
@[expose] def CLI_RUN_KEYGEN_LOOP_EXIT_OFF : BitVec 64 := 0x233c#64

/-- Exact concrete ownership of the prelude's live locals and complement stack slots in
`[spF .. spF + 10736)` preserved across the `for i in 1..=n` loop and dropped in the epilogue
`cliRunAtom + 0x233c..+0x23f0`:
- `spF + 0x028`: saved `sretPtr` (`u64`),
- `spF + 0x190`: `lrSig` `Box<[u8]>` (`16` B, dealloc'd at `+0x2344`),
- `spF + 0x1a8`: `cap28` (`u64`) for heap buffer `x28Val` (dealloc'd at `+0x23d4`),
- `spF + 0x1b0`: `ptr23` (`u64`) for heap buffer of capacity `x23Val` (dealloc'd at `+0x238c`),
- `spF + 0x1b8`: `spkSig` `Box<[u8]>` (`16` B, dealloc'd at `+0x2368`),
- `spF + 0x2a0`: `spkRec` `SignedPreKeyRecordStructureOwn` (`88` B, dropped at `+0x2360`),
- `spF + 0x300`: `lrKemKeyPair` `KemKeyPairOwn` (`32` B, dropped at `+0x2358`),
- `spF + 0x320`: `lrRec` `SignedPreKeyRecordStructureOwn` (`88` B, dropped at `+0x233c`),
plus all disjoint uninitialized gaps in `[spF .. spF + 0x29f0)`. Together with `KeygenLoopScratch`
this forms an exact `10,736`-byte partition of `[spF .. spF + 10736)`. -/
@[expose] noncomputable def KeygenPreludeLiveFrame (γ : GName)
    (spF sretPtr : BitVec 64) (tape : List (BitVec 8))
    (x23Val x28Val : BitVec 64) : SepProp :=
  let idKp := keygenCurveKeyPair tape 0
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
      signature := spkSig, timestamp := 0#64 }
  let (lrEk, lrDk) := keygenKyberPair tape 132
  let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  ptsToUninit spF 0x28 ∗
  ptsToU64 (spF + 0x28#64) .full sretPtr ∗
  ptsToUninit (spF + 0x38#64) 0x158 ∗
  RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature ∗
  ptsToUninit (spF + 0x1a0#64) 8 ∗
  (∃ₛ w28 : BitVec 64,
    ptsToU64 (spF + 0x1a8#64) .full w28 ∗
    (if BitVec.slt w28 1#64 then emp
     else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat)) ∗
  (∃ₛ (cap23 : Nat) (ptr23 : BitVec 64),
    ⌜x23Val = BitVec.ofNat 64 cap23 ∧ cap23 < 2 ^ 63⌝ ∗
    ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
    (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ∗
  RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
  ptsToUninit (spF + 0x1cc#64) 0x54 ∗
  ptsToUninit (spF + 0x260#64) 0x40 ∗
  SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
  ptsToUninit (spF + 0x2f8#64) 8 ∗
  KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
  SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x320#64) .full lrRec ∗
  ptsToUninit (spF + 0x378#64) 8 ∗
  ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
  ptsToUninit (spF + 0x29d0#64) 0x20

/-- Loop-local and scratch stack slots in `[spF .. spF + 10736)` complementary to
`KeygenPreludeLiveFrame` (sum of sizes with `KeygenPreludeLiveFrame` = `10,736 = 0x29f0` bytes). -/
@[expose] noncomputable def KeygenLoopScratch (spF storesPtr : BitVec 64) (n : Nat)
    (tape : List (BitVec 8)) : SepProp :=
  let idKp := keygenCurveKeyPair tape 0
  ptsToU64 (spF + 0x30#64) .full storesPtr ∗
  ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
  IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
  ptsToUninit (spF + 0x380#64) 56 ∗
  ptsToUninit (spF + 0x3b8#64) 32 ∗
  ptsToUninit (spF + 0x4d0#64) 4736 ∗
  ptsToUninit (spF + 0x1750#64) 3168 ∗
  ptsToUninit (spF + 0x23b0#64) 1568

/-- Full `10,736`-byte local stack frame + live prelude heap resources held on entry to the
post-loop epilogue `cliRunAtom + 0x233c` (reclaimed into `ptsToUninit spF 10736` by `C12`).
When `n = 0`, `[spF + 0x30]` was never initialized by the loop; when `n ≠ 0`, it holds `storesPtr`. -/
@[expose] noncomputable def KeygenEpilogueFrame (γ : GName)
    (spF sretPtr storesPtr : BitVec 64) (n : Nat) (tape : List (BitVec 8))
    (x23Val x28Val : BitVec 64) : SepProp :=
  let idKp := keygenCurveKeyPair tape 0
  (if n = 0 then ptsToUninit (spF + 0x30#64) 8 else ptsToU64 (spF + 0x30#64) .full storesPtr) ∗
  ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
  IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
  ptsToUninit (spF + 0x380#64) 56 ∗
  ptsToUninit (spF + 0x3b8#64) 32 ∗
  ptsToUninit (spF + 0x4d0#64) 4736 ∗
  ptsToUninit (spF + 0x1750#64) 3168 ∗
  ptsToUninit (spF + 0x23b0#64) 1568 ∗
  KeygenPreludeLiveFrame γ spF sretPtr tape x23Val x28Val

/-- Named-field inductive loop invariant at `cliRunAtom + 0x1c70` (`cmp w22, w8`) for iteration
`k` (`0 ≤ k < n ≤ 100`, i.e., `w22 = i = k + 1`). Carries the concrete `KeygenPreludeLiveFrame`
across all iterations to the post-loop drops at `cliRunAtom + 0x233c`. -/
structure KeygenLoopInv (pl : LinkPlacement) (γ : GName) where
  k : Nat
  n : Nat
  hk_lt : k < n
  hn_le : n ≤ 100
  spF : BitVec 64
  fp : BitVec 64
  storesPtr : BitVec 64
  sretPtr : BitVec 64
  x23Val : BitVec 64
  x28Val : BitVec 64
  meName : List (BitVec 8)
  meDev : BitVec 8
  tape : List (BitVec 8)
  nextPtr : BitVec 64
  dqTape : Dfrac
  gid0 : Nat
  ma0 : Nat
  m0 : Nat
  paFloor : Nat
  saFloor : Nat
  remPhys0 : Nat
  remSlots0 : Nat
  hphys_rem : n * ITER_POOL_PHYS ≤ remPhys0
  hslots_rem : n * ITER_POOL_SLOTS6400 ≤ remSlots0

/-- Register alignment predicate at `cliRunAtom + 0x1c70` (`KeygenLoopInv`). -/
@[expose] def KeygenLoopInv.regsOk {pl : LinkPlacement} {γ : GName}
    (inv : KeygenLoopInv pl γ) (rb : MachineRegs) : Prop :=
  rb.sp = inv.spF ∧
  rb.x29 = inv.fp ∧
  rb.x19 = inv.storesPtr ∧
  rb.x23 = inv.x23Val ∧
  rb.x28 = inv.x28Val ∧
  rb.x8.truncate 32 = BitVec.ofNat 32 inv.n ∧
  rb.x22.truncate 32 = BitVec.ofNat 32 (inv.k + 1)

/-- Spatial invariant held at `cliRunAtom + 0x1c70` before iteration `k` (`i = k + 1`). -/
@[expose] noncomputable def KeygenLoopInv.sepProp {pl : LinkPlacement} {γ : GName}
    (inv : KeygenLoopInv pl γ) : SepProp :=
  let off := keygenCoinsOff inv.k
  KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
  StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
    (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k) ∗
  ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min off inv.tape.length)) ∗
  CoinsState pl inv.dqTape
    (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) (inv.tape.drop off) ∗
  Sha512HwStorageInv pl ∗
  DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
    (inv.remPhys0 - inv.k * ITER_POOL_PHYS)
    (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400)

/-- Named-field mid-loop invariant at `cliRunAtom + 0x1cd8` (`adds w20, w22, #1`) between
`MainRunKeygenLoopOpk` (`C13`) and `MainRunKeygenLoopKyber` (`C14`), explicitly preserving
the live `PreKeyRecordOwn` at `spF + 0x380` across `C14` until its post-Kyber drop. -/
structure KeygenMidLoopInv (pl : LinkPlacement) (γ : GName) where
  base : KeygenLoopInv pl γ
  remPhysMid : Nat
  remSlotsMid : Nat
  hphys_mid : base.remPhys0 - (base.k + 1) * ITER_POOL_PHYS + 470000 ≤ remPhysMid
  hslots_mid : base.remSlots0 - (base.k + 1) * ITER_POOL_SLOTS6400 + 355000 ≤ remSlotsMid

/-- Register alignment predicate at `cliRunAtom + 0x1cd8` (`KeygenMidLoopInv`). -/
@[expose] def KeygenMidLoopInv.regsOk {pl : LinkPlacement} {γ : GName}
    (mid : KeygenMidLoopInv pl γ) (rb : MachineRegs) : Prop :=
  rb.sp = mid.base.spF ∧
  rb.x29 = mid.base.fp ∧
  rb.x19 = mid.base.storesPtr ∧
  rb.x23 = mid.base.x23Val ∧
  rb.x28 = mid.base.x28Val ∧
  rb.x22.truncate 32 = BitVec.ofNat 32 (mid.base.k + 1) ∧
  rb.x21.truncate 32 =
    BitVec.ofNat 32 (if mid.base.k + 1 < mid.base.n then mid.base.k + 2 else mid.base.k + 1)

/-- Spatial invariant held at `cliRunAtom + 0x1cd8` (`PreKeyRecordOwn` at `spF + 0x380` live!). -/
@[expose] noncomputable def KeygenMidLoopInv.sepProp {pl : LinkPlacement} {γ : GName}
    (mid : KeygenMidLoopInv pl γ) : SepProp :=
  let inv := mid.base
  let idKp := keygenCurveKeyPair inv.tape 0
  let off := keygenCoinsOff inv.k
  let opkId := BitVec.ofNat 32 (inv.k + 1)
  let opkKp := keygenCurveKeyPair inv.tape off
  let offMid := off + 32
  ptsToU64 (inv.spF + 0x30#64) .full inv.storesPtr ∗
  ptsToU32 (inv.spF + 0x1c8#64) .full (BitVec.ofNat 32 inv.n) ∗
  IdentityKeyPairAt (inv.spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
  PreKeyRecordOwn (MallocngBlock γ) (inv.spF + 0x380#64) .full
    opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId ∗
  ptsToUninit (inv.spF + 0x3b8#64) 32 ∗
  ptsToUninit (inv.spF + 0x4d0#64) 4736 ∗
  ptsToUninit (inv.spF + 0x1750#64) 3168 ∗
  ptsToUninit (inv.spF + 0x23b0#64) 1568 ∗
  KeygenPreludeLiveFrame γ inv.spF inv.sretPtr inv.tape inv.x23Val inv.x28Val ∗
  StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
    (keygenStepOpkStores inv.tape inv.k (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k)) ∗
  ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min offMid inv.tape.length)) ∗
  CoinsState pl inv.dqTape
    (inv.nextPtr + BitVec.ofNat 64 (Nat.min offMid inv.tape.length)) (inv.tape.drop offMid) ∗
  Sha512HwStorageInv pl ∗
  DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
    mid.remPhysMid mid.remSlotsMid

/-! ## 5. Shared Pure Scalar-Clamp & Tape-Slice Helpers -/

theorem clamp_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      (clampScalar ⟨raw, h32⟩).toList =
        [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

theorem clampScalar_idem (v : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar v) = clampScalar v := by
  rcases v with ⟨raw, h32⟩
  rcases clamp_split32 h32 with ⟨b0, mid30, b31, hmid30, _, hcl_eq⟩
  apply Subtype.ext
  have hcl32 : (clampScalar ⟨raw, h32⟩).toList.length = 32 := (clampScalar ⟨raw, h32⟩).2
  rcases clamp_split32 hcl32 with ⟨c0, cmid, c31, hcmid, hceq, hc2⟩
  change (clampScalar ⟨(clampScalar ⟨raw, h32⟩).toList, hcl32⟩).toList = (clampScalar ⟨raw, h32⟩).toList
  rw [hc2]
  have hjoin : [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] =
      [c0] ++ cmid ++ [c31] := hcl_eq.symm.trans hceq
  have hc0 : c0 = b0 &&& 0xf8#8 := by
    have := congrArg (fun l => l.getD 0 0#8) hjoin; simpa [List.getD] using this.symm
  have hc31 : c31 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
    have := congrArg (fun l => l.getD 31 0#8) hjoin; simp [List.getD, hmid30, hcmid] at this; exact this.symm
  have hcm : cmid = mid30 := by
    have := congrArg (fun l => (l.drop 1).take 30) hjoin; simp [hmid30, hcmid] at this; exact this.symm
  rw [hc0, hc31, hcm, hcl_eq]
  have hb0 : (b0 &&& 0xf8#8) &&& 0xf8#8 = b0 &&& 0xf8#8 := by rw [BitVec.and_assoc]; rfl
  have hb31 : (((b31 &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
    ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  rw [hb0, hb31]

theorem coinsDraw_eq_tapeSliceVec (tape : List (BitVec 8)) (off len : Nat) :
    (coinsDraw (tape.drop off) len).1 = (tapeSliceVec tape off len).toList := by
  dsimp only [coinsDraw, tapeSliceVec, toByteVec, List.Vector.toList]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_append, List.length_take, List.getElem_take,
      List.getElem_replicate, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases hi : i < (tape.drop off).length
    · simp only [List.length_drop] at hi
      have htake_len : i < ((tape.drop off).take len).length := by simp; omega
      rw [List.getElem?_eq_getElem htake_len]; simp [hi, h2]
    · simp only [List.length_drop] at hi
      have hge : ((tape.drop off).take len).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hge]; simp [hi]

theorem tapeSliceVec_drop (tape : List (BitVec 8)) (off len : Nat) :
    tapeSliceVec (tape.drop off) 0 len = tapeSliceVec tape off len := by
  simp only [tapeSliceVec, List.drop_zero]

theorem keygenCurveKeyPair_pub_eq (tape : List (BitVec 8)) (off : Nat) :
    CryptoGames.RFC7748.x25519Pubkey (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).publicKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf realPEParams CryptoVerification.SignalSession.realCrypto
    CryptoGames.RFC7748.x25519PubFromSecretRef
  dsimp only; rw [clampScalar_idem]; rfl

theorem keygenCurveKeyPair_priv_eq (tape : List (BitVec 8)) (off : Nat) :
    (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).privateKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf; dsimp only; rw [clampScalar_idem]

theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (AtomSep.ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       AtomSep.ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hdrop_len : (bs.drop 16).length ≤ 16 := by simp [hlen]
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le hdrop_len, List.take_append_drop]
  have h0 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  have hlen0 : ((bs.drop 0).take 16).length = 16 := by simp [hlen]
  have happ := AtomSep.ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, hlen0, ← h0, ← h16] at happ
  exact happ

theorem pack_rustVecU8_exact {γ : GName} (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen_pos : bs.length ≠ 0) (hlen63 : bs.length < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗
     MallocngBlock γ bufPtr bs.length) ⊢
      RustVecU8Own (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustVecU8Own
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs.length)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bufPtr)
  refine AtomSep.pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [hlen_pos, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero]
  sep_cancel

theorem reaches_open_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hperm : P ⊢ ResultNeg2AnyErrOwn block 0 (fun _ _ _ => emp) ptr .full (some ()) ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = 40 →
      AtomSep.Reaches onExit pc
        (ptsToU64 ptr .full Protocol.DefsLayout.resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad ∗ R) post) :
    AtomSep.Reaches onExit pc P post := by
  refine AtomSep.Reaches.mono_pre hperm ?_
  dsimp only [ResultNeg2AnyErrOwn]
  rw [AtomSep.sepExists_sepConj_left]
  apply AtomSep.Reaches.exists_left; intro pad
  rw [AtomSep.sepConj_assoc]
  apply AtomSep.Reaches.pure_left; rintro ⟨_, _, hpad⟩
  exact AtomSep.Reaches.mono_pre (by sep_cancel) (hk pad hpad)

theorem reaches_forget_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hpad : pad.length = 40)
    (hperm : P ⊢ (ptsToU64 ptr .full Protocol.DefsLayout.resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ∗ R)
    (hk : AtomSep.Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) :
    AtomSep.Reaches onExit pc P post := by
  refine AtomSep.Reaches.mono_pre hperm ?_
  have h1 : ptsToU64 ptr .full Protocol.DefsLayout.resultOkNeg2Word ⊢ |==> ptsToUninit ptr 8 :=
    AtomSep.ptsTo_uninit_of_full ptr (Arm64.leBytes64 Protocol.DefsLayout.resultOkNeg2Word)
  have h2 : ptsTo (ptr + 8#64) .full pad ⊢ |==> ptsToUninit (ptr + 8#64) 40 := by
    rw [← hpad]; exact AtomSep.ptsTo_uninit_of_full (ptr + 8#64) pad
  have h12 : (ptsToU64 ptr .full Protocol.DefsLayout.resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ⊢
      |==> ptsToUninit ptr 48 := by
    have h := AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _)
    rw [(AtomSep.ptsToUninit_add (addr := ptr) (m := 8) (n := 40) (by decide)).symm] at h; exact h
  exact AtomSep.Reaches.bupd_left
    (AtomSep.Entails.trans (AtomSep.sepConj_mono h12 (AtomSep.bupd_intro R)) (AtomSep.bupd_sepConj _ _)) hk

end LibsignalBinary.Proofs.Cli.MainRunKeygenBase
