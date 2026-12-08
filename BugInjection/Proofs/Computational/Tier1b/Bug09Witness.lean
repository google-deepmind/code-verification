/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug09` (`synthetic-zero-base-key-pqxdh`)

Constructs a concrete session-free responder `PqParty` (`bug09StB0`) and forged pre-key message
`bug09Msg` with all-zero `baseKey = 0^32`, proving:
1. `bug09KpkSec_terminates`: `Kyber1024DecapsTerminates bug09KpkSec.toList` (all 16 matrix entries
   terminate in 4 SHAKE-128 blocks, certified by `rfl_kernel` with zero `Symbolic` imports).
2. `spqrStateNoEkSentCt1_initB`: fresh `.b2a` `spqrV1Init` states decode to `.noHeaderReceived`,
   discharging `spqr::recv` without `SampleNttExcuseCtx`.
3. `bug09_stB0_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug09StB0`.
4. `bug09_recv_exec_and_ne`: `cliExecPre` holds for `bug09Hops` (with `allowSampleNttExcuse := False`,
   `bug09SpqrRecvTerminates`, and `bug09BobEval`), the mutated `cliExecEval` exits `0` with
   plaintext `[0x42#8]`, and clean `pqRecvPrekeyModel` rejects with `some none` (`exit 1`),
   yielding an unconditional exit-code contradiction (`0 ≠ 1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug09Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Shake128MatrixTerminates Shake128SeedTerminates
  kyber1024Decaps parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519Ref x25519 decodeU255)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageType PrivateKey PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt currentVersion initializeRecipientSession maxForwardJumps
  maxReceiverChains rootCreateChain zoom
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ChainParams Direction PqRatchetState PqRatchetStatePB
  PolynomialDecoder ProtoAuthenticator States V1State Version VersionNegotiationPB
  decodeState initInner pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi spqrV1 spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput addrsOk_refl
  aesCbcDecrypt_aesCbcEncrypt' djbKey keyPairOf kyberKey modelPrims ofU8
  pqxdhSessionParams pqxdhSpqrSession realUnreachedPrims responderRecordExtras
  rootCreateChain_honest serializedPartyAddresses signalMessage_new_firstMsg_length_lt
  signalWireShort_firstMsg toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  baseKeysBytes baseKeysFile cliProcessInputs encodeDir fileCapBytes filesOf
  kyberRecordBytes markKyberUsed maxPlaintextBytes observe partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome preKeysNamedBy
  realCrypto realPEParams realPqxdhPrims signedRecordBytes stdinCapBytes
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_recvPanics_false_of_recv_ok
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey computeMac_length dh_base_ne_zero encT_injective
  tryFrom_new verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (x25519Ref_toList)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Ladder_zero x25519Ref_comm
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhDeriveKeys_lengths
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (spqrStateNoEkSentCt1)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (dirValidRead_pqInputsFor spkFileBounded_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  canonical_bytes_length_le commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor
  evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  keyToBytes32_bytesToKey32 pksmParse_bounds pksmParse_canonical_bytes
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_prekey_of_hrm_for defaultHrmModelOps
  evalTryDecrypt_eq_tryDecryptFromRecord_for sessDeserBounded_pqInputsFor
  sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliProtocolOps cliSpqrInitB2A cliSpqrInitB2A_false_eq cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast_eq keccakAbsorbFast keccakAbsorbFast_eq
  keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (parseRej12CandidatesFast)

/-! ## 1. Mutated `Pqxdh::accept` Spec & `Bug09` Model Ops -/

/-- Pre-decapsulation guard of `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`:
omits `is_canonical()` on `theirEk` and skips zero-output checks on DH2/DH3/DH4. -/
@[expose] def bug09BobPreDecapsOk
    (_ourIk : IdentityKey) (_ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (_theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (_ourOpkKp : Option KeyPair) : Bool :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList !=
    List.replicate 32 0#8) &&
  (ctBs.head? == some 8#8) &&
  (ctBs.length == 1569)

/-- Pure result of `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`. Because
`calculate_agreement` fails iff `x25519Ref sk pk = 0^32` and the mutant substitutes
`[0u8; 32]` on DH2/DH3/DH4 errors, each of DH2/DH3/DH4 appends `(x25519Ref _ _).toList`
unconditionally. -/
@[expose] def bug09AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
    let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
    let dh4Part : List (BitVec 8) :=
      match ourOpkKp with
      | none => []
      | some opkKp => (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
    match ctBs with
    | [] => .error .noKeyTypeIdentifier
    | b0 :: ctRest =>
      if b0 != 8#8 then .error (.badKeyType b0)
      else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
      else
        let ss := kyberDecaps kpkSec ctRest
        let secrets := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Part ++ ss
        .ok (pqxdhDeriveKeys F secrets)

/-- Pure `ratchet::initialize_bob_session` evaluator parameterized by `acceptEval`. -/
@[expose] def pqxdhBobEvalWith
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-- Pure `initialize_bob_session` evaluator for `Synthetic/Bug09`. -/
@[expose] noncomputable def bug09BobEval :
    IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) →
      Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData :=
  pqxdhBobEvalWith cliSpqrInitB2A (bug09AcceptEval realCrypto.F kyber1024Decaps)

/-- Non-decapsulating, non-panicking `spqr::recv` guard for `Bug09` (discharges `spqr::recv`
without `SampleNttExcuseCtx` and vacates `spqr_recv_panic`). -/
@[expose] def bug09SpqrRecvTerminates (stBs msgBs : List (BitVec 8)) : Prop :=
  spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K stBs ∧
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
    false

/-- `CliProtocolModelOps` for `Bug09`: disables `SampleNTT` excuses, keeps `verify_mac` enabled,
uses `bug09SpqrRecvTerminates`, and substitutes `bug09BobPreDecapsOk` / `bug09BobEval`. -/
@[expose] noncomputable def bug09ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    spqrRecvTerminates := bug09SpqrRecvTerminates
    bobPreDecapsOk := bug09BobPreDecapsOk
    bobEval := bug09BobEval }

/-- `CliStoresSpqrOps` for `Bug09` (identical to clean `cliStoresSpqrOps`). -/
@[expose] noncomputable def bug09StoresSpqrOps : CliStoresSpqrOps :=
  cliStoresSpqrOps

/-- Closed HRM stack bound for `Bug09`. -/
@[expose] noncomputable def bug09HrmStack : Nat :=
  hrmStackMax bug09ProtocolOps bug09StoresSpqrOps

/-- `CliHrmModelOps` for `Bug09`. -/
@[expose] noncomputable def bug09Hops : CliHrmModelOps :=
  defaultHrmModelOps bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack

/-! ## 2. 4-Block `Kyber1024DecapsTerminates` Certificate for All-Zero `bug09KpkSec` -/

/-- Concrete 3168-byte all-zero Kyber-1024 secret key (`ρ = 0^32`). -/
@[expose] def bug09KpkSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

/-- Concrete 1568-byte all-zero Kyber-1024 public key / ciphertext. -/
@[expose] def bug09KpkPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

private def check4BlocksTerm (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 4 s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

private theorem bug09_mat_4blk_ok :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        check4BlocksTerm (List.replicate 32 0#8 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) =
      true := by
  rfl_kernel

private theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < CryptoGames.MLKEM.mlkemQ then [d1] else []) ++
            (if d2 < CryptoGames.MLKEM.mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by
        simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem check4BlocksTerm_sound {seed34 : List (BitVec 8)}
    (h : check4BlocksTerm seed34 = true) :
    Shake128SeedTerminates seed34 := by
  unfold check4BlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 4 (keccakAbsorbFast 21 0x1f#8 seed34) =
      shake128FirstBlocks seed34 (1 + 3) := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 4]
  rw [hsq] at h
  exact ⟨1, h⟩

/-- Certifies `Kyber1024DecapsTerminates bug09KpkSec.toList` in 4 SHAKE-128 blocks per entry. -/
theorem bug09KpkSec_terminates : Kyber1024DecapsTerminates bug09KpkSec.toList := by
  have hrho : (bug09KpkSec.toList.drop 3072).take 32 = List.replicate 32 0#8 := by
    simp [bug09KpkSec]
  unfold Kyber1024DecapsTerminates Shake128MatrixTerminates
  rw [hrho]
  intro i j hi hj
  have hrow := List.all_eq_true.mp bug09_mat_4blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  have htake : (List.replicate 32 0#8).take 32 = List.replicate 32 0#8 := by decide
  rw [htake]
  exact check4BlocksTerm_sound hent

/-! ## 3. `spqrStateNoEkSentCt1` on Fresh `.b2a` `NoHeaderReceived` SPQR State -/

private def initPd0 : PolynomialDecoder :=
  { ptsNeeded := 48#32, polys := 16#32, pts := List.replicate 16 [], isComplete := false }

private def initPbB (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.noHeaderReceived {
      uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } }
      receivingHdr := some initPd0 }) }
    versionNegotiation := some {
      authKey := ak, direction := 1#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) : bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : Bytes} (h : bs.length = 32) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField, isEmpty_false_32 h,
    Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_app :
    ∀ (xs ys : Bytes),
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact xs.length (xs ++ ys) = .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, takeExact_app xs ys,
      Bind.bind, Except.bind]

private theorem mergeBytes_32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes .lengthDelimited
      (0x20#8 :: (bs ++ after)) = .ok (bs, after) := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hvar : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (0x20#8 :: (bs ++ after)) =
      .ok (0x20#64, bs ++ after) := rfl
  rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_app bs after

private theorem decodeVarint_lt128 (b : BitVec 8) (rest : Bytes) (hb : b < 0x80#8) :
    CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (b :: rest) =
      .ok (b.zeroExtend 64, rest) := by
  have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) = b.zeroExtend 64 := by
    revert b hb; decide
  change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), rest) else _) = _
  simp only [hb, ↓reduceIte, hacc]

private theorem toNat_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  revert b; decide

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → CryptoVerification.LibsignalSpqrV1.Proto.WireType → Bytes → Nat →
      Except CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop mf b.toNat m sub d' = .ok m') :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage mf .lengthDelimited m
      (b :: (sub ++ after)) d = .ok (m', after) := by
  subst hd
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hwt : (CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited !=
      CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited) = false := rfl
  simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [decodeVarint_lt128 b (sub ++ after) hb]; dsimp only
  rw [(toNat_zext64_8 b).trans hlen.symm, takeExact_app sub after]; dsimp only
  rw [hlen, hloop]

private theorem decode_encode_pd0 :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop PolynomialDecoder.mergeField
      36 default (PolynomialDecoder.encodeRaw initPd0) 97 = .ok initPd0 := rfl

private theorem decodeState_initB (pqr0 : BitVec 256) :
    let auth0 := Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) =
      .ok (initPbB (keyToBytes32 pqr0) auth0.rootKey auth0.macKey) := by
  intro auth0
  have hak : (keyToBytes32 pqr0).length = 32 := by simp [keyToBytes32]
  have hkdf64 (ikm info : Bytes) :
      (CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked realCrypto.F
        (List.replicate 32 0) ikm info 64).length = 64 := by
    unfold CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked CryptoGames.HKDF.hkdfExpand
    rw [show (64 + 31) / 32 = 2 by decide, List.length_take,
      LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfBlocks_flatten_length]
    decide
  have hrk : auth0.rootKey.length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update]
    rw [List.length_take, hkdf64]; decide
  have hmk : auth0.macKey.length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update]
    rw [List.length_drop, hkdf64]
  have hInitB : (pqxdhSpqrSession realPEParams).init .b2a pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbB (keyToBytes32 pqr0) auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .b2a pqr0
    have hspqr : (pqxdhSpqrSession realPEParams).init .b2a pqr0 =
        spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0 := rfl
    rw [hspqr, heq]
    have hdir : CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection .b2a = .b2a := rfl
    have hinit : CryptoVerification.LibsignalSpqrV1.initialState
        (spqrDeps realCrypto.F realPqxdhPrims.K)
        (CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams false .b2a pqr0) =
        .ok ((spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
          (initPbB (keyToBytes32 pqr0) auth0.rootKey auth0.macKey)) := by
      unfold CryptoVerification.LibsignalSpqrV1.initialState
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
        initInner CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
      rw [hdir]; rfl
    rw [hinit] at hok; injection hok with hst; exact hst.symm
  rw [hInitB]
  set ak := keyToBytes32 pqr0
  set rk := auth0.rootKey
  set mk := auth0.macKey
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  have hAuthEnc : ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = authRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited =
        [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encodeBytesField_32 hrk, encodeBytesField_32 hmk,
      hk1, hk2, authRaw]
  have hAuthLen : authRaw.length = 68 := by simp [authRaw, hrk, hmk]
  have hAuthLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      ProtoAuthenticator.mergeField 68 default authRaw 96 =
      .ok { rootKey := rk, macKey := mk } := by
    dsimp only [authRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hrk]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes_32 hmk]
    rfl
  let vn : VersionNegotiationPB :=
    { authKey := ak, direction := 1#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])
  have hVnEnc : VersionNegotiationPB.encodeRaw vn = vnRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 1#32 =
        [0x10#8, 0x01#8] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail, vn, vnRaw]
  have hVnLen : vnRaw.length = 40 := by simp [vnRaw, hak]
  have hVnLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      VersionNegotiationPB.mergeField 40 default vnRaw 99 = .ok vn := by
    dsimp only [vnRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited),
          0x20#8 :: (ak ++ [0x10#8, 0x01#8, 0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hak]
    rfl
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.NoHeaderReceived.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.NoHeaderReceived.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hAuthEnc, hAuthLen, ucRaw, authRaw]
    rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, authRaw, hrk, hmk]
  have hUcLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Unchunked.NoHeaderReceived.mergeField 72 default ucRaw 97 =
      .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.NoHeaderReceived.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.NoHeaderReceived.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]
    rfl
  let pdRaw := PolynomialDecoder.encodeRaw initPd0
  have hPdLen : pdRaw.length = 36 := rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))
  have hChkEnc : V1State.Chunked.NoHeaderReceived.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
        receivingHdr := some initPd0 } = chkRaw := by
    simp [V1State.Chunked.NoHeaderReceived.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hUcEnc, hUcLen, hPdLen, chkRaw, pdRaw]
    rfl
  have hChkLen : chkRaw.length = 112 := by simp [chkRaw, hUcLen, hPdLen]
  have hChkLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Chunked.NoHeaderReceived.mergeField 112 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 } := by
    dsimp only [chkRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))) =
        .ok ((1#32, .lengthDelimited),
          0x48#8 :: (ucRaw ++ (0x12#8 :: 0x24#8 :: (pdRaw ++ [])))) := rfl
    have hdef_uc : (default : V1State.Chunked.NoHeaderReceived).uc = none := rfl
    have hdef_hdr : (default : V1State.Chunked.NoHeaderReceived).receivingHdr = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.NoHeaderReceived.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [hdef_uc, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.NoHeaderReceived.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } 0x48#8 ucRaw
      (0x12#8 :: 0x24#8 :: (pdRaw ++ [])) 98 97 rfl (by decide) hUcLen hUcLoop]
    dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x24#8 :: (pdRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x24#8 :: (pdRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.NoHeaderReceived.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [hdef_hdr, show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 PolynomialDecoder.mergeField default initPd0
      0x24#8 pdRaw [] 98 97 rfl (by decide) hPdLen decode_encode_pd0]
    rfl
  let v1Raw := 0x32#8 :: 0x70#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 }) } = v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hChkEnc, hChkLen, v1Raw]
    rfl
  have hV1Len : v1Raw.length = 114 := by simp [v1Raw, hChkLen]
  have hV1Loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.mergeField 114 default v1Raw 99 =
      .ok { innerState := some (.noHeaderReceived
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
            receivingHdr := some initPd0 }) } := by
    dsimp only [v1Raw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x32#8 :: 0x70#8 :: (chkRaw ++ [])) =
        .ok ((6#32, .lengthDelimited), 0x70#8 :: (chkRaw ++ [])) := rfl
    have hdef : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    simp only [hdef, show ((6#32 : BitVec 32) ≥ 1#32 && (6#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (6#32 == (1#32 : BitVec 32)) = false from rfl,
      show (6#32 == (2#32 : BitVec 32)) = false from rfl,
      show (6#32 == (3#32 : BitVec 32)) = false from rfl,
      show (6#32 == (4#32 : BitVec 32)) = false from rfl,
      show (6#32 == (5#32 : BitVec 32)) = false from rfl,
      show (6#32 == (6#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.NoHeaderReceived.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
        receivingHdr := some initPd0 } 0x70#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]
    rfl
  let topRaw := 0x0a#8 :: 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (initPbB ak rk mk) = topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbB,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      PqRatchetState.Inner.encode, CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hV1Enc, hV1Len, topRaw, vnRaw]
    rfl
  have hTopLen : topRaw.length = 158 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [decodeState, spqrDeps, CryptoVerification.LibsignalSpqrV1.Proto.decodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  dsimp only [Bool.false_eq_true, ↓reduceIte, topRaw]
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x0a#8 :: 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited), 0x28#8 :: (vnRaw ++ (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])))) := rfl
  have hdef_vn : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdef_in : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
  simp only [hdef_vn, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default vn
    0x28#8 vnRaw (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x1a#8 :: 0x72#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x72#8 :: (v1Raw ++ [])) := rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdef_in, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.noHeaderReceived
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } },
          receivingHdr := some initPd0 }) }
    0x72#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]
  rfl

/-- Fresh `.b2a` `spqrV1Init` states decode to `.noHeaderReceived`, so `spqrStateNoEkSentCt1` holds. -/
theorem spqrStateNoEkSentCt1_initB (pqr0 : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) := by
  intro statePb pb st0 hdec hinner hfrom s hs
  rw [decodeState_initB pqr0] at hdec
  injection hdec with hstPb
  subst hstPb
  dsimp only [initPbB] at hinner
  injection hinner with hpb
  subst hpb
  subst hs
  unfold States.from_pb at hfrom
  dsimp only [States.from_pb] at hfrom
  cases hfrom

/-! ## 4. Concrete Responder `bug09StB0`, Forged Zero-Base-Key Message `bug09Msg`, & Refutation -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList
  let kB := bytesToKey32 b.toList
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (keyToBytes32_bytesToKey32 v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      dsimp only [kA]
      rw [keyToBytes32_bytesToKey32 (List.Vector.toList_length (clampScalar a))]
      exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private theorem x25519Ref_zero (s : List.Vector (BitVec 8) 32) :
    x25519Ref s (List.Vector.replicate 32 0#8) = List.Vector.replicate 32 0#8 := by
  have hdec0 : decodeU255 (List.replicate 32 0#8) = 0 := by decide
  have hnat0 : VerifiedLibraries.Common.natToLeBytes 32 0 = List.replicate 32 0#8 := by decide
  apply List.Vector.eq
  rw [x25519Ref_toList]
  change x25519 s.toList (List.replicate 32 0#8) = List.replicate 32 0#8
  unfold x25519
  rw [hdec0, x25519Ladder_zero, hnat0]

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.kyber1024Decaps
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private def bug09MeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

private def bug09MeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

private def bug09SpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

private def bug09SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

/-- Concrete unreached PQXDH primitive bundle for `Bug09`. -/
@[expose] noncomputable def bug09X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

/-- Concrete 1-byte forged plaintext `[0x42#8]`. -/
@[expose] def bug09Plaintext : List (BitVec 8) := [0x42#8]

/-- Concrete 32-byte receiver ratchet coins (`0#256`). -/
@[expose] def bug09Rc : BitVec 256 := 0#256

/-- Concrete session-free responder `PqParty` for `Bug09` (with signed pre-key `1` and
last-resort Kyber pre-key `1`). -/
def bug09StB0 : PqParty :=
  { party := .B
    me := bug09MeB
    peerId := none
    session := none
    signed := [(1#32, { priv := bug09SpkPriv, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 })]
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [(1#32, { pub := bug09KpkPub, sec := bug09KpkSec,
                                 sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }, [])] }

theorem bug09_stB0_no_session : bug09StB0.session = none := by rfl

private theorem signedPreKeyRecord_encode_len_le (id : BitVec 32) (pub priv sig : List (BitVec 8))
    (ts : BitVec 64) (hpub : pub.length ≤ 2000) (hpriv : priv.length ≤ 4000)
    (hsig : sig.length ≤ 100) :
    (CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
      ⟨id, pub, priv, sig, ts⟩).length ≤ 10000 := by
  have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
    CryptoVerification.E2E.encodeVarint_length_le v
  have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
      (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := by
    unfold CryptoVerification.LibsignalProtoCodec.encodeKey
    exact hvl _
  have hbf (t : Nat) (bs : List (BitVec 8)) :
      (CryptoVerification.RecordCodecs.encodeProto3BytesField t bs).length ≤ bs.length + 20 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
    split
    · simp
    · unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
      have hk := hkey t .lengthDelimited
      have hv := hvl (BitVec.ofNat 64 bs.length)
      simp only [List.length_append]; omega
  have hu32 (t : Nat) (v : BitVec 32) :
      (CryptoVerification.RecordCodecs.encodeProto3Uint32Field t v).length ≤ 20 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field
    split
    · simp
    · unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
      have hk := hkey t .varint
      have hv := hvl (v.zeroExtend 64)
      simp only [List.length_append]; omega
  have hf64 (t : Nat) (v : BitVec 64) :
      (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field t v).length ≤ 18 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3Fixed64Field
    split
    · simp
    · unfold CryptoVerification.RecordCodecs.le64Bytes
      have hk := hkey t .sixtyFourBit
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  unfold CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
  simp only [List.length_append]
  have h1 := hu32 1 id
  have h2 := hbf 2 pub
  have h3 := hbf 3 priv
  have h4 := hbf 4 sig
  have h5 := hf64 5 ts
  omega

/-- `bug09StB0` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug09_stB0_in_domain : PqxdhPartyInSpecDomain realPEParams bug09StB0 := by
  refine ⟨(fun _ _ h => by dsimp only [bug09StB0] at h; cases h), ?_,
    by decide, by decide, by decide, by decide⟩
  intro f hf
  simp only [encodeDir, bug09StB0, List.cons_append, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · have hvB : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .B) :=
      validCliAddress_of_pair validAddressPair_partyAddress .B
    have haddr_len : (CryptoVerification.SignalSession.textBytes (partyAddress .B).text).length ≤ 40 := by
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress hvB]
      have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hvB).2
      simp only [bytesOfString, List.length_map, String.length_toList]; omega
    dsimp only; exact ⟨by omega, fun _ => by omega⟩
  · have hlen : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf realPEParams.C bug09MeB.idPriv).publicKey.bytes,
         bug09MeB.idPriv.toList⟩).length ≤ 1000 := by
      have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
        CryptoVerification.E2E.encodeVarint_length_le v
      have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
          (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := by
        unfold CryptoVerification.LibsignalProtoCodec.encodeKey
        exact hvl _
      have hbf (t : Nat) (bs : List (BitVec 8)) :
          (CryptoVerification.RecordCodecs.encodeProto3BytesField t bs).length ≤ bs.length + 20 := by
        unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
        split
        · simp
        · unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
          have hk := hkey t .lengthDelimited
          have hv := hvl (BitVec.ofNat 64 bs.length)
          simp only [List.length_append]; omega
      unfold CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      simp only [List.length_append]
      have hd1 : (djbKey (keyPairOf realPEParams.C bug09MeB.idPriv).publicKey.bytes).length = 33 := by
        simp [djbKey]
      have hd2 : bug09MeB.idPriv.toList.length = 32 := List.Vector.toList_length _
      have h1 := hbf 1 (djbKey (keyPairOf realPEParams.C bug09MeB.idPriv).publicKey.bytes)
      have h2 := hbf 2 bug09MeB.idPriv.toList
      omega
    dsimp only; exact ⟨by omega, fun _ => by omega⟩
  · refine ⟨by decide, fun _ => by decide⟩
  · have hlen := signedPreKeyRecord_encode_len_le 1#32
      (djbKey (keyPairOf realPEParams.C bug09SpkPriv).publicKey.bytes)
      bug09SpkPriv.toList (List.Vector.replicate 64 0#8).toList 0#64
      (by simp [djbKey]) (by simp) (by simp)
    dsimp only [signedRecordBytes]; exact ⟨by omega, fun _ => by omega⟩
  · have hlen := signedPreKeyRecord_encode_len_le 1#32
      (kyberKey bug09KpkPub) (0x08#8 :: bug09KpkSec.toList)
      (List.Vector.replicate 64 0#8).toList 0#64
      (by simp [kyberKey]) (by simp) (by simp)
    dsimp only [kyberRecordBytes]; exact ⟨by omega, fun _ => by omega⟩
  · refine ⟨by decide, fun _ => by decide⟩

private noncomputable def bug09IdA : KeyPair := keyPairOf realCrypto bug09MeA.idPriv
private noncomputable def bug09IdB : KeyPair := keyPairOf realCrypto bug09MeB.idPriv
private noncomputable def bug09SpkB : KeyPair := keyPairOf realCrypto bug09SpkPriv

private noncomputable def bug09Secrets : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++
    (x25519Ref bug09SpkB.privateKey.bytes bug09IdA.publicKey.bytes).toList ++
    (x25519Ref bug09IdB.privateKey.bytes (List.Vector.replicate 32 0#8)).toList ++
    (x25519Ref bug09SpkB.privateKey.bytes (List.Vector.replicate 32 0#8)).toList ++
    [] ++
    kyber1024Decaps bug09KpkSec.toList bug09KpkPub.toList

private noncomputable def bug09Derived : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F bug09Secrets

private noncomputable def bug09Rk0 : BitVec 256 := bytesToKey32 bug09Derived.1
private noncomputable def bug09Ck0 : BitVec 256 := bug09Derived.2.1.key
private noncomputable def bug09Pqr0 : BitVec 256 := bytesToKey32 bug09Derived.2.2

private theorem bug09SpqrWit :
    ∃ stA1 salt pqMsg stB1,
      (pqxdhSpqrSession realPEParams).send
        ((pqxdhSpqrSession realPEParams).init .a2b bug09Pqr0) bug09SendSeed.toList =
        some (stA1, salt, pqMsg) ∧
      pqMsg.length = 37 ∧
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) pqMsg = .ok (stB1, salt) :=
  spqrPq_firstMessage_send_recv realPEParams bug09Pqr0 bug09SendSeed

private noncomputable def bug09Salt1 : Option (List.Vector (BitVec 8) 32) :=
  bug09SpqrWit.choose_spec.choose

private noncomputable def bug09PqMsg1 : Bytes :=
  bug09SpqrWit.choose_spec.choose_spec.choose

private noncomputable def bug09StB1 : Bytes :=
  bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose

private theorem bug09_spqr_spec :
    bug09PqMsg1.length = 37 ∧
    (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) bug09PqMsg1 =
      .ok (bug09StB1, bug09Salt1) :=
  ⟨bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
   bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩

private noncomputable def bug09EphA : KeyPair :=
  KeyPair.generate realCrypto 0#256

private noncomputable def bug09PA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F bug09Rk0
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
      (realCrypto.pubKey (clampScalar bug09SpkPriv))).toList

private noncomputable def bug09Mk :=
  ((⟨bug09PA.2, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F bug09Salt1

private noncomputable def bug09Ctext : Bytes :=
  aesCbcEncrypt realCrypto.E bug09Mk.cipherKey bug09Mk.iv bug09Plaintext

private noncomputable def bug09InnerSm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug09Mk.macKey
    (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    bug09EphA.publicKey 0#32 0#32 bug09Ctext
    ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09PqMsg1

/-- Concrete forged pre-key message with `baseKey = 0^32`, matching `bug09StB0`'s SPK/KPK IDs
and carrying an inner `SignalMessage` encrypted under Bug09's zero-base-key derived secrets. -/
noncomputable def bug09Msg : PreKeyMessageFields :=
  { regId := bug09MeA.regId
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := bug09KpkPub
    baseKey := List.Vector.replicate 32 0#8
    idPub := bug09IdA.publicKey.bytes
    inner := bug09InnerSm.serialized }

theorem bug09_msg_inner_lt : bug09Msg.inner.length + 2048 < 2 ^ 32 :=
  signalMessage_new_firstMsg_length_lt realCrypto.F
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    bug09Mk.macKey bug09EphA.publicKey realCrypto.E bug09Mk.cipherKey bug09Mk.iv
    bug09Plaintext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09PqMsg1
    (by decide) (by rw [bug09_spqr_spec.1]; decide)

theorem bug09_msg_len_le : (wirePrekey :: bug09Msg.bytes).length ≤ stdinCapBytes := by
  have hsm_le : bug09InnerSm.serialized.length ≤ 400 := by
    dsimp only [bug09InnerSm, SignalMessage.new]
    rw [List.length_append, computeMac_length]
    dsimp only [CryptoGames.LibsignalSession.serializeContent, protoSignalCodec,
      CryptoVerification.LibsignalProtoCodec.encode]
    have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
      CryptoVerification.E2E.encodeVarint_length_le v
    have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
        (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := by
      unfold CryptoVerification.LibsignalProtoCodec.encodeKey; exact hvl _
    have hbf_o (t : Nat) (o : Option (List (BitVec 8))) :
        (CryptoVerification.LibsignalProtoCodec.encodeBytesField t o).length ≤
          (o.getD []).length + 20 := by
      cases o with
      | none => simp [CryptoVerification.LibsignalProtoCodec.encodeBytesField]
      | some bs =>
        unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
        have hk := hkey t .lengthDelimited
        have hv := hvl (BitVec.ofNat 64 bs.length)
        simp only [List.length_append, Option.getD_some]; omega
    have hct : bug09Ctext.length ≤ 17 :=
      CryptoVerification.E2E.aesCbcEncrypt_length_le realCrypto.E bug09Mk.cipherKey bug09Mk.iv
        bug09Plaintext
    have h6 := CryptoVerification.E2E.encodeBytesField_addrsE_length_le
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    have h4 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 4 (some bug09Ctext)).length ≤ 37 := by
      have h := hbf_o 4 (some bug09Ctext); simp only [Option.getD_some] at h; omega
    have h5 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 5
        (if bug09PqMsg1.isEmpty then none else some bug09PqMsg1)).length ≤ 57 := by
      have h := hbf_o 5 (if bug09PqMsg1.isEmpty then none else some bug09PqMsg1)
      have h5_get : ((if bug09PqMsg1.isEmpty then none else some bug09PqMsg1).getD []).length ≤ 37 := by
        split
        · simp
        · simp [bug09_spqr_spec.1]
      omega
    have hrk_le : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 1
        (some bug09EphA.publicKey.serialize)).length ≤ 53 := by
      have h := hbf_o 1 (some bug09EphA.publicKey.serialize)
      have hrk_get : (bug09EphA.publicKey.serialize).length = 33 := by simp [PublicKey.serialize]
      simp only [Option.getD_some] at h; omega
    have h2 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 2 (some 0#32)).length = 2 := by
      decide
    have h3 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 3 (some 0#32)).length = 2 := by
      decide
    simp only [List.length_cons, List.length_append, h2, h3, CryptoGames.LibsignalSession.macLength]
    have h4' : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 4
        (some (bug09Ctext : List (BitVec 8)))).length ≤ 37 := h4
    omega
  have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
    CryptoVerification.E2E.encodeVarint_length_le v
  have hbytes_le : bug09Msg.bytes.length ≤ 3000 := by
    unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    dsimp only [bug09Msg]
    have hbf (t : Nat) (bs : List (BitVec 8)) (ht : t < 16) (hbs : bs.length < 2 ^ 64) :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some bs)).length ≤ bs.length + 12 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append,
        LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint hbs]
      have := hvl (BitVec.ofNat 64 bs.length)
      omega
    have hu (t : Nat) (v : BitVec 32) (ht : t < 16) :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field t (some v)).length ≤ 12 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append,
        LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := hvl (BitVec.ofNat 64 v.toNat)
      omega
    simp only [List.length_cons, List.length_append]
    have h1 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 none).length = 0 := rfl
    have hd2 : (djbKey (List.Vector.replicate 32 0#8)).length = 33 := by simp [djbKey]
    have hd3 : (djbKey bug09IdA.publicKey.bytes).length = 33 := by simp [djbKey]
    have hk8 : (kyberKey bug09KpkPub).length = 1569 := by simp [kyberKey]
    have h2 := hbf 2 (djbKey (List.Vector.replicate 32 0#8)) (by decide) (by omega)
    have h3 := hbf 3 (djbKey bug09IdA.publicKey.bytes) (by decide) (by omega)
    have h4 := hbf 4 bug09InnerSm.serialized (by decide) (by omega)
    have h5 := hu 5 bug09MeA.regId (by decide)
    have h6 := hu 6 1#32 (by decide)
    have h7 := hu 7 1#32 (by decide)
    have h8 := hbf 8 (kyberKey bug09KpkPub) (by decide) (by omega)
    omega
  simp only [List.length_cons, stdinCapBytes]
  omega

/-- Concrete `recv` inputs for `Bug09` (`bug09StB0` receiving `wirePrekey :: bug09Msg.bytes`). -/
@[expose] noncomputable def bug09RecvInp : Inputs :=
  pqRecvInputs realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc

theorem bug09RecvInp_argv :
    bug09RecvInp.argv = (Cmd.recv (partyAddress .A)).argv := by
  rfl

private theorem bug09_tryFrom_inner :
    SignalMessage.tryFrom protoSignalCodec bug09Msg.inner = .ok bug09InnerSm := by
  have hrt := CryptoVerification.LibsignalSession.signalRoundTripShort_proto
    ⟨currentVersion, bug09EphA.publicKey, 0#32, 0#32, bug09PqMsg1,
      serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B⟩
    bug09Ctext
    (signalWireShort_firstMsg CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
      bug09EphA.publicKey realCrypto.E bug09Mk.cipherKey bug09Mk.iv bug09Plaintext bug09PqMsg1
      (by decide) (by rw [bug09_spqr_spec.1]; decide))
  exact tryFrom_new realCrypto.F currentVersion bug09Mk.macKey
    (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    bug09EphA.publicKey 0#32 0#32 bug09Ctext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩
    bug09PqMsg1 hrt

private theorem bug09_dh1_ne_zero :
    (x25519Ref bug09SpkB.privateKey.bytes bug09IdA.publicKey.bytes).toList ≠
      List.replicate 32 0#8 := by
  intro heq
  have h1 := realCrypto_x25519_ne_zero bug09SpkPriv bug09MeA.idPriv
  apply h1
  apply List.Vector.eq
  have hclA : clampScalar bug09MeA.idPriv = bug09MeA.idPriv := by decide
  have hclS : clampScalar bug09SpkPriv = bug09SpkPriv := by decide
  change (x25519Ref (clampScalar bug09SpkPriv)
    (realPEParams.C.pubKey (clampScalar bug09MeA.idPriv))).toList = List.replicate 32 0#8
  rw [hclS, hclA]
  exact heq

/-- Clean `pqRecvPrekeyModel` rejects `bug09Msg` (`some none`, i.e., `exit 1`) because
`x25519Ref idB.sk 0^32 = 0^32`. -/
theorem bug09_clean_model_none :
    pqRecvPrekeyModel bug09X realPEParams bug09StB0 bug09Msg bug09Rc = some none := by
  unfold pqRecvPrekeyModel
  rw [bug09_tryFrom_inner]
  dsimp only [bug09StB0, CryptoVerification.SignalSession.PqParty.trusts, preKeysNamedBy,
    List.lookup]
  rw [show bug09Msg.spkId = 1#32 from rfl, show bug09Msg.opkId = none from rfl,
    show bug09Msg.kpkId = 1#32 from rfl]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map]
  unfold CryptoVerification.E2E.recvPrekeyState
  rw [bug09_tryFrom_inner]
  rw [show bug09Msg.spkId = 1#32 from rfl, show bug09Msg.kpkId = 1#32 from rfl]
  simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hacc_none :
      SignalPqxdh.Model.acceptKeys (modelPrims bug09X realPEParams)
        (acceptInput realPEParams bug09MeB
          { spkId := 1#32, spkPriv := bug09SpkPriv, kpkId := 1#32,
            kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none }
          bug09Msg) = none := by
    unfold SignalPqxdh.Model.acceptKeys acceptInput
    have hdh2 : (modelPrims bug09X realPEParams).x25519
        (vecU8 (keyPairOf realPEParams.C bug09MeB.idPriv).privateKey.bytes)
        (vecU8 (List.Vector.replicate 32 0#8)) = List.replicate 32 0 := by
      change vecU8 (x25519Ref
        (clampScalar (u8Vec 32 (vecU8 (keyPairOf realPEParams.C bug09MeB.idPriv).privateKey.bytes)))
        (u8Vec 32 (vecU8 (List.Vector.replicate 32 0#8)))) = List.replicate 32 0
      have hzero_vec : u8Vec 32 (vecU8 (List.Vector.replicate 32 0#8)) =
          List.Vector.replicate 32 0#8 := by
        apply List.Vector.eq
        unfold u8Vec vecU8 CryptoVerification.E2E.fitVec
        decide
      rw [hzero_vec, x25519Ref_zero]
      decide
    dsimp only [bug09Msg]
    have hlen32 (v : List.Vector (BitVec 8) 32) : (vecU8 v).length = 32 := by simp [vecU8, toU8]
    by_cases hcan : (modelPrims bug09X realPEParams).isCanonical
        (vecU8 (List.Vector.replicate 32 0#8)) = true
    · simp only [hcan, hdh2, hlen32, guard, Alternative.failure, bind, pure, Option.bind,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      split_ifs <;> rfl
    · simp only [hcan, hlen32, guard, Alternative.failure, bind, pure, Option.bind,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [hacc_none]

private theorem bug09_tryDecrypt_ok :
    let st0 : SessionState Bytes :=
      initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩ bug09SpkB bug09Rk0 bug09Ck0 bug09Pqr0
    ∃ s', SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .B) bug09InnerSm .preKey bug09Rc st0 =
      (.ok bug09Plaintext, s') := by
  intro st0
  have hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      realCrypto.X (clampScalar a) (realCrypto.pubKey (clampScalar b)) ≠
        List.Vector.replicate 32 0#8 := realCrypto_x25519_ne_zero
  have hXcomm : ∀ a b : List.Vector (BitVec 8) 32,
      realCrypto.X (clampScalar a) (realCrypto.pubKey (clampScalar b)) =
      realCrypto.X (clampScalar b) (realCrypto.pubKey (clampScalar a)) := fun a b => by
    change x25519Ref (clampScalar a) (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar b)) =
      x25519Ref (clampScalar b) (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar a))
    exact x25519Ref_comm (clampScalar a) (clampScalar b)
  have hrc1 : rootCreateChain realCrypto bug09Rk0 bug09InnerSm.senderRatchetKey
      bug09SpkB.privateKey = .ok (bug09PA.1, ⟨bug09PA.2, 0#32⟩) := by
    change rootCreateChain realCrypto bug09Rk0
      ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))⟩
      ⟨clampScalar bug09SpkPriv⟩ = .ok (bug09PA.1, ⟨bug09PA.2, 0#32⟩)
    rw [rootCreateChain_honest realCrypto hXnz bug09Rk0 bug09SpkPriv
        (CryptoGames.Ratchet.keyToBytesVec32 0#256),
      hXcomm bug09SpkPriv (CryptoGames.Ratchet.keyToBytesVec32 0#256)]
    rfl
  have hrc2 : rootCreateChain realCrypto bug09PA.1 bug09InnerSm.senderRatchetKey
      (KeyPair.generate realCrypto bug09Rc).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F bug09PA.1
             (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc))
               (realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256)))).toList
           (p.1, ⟨p.2, 0#32⟩)) := by
    change rootCreateChain realCrypto bug09PA.1
      ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))⟩
      ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc)⟩ = _
    exact rootCreateChain_honest realCrypto hXnz bug09PA.1
      (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc)
      (CryptoGames.Ratchet.keyToBytesVec32 0#256)
  have hmac : bug09InnerSm.verifyMacWithAddresses realCrypto.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09Mk.macKey = true :=
    verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug09Mk.macKey
      (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
      (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
      bug09EphA.publicKey 0#32 0#32 bug09Ctext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩
      bug09PqMsg1 (addrsOk_refl _)
  have hcbc : aesCbcDecrypt realCrypto.D bug09Mk.cipherKey bug09Mk.iv bug09InnerSm.ciphertext =
      some bug09Plaintext :=
    aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc bug09Mk.cipherKey bug09Mk.iv bug09Plaintext
  have hSpqrRecv := bug09_spqr_spec.2
  have hSpqrRecvPan := spqrPq_recvPanics_false_of_recv_ok realPEParams
    ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) bug09PqMsg1 hSpqrRecv
  have hver : ¬ (st0.version.toNat ≠ bug09InnerSm.messageVersion.toNat) := fun h => h rfl
  have hcnt : ¬ (bug09InnerSm.counter < (0#32 : BitVec 32)) := by
    change ¬ ((0#32 : BitVec 32) < 0#32); decide
  have hsub0 : (bug09InnerSm.counter - 0#32).toNat = 0 := by
    change ((0#32 : BitVec 32) - 0#32).toNat = 0; decide
  have hdrop : (1 - 5 : Nat) = 0 := rfl
  have hnext : (⟨bug09PA.2, 0#32⟩ : ChainKey).nextChainKey realCrypto.F =
      .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F bug09PA.2
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := rfl
  refine ⟨?_, ?_⟩
  swap
  unfold SessionState.tryDecryptFromRecord
  simp only [hver, ↓reduceIte]
  dsimp only [st0, initializeRecipientSession, SessionState.tryDecryptWithState,
    TripleRatchet.fromSessionState, SessionState.takeRatchetState, SessionState.takePqRatchetState,
    TripleRatchet.decrypt, TripleRatchet.onRatchet, zoom,
    RatchetState.ensureReceiverChain, RatchetState.findReceiverChainKey,
    RatchetState.findReceiverChainIndex, List.findIdx?, List.findIdx?.go,
    RatchetState.dhRatchetStep, RatchetState.takeRootKey,
    RatchetState.evictReceiverChains, maxReceiverChains,
    RatchetState.consumeMessageKey, RatchetState.advanceChain,
    RatchetState.setReceiverChainKey,
    SessionState.new, SessionState.setSenderChain,
    CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM,
    ExceptT.lift, Functor.map, StateT.map,
    bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get,
    StateT.get, set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, CryptoGames.LibsignalSession.liftE]
  rw [hrc1]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hrc2]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.nil_append, List.length_singleton]
  simp only [hdrop, List.drop_zero, hcnt, hsub0, maxForwardJumps, Nat.not_lt_zero,
    RatchetState.advanceChain, ↓reduceIte]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hnext]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
  simp only [beq_self_eq_true, ↓reduceIte]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.getElem?_cons_zero, List.set]
  rw [show bug09InnerSm.pqRatchet = bug09PqMsg1 from rfl]
  simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrRecv]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set]
  dsimp only [bug09Mk] at hmac hcbc
  rw [hmac]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hcbc]
  rfl

private theorem evalTryDecryptWithState_bug09_eq
    (sd : ProtoSessionData) (sm : SignalMessage) (mt : MessageType)
    (rn : List (BitVec 8)) (rd : BitVec 32) (ln : List (BitVec 8)) (ld : BitVec 32)
    (rc : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K bug09ProtocolOps sd sm mt rn rd ln ld rc =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K cliProtocolOps sd sm mt rn rd ln ld rc := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
  rfl

private theorem evalDhRatchetStep_bug09_eq
    (rs : RatchetState) (pk : PublicKey) (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep bug09ProtocolOps rs pk tape =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep cliProtocolOps rs pk tape := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
  rfl

private noncomputable def bug09PeerAddr :=
  addrOfParty (partyAddress .A) (partyAddress .B) bug09StB0.party.other

private noncomputable def bug09MyAddr :=
  addrOfParty (partyAddress .A) (partyAddress .B) bug09StB0.party

private noncomputable def bug09RName : List (BitVec 8) := bytesOfString bug09PeerAddr.name
private noncomputable def bug09RDev : BitVec 8 := BitVec.ofNat 8 bug09PeerAddr.device
private noncomputable def bug09LName : List (BitVec 8) := bytesOfString bug09MyAddr.name
private noncomputable def bug09LDev : BitVec 8 := BitVec.ofNat 8 bug09MyAddr.device

private noncomputable def bug09Entries : Arm64.FsPath → Option Arm64.FsEntry :=
  (initFsState (cliProcessInputs
    (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc))).entries

private noncomputable def bug09Dk : SignalPqxdh.DRKey :=
  ⟨toU8 bug09Derived.1, toU8 (keyToBytes32 bug09Ck0), toU8 bug09Derived.2.2⟩

private noncomputable def bug09St0 : SessionState Bytes :=
  initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩ bug09SpkB bug09Rk0 bug09Ck0 bug09Pqr0

private noncomputable def bug09X0 : RecordExtras :=
  responderRecordExtras bug09MeB bug09Msg

private noncomputable def bug09G0 : GhostState Bytes :=
  ⟨.B, bug09St0, 1, [1]⟩

private noncomputable def bug09BobSd : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf bug09X0 bug09G0)

private theorem publicKey_eta (pk : PublicKey) : PublicKey.mk pk.bytes = pk := rfl

private theorem keyPair_mk_eq {pub : PublicKey} {priv : PrivateKey} {kp : KeyPair}
    (hp : pub = kp.publicKey) (hs : priv = kp.privateKey) :
    (⟨pub, priv⟩ : KeyPair) = kp := by
  cases kp; subst hp; subst hs; rfl

private theorem bug09SpkPriv_clamp :
    VerifiedLibraries.Common.clampScalarBytes bug09SpkPriv.toList = bug09SpkPriv.toList := by
  decide

private theorem pqxdhSpqrSession_init_b2a_eq (k : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .b2a k =
      spqrV1Init realCrypto.F realPqxdhPrims.K .b2a k := rfl

private theorem pqxdhSpqrSession_recv_eq :
    (pqxdhSpqrSession realPEParams).recv =
      (spqrV1 realCrypto.F realPqxdhPrims.K).recv := rfl

private theorem spqr_recv_isPanic_false_of_v1_ok {stBs msgBs st' : Bytes}
    {salt : Option (List.Vector (BitVec 8) 32)}
    (hok : (pqxdhSpqrSession realPEParams).recv stBs msgBs = .ok (st', salt)) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
      false := by
  rw [pqxdhSpqrSession_recv_eq, CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hok
  dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel] at hok
  cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs with
  | ok _ => rfl
  | error e => cases e <;> rw [hrv] at hok <;> cases hok

private theorem realPEParams_C_eq : realPEParams.C = realCrypto := rfl

private theorem pqxdhBobEvalWith_ok
    (spqrInit : Bool → List (BitVec 8) → List (BitVec 8))
    (acceptFn : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (selfS : Bool) (rKp : KeyPair)
    (res : List (BitVec 8) × ChainKey × List (BitVec 8))
    (h : acceptFn ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .ok res) :
    pqxdhBobEvalWith spqrInit acceptFn ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfS rKp =
      .ok { protoSessionNew 4#8 ourIk theirIk res.1 theirEk (spqrInit selfS res.2.2) with
            senderChain := some
              { senderRatchetKey := rKp.publicKey.serialize
                senderRatchetKeyPrivate := rKp.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey res.2.1) } } := by
  rcases res with ⟨rk, ck, pqr⟩
  unfold pqxdhBobEvalWith
  rw [h]

private theorem bug09_bob_eq {pm : PreKeySignalMessage}
    (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩)
    (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    ∃ bobSd0, bug09BobEval ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB
      pm.identityKey pm.baseKey bug09KpkPub.toList bug09KpkSec.toList
      (kyberKey bug09KpkPub) none false bug09SpkB = .ok bobSd0 ∧
    { bobSd0 with remoteRegistrationId := pm.registrationId,
                  localRegistrationId := bug09MeB.regId } = bug09BobSd := by
  have hdk_len := pqxdhDeriveKeys_lengths realCrypto.F bug09Secrets
  have hrk32 : bug09Derived.1.length = 32 := hdk_len.1
  have hck_idx : bug09Derived.2.1.index = 0#32 := hdk_len.2.1
  have haccept_ok : bug09AcceptEval realCrypto.F kyber1024Decaps bug09IdB.privateKey bug09SpkB
      ⟨bug09IdA.publicKey⟩ ⟨List.Vector.replicate 32 0#8⟩ bug09KpkSec.toList
      (kyberKey bug09KpkPub) none = .ok bug09Derived := by
    unfold bug09AcceptEval kyberKey
    have hdh1_f : ((x25519Ref bug09SpkB.privateKey.bytes bug09IdA.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false := beq_false_of_ne bug09_dh1_ne_zero
    simp only [hdh1_f, Bool.false_eq_true, ↓reduceIte,
      show ((8#8 : BitVec 8) != 8#8) = false by decide,
      show ((8#8 :: bug09KpkPub.toList).length != 1569) = false by simp]
    unfold bug09Derived bug09Secrets
    congr 1
  have h1 : bug09BobEval ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB
      pm.identityKey pm.baseKey bug09KpkPub.toList bug09KpkSec.toList
      (kyberKey bug09KpkPub) none false bug09SpkB =
      .ok { protoSessionNew 4#8 ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩
              bug09Derived.1 ⟨List.Vector.replicate 32 0#8⟩
              (cliSpqrInitB2A false bug09Derived.2.2) with
            senderChain := some
              { senderRatchetKey := bug09SpkB.publicKey.serialize
                senderRatchetKeyPrivate := bug09SpkB.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey bug09Derived.2.1) } } := by
    unfold bug09BobEval
    rw [hpm_ik, hpm_bk]
    dsimp only [bug09Msg]
    rw [publicKey_eta bug09IdA.publicKey]
    exact pqxdhBobEvalWith_ok cliSpqrInitB2A (bug09AcceptEval realCrypto.F kyber1024Decaps)
      ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB ⟨bug09IdA.publicKey⟩
      ⟨List.Vector.replicate 32 0#8⟩ bug09KpkPub.toList bug09KpkSec.toList
      (kyberKey bug09KpkPub) none false bug09SpkB bug09Derived haccept_ok
  refine ⟨_, h1, ?_⟩
  rw [hpm_reg, cliSpqrInitB2A_false_eq bug09Derived.2.2]
  dsimp only [bug09BobSd, ProtoSessionData.ofSession, pqSessionOf, bug09X0, bug09G0, bug09St0,
    responderRecordExtras, bug09Msg, bug09MeA, bug09MeB]
  unfold protoSessionNew initializeRecipientSession SessionState.new SessionState.setSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey
    currentVersion
  simp only [Option.map_some, Option.getD_some, List.map_nil]
  rw [pqxdhSpqrSession_init_b2a_eq,
    show keyToBytes32 bug09Rk0 = bug09Derived.1 from keyToBytes32_bytesToKey32 hrk32,
    show bug09Derived.2.1 = ⟨bug09Ck0, 0#32⟩ by
      cases hck : bug09Derived.2.1; dsimp only [bug09Ck0]; rw [hck] at hck_idx ⊢; exact congrArg _ hck_idx,
    show bytesToKey32 bug09Derived.2.2 = bug09Pqr0 from rfl,
    show (⟨List.Vector.replicate 32 0#8⟩ : PublicKey).serialize =
      djbKey (List.Vector.replicate 32 0#8) from rfl]
  rfl

private theorem handshakeProcessPrekeyEval_step
    (pops : CliProtocolModelOps) (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (pm : PreKeySignalMessage) (rName lName : List (BitVec 8))
    (spkRec kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
    (ourSpkKp : KeyPair) (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (bobSd0 bobSd : ProtoSessionData)
    (localRegId : BitVec 32)
    (hpeer : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity entries [] rName =
      some none)
    (hpm : pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hver : pm.messageVersion = 4#8)
    (hspk_id : pm.signedPreKeyId = 1#32)
    (hspk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey entries []
      pm.signedPreKeyId = some spkRec)
    (hspk_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
      spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkpk_pm : pm.kyberPayload = some ⟨1#32, ctBs⟩)
    (hkpk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey entries [] [] 1#32 =
      some kpkRec)
    (hkem : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
      kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopk : pm.preKeyId = none)
    (hid : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair entries [] =
      some (ourIk, ourIdSk))
    (hself : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      ourIk lName pm.identityKey rName = false)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec ctBs none false ourSpkKp = .ok bobSd0)
    (hreg : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId entries [] =
      some localRegId)
    (hprev : pops.promotePrev [] none = [])
    (hsd : { bobSd0 with remoteRegistrationId := pm.registrationId,
                         localRegistrationId := localRegId } = bobSd) :
    handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] none =
      some ([], bobSd, some (1#32, 1#32), none) := by
  unfold handshakeProcessPrekeyEval
  rw [hpeer]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hpm]; dsimp only
  rw [hver]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hspk]; dsimp only
  rw [hspk_dec]; dsimp only
  rw [hkpk_pm]; dsimp only
  rw [hkpk]; dsimp only
  rw [hkem]; dsimp only
  rw [hopk]; dsimp only
  rw [hid]; dsimp only
  rw [hself, hbob]; dsimp only
  rw [hreg]; dsimp only
  rw [hprev, hsd, hspk_id]

private theorem bug09_hproc_eq {pm : PreKeySignalMessage}
    (hpm_ver : pm.messageVersion = 4#8)
    (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_opk : pm.preKeyId = bug09Msg.opkId)
    (hpm_spk : pm.signedPreKeyId = bug09Msg.spkId)
    (hpm_kpk : pm.kyberPayload = some ⟨bug09Msg.kpkId, kyberKey bug09Msg.kyberCt⟩)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩)
    (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    handshakeProcessPrekeyEval bug09ProtocolOps bug09Entries pm bug09RName bug09LName
      [] [] [] [] [] [] none = some ([], bug09BobSd, some (1#32, 1#32), none) := by
  have hpair := validAddressPair_partyAddress
  have hdomFor : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hstores := storesEval_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h)
  obtain ⟨bobSd0, hbob_ok, hbob_sd⟩ := bug09_bob_eq hpm_reg hpm_bk hpm_ik
  have hpeer : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
      bug09Entries [] bug09RName = some none := hstores.2.2.2.1
  have hspk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
      bug09Entries [] pm.signedPreKeyId =
      some { id := 1#32, publicKey := djbKey bug09SpkB.publicKey.bytes,
             privateKey := bug09SpkPriv.toList,
             signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 } := by
    have h := hstores.2.2.2.2.1 pm.signedPreKeyId
    rw [hpm_spk, show bug09Msg.spkId = 1#32 from rfl] at h ⊢
    rw [show List.lookup 1#32 bug09StB0.signed =
        some { priv := bug09SpkPriv, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 } from rfl] at h
    dsimp only [Option.map] at h
    rw [realPEParams_C_eq] at h
    exact h
  have hspk_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
      (djbKey bug09SpkB.publicKey.bytes) bug09SpkPriv.toList = Except.ok bug09SpkB := by
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
    have hl : bug09SpkPriv.toList.length = 32 := List.Vector.toList_length _
    simp only [hl, ↓reduceDIte, Except.ok.injEq]
    rw [publicKey_eta]
    apply keyPair_mk_eq
    · rfl
    · apply congrArg PrivateKey.mk
      apply List.Vector.eq
      exact bug09SpkPriv_clamp
  have hkpk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
      bug09Entries [] [] 1#32 =
      some { id := 1#32, publicKey := kyberKey bug09KpkPub,
             privateKey := 0x08#8 :: bug09KpkSec.toList,
             signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 } := by
    have h := hstores.2.2.2.2.2.2 1#32
    rw [show bug09StB0.kyberOneTime = [] from rfl,
      show List.lookup 1#32 bug09StB0.kyberLastResort =
        some ({ pub := bug09KpkPub, sec := bug09KpkSec,
                sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }, []) from rfl] at h
    exact h
  have hkem : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
      (kyberKey bug09KpkPub) (0x08#8 :: bug09KpkSec.toList) =
      some (bug09KpkPub.toList, bug09KpkSec.toList) := by
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt kyberKey
    simp [List.Vector.toList_length]
  have hid : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
      bug09Entries [] = some (⟨bug09IdB.publicKey⟩, bug09IdB.privateKey) := by
    have h := hstores.2.1
    rw [show bug09StB0.me = bug09MeB from rfl, realPEParams_C_eq] at h
    exact h
  have hself : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      ⟨bug09IdB.publicKey⟩ bug09LName pm.identityKey bug09RName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .B
      ⟨bug09IdB.publicKey⟩ pm.identityKey
  have hreg : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId
      bug09Entries [] = some bug09MeB.regId := hstores.2.2.1
  exact handshakeProcessPrekeyEval_step bug09ProtocolOps bug09Entries pm bug09RName bug09LName
    _ _ bug09SpkB bug09KpkPub.toList bug09KpkSec.toList (kyberKey bug09KpkPub)
    ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bobSd0 bug09BobSd bug09MeB.regId
    hpeer rfl hpm_ver hpm_spk hspk hspk_dec hpm_kpk hkpk hkem hpm_opk hid hself hbob_ok hreg rfl hbob_sd

private theorem sessionTargetReady_bug09_of_clean
    (sd : ProtoSessionData) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (hclean : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps sd pm
      rName rDev lName lDev tape)
    (hspqr : ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      spqrStateNoEkSentCt1
        realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        tr.pqrState pm.message.pqRatchet).isPanic = false) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K bug09ProtocolOps sd pm
      rName rDev lName lDev tape := by
  obtain ⟨h1, h2, h3, h4, htd, h6, h7a, h7b, h7c⟩ := hclean
  refine ⟨h1, h2, h3, h4, ?_, h6, h7a, h7b, fun pt sd'' hev =>
    h7c pt sd'' ((evalTryDecryptWithState_bug09_eq ..).symm.trans hev)⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := htd
  refine ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, fun selfS tr htr => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, c11⟩ := t10 selfS tr htr
  exact ⟨c1, c2, c3, fun rs1 ck hdh =>
      c4 rs1 ck ((evalDhRatchetStep_bug09_eq ..).symm.trans hdh),
    c5, c6, c7, c8, c9, Or.inr (hspqr selfS tr htr), c11⟩

private theorem bug09_hready {pm : PreKeySignalMessage}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug09Msg.bytes = some pm)
    (hpm_msg : pm.message = bug09InnerSm) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm
      bug09RName bug09RDev bug09LName bug09LDev (keyToBytes32 bug09Rc) ∧
    (∀ pt sd'',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm.message .preKey
        bug09RName (bug09RDev.zeroExtend 32) bug09LName (bug09LDev.zeroExtend 32)
        (keyToBytes32 bug09Rc) = .ok (pt, sd'') →
      LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sd'') := by
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  have hready_clean := sessionTargetReady_of_bobInit_for hlaws hpair
    (st := bug09StB0)
    (k := { spkId := 1#32, spkPriv := bug09SpkPriv, kpkId := 1#32,
            kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none })
    (m := bug09Msg) (dk := bug09Dk) (rc := bug09Rc) bug09_msg_len_le hparse
  have hbobSd_eq_clean :
      ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras bug09StB0.me bug09Msg)
        ⟨bug09StB0.party,
         initializeRecipientSession (pqxdhSpqrSession realPEParams)
           ⟨(keyPairOf realCrypto bug09StB0.me.idPriv).publicKey⟩ ⟨⟨bug09Msg.idPub⟩⟩
           (keyPairOf realCrypto bug09SpkPriv)
           (bytesToKey32 (ofU8 bug09Dk.rootKey)) (bytesToKey32 (ofU8 bug09Dk.chainKey))
           (bytesToKey32 (ofU8 bug09Dk.pqrKey)),
         1, [1]⟩) = bug09BobSd := by
    have h1 : ofU8 bug09Dk.rootKey = bug09Derived.1 :=
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
    have h2 : bytesToKey32 (ofU8 bug09Dk.chainKey) = bug09Ck0 := by
      rw [show ofU8 bug09Dk.chainKey = keyToBytes32 bug09Ck0 from
        LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _]
      exact LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32 bug09Ck0
    have h3 : ofU8 bug09Dk.pqrKey = bug09Derived.2.2 :=
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
    rw [h1, h2, h3,
      show bug09StB0.me = bug09MeB from rfl,
      show bug09StB0.party = .B from rfl,
      show (⟨bug09Msg.idPub⟩ : PublicKey) = bug09IdA.publicKey from publicKey_eta bug09IdA.publicKey,
      show keyPairOf realCrypto bug09MeB.idPriv = bug09IdB from rfl,
      show keyPairOf realCrypto bug09SpkPriv = bug09SpkB from rfl,
      show bytesToKey32 bug09Derived.1 = bug09Rk0 from rfl,
      show bytesToKey32 bug09Derived.2.2 = bug09Pqr0 from rfl]
    rfl
  dsimp only at hready_clean
  rw [hbobSd_eq_clean] at hready_clean
  refine ⟨sessionTargetReady_bug09_of_clean bug09BobSd pm bug09RName bug09RDev
      bug09LName bug09LDev (keyToBytes32 bug09Rc) hready_clean.1 ?_,
    fun pt sd'' hev =>
      hready_clean.2 pt sd'' ((evalTryDecryptWithState_bug09_eq ..).symm.trans hev)⟩
  intro selfS tr htr
  have hpqr_tr : tr.pqrState = (pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0 :=
    (hlaws.trExtract_ok bug09X0 bug09G0 selfS tr htr).2.1
  rw [hpqr_tr, hpm_msg]
  refine ⟨spqrStateNoEkSentCt1_initB bug09Pqr0, ?_⟩
  rw [show bug09InnerSm.pqRatchet = bug09PqMsg1 from rfl]
  exact spqr_recv_isPanic_false_of_v1_ok bug09_spqr_spec.2

private theorem bug09_hdom_pk {pm : PreKeySignalMessage}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug09Msg.bytes = some pm)
    (hpm_msg : pm.message = bug09InnerSm)
    (hpm_ver : pm.messageVersion = 4#8)
    (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_opk : pm.preKeyId = bug09Msg.opkId)
    (hpm_spk : pm.signedPreKeyId = bug09Msg.spkId)
    (hpm_kpk : pm.kyberPayload = some ⟨bug09Msg.kpkId, kyberKey bug09Msg.kyberCt⟩)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩)
    (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug09ProtocolOps
      bug09StoresSpqrOps bug09Entries pm bug09RName bug09RDev bug09LName bug09LDev
      [] [] [] [] [] [] [] (keyToBytes32 bug09Rc) := by
  have hpair := validAddressPair_partyAddress
  have hdomFor : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hstores := storesEval_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      bug09StoresSpqrOps.sessDec bug09Entries [] bug09RName bug09RDev = some none :=
    evalLoadSession_pqInputsFor hlaws hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
      (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h)
  have hproc_eq := bug09_hproc_eq hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  have hready := bug09_hready hparse hpm_msg
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    have h36 : (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length = 36 := by
      simp [bytesOfString,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.isAciUuid_length
          (validCliAddress_of_pair hpair Q).1]
    omega
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug09StB0)
    (cmd := .recv bug09PeerAddr) (extra := []) (coins := keyToBytes32 bug09Rc)
    (stdin := wirePrekey :: bug09Msg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hspk_b := spkFileBounded_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hlen_lt := bug09_msg_len_le
  simp only [List.length_cons] at hlen_lt
  refine ⟨hp_len _, hp_len _,
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
    by omega, by omega, by rw [hser]; omega,
    by rw [hser]; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega,
    by omega, by unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega,
    by rw [hser]; omega,
    fun kp hkp => ⟨by have := hkp_lt kp hkp; omega,
      by have := hkp_lt kp hkp; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega⟩,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 bug09PeerAddr (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 bug09PeerAddr (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.1 pm.signedPreKeyId [] nofun,
    (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId),
    fun opkId _ => ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 opkId [] nofun,
    fun kp _ => ⟨
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 kp.preKeyId [] nofun),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 kp.preKeyId [] rfl),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 kp.preKeyId [] nofun⟩,
    by decide, by decide, by decide, by decide, by decide,
    fun bs hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdomFor
      (cmd := .recv bug09PeerAddr) (extra := []) (coins := keyToBytes32 bug09Rc)
      (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h) hg hne,
    (fun prev curr hls => by rw [hload_none] at hls; cases hls),
    fun curr hcurr => ?_,
    ⟨Or.inr ?_, by intros; trivial⟩⟩
  · have hcurr_none : curr = none := by
      rw [hload_none] at hcurr
      rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
      · rfl
      · cases hls
    subst hcurr_none
    refine ⟨hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none, ?_, ?_⟩
    · intro matched prev' curr' hpm
      change some (false, [], none) = some (matched, prev', curr') at hpm
      injection hpm with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, nofun, fun _ => ⟨hlaws.archiveCurrBounded_none, by decide, nofun⟩⟩
    · intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
      rw [hproc_eq] at hsome
      injection hsome with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      exact ⟨hready.1, fun pt sd'' hev =>
        hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun (hready.2 pt sd'' hev),
        Or.inl rfl⟩
  · intro kp kpkRec kpkPub kpkSec hkp hget hkem
    rw [hpm_kpk] at hkp; injection hkp with hkp'; subst hkp'
    dsimp only [bug09Entries, pqRecvInputsFor] at hget
    have hst_k := hstores.2.2.2.2.2.2 1#32
    dsimp only [bug09PeerAddr] at hst_k
    rw [show bug09Msg.kpkId = 1#32 from rfl, hst_k] at hget
    dsimp only [bug09StB0, List.lookup] at hget
    simp only [beq_self_eq_true, Option.map] at hget
    injection hget with hrec; subst hrec
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt kyberKey at hkem
    simp [List.Vector.toList_length] at hkem
    rw [← hkem.2]
    exact bug09KpkSec_terminates

private theorem bug09_htd_eq {pm : PreKeySignalMessage}
    (hpm_msg : pm.message = bug09InnerSm) :
    ∃ s',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm.message .preKey
        bug09RName (bug09RDev.zeroExtend 32) bug09LName (bug09LDev.zeroExtend 32)
        (keyToBytes32 bug09Rc) =
      .ok (bug09Plaintext, .ofSession (pqSessionOf bug09X0 { bug09G0 with session := s' })) := by
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨s', hmod_dec⟩ := bug09_tryDecrypt_ok
  refine ⟨s', ?_⟩
  have hrem0 : bug09G0.session.remoteIdentity = some ⟨bug09IdA.publicKey⟩ := rfl
  have hcl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      bug09G0.session.senderChain := by
    intro sc hsc
    simp only [bug09G0, bug09St0, initializeRecipientSession, SessionState.setSenderChain,
      Option.some.injEq] at hsc
    subst hsc
    exact LibsignalBinary.Proofs.Protocol.BundlePure.privateKeyClamped_keyPairOf
      realCrypto bug09SpkPriv
  have hver : (if bug09G0.session.sessionVersion == 0#32 then 2#32 else bug09G0.session.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    rw [hpm_msg]; rfl
  have htd := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair bug09X0 bug09G0 hcl hrem0
    pm.message .preKey bug09Rc hver).1
  rw [evalTryDecryptWithState_bug09_eq]
  rw [hpm_msg] at htd ⊢
  dsimp only [bug09G0] at htd
  have hmod_dec' :
      SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .B) bug09InnerSm .preKey bug09Rc bug09St0 =
      (.ok bug09Plaintext, s') := hmod_dec
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at htd
  rw [hmod_dec'] at htd
  exact htd

private theorem handshakeDecPrekeyEval_step
    (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (pm : PreKeySignalMessage) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (bobSd sd'' : ProtoSessionData) (pt : List (BitVec 8))
    (cOt cLr : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (serBs : List (BitVec 8))
    (hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      sops.sessDec entries [] rName rDev = some none)
    (hproc : handshakeProcessPrekeyEval pops entries pm rName lName
      [] [] [] [] [] [] none = some ([], bobSd, some (1#32, 1#32), none))
    (hver : (if (bobSd.sessionVersion == 0#32) = true then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (htd : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      F K pops bobSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hemk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      entries [] [] 1#32 1#32 pm.baseKey = (true, cOt, cLr))
    (hser : sops.sessEnc [] (some sd'') = some serBs) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] tape =
      .ok (pt, [], [(rName, pm.identityKey.publicKey.serialize)], cOt, cLr, [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev, serBs)]) := by
  unfold handshakeDecPrekeyEval
  rw [hload]; dsimp only
  rw [hproc]; dsimp only
  rw [hver]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [htd]; dsimp only
  rw [hemk]; dsimp only [↓reduceIte]
  rw [hser]; rfl

private theorem match_hrm_commit_ok
    {e : LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval
      (List (BitVec 8) ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)}
    {pt : List (BitVec 8)}
    {c1 c2 c3 c4 c5 c6 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges}
    {st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState} {out : List (BitVec 8)}
    (he : e = .ok (pt, c1, c2, c3, c4, c5, c6))
    (hok : (match e with
      | .panic => LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.panic
      | .err => LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.err
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.ok
          (({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
              kyberLastResort := c4, oneTime := c5, sessions := c6 } :
              LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState), pt)) = .ok (st', out)) :
    st' = { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
            kyberLastResort := c4, oneTime := c5, sessions := c6 } := by
  rw [he] at hok
  injection hok with h'
  exact (Prod.mk.inj h').1.symm

private theorem cliExecEval_ne_exit1_of_hrm_ok
    {evalOut : Outcome}
    {e : LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval
      (List (BitVec 8) ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges ×
       LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)}
    {fs0 : Arm64.FsState} {errFiles : String → Option (List (BitVec 8))}
    {pt : List (BitVec 8)}
    {c1 c2 c3 c4 c5 c6 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges}
    {expFiles : String → Option (List (BitVec 8))}
    (hcall : evalOut = match e with
      | .panic => .aborted
      | .err => .exited 1 [] errFiles
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        .exited 0 pt (CryptoVerification.SignalSession.fsView
          { fs0 with
            entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
              fs0.entries
              { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                kyberLastResort := c4, oneTime := c5, sessions := c6 } }))
    (he : e = .ok (pt, c1, c2, c3, c4, c5, c6)) :
    evalOut ≠ .exited 1 [] expFiles := by
  rw [hcall, he]
  intro hEq
  injection hEq with hCode _ _
  exact absurd hCode (by decide)

/-- Master image-free separation theorem for `Synthetic/Bug09`: `cliExecPre` holds for
`bug09Hops` on `bug09StB0` / `bug09Msg`, the mutated `cliExecEval` exits `0` with `[0x42#8]`,
and clean `pqRecvPrekeyModel` exits `1`. -/
theorem bug09_recv_exec_and_ne :
    let inp := pqRecvInputs realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom bug09Hops) (cliRunEval bug09Hops) cmd fs0.entries
      (keyToBytes32 bug09Rc) (wirePrekey :: bug09Msg.bytes) ∧
    cliExecEval (cliRunEval bug09Hops) cmd fs0 (keyToBytes32 bug09Rc)
      (wirePrekey :: bug09Msg.bytes) ≠
      pqxdhExpectedOutcome realPEParams inp
        (pqRecvPrekeyModel bug09X realPEParams bug09StB0 bug09Msg bug09Rc) := by
  intro inp fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdomFor : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc :=
    (pqRecvInputsFor_partyAddress realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc).symm
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pm, hparse, _, hpm_msg, _, hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kpk,
      hpm_bk, hpm_ik⟩ :=
    (pksmParse_canonical_bytes bug09Msg (by have := bug09_msg_inner_lt; omega)).2
      bug09InnerSm bug09_tryFrom_inner
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      bug09StoresSpqrOps.sessDec bug09Entries [] bug09RName bug09RDev = some none :=
    evalLoadSession_pqInputsFor hlaws hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
      (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h)
  have hproc_eq := bug09_hproc_eq hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  have hready := bug09_hready hparse hpm_msg
  have hdom_pk := bug09_hdom_pk hparse hpm_msg hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  obtain ⟨s', htd_eq⟩ := bug09_htd_eq hpm_msg
  have hmark_eq := evalMarkKyberUsed_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h) bug09Msg (by simp [bug09StB0, bug09Msg])
  have hmk_some : markKyberUsed bug09StB0 bug09Msg =
      some { bug09StB0 with kyberLastResort := [(1#32, { pub := bug09KpkPub, sec := bug09KpkSec,
                                                         sig := List.Vector.replicate 64 0#8, timestamp := 0#64 },
        [(1#32, List.Vector.replicate 32 0#8)])] } := by
    unfold markKyberUsed
    dsimp only [bug09StB0, bug09Msg, List.lookup]
    simp only [beq_self_eq_true, List.length_nil, Nat.mul_zero, fileCapBytes,
      show ¬ (0 > 2097152) by decide, List.not_mem_nil, or_self, ↓reduceIte,
      List.map_cons, List.map_nil, List.nil_append]
  rw [hmk_some] at hmark_eq
  rcases hemk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed bug09Entries [] []
      1#32 1#32 ⟨List.Vector.replicate 32 0#8⟩ with ⟨okB, cOt, cLr⟩
  have hemk' := hemk
  dsimp only [bug09Entries, pqRecvInputsFor] at hemk'
  dsimp only [bug09PeerAddr] at hmark_eq
  rw [show bug09Msg.kpkId = 1#32 from rfl, show bug09Msg.spkId = 1#32 from rfl,
    show bug09Msg.baseKey = List.Vector.replicate 32 0#8 from rfl] at hmark_eq
  rw [hemk'] at hmark_eq
  obtain ⟨hok_t, hkyb_ch⟩ := hmark_eq
  dsimp only at hok_t hkyb_ch
  subst hok_t
  set sd'' := ProtoSessionData.ofSession (pqSessionOf bug09X0 { bug09G0 with session := s' })
  set serBs := encodeRecordStructure [] (some sd'')
  have hbd'' : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sd'' :=
    hready.2 bug09Plaintext sd'' htd_eq
  have hser_le : serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have hpool := hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun hbd''
    have h2cap : serBs.length ≤ 2 * LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP :=
      hpool.2.2.2.1
    unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h2cap
    unfold Arm64.FS_SAFE_MAX_FILESIZE
    omega
  have hver_sd : (if (bug09BobSd.sessionVersion == 0#32) = true then 2#32 else bug09BobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    rw [hpm_msg]; rfl
  have hemk_pm : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      bug09Entries [] [] 1#32 1#32 pm.baseKey = (true, cOt, cLr) := by
    rw [hpm_bk, show bug09Msg.baseKey = List.Vector.replicate 32 0#8 from rfl]
    exact hemk
  have heval_ok := handshakeDecPrekeyEval_step realCrypto.F realPqxdhPrims.K bug09ProtocolOps
    bug09StoresSpqrOps bug09Entries pm bug09RName bug09RDev bug09LName bug09LDev
    (keyToBytes32 bug09Rc) bug09BobSd sd'' bug09Plaintext cOt cLr serBs
    hload_none hproc_eq hver_sd htd_eq hemk_pm rfl
  have hcom := (commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug09StB0)
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (cOt := cOt) (cLr := cLr) (idA := pm.identityKey) (x' := bug09X0)
    (g' := { bug09G0 with session := s' }) (serBs := serBs)
    hpair hdomFor hmk_some hkyb_ch (by intro _ h; cases h) hser_le).1
  have hcall := cliExec_prekey_of_hrm_for (pops := bug09ProtocolOps) (sops := bug09StoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys bug09ProtocolOps bug09StoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots bug09ProtocolOps bug09StoresSpqrOps)
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys bug09ProtocolOps bug09StoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys bug09ProtocolOps bug09StoresSpqrOps n))
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots bug09ProtocolOps bug09StoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots bug09ProtocolOps bug09StoresSpqrOps n))
    bug09HrmStack hpair hdomFor bug09Rc bug09_msg_len_le hparse hdom_pk
    (fun st' out hok => by
      have hst := match_hrm_commit_ok heval_ok hok
      rw [hst]
      exact hcom)
  refine ⟨?_, ?_⟩
  · dsimp only [fs0, cmd]; rw [hinp_eq]; exact hcall.1
  · dsimp only [fs0, cmd]
    rw [bug09_clean_model_none, hinp_eq]
    exact cliExecEval_ne_exit1_of_hrm_ok hcall.2 heval_ok

end BugInjection.Proofs.Computational.Tier1b.Bug09Witness
