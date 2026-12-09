/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug01` (`synthetic-addr-key-leak`)

Constructs a concrete valid post-`init` initiator `PqParty` (`bug01StA1`), 1-byte plaintext
`bug01Plaintext`, and 64-byte all-zero send seed `bug01SendSeed`, proving:
1. `bug01SendSeed_terminates`: `Mlkem768FromSeedTerminates bug01SendSeed` (all 9 matrix entries
   terminate in 3 SHAKE-128 blocks, certified by `rfl_kernel` with zero `Symbolic` imports).
2. `bug01_stA1_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug01StA1`.
3. `bug01_send_exec`: `cliExecPre` holds for `bug01Hops` (with `allowSampleNttExcuse := False`,
   `allowSignalMsgVerifyMac := False`, and `bug01SignalMessageNew` replacing `addresses` with
   `keyToBytes32 macKey`), and the resulting `cliExecEval` outcome strictly differs from
   `pqxdhExpectedOutcome realPEParams bug01SendInp (pqSendModel realPEParams ...)` via
   `RoundtripRefute.signalMessage_serialized_len_lt_of_addr_len_lt` (`32 < 36 < 128`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug01Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair Mut OutgoingTripleRatchet PublicKey
  SessionState ShaCompress SignalMessage currentVersion initializeInitiatorSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ChainParams Direction PqRatchetState PqRatchetStatePB
  ProtoAuthenticator States V1State Version VersionNegotiationPB
  initInner pbToPqRatchetState spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
  spqrV1 spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey firstMessageBody
  honestBundle initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession
  realUnreachedPrims rootCreateChain_honest serializedPartyAddresses toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain
  cliProcessInputs fileCapBytes filesOf fsView
  maxPlaintextBytes observe partyAddress pqSendInputs pqSendModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_sendPanics_false_of_send_some
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SignalMessageBuilder otrEncryptPureWith)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetEncDom ratchetEncEval ratchetEncFinish ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cmSerializedLen encodeSendWire)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  parseCliAddress_validCliAddress reachPqFor_topStateTight
  serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  prostKey_len_one prostVarint_eq_encodeVarint prostVarint_len_one
  sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 storesEval_pqInputsFor
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdAddrBytes cmdEffInput cmdIsSend
  cmdToCallVal cmdWithinStdinCap concreteHrmModelOps defaultHrmModelOps
  reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  pqSendInputsFor pqSendInputsFor_partyAddress pqSendModelFor
  pqSendModelFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast_eq forceArrayBV64_eq forceListBV8_eq forceListNat_eq
  keccakAbsorbFast keccakAbsorbFast_eq keccakSqueezeBlocksFast
  keccakSqueezeBlocksFast_eq sha3_512Fast sha3_512Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (parseRej12CandidatesFast)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  firstMessageBody_ne_of_serialized_len_lt signalMessage_serialized_len_lt_of_addr_len_lt
)

/-! ## 1. Mutated `SignalMessage::new` Builder & `Bug01` Model Ops -/

/-- Pure specification of `Synthetic/Bug01`'s mutated `SignalMessage::new`, which writes the
32-byte MAC key into the wire `addresses` field instead of `serializedAddrs`. -/
@[expose] def bug01SignalMessageNew (F : ShaCompress) : SignalMessageBuilder :=
  fun ver macKey _serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg =>
    SignalMessage.new F protoSignalCodec ver macKey (some (keyToBytes32 macKey))
      srk counter prevCounter ct localIk remoteIk pqMsg

/-- `CliProtocolModelOps` for `Bug01`: disables `SampleNTT` excuses, `verify_mac`, and
`spqr::recv` (not reached on `send`). -/
@[expose] noncomputable def bug01ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False }

/-- `CliStoresSpqrOps` for `Bug01` using `bug01SignalMessageNew`. -/
@[expose] noncomputable def bug01StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack bug01SignalMessageNew

/-- Closed HRM stack bound for `Bug01`. -/
@[expose] noncomputable def bug01HrmStack : Nat :=
  hrmStackMax bug01ProtocolOps bug01StoresSpqrOps

/-- `CliHrmModelOps` for `Bug01` (`defaultHrmModelOps` instantiated at `bug01ProtocolOps` and
`bug01StoresSpqrOps`; `decPrekeyDom`/`decSignalDom` are automatically vacuous because
`bug01ProtocolOps.allowSignalMsgVerifyMac = False`). -/
@[expose] noncomputable def bug01Hops : CliHrmModelOps :=
  defaultHrmModelOps bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack

/-! ## 2. 3-Block `Mlkem768FromSeedTerminates` Certificate for the All-Zero 64-Byte Seed -/

/-- Concrete 64-byte send coin seed (`0x00^64`). -/
@[expose] def bug01SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

private def bug01RhoLit : List (BitVec 8) :=
  [0x6d#8, 0x3a#8, 0xe4#8, 0x06#8, 0x76#8, 0x3c#8, 0x50#8, 0x45#8,
   0x7d#8, 0x14#8, 0x81#8, 0x40#8, 0x2a#8, 0xaf#8, 0xc7#8, 0xe2#8,
   0x3f#8, 0x43#8, 0xf9#8, 0xd1#8, 0xd7#8, 0xc0#8, 0xaf#8, 0x70#8,
   0x60#8, 0xac#8, 0x1d#8, 0xaa#8, 0x9e#8, 0xcb#8, 0x0e#8, 0x67#8]

private def check3BlocksTerm (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 3 s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

private theorem bug01_rho_fast_eq :
    (sha3_512Fast (bug01SendSeed.toList.take 32 ++ [3#8])).take 32 = bug01RhoLit := by
  rfl_kernel

private theorem bug01_mat_3blk_ok :
    (List.range 3).all (fun i =>
      (List.range 3).all (fun j =>
        check3BlocksTerm (bug01RhoLit ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) = true := by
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

private theorem check3BlocksTerm_sound {seed34 : List (BitVec 8)}
    (h : check3BlocksTerm seed34 = true) :
    Shake128SeedTerminates seed34 := by
  unfold check3BlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 3 (keccakAbsorbFast 21 0x1f#8 seed34) =
      shake128FirstBlocks seed34 3 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 3]
  rw [hsq] at h
  exact ⟨0, h⟩

/-- Certifies `Mlkem768FromSeedTerminates bug01SendSeed` in 3 SHAKE-128 blocks per entry. -/
theorem bug01SendSeed_terminates : Mlkem768FromSeedTerminates bug01SendSeed := by
  have hrho : (sha3_512List (bug01SendSeed.toList.take 32 ++ [3#8])).take 32 = bug01RhoLit := by
    rw [← sha3_512Fast_eq]; exact bug01_rho_fast_eq
  unfold Mlkem768FromSeedTerminates Shake128MatrixTerminates
  dsimp only
  rw [hrho]
  intro i j hi hj
  have hrow := List.all_eq_true.mp bug01_mat_3blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  have htake : bug01RhoLit.take 32 = bug01RhoLit := by decide
  rw [htake]
  exact check3BlocksTerm_sound hent

/-! ## 3. `SpqrSendSampleNttTerminates` on Fresh `.a2b` `KeysUnsampled` SPQR State -/

private def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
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

private theorem spqrDecodeState_initA (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (pbToPqRatchetState (initPbA ak auth0.rootKey auth0.macKey)) := by
  intro ak auth0
  have hak : ak.length = 32 := rfl
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hInitA : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbA ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
    change spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 = _
    rw [hinit]
    dsimp only [CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
      Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
    have hInnerA : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v1 .a2b
        (keyToBytes32 pqr0) =
        .ok (some { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey,
                                        macKey := auth0.macKey } } }) }) := rfl
    rw [hInnerA] at hok
    exact (Except.ok.inj hok).symm
  rw [hInitA]
  set rk := auth0.rootKey
  set mk := auth0.macKey
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  have hAuthEnc : ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = authRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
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
    { authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
  have hVnEnc : VersionNegotiationPB.encodeRaw vn = vnRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail, vn, vnRaw]
  have hVnLen : vnRaw.length = 38 := by simp [vnRaw, hak]
  have hVnLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      VersionNegotiationPB.mergeField 38 default vnRaw 99 = .ok vn := by
    dsimp only [vnRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hak]
    rfl
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.KeysUnsampled.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hAuthEnc, hAuthLen, ucRaw, authRaw]
    rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, hAuthLen]
  have hUcLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Unchunked.KeysUnsampled.mergeField 72 default ucRaw 97 =
      .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.KeysUnsampled.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]
    rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ [])
  have hChkEnc : V1State.Chunked.KeysUnsampled.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } = chkRaw := by
    simp [V1State.Chunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hUcEnc, hUcLen, chkRaw]
    rfl
  have hChkLen : chkRaw.length = 74 := by simp [chkRaw, hUcLen]
  have hChkLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Chunked.KeysUnsampled.mergeField 74 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } := by
    dsimp only [chkRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x0a#8 :: 0x48#8 :: (ucRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ [])) := rfl
    have hdef : (default : V1State.Chunked.KeysUnsampled).uc = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [hdef, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.KeysUnsampled.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } 0x48#8 ucRaw [] 98 97 rfl
      (by decide) hUcLen hUcLoop]
    rfl
  let v1Raw := 0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } =
      v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hChkEnc, hChkLen, v1Raw]
    rfl
  have hV1Len : v1Raw.length = 76 := by simp [v1Raw, hChkLen]
  have hV1Loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.mergeField 76 default v1Raw 99 =
      .ok { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } := by
    dsimp only [v1Raw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x4a#8 :: (chkRaw ++ [])) := rfl
    have hdef : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    simp only [hdef, show ((1#32 : BitVec 32) ≥ 1#32 && (1#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }
      0x4a#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]
    rfl
  let topRaw := 0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (initPbA ak rk mk) = topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbA,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      PqRatchetState.Inner.encode, CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hV1Enc, hV1Len, topRaw, vnRaw]
    rfl
  have hTopLen : topRaw.length = 118 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  dsimp only [Bool.false_eq_true, ↓reduceIte, topRaw]
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited), 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) := rfl
  have hdef_vn : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdef_in : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
  simp only [hdef_vn, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default vn
    0x26#8 vnRaw (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x4c#8 :: (v1Raw ++ [])) := rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdef_in, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    0x4c#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]
  rfl

/-- `SpqrSendSampleNttTerminates` holds unconditionally on any fresh `.a2b` `spqrV1Init` state
with `coinsTapePad bug01SendSeed.toList`. -/
theorem bug01_spqr_send_terminates (pqr0 : BitVec 256) :
    SpqrSendSampleNttTerminates realCrypto.F
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)
      (coinsTapePad bug01SendSeed.toList) := by
  intro stPb pb st0 hdec hinner hfrom
  rw [spqrDecodeState_initA pqr0] at hdec
  injection hdec with hstPb
  subst hstPb
  dsimp only [pbToPqRatchetState, initPbA] at hinner
  injection hinner with hpb
  injection hpb with hpb'
  subst hpb'
  constructor
  · intro _ _
    have hdraw : (coinsDraw (coinsTapePad bug01SendSeed.toList) 64).1 = bug01SendSeed.toList := by
      decide
    have hvec : (⟨(coinsDraw (coinsTapePad bug01SendSeed.toList) 64).1,
        coinsDraw_fst_length (coinsTapePad bug01SendSeed.toList) 64⟩ : List.Vector (BitVec 8) 64) =
        bug01SendSeed :=
      List.Vector.eq _ _ hdraw
    rw [hvec]
    exact bug01SendSeed_terminates
  · intro s hs
    subst hs
    unfold States.from_pb at hfrom
    dsimp only at hfrom
    cases hfrom

/-! ## 4. Concrete Post-`init` `PqParty` Witness (`bug01StA1`) & `send` Separation -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
    fun _ hbs => LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 hbs
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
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
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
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

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private def bug01MeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

private def bug01MeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

private def bug01KlrPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

private def bug01KlrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

private def bug01SpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

private def bug01KB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := bug01SpkPriv, kpkId := 1#32,
    kpkPub := bug01KlrPub, kpkSec := bug01KlrSec, opk := none }

private def bug01TInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

private noncomputable def bug01X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def bug01SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug01MeB.idPriv
    (djbKey (keyPairOf realPEParams.C bug01SpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def bug01KlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug01MeB.idPriv
    (kyberKey bug01KlrPub) (List.Vector.replicate 64 0#8)

private noncomputable def bug01BundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C bug01MeB bug01KB bug01SpkSig bug01KlrSig

private theorem bug01_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes) (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug01X realPEParams .A bug01MeA bug01BundleB bug01TInit = some (xA, gA) ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug01MeA.idPriv).publicKey⟩
            ⟨⟨bug01BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have hCanon : ∀ a, (modelPrims bug01X realPEParams).isCanonical
      (vecU8 (realPEParams.C.pubKey (clampScalar a))) = true := fun a => by
    have h1 := realX25519_canon_base bug01X (vecU8 a) (by simp [vecU8])
    have h2 : (modelPrims bug01X realPEParams).x25519Base (vecU8 a) =
        vecU8 (realPEParams.C.pubKey (clampScalar a)) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h2] at h1; exact h1
  have hsigs : bug01BundleB.signaturesVerify bug01X realPEParams = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C bug01MeB.idPriv).publicKey.bytes =
        bug01X.sigPkGen (vecU8 bug01MeB.idPriv) := by
      change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar bug01MeB.idPriv)) =
        vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
          (clampScalar (u8Vec 32 (vecU8 bug01MeB.idPriv))))
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    unfold PreKeyBundleFields.signaturesVerify
    rw [Bool.and_eq_true]
    dsimp only [bug01BundleB, honestBundle, bug01KB, bug01SpkSig, bug01KlrSig, initiateInput]
    rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
    have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C bug01SpkPriv).publicKey.bytes) =
        toU8 (djbKey (keyPairOf realPEParams.C bug01SpkPriv).publicKey.bytes) := rfl
    have hkem : SignalPqxdh.encodeKEM (vecU8 bug01KlrPub) = toU8 (kyberKey bug01KlrPub) := rfl
    rw [hec, hkem]
    exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims bug01X realPEParams)
      (initiateInput realPEParams bug01MeA bug01BundleB bug01TInit) = some (dk, hdr) := by
    set P := modelPrims bug01X realPEParams
    set inp := initiateInput realPEParams bug01MeA bug01BundleB bug01TInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps bug01KlrPub (initiateKemCoins bug01TInit)).2,
              vecU8 (realPEParams.Q.encaps bug01KlrPub (initiateKemCoins bug01TInit)).1) := by
      dsimp only [P, inp, initiateInput, bug01BundleB, honestBundle, bug01KB, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b
      apply bne_iff_ne.mpr
      intro h0
      have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
          vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
            (realPEParams.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
        rw [CryptoVerification.E2E.u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by
          decide
        rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
      have hv := congrArg (u8Vec 32) h0
      rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
      exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ikASk bug01SpkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk bug01MeB.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk bug01SpkPriv
    unfold SignalPqxdh.Model.initiateKeys
    simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
      ↓reduceIte, show inp.trustedPeer = true from rfl,
      show SignalPqxdh.dhOptNonZero (Option.map (fun x => P.x25519 inp.ekASk x.2)
        inp.bundle.opkB?) = true from rfl]
    exact ⟨_, _, rfl⟩
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((bug01TInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar bug01SpkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C bug01MeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bug01BundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras bug01MeA bug01BundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨xA, gA, pA, ck0, pqr0, ephA, ?_, rfl, rfl, rfl⟩
  unfold initiateState; rw [hIK]; dsimp only
  have hInitSess :
      initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) idA_key idB_key
        ⟨bug01BundleB.spkPub⟩ rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, bug01BundleB, honestBundle,
      bug01KB, keyPairOf, pA]
    rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
      (CryptoGames.Ratchet.keyToBytesVec32 coinsA) bug01SpkPriv]
    rfl
  rw [hInitSess]

/-- Concrete `RecordExtras` for Alice's post-`init` session. -/
noncomputable def bug01XA : RecordExtras :=
  (Classical.choose bug01_initiateState_some)

/-- Concrete `GhostState` for Alice's post-`init` session. -/
noncomputable def bug01GA : GhostState Bytes :=
  (Classical.choose (Classical.choose_spec bug01_initiateState_some))

private theorem bug01_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug01X realPEParams .A bug01MeA bug01BundleB bug01TInit =
        some (bug01XA, bug01GA) ∧
      bug01GA.party = .A ∧
      bug01GA.epoch = 0 ∧
      bug01GA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug01MeA.idPriv).publicKey⟩
            ⟨⟨bug01BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec bug01_initiateState_some)

/-- Concrete post-`init` initiator `PqParty` for `Synthetic/Bug01`. -/
noncomputable def bug01StA1 : PqParty :=
  { party := .A
    me := bug01MeA
    peerId := some ⟨⟨bug01BundleB.idPub⟩⟩
    session := some (bug01XA, bug01GA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete 1-byte plaintext (`"A"`). -/
@[expose] def bug01Plaintext : List (BitVec 8) := [0x41#8]

/-- Concrete `send` CLI input for `Synthetic/Bug01`. -/
@[expose] noncomputable def bug01SendInp : Inputs :=
  pqSendInputs realPEParams bug01StA1 bug01Plaintext bug01SendSeed

/-- `bug01SendInp.argv` matches `Cmd.send (partyAddress .B)`. -/
theorem bug01SendInp_argv : bug01SendInp.argv = (Cmd.send (partyAddress .B)).argv := by
  dsimp only [bug01SendInp, pqSendInputs, CryptoVerification.SignalSession.pqInputs, bug01StA1]
  rfl

/-- `bug01StA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug01_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams bug01StA1 := by
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty, _, hsess⟩ := bug01_init_spec
  have hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams bug01MeA bug01XA bug01GA :=
    .initiate bug01X .A bug01MeA bug01BundleB bug01TInit bug01XA bug01GA hinit
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug01MeA bug01XA bug01GA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr hR
  have hrec_le : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug01XA) bug01GA).length ≤
      1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [bug01StA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨bug01GA, hR, rfl, rfl⟩, hparty, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, bug01StA1, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · dsimp only
      have htb : CryptoVerification.SignalSession.textBytes (partyAddress .A).text =
          bytesOfString (partyAddress .A).text :=
        LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)).2
        omega
      rw [hcap, htb]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C bug01MeA.idPriv).publicKey.bytes,
           bug01MeA.idPriv.toList⟩).length < 256 := by
        have hlen1 : (djbKey (keyPairOf realPEParams.C bug01MeA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey, List.Vector.toList_length]
        have hlen2 : bug01MeA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have hne1 : djbKey (keyPairOf realPEParams.C bug01MeA.idPriv).publicKey.bytes ≠ [] := by
          intro h0; simp [h0] at hlen1
        have hne2 : bug01MeA.idPriv.toList ≠ [] := by
          intro h0; simp [h0] at hlen2
        dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField]
        simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          List.length_append, hlen1, hlen2]
        decide
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : (⟨⟨bug01BundleB.idPub⟩⟩ : IdentityKey).serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

private theorem firstMessage_encrypt_ok_local (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPub : PublicKey)
    (ck0 : CryptoGames.Ratchet.ChainKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA : KeyPair) (stA_pq0 stA_pq1 : Bytes) (salt1 : CryptoGames.HKDF.Salt)
    (pqMsg1 m rSend : Bytes) (addrs : Option Bytes)
    (hSpqrSend : spqr.send stA_pq0 rSend = some (stA_pq1, salt1, pqMsg1))
    (hSpqrSendPan : spqr.sendPanics stA_pq0 rSend = false) :
    let sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
    let mk := ((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys
      C.F).generateKeys C.F salt1
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt C.E mk.cipherKey mk.iv m
    let msg := SignalMessage.new C.F codec currentVersion mk.macKey addrs
      ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
    let sA1 := { (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac C.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 }
    SessionState.messageEncrypt C codec spqr addrs m rSend sA0 = (.ok msg, sA1) := by
  intro sA0 mk ctext msg sA1
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState sA0 =
      (.ok ⟨ephA, ⟨pA.2, 0#32⟩, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
       { sA0 with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map,
    StateT.map, bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, Pure.pure,
    ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  simp only [hSpqrSendPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrSend]; rfl

/-- Main pure witness theorem for `Synthetic/Bug01`:
- `cliExecPre` holds for `bug01Hops` on `bug01SendInp`;
- the `cliExecEval` outcome strictly differs from `pqxdhExpectedOutcome` because the 32-byte
  leaked MAC key produces a strictly shorter wire payload than the 36-byte serialized addresses. -/
theorem bug01_send_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug01SendInp)
    let cmd := Cmd.send (partyAddress .B)
    cliExecPre (cliRunDom bug01Hops) (cliRunEval bug01Hops) cmd fs0.entries
      bug01SendSeed.toList bug01Plaintext ∧
    cliExecEval (cliRunEval bug01Hops) cmd fs0 bug01SendSeed.toList bug01Plaintext ≠
      pqxdhExpectedOutcome realPEParams bug01SendInp
        (pqSendModel realPEParams bug01StA1 bug01Plaintext bug01SendSeed.toList) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug01StA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug01_stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty, hepoch, hsess⟩ := bug01_init_spec
  obtain ⟨stA_pq1, salt1, pqMsg1, _, hSpqrSend, hpqLen, _⟩ :=
    spqrPq_firstMessage_send_recv realPEParams pqr0 bug01SendSeed
  have hSpqrSendPan := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList hSpqrSend
  have h64 : 64 ≤ bug01SendSeed.toList.length := by decide
  have hpad : (spqrV1 realCrypto.F realPqxdhPrims.K).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) (coinsTapePad bug01SendSeed.toList) =
      some (stA_pq1, salt1, pqMsg1) := by
    have hEq := send_fst_coinsTapePad_64 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList h64
    generalize ((pqxdhSpqrSession realPEParams).init .a2b pqr0) = st0 at hEq hSpqrSend ⊢
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel]
    rw [hEq]
    dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith, realPEParams] at hSpqrSend
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hSpqrSend
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel] at hSpqrSend
    exact hSpqrSend
  have hpan_b : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) (coinsTapePad bug01SendSeed.toList) = false := by
    have hEq := send_fst_coinsTapePad_64 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList h64
    generalize ((pqxdhSpqrSession realPEParams).init .a2b pqr0) = st0 at hEq hSpqrSendPan ⊢
    rw [sendPanicsB_eq_sendPanicsPureB]
    unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
    rw [hEq]
    dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith, realPEParams] at hSpqrSendPan
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hSpqrSendPan
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalSpqrV1.sendPanicsPureB] at hSpqrSendPan
    exact hSpqrSendPan
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug01StA1)
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own := hstores.1
  have hpeer := hstores.2.2.2.1
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug01MeA bug01XA bug01GA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate bug01X .A bug01MeA bug01BundleB bug01TInit bug01XA bug01GA hinit)
  have hb := reachPqFor_session_clone_bounds hR rfl
  have hparts := sessionDataParts_reachPqFor hR rfl
  have hotr_extr := hlaws.otrExtract_ofSession bug01XA bug01GA
    (reachPqFor_senderChainClamped hR)
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C bug01MeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bug01BundleB.idPub⟩⟩
  set otr0 : OutgoingTripleRatchet (List (BitVec 8)) :=
    ⟨ephA, ⟨pA.2, 0#32⟩, 0, (pqxdhSpqrSession realPEParams).init .a2b pqr0,
      currentVersion, idA_key, idB_key⟩
  have hotr_eq : bug01ProtocolOps.otrExtract (.ofSession (pqSessionOf bug01XA bug01GA)) =
      .ok otr0 := by
    dsimp only [bug01ProtocolOps]
    rw [hotr_extr, hsess]; rfl
  set mk := ((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys
    realCrypto.F).generateKeys realCrypto.F salt1
  set ctext := CryptoGames.LibsignalSession.aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv
    bug01Plaintext
  set addrsClean := serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
  set smClean := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk.macKey
    addrsClean ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set smBug := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk.macKey
    (some (keyToBytes32 mk.macKey)) ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set otr1 : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr0 with
      senderChainKey := ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      pqrState := stA_pq1 }
  have hotr_eval_any : ∀ serAddrs,
      bug01StoresSpqrOps.otrEncryptEval realCrypto.F realPqxdhPrims.K otr0
        bug01Plaintext serAddrs (coinsTapePad bug01SendSeed.toList) = .ok (smBug, otr1) := by
    intro serAddrs
    dsimp only [bug01StoresSpqrOps, concreteStoresSpqrOps]
    unfold otrEncryptPureWith bug01SignalMessageNew
    dsimp only [otr0]
    rw [hpad]
    rfl
  have hnew_le : otr1.pqrState.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _
      (by have ht := reachPqFor_topStateTight hR; rw [hsess] at ht; exact ht) hpad)
  have hser_sd : PoolSerializeBounded []
      (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
        (.ofSession (pqSessionOf bug01XA bug01GA)))) :=
    hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
  have hsmBug_len : smBug.serialized.length ≤ bug01Plaintext.length + 512 :=
    signalMessage_new_len_le (by omega : pqMsg1.length ≤ 64)
      (by rintro _ ⟨rfl⟩; simp [keyToBytes32])
  have hsmBug_lt_clean : smBug.serialized.length < smClean.serialized.length := by
    have haEq : addrsClean = some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
        (partyAddress .A) (partyAddress .B)) :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)
    have haLen : (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
        (partyAddress .A) (partyAddress .B)).length = 36 := by decide
    dsimp only [smBug, smClean]
    rw [haEq]
    exact signalMessage_serialized_len_lt_of_addr_len_lt realCrypto.F currentVersion mk.macKey
      (keyToBytes32 mk.macKey) _ (by rw [haLen]; simp [keyToBytes32])
      (by rw [haLen]; decide) ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug01StA1 cmd []
        bug01SendSeed.toList bug01Plaintext))).entries := by
    dsimp only [fs0, bug01SendInp, cmd]
    rw [← pqSendInputsFor_partyAddress]
    rfl
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hres_own
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some idB_key) := by rw [hfs0_eq]; exact hpeer
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf bug01XA bug01GA)))) := by
    rw [hfs0_eq]; exact hload
  have hpend0 : bug01GA.session.pendingPreKey = true := by rw [hsess]; rfl
  have hrem0 : bug01GA.session.remoteIdentity = some idB_key := by rw [hsess]; rfl
  have hsc0 : bug01GA.session.senderChain = some ⟨ephA, ⟨pA.2, 0#32⟩⟩ := by rw [hsess]; rfl
  have hp_len (Q : Party) : (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps
      fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hfs0_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList)
          (stdin := bug01Plaintext) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    dsimp only [bug01StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]
               simp [IdentityKey.serialize, PublicKey.serialize],
      fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
    · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0
      simp only [hpend0, ↓reduceIte, Option.map_some, Option.some.injEq] at hp0
      subst hp0
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
      rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
    · rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
      refine ⟨hb.2.2.2.2.2.2.1, ?_, fun _ => trivial, fun _ => trivial, fun serAddrs sm otr' henc => ?_⟩
      · have hle := hb.2.2.2.1
        dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hle
        rw [hsess] at hle
        exact Nat.le_trans hle (by decide)
      · rw [hotr_eval_any serAddrs] at henc
        injection henc with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        refine ⟨by dsimp only [bug01ProtocolOps, bug01StoresSpqrOps, concreteStoresSpqrOps]
                   rw [hlaws.otrSessionAfter_apply]; exact hser_sd,
          hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun _ => ?_⟩
        unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
          LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.optKyberLen
        dsimp only [bug01ProtocolOps] at hun
        rw [hlaws.unackEval_ofSession hR rfl, hpend0] at hun
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
        have hopt_le : (match kpkId, kyberCtOpt with
            | some _, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
          rw [← hkpk, ← hkyb]
          cases hxk : bug01XA.kyber with
          | none => simp
          | some ky =>
            dsimp only [Option.map]
            rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
        have hpt1 : bug01Plaintext.length = 1 := rfl
        have hsm_le := hsmBug_len
        cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      dsimp only [bug01ProtocolOps] at hun
      rw [hlaws.unackEval_ofSession hR rfl, hpend0] at hun
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htvS, htvN, _, hkyb, _⟩
      refine ⟨by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvN]; decide,
        by rw [← hkyb]; intro bs hbs; cases hxk : bug01XA.kyber with
          | none => simp [hxk] at hbs
          | some ky => simp [hxk] at hbs; subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide⟩
  have hfull_dom : ratchetEncFullDom realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps
      fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList := by
    refine ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩
    dsimp only [bug01StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨_, rfl⟩
    rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
    refine ⟨hlaws.otrPqrValid_topStateTight _
        (by have ht := reachPqFor_topStateTight hR; rw [hsess] at ht; exact ht),
      fun h => by dsimp only [otr0] at h; exact absurd h (by decide),
      Or.inr (bug01_spqr_send_terminates pqr0)⟩
  set sA1 := { bug01GA.session with
    senderChain := some ⟨ephA, ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩⟩
    pqRatchetState := stA_pq1 }
  have hsA1_eq : { (((SessionState.new currentVersion idA_key idB_key pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA
      ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 } = sA1 := by
    dsimp only [sA1]; rw [hsess]; rfl
  have hga1_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
      (.ofSession (pqSessionOf bug01XA bug01GA)) =
      .ofSession (pqSessionOf bug01XA { bug01GA with session := sA1 }) := by
    simp [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrChain,
      ProtoSessionData.ofSession, pqSessionOf,
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
      hsc0, sA1, otr1]
  let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
    bug01XA.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
  set pksmBug := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
    bug01XA.localRegistrationId bug01XA.pending.preKeyId bug01XA.pending.signedPreKeyId
    kybPay bug01XA.pending.baseKey idA_key smBug
  have hR1 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug01MeA bug01XA { bug01GA with session := sA1, epoch := 1 } := by
    have hsend := ReachablePqxdhSessionFor.send bug01Plaintext bug01SendSeed.toList hR
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl; omega)
    have hmod_step : ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
        realPEParams (partyAddress .A) (partyAddress .B)).send bug01GA bug01Plaintext
        bug01SendSeed.toList).1 = { bug01GA with session := sA1, epoch := 1 } := by
      have hEnc := firstMessage_encrypt_ok_local realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨bug01BundleB.spkPub⟩ ck0 pA ephA
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1 bug01Plaintext
        bug01SendSeed.toList addrsClean hSpqrSend hSpqrSendPan
      unfold CryptoGames.LibsignalSession.Params.send
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress]
      rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug01GA.party =
          addrsClean by rw [hparty]; rfl]
      dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
      rw [show realPEParams.C = realCrypto from rfl, hsess, hEnc]
      have hsi : bug01GA.party.sendsIn 0 = false := by rw [hparty]; decide
      simp only [hepoch, hsi, Bool.false_eq_true, ↓reduceIte]
      rw [hsA1_eq]
    rwa [hmod_step] at hsend
  have henc_val : ratchetEncEval realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps
      fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList =
      .ok (.preKey pksmBug smBug.addresses, [], [(rName, idB_key.publicKey.serialize)],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug01XA)
            { bug01GA with session := sA1 })]) := by
    unfold ratchetEncEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug01StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some (.ofSession (pqSessionOf bug01XA bug01GA)))) := hload'
    rw [hload_b]; dsimp only
    rw [hotr_eq]; dsimp only
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf bug01XA bug01GA)).remoteIdentityPublic.isEmpty =
        false := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]
      simp [IdentityKey.serialize, PublicKey.serialize]
    have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        (ProtoSessionData.ofSession (pqSessionOf bug01XA bug01GA)).remoteIdentityPublic =
        .ok idB_key := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]
      rw [hrem0]
      dsimp only [Option.map, Option.getD,
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey,
        IdentityKey.serialize, PublicKey.serialize, PublicKey.deserialize]
      simp only [CryptoGames.LibsignalSession.djbType, ne_eq, not_true_eq_false, ↓reduceIte,
        List.Vector.toList_length, le_refl, ↓reduceDIte, Except.map]
      exact congrArg Except.ok (congrArg IdentityKey.mk (congrArg PublicKey.mk
        (List.Vector.eq _ _ (by dsimp only [List.Vector.toList]; rw [List.take_of_length_le (by simp)]))))
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_dec, Except.map]
    have hunack : bug01ProtocolOps.unackEval (.ofSession (pqSessionOf bug01XA bug01GA)) =
        some (some (bug01XA.pending.preKeyId, bug01XA.kyber.map (·.preKeyId),
          0#64, 0#32, bug01XA.pending.baseKey, bug01XA.kyber.map (·.ciphertext),
          bug01XA.pending.signedPreKeyId)) := by
      dsimp only [bug01ProtocolOps]
      rw [hlaws.unackEval_ofSession hR rfl, hpend0, hb.2.2.2.2.2.2.2.2.2.1]; rfl
    rw [hunack]; dsimp only
    have htv_ok : ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false := by decide
    have hnot_pan : CryptoVerification.LibsignalSpqrV1.sendPanicsB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        otr0.pqrState (coinsTapePad bug01SendSeed.toList) = false := hpan_b
    simp only [htv_ok, hnot_pan, show (otr0.senderChainKey.index == BitVec.allOnes 32) = false from rfl,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [hotr_eval_any]; dsimp only
    have hpksm_ok : ∀ ky, bug01ProtocolOps.pksmBuild otr1.sessionVersion
        (ProtoSessionData.ofSession (pqSessionOf bug01XA bug01GA)).localRegistrationId
        bug01XA.pending.preKeyId bug01XA.pending.signedPreKeyId ky
        bug01XA.pending.baseKey otr1.localIdentityKey smBug =
        .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
          bug01XA.localRegistrationId bug01XA.pending.preKeyId bug01XA.pending.signedPreKeyId
          ky bug01XA.pending.baseKey idA_key smBug) := fun ky => by
      dsimp only [bug01ProtocolOps]
      rw [hlaws.pksmBuild_eq]; rfl
    rw [hpksm_ok]; dsimp only
    unfold ratchetEncFinish
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hser_eq : bug01StoresSpqrOps.sessEnc []
        (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
          (.ofSession (pqSessionOf bug01XA bug01GA)))) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug01XA)
          { bug01GA with session := sA1 }) := by
      dsimp only [bug01StoresSpqrOps, concreteStoresSpqrOps]
      rw [hga1_eq]
      exact hlaws.sessEnc_curr hR1 rfl
    rw [hser_eq]
    dsimp only [pksmBug, kybPay]
    cases bug01XA.kyber <;> rfl
  have hcm_len : ∀ cm c1 c2 c3,
      ratchetEncEval realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps
        fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList =
        .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ bug01Plaintext.length + 65536 := by
    intro cm c1 c2 c3 hok
    rw [henc_val] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
    dsimp only [cmSerializedLen, pksmBug]
    unfold CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
      CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode IdentityKey.serialize
    dsimp only; simp only [List.length_cons, List.length_append]
    have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
      cases o with
      | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
      | some v =>
        unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
        rw [List.length_append, prostKey_len_one (by omega),
          prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
        have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
        unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some pk.serialize)).length ≤ 45 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one ht,
        show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]
      omega
    have hf4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some smBug.serialized)).length ≤
        smBug.serialized.length + 11 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by simp [bug01Plaintext] at hsmBug_len; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 smBug.serialized.length)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hf78 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kybPay.map (·.preKeyId))).length +
        (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
      dsimp only [kybPay]
      cases hxk : bug01XA.kyber with
      | none =>
        simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field,
          CryptoGames.LibsignalSessionApi.Prost.bytesField]
      | some ky =>
        dsimp only [Option.map]
        have := hu 7 (by omega) (some ky.preKeyId)
        unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
        rw [List.length_append, List.length_append, prostKey_len_one (by omega),
          hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk, prostVarint_eq_encodeVarint (by decide),
          show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]
        omega
    have hu1 := hu 1 (by omega) bug01XA.pending.preKeyId
    have hb2 := hb33 2 (by omega) bug01XA.pending.baseKey
    have hb3 := hb33 3 (by omega) idA_key.publicKey
    have hu5 := hu 5 (by omega) (some bug01XA.localRegistrationId)
    have hu6 := hu 6 (by omega) (some bug01XA.pending.signedPreKeyId)
    omega
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom bug01Hops) (re := cliRunEval bug01Hops)
    cmd (partyAddress .B) fs0 bug01SendSeed.toList bug01Plaintext
    (validCliAddress_of_pair hpair .B) rfl (by decide) (by decide) (by decide)
    (by
      dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, bug01Hops, defaultHrmModelOps,
        concreteHrmModelOps, cmd]
      rw [hres_own']; dsimp only
      exact ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, hfull_dom, hcm_len⟩)
    (by
      intro st' out hok
      dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, bug01Hops, defaultHrmModelOps,
        concreteHrmModelOps, cmd] at hok
      rw [hres_own'] at hok; dsimp only at hok
      rw [henc_val] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      rw [hfs0_eq]
      exact (commit_peer_session_fsView_for (W := realPEParams)
        (aA := partyAddress .A) (aB := partyAddress .B) (st := bug01StA1)
        (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext) hpair
        (by intro _ h; cases h) (by intro _ h; cases h) idB_key bug01XA
        { bug01GA with session := sA1 }
        (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { bug01GA with session := sA1 }) hR1 rfl
            unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1)
  refine ⟨hpre, ?_⟩
  rw [hev]
  dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, bug01Hops, defaultHrmModelOps,
    concreteHrmModelOps, cmd]
  rw [hres_own']; dsimp only
  rw [henc_val]; dsimp only
  let stA2 : PqParty :=
    { bug01StA1 with
      peerId := some idB_key
      session := some (bug01XA, { bug01GA with session := sA1 }) }
  have hSendMod : pqSendModel realPEParams bug01StA1 bug01Plaintext bug01SendSeed.toList =
      some (some (stA2,
        wirePrekey :: firstMessageBody bug01XA bug01GA.session smClean)) := by
    have hEnc := firstMessage_encrypt_ok_local realCrypto protoSignalCodec
      (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨bug01BundleB.spkPub⟩ ck0 pA ephA
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1 bug01Plaintext
      bug01SendSeed.toList addrsClean hSpqrSend hSpqrSendPan
    unfold pqSendModel
    rw [show bug01StA1.session = some (bug01XA, bug01GA) from rfl]
    dsimp only
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug01GA.party =
        addrsClean by rw [hparty]; rfl]
    rw [show realPEParams.C = realCrypto from rfl, hsess, hEnc]; dsimp only
    have hrem : ((((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).remoteIdentity =
        some idB_key := rfl
    have hpend : ((((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨bug01BundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).pendingPreKey =
        true := rfl
    rw [hrem]; dsimp only
    have htr : bug01StA1.trusts idB_key = true := by simp [bug01StA1, PqParty.trusts, idB_key]
    simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpend]
    dsimp only [stA2]
    rw [hsA1_eq]
  rw [hSendMod]
  unfold pqxdhExpectedOutcome observe
  dsimp only [Option.map]
  intro hEq
  injection hEq with _ hStdout _
  have hBugWire : encodeSendWire (.preKey pksmBug smBug.addresses) =
      wirePrekey :: firstMessageBody bug01XA bug01GA.session smBug := by
    dsimp only [encodeSendWire, pksmBug, firstMessageBody]
    rw [hsess]; rfl
  rw [hBugWire] at hStdout
  injection hStdout with _ hBody
  exact firstMessageBody_ne_of_serialized_len_lt bug01XA bug01GA.session smBug smClean
    hsmBug_lt_clean hBody

end BugInjection.Proofs.Computational.Tier1b.Bug01Witness
