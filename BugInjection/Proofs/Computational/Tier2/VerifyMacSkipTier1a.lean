/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import BugInjection.Framework.ComputationalDisproof
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainBridge

/-!
# Unconditional (`0`-Excuse) Tier 1a Real-ELF Disproof for `Synthetic/Bug05` (`VerifyMacSkipTier1a`)

Proves `mutantCliElf_tier1a : BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect
mutantCliElfBytes`) unconditionally — with **zero** `SampleNTT` excuses, **zero** cryptographic
assumptions, and **zero** kernel evaluation of SHA-256 / AES / X25519 / Kyber / XEdDSA — on the
real compiled `synthetic-verify-mac-skip` AArch64 `libsignal-cli` ELF binary:

1. Obtains a non-vacuous initiated Alice `PqParty` `st1` in `PqxdhPartyInSpecDomain realPEParams`
   from `VerifyMacSkipGame.exists_initiated_pqParty_realPEParams`.
2. Considers the 87-byte forged Whisper body `forgedWhisperBodyWithMac vStar mac` parameterized by
   an arbitrary 8-byte MAC tag `mac`, where `vStar = forgedWhisperWinByte g.session` guarantees
   valid AES-256-CBC PKCS#7 padding and `pqRatchet = [2, 1, 0]` hits the ML-KEM-free
   `Ordering::Greater` chain-only fast path of `spqr::recv` (`VerifyMacSkipSpqrGt`).
3. Using `MutantStartup.cli_mutant_runsTo_of_main_gib2` (`ExtraCtx := emp`, `allowExcuse := False`),
   `VerifyMacSkipSpqrGt.cli_spqr_recv_forged_no_excuse_of_nonProtocol`, and
   `VerifyMacSkipVerifyMac.mutant_verify_mac_sym_ok`, proves that for **every** 8-byte `mac`, the
   mutant ELF unconditionally terminates with `exit 0` (`cliRun mutantCliElfImage inp = some (.exited 0 pt fs')`).
4. By 2-tag pigeonhole (`0^8 ≠ 0x01 ‖ 0^7`) on `SignalMessage.computeMac`, picks an 8-byte `mac`
   for which honest `SignalMessage.verifyMacWithAddresses` returns `false`, so `pqRecvWhisperModel`
   returns `some none` (`pqxdhExpectedOutcome = .exited 1 [] ...`), contradicting Clause 3 of
   `CliPqxdhElfCorrect mutantCliElfImage`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipTier1a

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs AbiSpec AbiCallOk
  Reaches StackBelow emp regsOwn stdinStream fdCredit fdCredit_add stdoutStream stderrStream
  fsTreeOwn cStringOfBytes false_elim pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface MallocngCodeRodataCtx)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.CBC (Block blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator PrivateKey PublicKey
  RatchetState SessionState SignalMessage SignalMessageProtoCodec TripleRatchet
  aesCbcDecrypt computeMac initializeInitiatorSession macLength rootCreateChain
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (recv recvKeyToSalt? spqrDeps spqrHkdfWith)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (
  Bytes PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  initiateInput initiateState initiateTapeLen keyPairOf modelPrims ofU8
  pqxdhSessionParams pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack CliPqxdhElfCorrect CliRun Cmd Inputs Outcome
  OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain PrintableAsciiArg
  cliProcessInputs cliRun filesOf fsView partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome pqxdhSessionDecryptModel realCrypto realPEParams realPqxdhPrims
  stdinCapBytes
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open BugInjection.Computational (BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantStartupCliCtx cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (
  aesCbcDecrypt_forgedCiphertext_winning forgedCiphertext forgedPqRatchet forgedRatchetKey
  forgedSignalMessage forgedWhisperBody forgedWhisperBody_length forgedWhisperBody_tryFrom
  forgedWhisperChainKey forgedWhisperCipherKey forgedWhisperPrefix forgedWhisperPrefix_length
  forgedWhisperSuffix forgedWhisperWinByte
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame (
  exists_initiated_pqParty_realPEParams
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac (
  mutVerifyMacAtom mutantVerifyMacEval mutant_verify_mac_sym_ok
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve (
  mutantPl mutantCliBinLoadedCtx mutantCliBin_parse_ok mutantCliBin_carve_static
  mutantCliBinFullPlacement mutantCliBinStartupPlacement mutantCliBinTlsLayout
  mutantCliBin_cliHrm_loaded_ok mutantCliBin_cliHandshakeInit_loaded_ok
  mutantCliBin_cliTryDecrypt_loaded_ok mutantCliBin_cliStoresDirPut_ok
  mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
  mutantCliBin_protocolCodecsCore_ok mutantCliBin_protocolSession_ok
  mutantCliBin_pqxdhCanon_ok mutantCliBin_edwardsTorsionFree_ok
  mutantCliBin_protocolRatchetPqxdh_ok mutantCliBin_setSessionState_ok
  mutantCliBin_sessionSerialize_ok mutantCliBin_findRecvChain_ok mutantCliBin_ratchetPanicLoc_ok
  mutantCliBin_computeMac_loaded_ok mutantCliBin_serializeAddresses_loaded_ok
  mutantCliBin_mutVerifyMac_loaded_ok mutantCliBin_writable_ok
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt (
  spqrRecvTermForged spqr_recv_forged_not_panic pqxdhSpqrSession_recv_forged_ok
  cli_spqr_recv_forged_no_excuse_of_nonProtocol
)
open LibsignalBinary.Proofs.LinkBase (CliAllLoadedCtx LibsignalCliCoreLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentArgvPairs transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (compress256Spec sha256StateAt sha256StateBytes)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec shaStateBytes)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSym verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv StoresState addressTextBytes parseCliAddress)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageVerifyMacSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts HrmEval cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid MainCalleeDeps commitStoresTree mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  fsViewOfEntries fsView_eq_fsViewOfEntries
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  cliAbortRunEnv_with_fsTree cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliStoresSpqrOps
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  mainCtx_to_mCtx mainCtx_to_maxLogOff
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_cryptoFull
  nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_getauxval_hwcap_callee_auxv_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement mainCtx_to_loaded
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (protocolRatchetPqxdhCtx_to_mkgGen)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_nonProtocol cliProtocolOpsWith cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_deserialize_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor
  sessionDataBounded_of_parts sessionDataParts_ratTryDecrypt sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  bytesToKey_keyToBytes32 commit_peer_session_fsView_for decodeIdentityKey_serialize
  evalLoadSession_pqInputsFor ext_dirValidRead_nil storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_valid_of_run
  cmdAddrBytes cmdEffInput cmdIsSend cmdToCallVal cmdWithinStdinCap
  concreteHrmModelOps defaultHrmModelOps mainValidPhys_default_le mainValidSlots_default_le
  nil_dirs_bundle pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable
  pqInputs_dirs_loadable reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
)

/-! ## 1. Variable-MAC Forged Whisper Body & `tryFrom` Invariance -/

/-- 79-byte MAC-input prefix (`versionByte 4 ‖ protobuf`) shared by all 8-byte MAC variants. -/
private def forgedWhisperContent (b : BitVec 8) : Bytes :=
  forgedWhisperPrefix ++ [b] ++ List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8]

/-- 87-byte forged Whisper body with arbitrary 8-byte MAC tag `mac`. -/
private def forgedWhisperBodyWithMac (b : BitVec 8) (mac : List (BitVec 8)) : Bytes :=
  forgedWhisperContent b ++ mac

/-- Parsed `SignalMessage` corresponding to `forgedWhisperBodyWithMac b mac`. -/
private def forgedSignalMessageWithMac (b : BitVec 8) (mac : List (BitVec 8)) : SignalMessage :=
  { forgedSignalMessage b with serialized := forgedWhisperBodyWithMac b mac }

private theorem forgedWhisperContent_length (b : BitVec 8) :
    (forgedWhisperContent b).length = 79 := by
  simp [forgedWhisperContent, forgedWhisperPrefix_length]

private theorem forgedWhisperBodyWithMac_length (b : BitVec 8) {mac : List (BitVec 8)}
    (hmac : mac.length = 8) :
    (forgedWhisperBodyWithMac b mac).length = 87 := by
  simp [forgedWhisperBodyWithMac, forgedWhisperContent_length, hmac]

private theorem forgedWhisperBodyWithMac_take (b : BitVec 8) {mac : List (BitVec 8)}
    (hmac : mac.length = 8) :
    (forgedWhisperBodyWithMac b mac).take ((forgedWhisperBodyWithMac b mac).length - macLength) =
      forgedWhisperContent b := by
  rw [forgedWhisperBodyWithMac_length b hmac]
  unfold forgedWhisperBodyWithMac macLength
  have hc := forgedWhisperContent_length b
  rw [show 87 - 8 = 79 from rfl, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

private theorem forgedWhisperBodyWithMac_drop (b : BitVec 8) {mac : List (BitVec 8)}
    (hmac : mac.length = 8) :
    (forgedWhisperBodyWithMac b mac).drop ((forgedWhisperBodyWithMac b mac).length - macLength) =
      mac := by
  rw [forgedWhisperBodyWithMac_length b hmac]
  unfold forgedWhisperBodyWithMac macLength
  have hc := forgedWhisperContent_length b
  rw [show 87 - 8 = 79 from rfl, List.drop_append, hc,
    List.drop_eq_nil_of_le (le_refl 79), Nat.sub_self, List.drop_zero, List.nil_append]

private theorem forgedWhisperBody_eq_withMac (b : BitVec 8) :
    forgedWhisperBody b = forgedWhisperBodyWithMac b (List.replicate 8 0#8) := by
  simp [forgedWhisperBody, forgedWhisperBodyWithMac, forgedWhisperContent, forgedWhisperSuffix,
    List.append_assoc]

private theorem signalMessage_tryFrom_replace_mac (codec : SignalMessageProtoCodec)
    {bs1 bs2 : List (BitVec 8)} {sm : SignalMessage}
    (hlen : bs1.length = bs2.length)
    (hhead : bs1.headD 0 = bs2.headD 0)
    (htake : bs1.take (bs1.length - macLength) = bs2.take (bs2.length - macLength))
    (hok : SignalMessage.tryFrom codec bs1 = .ok sm) :
    SignalMessage.tryFrom codec bs2 = .ok { sm with serialized := bs2 } := by
  unfold SignalMessage.tryFrom at hok ⊢
  rw [← htake, ← hlen, ← hhead]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hok ⊢
  split_ifs at hok ⊢
  cases hdec : codec.decode ((bs1.take (bs1.length - macLength)).drop 1) with
  | none => rw [hdec] at hok; cases hok
  | some p =>
    rw [hdec] at hok; dsimp only at hok ⊢
    cases hrk : p.ratchetKey with
    | none => rw [hrk] at hok; cases hok
    | some rk =>
      rw [hrk] at hok; dsimp only at hok ⊢
      cases hpk : PublicKey.deserialize rk with
      | error _ => rw [hpk] at hok; cases hok
      | ok pk =>
        rw [hpk] at hok; dsimp only at hok ⊢
        cases hcnt : p.counter with
        | none => rw [hcnt] at hok; cases hok
        | some cnt =>
          rw [hcnt] at hok; dsimp only at hok ⊢
          cases hct : p.ciphertext with
          | none => rw [hct] at hok; cases hok
          | some ct =>
            rw [hct] at hok; dsimp only at hok ⊢
            injection hok with hsm; rw [← hsm]

private theorem forgedWhisperBodyWithMac_tryFrom (b : BitVec 8) {mac : List (BitVec 8)}
    (hmac : mac.length = 8) :
    SignalMessage.tryFrom protoSignalCodec (forgedWhisperBodyWithMac b mac) =
      .ok (forgedSignalMessageWithMac b mac) := by
  have h0 := forgedWhisperBody_tryFrom b
  rw [forgedWhisperBody_eq_withMac b] at h0
  have hlen : (forgedWhisperBodyWithMac b (List.replicate 8 0#8)).length =
      (forgedWhisperBodyWithMac b mac).length := by
    rw [forgedWhisperBodyWithMac_length b (by simp), forgedWhisperBodyWithMac_length b hmac]
  have hhead : (forgedWhisperBodyWithMac b (List.replicate 8 0#8)).headD 0 =
      (forgedWhisperBodyWithMac b mac).headD 0 := by
    rfl
  have htake : (forgedWhisperBodyWithMac b (List.replicate 8 0#8)).take
        ((forgedWhisperBodyWithMac b (List.replicate 8 0#8)).length - macLength) =
      (forgedWhisperBodyWithMac b mac).take
        ((forgedWhisperBodyWithMac b mac).length - macLength) := by
    rw [forgedWhisperBodyWithMac_take b (by simp), forgedWhisperBodyWithMac_take b hmac]
  exact signalMessage_tryFrom_replace_mac protoSignalCodec hlen hhead htake h0

/-! ## 2. Zero-Excuse Mutant ELF Adequacy (`ExtraCtx := emp`, `allowExcuse := False`) -/

private noncomputable def mutantCliElfImage : ElfImage :=
  Classical.choose mutantCliBin_parse_ok

private theorem mutantCliElfImage_spec_all :
    ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage ∧
    mutantCliElfImage.WellFormed = true ∧
    mutantCliElfImage.entry = 0x241ac0#64 ∧
    mutantCliElfImage.phdrVaddr = 0x200040#64 ∧
    mutantCliElfImage.phent = 56 ∧
    mutantCliElfImage.phnum = 9 ∧
    mutantCliElfImage.brkStart.toNat ≤ STACK_BASE_MIN :=
  Classical.choose_spec mutantCliBin_parse_ok

private theorem mutantCliElfImage_parse :
    ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage :=
  mutantCliElfImage_spec_all.1

private theorem mutantRuntimeSatisfies : RuntimeSatisfiesModule mutantPl :=
  LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies mutantCliBinFullPlacement.runtime

private theorem mutantWireSatisfies : WireSatisfiesModule mutantPl :=
  LibsignalBinary.Proofs.Wire.Top.wire_satisfies mutantCliBinFullPlacement.wire

private theorem mutantHplStart : CliStartupPlacement mutantPl 0x241ac0#64 :=
  cliStartupPlacement_of_full mutantCliBinFullPlacement

private theorem mutantHplFmt : CliRuntimeFmtPlacement mutantPl :=
  cliRuntimeFmtPlacement_of_full mutantCliBinFullPlacement

private theorem mutantCliBin_core_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      LibsignalCliCoreLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  nonProtocol_to_core mutantCliBin_nonProtocol_loaded_ok

private theorem mutantCliBin_startupCli_loaded_ok :
    mutantCliBinLoadedCtx ⊢ MutantStartupCliCtx mutantPl := by
  refine Entails.trans (nonProtocol_to_cliAll mutantCliBin_nonProtocol_loaded_ok) ?_
  unfold CliAllLoadedCtx MutantStartupCliCtx
  sep_cancel

private theorem mutantCliBin_runtimeFmt_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliRuntimeFmtCtx mutantPl :=
  nonProtocol_to_cliRuntimeFmt mutantCliBin_nonProtocol_loaded_ok

/-- Zero-excuse `CliProtocolModelOps` with `allowSampleNttExcuse := False`,
`spqrRecvTerminates := spqrRecvTermForged`, and Bug05's `verifyMacEval := mutantVerifyMacEval`. -/
private noncomputable def mutPopsTier1a : CliProtocolModelOps :=
  { cliProtocolOpsWith False True spqrRecvTermForged with
    verifyMacEval := mutantVerifyMacEval }

private noncomputable def mutSopsTier1a : CliStoresSpqrOps :=
  { cliStoresSpqrOps with otrPqrValid := fun _ => False }

private noncomputable abbrev mutHrmStkTier1a : Nat := hrmStackMax mutPopsTier1a mutSopsTier1a

private noncomputable def mutHopsTier1a :=
  defaultHrmModelOps mutPopsTier1a mutSopsTier1a mutHrmStkTier1a

private theorem mut_verify_mac_sym_eq :
    mutantPl.symAddr signalMessageVerifyMacSym = mutantPl.atomAddr mutVerifyMacAtom.id := by
  decide

private theorem mut_compute_mac_addr_eq :
    mutantPl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId =
      mutantPl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom.id := by
  decide

private theorem mut_serialize_addrs_addr_eq :
    mutantPl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId =
      mutantPl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom.id := by
  decide

private theorem mut_verify_mac_no_veneer :
    ∀ off : Nat, mutantPl.veneerAt mutVerifyMacAtom.id off = none :=
  fun _ => rfl

private theorem mut_sha256_compress_tier1a_ok {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (mutantCliBinLoadedCtx ∗ emp)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    ∀ (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
      (st : CryptoGames.HMAC.ShaState) (n : Nat) (bs : List (BitVec 8)),
      AbiCallOk onExit (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym)
        mainCtx (sha256CompressBlocksCallSpec realCrypto.F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs) := by
  intro onExit tp m mainCtx pa sa stPtr blkPtr dqBlk st n bs
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
    Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have cf := crypto_full_satisfies mutantCliBinFullPlacement.cryptoFull
  have hsym_ctx := Entails.trans (nonProtocol_to_cryptoFull hstatic) (cryptoFullLoadedCtx_sym mutantPl)
  have hctxM : mainCtx ⊢ MallocngCodeRodataCtx mutantPl _ (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) 0x200040#64 56 9 0x241ac0#64)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 :=
    mainCtx_to_mCtx
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocol (onExit := onExit)
    mutantCliBinFullPlacement i sp0 hstatic
    (Entails.trans hctxM (by unfold MallocngCodeRodataCtx; sep_frame))
  have hraw : AbiCallOk onExit
      (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) mainCtx
      (sha256CompressBlocksCallSpec realCrypto.F 4096 (cliShaHwStorageInv mutantPl)
        stPtr blkPtr dqBlk st n bs) := by
    refine LibsignalBinary.Proofs.Protocol.BundleSpec.abiCallOk_frame_conseq
      (Sha512HwStorageInv mutantPl)
      (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
      (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
        shaStateBytes, cliShaHwStorageInv]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ =>
        Entails.trans (pure_sepConj_intro_left
          (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n from
            ⟨hx0, hx1, hx2, hlen⟩) Entails.rfl) (by sep_perm)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
        shaStateBytes, cliShaHwStorageInv, realCrypto]
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
      sep_perm
  exact LibsignalBinary.Proofs.Protocol.BundleSpec.abiCallOk_frame_conseq
    ((cliMkMallocngGib2Raw mutantHplStart sp0 i Q 0x200040#64 9 γ).Heap pa sa)
    hraw (Nat.le_refl 4096)
    (fun _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm)
    (fun _ _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm)

set_option maxRecDepth 4000000 in
private theorem mut_extProtocol_tier1a_holds {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (mutantCliBinLoadedCtx ∗ emp)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv mutantPl Q tp mutantCliBinPtTlsInitBytes)
    CliExtProtocol onExit mutantPl mainCtx m realCrypto.F realPqxdhPrims.K mutPopsTier1a abortPre := by
  intro onExit tp m mainCtx abortPre
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
    Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have ext0 := cliExtProtocol_of_nonProtocol
    (ExtraCtx := emp) (allowExcuse := False) (allowVerifyMac := False)
    (spqrRecvTerm := spqrRecvTermForged)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantHplFmt mutantRuntimeSatisfies mutantWireSatisfies {} {}
    mutantCliBinTlsLayout rfl
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
    mutantCliBin_protocolCodecsCore_ok mutantCliBin_protocolSession_ok
    mutantCliBin_pqxdhCanon_ok mutantCliBin_edwardsTorsionFree_ok
    mutantCliBin_protocolRatchetPqxdh_ok mutantCliBin_setSessionState_ok
    mutantCliBin_findRecvChain_ok mutantCliBin_ratchetPanicLoc_ok
    mutantCliBin_runtimeFmt_loaded_ok
    (fun h => False.elim h)
    (fun h => False.elim h)
    (fun paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa =>
      cli_spqr_initial_state_b2a_bounded_of_nonProtocol mutantCliBinFullPlacement
        mutantRuntimeSatisfies i Q sp0 γ hstatic mainCtx_to_maxLogOff hm_ctx
        1572864 384 (by decide) (by decide)
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)
    (fun paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol mutantCliBinFullPlacement
        mutantRuntimeSatisfies i Q sp0 γ hstatic mainCtx_to_maxLogOff hm_ctx
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa)
    (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
      cli_spqr_recv_forged_no_excuse_of_nonProtocol mutantCliBinFullPlacement
        i Q sp0 γ hstatic hm_ctx stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
    (fun h => False.elim h)
  have hbb : AbiCallOk onExit
      (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.subtleBlackBoxHpkeSym)
      mainCtx LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.subtleBlackBoxU8Spec :=
    AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (mutantWireSatisfies.subtle_black_box_u8_ok (nonProtocol_to_wire hstatic))
  have hsha256 := mut_sha256_compress_tier1a_ok (sp0 := sp0) (i := i) (Q := Q)
    (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) mutantCliBinFullPlacement hstatic
  have hms := cli_memset_uninit_of_nonProtocol (onExit := onExit) mutantCliBinFullPlacement hstatic
  exact
    { ext0 with
      mkg_generate_keys_ok := fun _ => cli_mkg_generate_keys_of_ctx
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
        (mutantCliBin_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen)
      signal_msg_verify_mac_ok := fun _ sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa haddr => by
        by_cases hsmA : smA = sm.addresses
        · subst hsmA
          have hcore := Entails.trans hload_proj mutantCliBin_protocolCoreSubCtxs_ok.core
          have hcrypto_ctx := Entails.trans hload_proj mutantCliBin_protocolCoreSubCtxs_ok.crypto
          have hcode_mut := Entails.trans hload_proj mutantCliBin_mutVerifyMac_loaded_ok
          have hcm_code := Entails.trans hload_proj mutantCliBin_computeMac_loaded_ok
          have hsa_code := Entails.trans hload_proj mutantCliBin_serializeAddresses_loaded_ok
          have hrt_ctx := nonProtocol_to_runtime hstatic
          have hp_le : verifyMacPhysNeed ≤ mutPopsTier1a.callPhys := by
            dsimp only [mutPopsTier1a, cliProtocolOpsWith, cliProtocolOps]; decide
          have hs_le : verifyMacSlotsNeed ≤ mutPopsTier1a.callSlots := by
            dsimp only [mutPopsTier1a, cliProtocolOpsWith, cliProtocolOps]; decide
          have hstk_le : verifyMacStackNeed m ≤ mutPopsTier1a.callStack := by
            have hm1 := m.mallocStackNeed_le
            have hm2 := m.reallocStackNeed_le
            have hm3 := m.freeStackNeed_le
            simp only [verifyMacStackNeed, mutPopsTier1a, cliProtocolOpsWith, cliProtocolOps, Nat.max_def]
            split_ifs <;> omega
          exact mutant_verify_mac_sym_ok realCrypto.F m sretPtr smPtr sAddr rAddr sIk rIk mPtr
            dqSm dqS dqR dqM sm sm.addresses addrOwn serA sik rik mk pa sa
            mutPopsTier1a.callPhys mutPopsTier1a.callSlots mutPopsTier1a.callStack
            (fun _ hne => by
              obtain ⟨dqSa, dqRa, sName, rName, sDev, rDev, hser, hown⟩ := haddr (Or.inr hne)
              rw [hown]
              refine Entails.trans ?_ (sepExists_intro _ dqSa)
              refine Entails.trans ?_ (sepExists_intro _ dqRa)
              refine Entails.trans ?_ (sepExists_intro _ sName)
              refine Entails.trans ?_ (sepExists_intro _ rName)
              refine Entails.trans ?_ (sepExists_intro _ sDev)
              refine Entails.trans ?_ (sepExists_intro _ rDev)
              have hwand : (emp : SepProp) ⊢
                  ((LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block rAddr dqRa rName rDev) -∗
                  (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :=
                AtomSep.sepImp_intro (by rw [AtomSep.emp_sepConj]; exact Entails.rfl)
              exact pure_sepConj_intro_left hser
                (Entails.trans (by rw [sepConj_emp]; exact Entails.rfl)
                  (Entails.trans (sepConj_mono_right _ hwand) (by sep_perm))))
            mutantCliBinFullPlacement.protocolFull.core mutantRuntimeSatisfies ext0.wire
            hcore hcrypto_ctx hcode_mut hcm_code hsa_code mainCtx_to_maxLogOff hrt_ctx hm_ctx
            hbb hsha256 hmc hms
            mut_verify_mac_sym_eq mut_compute_mac_addr_eq mut_serialize_addrs_addr_eq
            mut_verify_mac_no_veneer hp_le hs_le hstk_le
        · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [signalMessageVerifyMacSpec]
          refine LibsignalBinary.Proofs.Cli.ParseAlloc.reaches_pure_4th
            fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ =>
              False.elim (hsmA hEq) }

private theorem mut_extStoresSpqr_tier1a_holds {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (mutantCliBinLoadedCtx ∗ emp)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv mutantPl Q tp mutantCliBinPtTlsInitBytes)
    CliParseExtDeps onExit mutantPl mainCtx m ∧
    CliStoresExtDeps onExit mutantPl mainCtx m mutSopsTier1a.sessDec mutSopsTier1a.sessEnc
      mutSopsTier1a.sessDeserBounded mutSopsTier1a.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots ∧
    CliExtStoresSpqr onExit mutantPl mainCtx m realCrypto.F realPqxdhPrims.K mutPopsTier1a mutSopsTier1a abortPre := by
  intro onExit tp m mainCtx abortPre
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic := Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx mutantPl := nonProtocol_to_cliAll hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx mutantPl := nonProtocol_to_runtime hstatic
  have hw_ctx : mainCtx ⊢ WireLoadedCtx mutantPl := nonProtocol_to_wire hstatic
  have hio_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx mutantPl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hpw := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
  have hdv := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
  have hpExt : CliParseExtDeps onExit mutantPl mainCtx m :=
    { runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx
      mallocCtx := hm_ctx
      wire := hpw
      decode_varint_slow_ok := hdv
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          mutantHplStart.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
          mutantHplStart.cliAll.io hio_ctx hm_ctx }
  have hsExt : CliStoresExtDeps onExit mutantPl mainCtx m mutSopsTier1a.sessDec mutSopsTier1a.sessEnc
      mutSopsTier1a.sessDeserBounded mutSopsTier1a.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx
      mallocCtx := hm_ctx
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          mutantHplStart.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
          mutantHplStart.cliAll.io hio_ctx hm_ctx
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantCliBin_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
      session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
        mutantCliBin_sessionSerialize_ok
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok }
  have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
    mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
    (mainCtx_to_loaded mutantCliBin_cliStoresDirPut_ok) hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx)
    (fun s sP dq bs pa sa hne =>
      LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
        mutantHplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    mutantHplStart.cliAll.stores mutantCliBinFullPlacement.cliStoresSyms
    (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra
    (LibsignalBinary.Proofs.Cli.MainDeps.storesPollStack_le m)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨hpExt, hsExt,
    { runtime := mutantRuntimeSatisfies, runtimeCtx := hrt_ctx
      wire := mutantWireSatisfies, wireCtx := hw_ctx
      decode_varint_slow_ok := hdv
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol
        (ExtraCtx := emp) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantHplFmt mutantRuntimeSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_runtimeFmt_loaded_ok
        mutantCliBin_protocolCoreSubCtxs_ok.fmtPrimary
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session, vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp, vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity, vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity, vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk, vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk, vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok, store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok, get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok, is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok, get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok, remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok, mark_kpk_ok := hstores.mark_kpk_ok
      poll_load_session_ok := hstores.poll_load_session_ok
      poll_store_session_ok := hstores.poll_store_session_ok trivial
      poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
      poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
      poll_save_identity_ok := hstores.poll_save_identity_ok trivial
      poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
      poll_get_identity_ok := hstores.poll_get_identity_ok
      poll_get_spk_ok := hstores.poll_get_spk_ok
      poll_get_opk_ok := hstores.poll_get_opk_ok
      poll_remove_opk_ok := hstores.poll_remove_opk_ok trivial
      poll_get_kpk_ok := hstores.poll_get_kpk_ok
      poll_mark_kpk_ok := hstores.poll_mark_kpk_ok trivial
      otr_encrypt_coins_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        apply AbiCallOk.of_exact_stack; intro rb _
        dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.otrEncryptCoinsSpec]
        exact LibsignalBinary.Proofs.Cli.ParseAlloc.reaches_pure_4th
          fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ => False.elim hf
      otr_encrypt_coins_stuck := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ hvalid _ _ _ => False.elim hvalid
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvalid _ _ _ _ => False.elim hvalid
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
        absurd (spqr_recv_forged_not_panic hterm) (by rw [hpan]; decide) }⟩

private def mutValidArgvOfCmd : Cmd → LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv
  | .init peer b => .init peer.text b
  | .send peer => .send peer.text
  | .recv peer => .recv peer.text
  | .keygen me _ => .send me.text

private theorem mutValidArgvOfCmd_props (cmd : Cmd) (stdin : List (BitVec 8))
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n) :
    (mutValidArgvOfCmd cmd).rawArgs = cmd.argv ∧
    (mutValidArgvOfCmd cmd).addrBytes = cmdAddrBytes cmd ∧
    LibsignalBinary.Proofs.Cli.MainExec.validEffInput (mutValidArgvOfCmd cmd) stdin = cmdEffInput cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap (mutValidArgvOfCmd cmd) stdin = cmdWithinStdinCap cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validIsSend (mutValidArgvOfCmd cmd) = cmdIsSend cmd ∧
    (∀ pn pd, (mutValidArgvOfCmd cmd).toCallVal pn pd = cmdToCallVal cmd pn pd) := by
  cases cmd with
  | init _ _ | send _ | recv _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | keygen me n => exact absurd rfl (hnot_kg me n)

private theorem mut_list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private def mutCliExecTarget
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (tree0 : FsTree) (coins origStdin : List (BitVec 8)) :
    List (BitVec 8) × FsTree × Bool :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => ([], tree0, false)
  | some (pn, pd) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ CryptoVerification.SignalSession.maxPlaintextBytes < origStdin.length then
        ([], tree0, false)
      else match re tree0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | .panic => ([], tree0, true)
        | .err => ([], tree0, false)
        | .ok (st', out) => (out, commitStoresTree tree0 st', false)
    else ([], tree0, false)

private theorem mut_cliAbort_pre_align
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8))
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin))
    (abortEnv : SepProp) (herr_stream : abortEnv ⊢ stderrStream []) :
    let v := mutValidArgvOfCmd cmd
    abortEnv ⊢
      (if LibsignalBinary.Proofs.Cli.MainExecMain3.cliMainWillPanic re v fs0.tree (some coins) origStdin
        then ⌜Q .aborted⌝ ∗ abortEnv else stderrStream []) := by
  dsimp only
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd origStdin hnot_kg
  unfold LibsignalBinary.Proofs.Cli.MainExecMain3.cliMainWillPanic; dsimp only [Option.getD]
  rw [hv_addr, hv_win, hv_send, hv_eff]
  unfold cliExecEval at hQ
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]; exact herr_stream
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; simp only [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · rcases hcap with ⟨hc1, hc2⟩
      by_cases hover : cmdIsSend cmd = true ∧ CryptoVerification.SignalSession.maxPlaintextBytes < origStdin.length
      · have h2 : LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        simp only [hc1, hc2, hover.1, h2, decide_true, Bool.true_and,
          Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact herr_stream
      · have hn2 : ¬ (cmdIsSend cmd = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := hover
        have hsend_b : (cmdIsSend cmd && decide (LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length)) = false := by
          cases hb : cmdIsSend cmd <;> simp [hb] at hn2 ⊢; exact hn2
        simp only [hc1, hc2, hover, hsend_b, decide_true, Bool.true_and,
          Bool.not_false, ↓reduceIte] at hQ ⊢
        cases hre : re fs0.tree.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | panic =>
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .panic := hre
          rw [hre'] at hQ; simp only [HrmEval.isPanic, ↓reduceIte]
          exact pure_sepConj_intro_left hQ Entails.rfl
        | err | ok _ =>
          simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; exact herr_stream
    · have hcap_b : (decide (coins.length ≤ FILE_CAP) && cmdWithinStdinCap cmd origStdin) = false := by
        by_cases hc1 : coins.length ≤ FILE_CAP
        · have hc2 : cmdWithinStdinCap cmd origStdin = false := by
            cases h : cmdWithinStdinCap cmd origStdin
            · rfl
            · exact False.elim (hcap ⟨hc1, h⟩)
          simp [hc1, hc2]
        · simp [hc1]
      simp only [hcap_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact herr_stream

private theorem mut_cliMainPost_align {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n) (fs0 : FsState)
    (coins origStdin : List (BitVec 8)) (pa sa : Nat) (rbOut : MachineRegs)
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin)) :
    let v := mutValidArgvOfCmd cmd
    let t := mutCliExecTarget re cmd fs0.tree coins origStdin
    (LibsignalBinary.Proofs.Cli.MainExec.cliMainPost m re rp rs v fs0.tree (some coins) origStdin
        [] [] pa sa rbOut ∗ emp ∗ emp) ⊢
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          Q (.exited code t.1 (fsViewOfEntries t.2.1.entries))⌝ ∗
        stdoutStream t.1 ∗ stderrStream [] ∗ fsTreeOwn .full t.2.1 := by
  dsimp only
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop :=
    pa - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys rp origStdin.length ≤ pa' ∧
    sa - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots rs origStdin.length ≤ sa' ∧
    rbOut.x0 = code
  have hmk : ∀ {Rest : SepProp} (code : Nat) (out : List (BitVec 8)) (tr : FsTree),
      code < 256 → rbOut.x0 = BitVec.ofNat 64 code →
      Q (.exited code out (fsView { fs0 with tree := tr })) →
      (Rest ⊢ stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) →
      Rest ⊢ ∃ₛ c : Nat,
        ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
          Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
        stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr :=
    fun code out tr hc hr hq hsp =>
      have hfv : fsView { fs0 with tree := tr } = fsViewOfEntries tr.entries :=
        fsView_eq_fsViewOfEntries { fs0 with tree := tr }
      Entails.trans hsp (Entails.trans
        (pure_sepConj_intro_left (And.intro hc (And.intro hr (hfv ▸ hq))) Entails.rfl)
        (sepExists_intro (fun c =>
          ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
            Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
          stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) code))
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd origStdin hnot_kg
  unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost; unfold cliExecEval at hQ
  dsimp only [Option.getD, List.nil_append]
  rw [hv_addr, hv_eff, hv_win, hv_send]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
      simp [mutCliExecTarget, haddr]
    rw [ht]; rw [haddr] at hQ; dsimp only at hQ ⊢
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
      (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
    exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · simp only [hcap.1, hcap.2, and_self, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      by_cases hover : cmdIsSend cmd = true ∧ CryptoVerification.SignalSession.maxPlaintextBytes < origStdin.length
      · have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
          simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover.1, hover.2]
        have hover2 : LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        rw [ht]; simp only [hover.1, hover.2, hover2, and_self, ↓reduceIte] at hQ ⊢
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
      · have hnover' : ¬ (cmdIsSend cmd = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := hover
        simp only [hover, hnover', ↓reduceIte] at hQ ⊢
        cases hre : re fs0.tree.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | panic =>
          exact (AtomSep.sepConj_elim_left _ _).trans (false_elim _)
        | err =>
          have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
            simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .err := hre
          rw [ht]; rw [hre'] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
            (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
        | ok val =>
          rcases val with ⟨st', out⟩
          have ht : mutCliExecTarget re cmd fs0.tree coins origStdin =
              (out, commitStoresTree fs0.tree st', false) := by
            simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .ok (st', out) := hre
          rw [ht]; rw [hre'] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 0#64 pa' sa'⌝ ∗
            (stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full (commitStoresTree fs0.tree st'))) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
            hmk 0 out (commitStoresTree fs0.tree st') (by decide) hr0 hQ Entails.rfl
    · have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
        simp [mutCliExecTarget, haddr, hcap]
      rw [ht]; simp only [hcap, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl

set_option maxHeartbeats 400000 in
/-- Unconditional (`0`-excuse) real-ELF `cliRun mutantCliElfImage i = some ...` adequacy for
`mutHopsTier1a` via `MutantStartup.cli_mutant_runsTo_of_main_gib2`. -/
private theorem mut_cli_run_tier1a_adequacy
    (i : Inputs) (cmd : Cmd) (coins : List (BitVec 8))
    (hargv : i.argv = cmd.argv)
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, CryptoVerification.SignalSession.LoadablePath d)
    (hfiles : ∀ f ∈ i.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f)
    (hcoins_ent : (initFsState (cliProcessInputs i)).entries
      (normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
      some (.file coins))
    (hpre : cliExecPre (cliRunDom mutHopsTier1a) (cliRunEval mutHopsTier1a) cmd
      (initFsState (cliProcessInputs i)).tree coins i.stdin) :
    let fs0 := initFsState (cliProcessInputs i)
    cliRun mutantCliElfImage i =
      some (cliExecEval (cliRunEval mutHopsTier1a) cmd fs0 coins i.stdin) := by
  intro fs0
  let t := mutCliExecTarget (cliRunEval mutHopsTier1a) cmd fs0.tree coins i.stdin
  let o0 : Outcome := cliExecEval (cliRunEval mutHopsTier1a) cmd fs0 coins i.stdin
  let Q0 : Outcome → Prop := (· = o0)
  have hQ0 : Q0 o0 := rfl
  obtain ⟨_, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := mutantCliElfImage_spec_all
  refine (cli_mutant_runsTo_of_main_gib2 (o := o0)
    (finalOut := t.1) (finalTree := t.2.1) mutantCliBinStartupPlacement
    mutantCliBinTlsLayout hwf hentry hphdr hphent hphnum hbrk hascii hfit hdirs hfiles
    (fun s0 hload => mutantCliBin_carve_static mutantCliElfImage_parse hload)
    mutantCliBin_core_loaded_ok mutantCliBin_startupCli_loaded_ok mutantCliBin_writable_ok ?_).2
  intro s0 hload γ lseFlag featWord _hnz
  let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 mutantHplStart s0.sp i Q0 0x200040#64 9 γ
  let mainCtx := CliMainStartupCtx m (mutantCliBinLoadedCtx ∗ emp)
    s0.sp i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
  let abortEnv := CliAbortEnv mutantPl tp mutantCliBinPtTlsInitBytes
  let abortTidEnv := CliAbortTidEnv mutantPl Q0 tp mutantCliBinPtTlsInitBytes
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic := Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx mutantPl := nonProtocol_to_cliAll hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx mutantPl := nonProtocol_to_runtime hstatic
  have hw_ctx : mainCtx ⊢ WireLoadedCtx mutantPl := nonProtocol_to_wire hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hextP := mut_extProtocol_tier1a_holds (sp0 := s0.sp) (i := i) (Q := Q0) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
  obtain ⟨hpExt, hsExt, hs⟩ := mut_extStoresSpqr_tier1a_holds (sp0 := s0.sp) (i := i) (Q := Q0)
    (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    mutantHplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
  obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m mutPopsTier1a mutSopsTier1a
  have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliHrm_loaded_ok
  have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliHandshakeInit_loaded_ok
  have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliTryDecrypt_loaded_ok
  have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
      (fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out) mutantPl mainCtx m :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
        mutantCliBinFullPlacement.mallocng _ _ _ _ _ 0#8 γ
        mutantHplStart.cliAll.hrm mutantWireSatisfies hhrm_ctx
        hw_ctx hrt_ctx hm_ctx)
      (cliShaHwStorageInv mutantPl) mutantHplStart.cliAll.hrm mutantWireSatisfies hw_ctx hrt_ctx
  have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool
      (fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out) mutantPl mainCtx m :=
    LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
        mutantCliBinFullPlacement.mallocng _ _ _ _ _ 0#8 γ
        mutantHplStart.cliAll.hrm hhrm_ctx hrt_ctx hm_ctx)
      (cliShaHwStorageInv mutantPl)
  have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
    realCrypto.F realPqxdhPrims.K mutPopsTier1a mutSopsTier1a mutHopsTier1a (CliAbortRunEnv abortTidEnv)
    mutantHplStart.cliAll.hrm mutantCliBinFullPlacement.ndef_memcpy
    hhrm_ctx hhinit_ctx htry_ctx hm_ctx hextP hs
    (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (Nat.le_refl _) (Nat.le_refl _) hstk_init
    (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
  have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
    realCrypto.F realPqxdhPrims.K mutPopsTier1a mutSopsTier1a mutHopsTier1a (CliAbortRunEnv abortTidEnv)
    mutantHplStart.cliAll.hrm mutantCliBinFullPlacement.ndef_memcpy
    hhrm_ctx htry_ctx hm_ctx hextP hs
    (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
  have hrm : CliHrmContracts (fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out)
      mutantPl mainCtx m mutHopsTier1a (CliAbortRunEnv abortTidEnv) :=
    ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
  have hmain_deps : MainCalleeDeps (fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out)
      mutantPl mainCtx m
      (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHopsTier1a))
      (cliRunEval mutHopsTier1a) (cliRunPhys mutPopsTier1a mutHopsTier1a)
      (cliRunSlots mutPopsTier1a mutHopsTier1a)
      (cliRunStack m mutPopsTier1a mutHopsTier1a) (CliAbortRunEnv abortTidEnv) :=
    { placement := mutantHplStart.cliAll, loadedCtx := hcli_ctx
      mainCode := Entails.trans (nonProtocol_to_core hstatic)
        (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
              LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
      runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
      run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa =>
        LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m mutPopsTier1a mutHopsTier1a hextP hleaf hrm
          mutantHplStart.cliAll hcli_ctx hrt_ctx hm_ctx sr cp sp ip np di df dt ent c st inp tp pa sa }
  let v := mutValidArgvOfCmd cmd
  let pairs := transparentArgvPairs (cliInputs0 i)
  refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
      (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHopsTier1a))
      (cliRunEval mutHopsTier1a) (cliRunPhys mutPopsTier1a mutHopsTier1a)
      (cliRunSlots mutPopsTier1a mutHopsTier1a) (cliRunStack m mutPopsTier1a mutHopsTier1a)
      abortTidEnv (execveArgvPtr s0.sp) v pairs fs0.tree (some coins) i.stdin [] [] (2 ^ 30) 130800,
    true, emp,
    LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ?_,
    LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps
      (execveArgvPtr s0.sp) v pairs fs0.tree (some coins) i.stdin [] []
      (2 ^ 30) 130800 (cliAbortTidEnv_to_runEnv abortTidEnv),
    ?_, ?_⟩
  · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]; unfold mainStackNeed cliRunStack
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    change _ ≤ 6283264
    have hsm : 143152 + mutPopsTier1a.callStack + mutHrmStkTier1a ≤ 6283264 := cli_stack_main_le
    have hhs : mutHopsTier1a.hrmStack = mutHrmStkTier1a := rfl; rw [hhs]; omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    obtain ⟨hv_raw, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd i.stdin hnot_kg
    have hplen : pairs.length = v.rawArgs.length := by
      rw [hv_raw, ← hargv]; exact transparentArgvPairs_cliInputs0_length i
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k] :=
      fun k hk hk' => by
        rw [transparentArgvPairs_cliInputs0_snd i k hk]
        exact congrArg bytesOfString (mut_list_getElem_congr (hargv.trans hv_raw.symm) k
          (transparentArgvPairs_cliInputs0_length i ▸ hk) hk')
    have hpa_ok :
        LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys (cliRunPhys mutPopsTier1a mutHopsTier1a) i.stdin.length ≤
          2 ^ 30 :=
      mainValidPhys_default_le mutPopsTier1a mutSopsTier1a mutHrmStkTier1a cliOtrMaxPhys cli_otr_phys_le
        cli_phys_gib2_le i.stdin.length
    have hsa_ok :
        LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots (cliRunSlots mutPopsTier1a mutHopsTier1a) i.stdin.length ≤
          130800 :=
      mainValidSlots_default_le mutPopsTier1a mutSopsTier1a mutHrmStkTier1a cliOtrMaxSlots cli_otr_slots_le
        cli_slots_gib2_le i.stdin.length
    have hcoins_tv : LibsignalBinary.Proofs.Cli.MainExecMain2.CoinsTreeValid
        fs0.tree (some coins) := by
      have hstd := LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState
        (cliProcessInputs i)
      have hnorm : normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes) =
          ["coins"] := by decide
      have hstr : cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes = "coins" := by
        decide
      have hnorm' : normalizePath "coins" = ["coins"] := by decide
      have hcoins' : fs0.tree.entries ["coins"] = some (.file coins) :=
        hnorm ▸ hcoins_ent
      have hnd : fs0.tree.entries ["coins"] ≠ some .dir := by
        intro hd; rw [hcoins'] at hd; cases hd
      have hres := hstd.resolveAtPath_single (s := "coins")
        LibsignalBinary.Proofs.Cli.MainBridge2.validComp_rootFiles.2.2.2 hnd
      dsimp only [LibsignalBinary.Proofs.Cli.MainExecMain2.CoinsTreeValid]
      refine ⟨hcoins_ent, ?_, ?_⟩
      · rw [hstr, hnorm']; exact congrArg AtomSep.fsResolveTargetIno? hres
      · rw [hnorm]; exact (hstd.fsTreePathHasMode_file hcoins').1
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP →
        LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v i.stdin = true →
        ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
           LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < i.stdin.length) →
        LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHopsTier1a) fs0.tree
          (v.toCallVal pn pd) {} (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins ∧
        (∀ st' out, cliRunEval mutHopsTier1a fs0.entries (v.toCallVal pn pd) {}
          (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins = .ok (st', out) →
          CommitStoresValid fs0.tree st') := by
      intro pn pd had hcf hwin hnover
      have heff_le : (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin).length ≤ 2097152 := by
        have hgen : ∀ w : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv,
            LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap w i.stdin = true →
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput w i.stdin).length ≤ 2097152 := by
          intro w hw
          cases w <;> simp only [LibsignalBinary.Proofs.Cli.MainExec.validEffInput,
            LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, decide_eq_true_eq] at hw ⊢
          · decide
          · change i.stdin.length ≤ 1048576 at hw; omega
          · change i.stdin.length ≤ 1048576 at hw; omega
        exact hgen v hwin
      rw [hv_addr] at had; rw [hv_win] at hwin; rw [hv_send] at hnover; rw [hv_call, hv_eff]
      have hp := hpre pn pd had hcf hwin hnover
      exact ⟨⟨hv_eff ▸ heff_le, hp.1⟩, hp.2⟩
    rw [sepConj_emp]
    dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD, CliMainSpatialPre,
      VaGranularity.initSupply, ↓reduceIte]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, by rwa [hv_raw, ← hargv], by rwa [hv_raw, ← hargv], htail_bnd,
        hcoins_tv, hpa_ok, hsa_ok, hpre_v⟩ ?_
    have hfd_join : (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ⊢
        fdCredit (FsState.maxOpenFds - 3) := by
      rw [← fdCredit_add]; exact Entails.rfl
    have hab_al := mut_cliAbort_pre_align (cliRunEval mutHopsTier1a) cmd hnot_kg fs0 coins i.stdin hQ0
      abortEnv (by dsimp only [abortEnv, CliAbortEnv]; sep_cancel)
    refine Entails.trans (sepConj_mono
      (by sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init mutantPl]
          sep_rw [hfd_join]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn mutantPl 1#64 0 ∗
          stdinStream i.stdin ∗ CliHwStorageInv mutantPl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
          fsTreeOwn .full fs0.tree ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800) hab_al) ?_
    dsimp only [v, abortEnv, abortTidEnv, CliAbortTidEnv]
    repeat rw [AtomSep.sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    exact mut_cliMainPost_align m (cliRunEval mutHopsTier1a) (cliRunPhys mutPopsTier1a mutHopsTier1a)
      (cliRunSlots mutPopsTier1a mutHopsTier1a) cmd hnot_kg fs0 coins i.stdin (2 ^ 30) 130800 rb_out hQ0

/-! ## 3. Shared Forged-Whisper X25519 / CBC / Commit Helpers -/

private theorem forgedWhisper_x25519_ne_zero (sk : PrivateKey) :
    (x25519Ref sk.bytes forgedRatchetKey.bytes).toList ≠ List.replicate 32 0#8 := by
  let x : BitVec 256 := bytesToKey32 sk.bytes.toList
  have hreal := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519RealizesDh_realCrypto.1
  have hne_pt := hreal.dh_ne_zero x CryptoGames.RFC7748.x25519Dh.base hreal.base_ne_zero
  intro hzero
  apply hne_pt
  apply hreal.enc_injective
  have hhook := hreal.hook x CryptoGames.RFC7748.x25519Dh.base
  rw [hreal.enc_zero]
  have hsk_list : keyToBytes32 x = sk.bytes.toList :=
    LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 sk.bytes.2
  have hbase_list : CryptoGames.RFC7748.x25519EncPt CryptoGames.RFC7748.x25519Dh.base =
      forgedRatchetKey.bytes.toList := by
    have h1 : CryptoGames.RFC7748.x25519EncPt CryptoGames.RFC7748.x25519Dh.base =
        CryptoGames.CKA.x25519Base := hreal.enc_base
    have h2 : forgedRatchetKey.bytes.toList = CryptoGames.CKA.x25519Base := by decide
    exact h1.trans h2.symm
  have hvec_id : ∀ v : List.Vector (BitVec 8) 32,
      CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := fun v => by
    apply List.Vector.eq
    change (v.toList ++ List.replicate 32 0).take 32 = v.toList
    have hv : v.toList.length = 32 := v.2
    rw [List.take_append_of_le_length (by rw [hv]), List.take_of_length_le (by rw [hv])]
  rw [hsk_list, hbase_list] at hhook
  have hlhs : (x25519Ref (CryptoGames.Ratchet.LibsignalInst.vec32 sk.bytes.toList)
      (CryptoGames.Ratchet.LibsignalInst.vec32 forgedRatchetKey.bytes.toList)).toList =
      CryptoGames.RFC7748.x25519EncPt
        (CryptoGames.RFC7748.x25519Dh.dh x CryptoGames.RFC7748.x25519Dh.base) := hhook
  rw [hvec_id sk.bytes, hvec_id forgedRatchetKey.bytes] at hlhs
  rw [← hlhs, hzero]
  rfl

private theorem forgedWhisper_createChainEval_ok (rk : CryptoGames.LibsignalSession.RootKey)
    (ourPriv : PrivateKey) :
    ∃ rk' ck,
      mutPopsTier1a.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = .ok (keyToBytes32 rk', ck) ∧
      rootCreateChain realPEParams.C rk forgedRatchetKey ourPriv = .ok (rk', ck) := by
  have heq := cliProtocolFullLawsFor_holds.createChainEval_eq rk forgedRatchetKey ourPriv
  change mutPopsTier1a.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = _ at heq
  have hne := forgedWhisper_x25519_ne_zero ourPriv
  have hcr : ∃ rk1Bs ck,
      LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval realCrypto.F (keyToBytes32 rk)
        forgedRatchetKey ourPriv = .ok (rk1Bs, ck) := by
    unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  rcases hcr with ⟨rk1Bs, ck, hok⟩
  change mutPopsTier1a.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = .ok (rk1Bs, ck) at hok
  rw [hok] at heq
  cases hmod : rootCreateChain realCrypto rk forgedRatchetKey ourPriv with
  | error e => rw [hmod] at heq; cases heq
  | ok pair =>
    rcases pair with ⟨rk', ck'⟩
    rw [hmod] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨hrk_eq, hck_eq⟩
    subst hck_eq
    exact ⟨rk', ck, by rw [hok, hrk_eq], hmod⟩

private theorem commitStoresValid_replace_session_bytes
    {tree : FsTree} {rName sKey : List (BitVec 8)}
    {ikBs rec1 rec2 : List (BitVec 8)}
    (h1 : CommitStoresValid tree
      { identityOwn := [], identityPeers := [(rName, ikBs)], signed := [],
        kyberOneTime := [], kyberLastResort := [], oneTime := [],
        sessions := [(sKey, rec1)], pubDir := [] })
    (hlen2 : rec2.length ≤ FS_SAFE_MAX_FILESIZE) :
    CommitStoresValid tree
      { identityOwn := [], identityPeers := [(rName, ikBs)], signed := [],
        kyberOneTime := [], kyberLastResort := [], oneTime := [],
        sessions := [(sKey, rec2)], pubDir := [] } := by
  rcases h1 with ⟨htot, h0, h1p, h2, h3, h4, h5, h6, h7⟩
  refine ⟨htot, h0, h1p, h2, h3, h4, h5, ?_, h7⟩
  rcases h6 with ⟨⟨hk1, hk2, hk3, hk4, hk5, _, hk7, hk8⟩, _⟩
  exact ⟨⟨hk1, hk2, hk3, hk4, hk5, hlen2, hk7, hk8⟩, trivial⟩

private theorem mut_exec_bind {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s' := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.run, ExceptT.run, ExceptT.mk]
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (pure a : CryptoGames.LibsignalSession.Mut σ α) s =
      (.ok a, s) := rfl

private theorem mut_exec_throw {σ α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (throw e : CryptoGames.LibsignalSession.Mut σ α) s =
      (.error e, s) := rfl

private theorem mut_exec_liftE {σ α : Type}
    (r : Except CryptoGames.LibsignalSession.SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.liftE r) s = (r, s) := by
  cases r <;> rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s =
      (.ok s, s) := rfl

private theorem mut_exec_set {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (set s' : CryptoGames.LibsignalSession.Mut σ PUnit) s =
      (.ok (), s') := rfl

private theorem mut_exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (modifyGet f : CryptoGames.LibsignalSession.Mut σ α) s =
      (.ok (f s).1, (f s).2) := rfl

private theorem mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (modify f : CryptoGames.LibsignalSession.Mut σ PUnit) s =
      (.ok (), f s) := rfl

private theorem mut_exec_zoom {σ τ α : Type} (proj : σ → τ) (inj : σ → τ → σ)
    (m : CryptoGames.LibsignalSession.Mut τ α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.zoom proj inj m) s =
      let p := CryptoGames.LibsignalSession.Mut.exec m (proj s)
      (p.1, inj s p.2) := by
  unfold CryptoGames.LibsignalSession.zoom
  rw [mut_exec_bind, mut_exec_get]; dsimp only
  rw [mut_exec_bind, mut_exec_set]; dsimp only
  rw [mut_exec_liftE]

/-! ## 4. Unconditional (`0`-Excuse) Tier 1a Real-ELF Refutation -/

set_option maxHeartbeats 600000 in
/-- **Unconditional (`0`-excuse) Real-ELF Tier 1a Disproof (`BinaryRefinementRefuted`):**
refutes `CliPqxdhBinaryCorrect mutantCliElfBytes` with zero cryptographic or `SampleNTT`
assumptions. -/
theorem mutantCliElf_tier1a : BinaryRefinementRefuted mutantCliElfBytes := by
  refine binaryRefinementRefuted_of_not_correct mutantCliElfImage_parse fun hCorr => ?_
  let aA := partyAddress .A
  let aB := partyAddress .B
  have hpair := validAddressPair_partyAddress
  obtain ⟨X, st0, b, t, x, g, hdom0, hA0, _hpeer0, _hs_none0, hist, _hpq⟩ :=
    exists_initiated_pqParty_realPEParams
  have hR : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor
      realPEParams aA aB st0.me x g :=
    .initiate X .A st0.me b t x g hist
  have hinit_fields : ∃ (dk : SignalPqxdh.DRKey) (sc : CryptoGames.LibsignalSession.SenderChain),
      g.party = .A ∧
      g.session.sessionVersion = 4#32 ∧
      g.session.remoteIdentity = some ⟨⟨b.idPub⟩⟩ ∧
      g.session.senderChain = some sc ∧
      g.session.receiverChains =
        [⟨⟨b.spkPub⟩, some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }, []⟩] ∧
      g.session.pqRatchetState =
        (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) := by
    unfold initiateState at hist
    cases hik : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
        (initiateInput realPEParams st0.me b t) with
    | none => simp [hik] at hist
    | some pair =>
      rcases pair with ⟨dk, _⟩
      simp only [hik] at hist
      cases his : initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
            ⟨(keyPairOf realPEParams.C st0.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
            (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) with
      | error _ => simp [his] at hist
      | ok sess =>
        simp only [his, Option.some.injEq, Prod.mk.injEq] at hist
        rcases hist with ⟨_, hg_eq⟩
        subst hg_eq
        unfold initializeInitiatorSession at his
        simp only [Bind.bind, Except.bind] at his
        cases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
            (KeyPair.generate realPEParams.C (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
        | error _ => simp [hrc] at his
        | ok pair2 =>
          rcases pair2 with ⟨rk2, ck2⟩
          simp only [hrc, Pure.pure, Except.pure, Except.ok.injEq] at his
          subst his
          dsimp only [CryptoGames.LibsignalSession.SessionState.setUnacknowledgedPreKeyMessage,
            CryptoGames.LibsignalSession.SessionState.setSenderChain,
            CryptoGames.LibsignalSession.SessionState.addReceiverChain,
            CryptoGames.LibsignalSession.SessionState.new]
          exact ⟨dk, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hinit_fields with ⟨dk, sc, hg_party, hsv4, hrem0, hsc_eq, hrcs_eq, hpqr_init⟩
  let st1 : PqParty := { st0 with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }
  have hdom0For := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom0
  have hrec_le0 := LibsignalBinary.Proofs.Cli.MainBridge3.reachPqFor_encodeRecord_le_1209331_of_eq hR rfl
  have hdomStFor : LibsignalBinary.Proofs.Cli.AddressParamDefs.PqxdhPartyInSpecDomainFor
      realPEParams aA aB st1 := by
    refine ⟨?_, ?_, hdom0For.2.2.1, hdom0For.2.2.2.1, hdom0For.2.2.2.2.1, hdom0For.2.2.2.2.2⟩
    · intro x' g' hs'
      simp only [st1, Option.some.injEq, Prod.mk.injEq] at hs'
      rcases hs' with ⟨rfl, rfl⟩
      exact ⟨⟨g, hR, rfl, rfl⟩, hg_party.trans hA0.symm, by omega⟩
    · intro f hf
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
      simp only [st1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf)
      · rcases hf with rfl | rfl | rfl <;>
          exact hdom0For.2.1 _ (by
            unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
            dsimp only [aA, aB]
            simp only [List.mem_append, List.mem_cons, true_or, or_true])
      · subst hf
        refine ⟨by simp [IdentityKey.serialize, PublicKey.serialize], fun _ => by
          simp [IdentityKey.serialize, PublicKey.serialize, CryptoVerification.SignalSession.fileCapBytes]⟩
      · subst hf
        refine ⟨by dsimp only; omega, fun _ => by
          dsimp only; unfold CryptoVerification.SignalSession.fileCapBytes; omega⟩
      · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
      · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
      · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
      · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
  have hdomSt1 : PqxdhPartyInSpecDomain realPEParams st1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdomStFor
  -- Pick an 8-byte MAC tag `mac` rejected by honest `SignalMessage.verifyMac` (2-tag pigeonhole,
  -- zero SHA-256 kernel evaluation).
  let vStar := forgedWhisperWinByte g.session
  let expectedMac : List (BitVec 8) :=
    computeMac realCrypto.F ⟨⟨b.idPub⟩⟩ g.session.localIdentity
      (((forgedWhisperChainKey g.session).messageKeys realCrypto.F).generateKeys realCrypto.F none).macKey
      (forgedWhisperContent vStar)
  have hpigeon : ∃ mac : List (BitVec 8), mac.length = 8 ∧ (expectedMac == mac) = false := by
    by_cases h0 : (expectedMac == List.replicate 8 0#8) = false
    · exact ⟨List.replicate 8 0#8, by decide, h0⟩
    · have heq0 : expectedMac = List.replicate 8 0#8 :=
        beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h0)
      refine ⟨1#8 :: List.replicate 7 0#8, by decide, ?_⟩
      rw [heq0]; decide
  rcases hpigeon with ⟨mac, hmac_len, hmac_ne⟩
  let body := forgedWhisperBodyWithMac vStar mac
  let sm := forgedSignalMessageWithMac vStar mac
  have htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm :=
    forgedWhisperBodyWithMac_tryFrom vStar hmac_len
  let rc : BitVec 256 := 0#256
  let cmd := Cmd.recv (addrOfParty aA aB st1.party.other)
  let i₁ := pqRecvInputsFor realPEParams aA aB st1 (wireWhisper :: body) rc
  have hi₁_eq : pqRecvInputs realPEParams st1 (wireWhisper :: body) rc = i₁ :=
    (pqRecvInputsFor_partyAddress realPEParams st1 (wireWhisper :: body) rc).symm
  let fs1 := initFsState (cliProcessInputs i₁)
  let rName := bytesOfString (addrOfParty aA aB st1.party.other).name
  let rDev := BitVec.ofNat 8 (addrOfParty aA aB st1.party.other).device
  let lName := bytesOfString (addrOfParty aA aB st1.party).name
  let lDev := BitVec.ofNat 8 (addrOfParty aA aB st1.party).device
  have hbody_len : body.length = 87 := forgedWhisperBodyWithMac_length vStar hmac_len
  have hcap_in : (wireWhisper :: body).length ≤ stdinCapBytes := by
    rw [List.length_cons, hbody_len]; decide
  -- (A) Prove the mutant ELF unconditionally accepts `i₁` with `exit 0`.
  have hMutAcc : ∃ pt fs', cliRun mutantCliElfImage i₁ = some (.exited 0 pt fs') := by
    have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st1)
      (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair
      nil_dirs_bundle bundleFlat_nil
    have hres_own := (storesEval_pqInputsFor hpair hdomStFor (cmd := cmd)
      (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
      nil_dirs_bundle bundleFlat_nil).1
    have hload_s := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomStFor
      (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
      nil_dirs_bundle bundleFlat_nil
    have hpeer := (storesEval_pqInputsFor hpair hdomStFor (cmd := cmd)
      (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
      nil_dirs_bundle bundleFlat_nil).2.2.2.1
    have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
      have hlen36 : (bytesOfString (addrOfParty aA aB Q).name).length = 36 := by
        unfold bytesOfString
        simp only [List.length_map]
        exact LibsignalBinary.Proofs.Cli.AddressParamDefs.isAciUuid_length
          (validCliAddress_of_pair hpair Q).1
      omega
    have hlaws := cliProtocolFullLawsFor_holds
    have hb := LibsignalBinary.Proofs.Cli.MainBridge3.reachPqFor_session_clone_bounds hR rfl
    have inv := LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_invCli hR
    have hdom_dec : LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalDom
        realCrypto.F realPqxdhPrims.K mutPopsTier1a mutSopsTier1a fs1.tree sm
        rName rDev lName lDev [] [] [] (keyToBytes32 rc) := by
      obtain ⟨hser, hser9, hct_le, hpq_le⟩ :=
        LibsignalBinary.Proofs.Cli.MainBridge5.signalMessage_tryFrom_bounds htf
      have hcap_val : stdinCapBytes = 1048576 := rfl
      refine ⟨hp_len _, hp_len _,
        LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
          (validCliAddress_of_pair hpair _),
        LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
          (validCliAddress_of_pair hpair _),
        by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega,
        by rw [hser]; omega,
        ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st1.party.other)
          (validCliAddress_of_pair hpair st1.party.other) [] nofun,
        ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st1.party.other)
          (validCliAddress_of_pair hpair st1.party.other) [] nofun,
        by decide, by decide, fun bs hg hne => by
          dsimp only [fs1, i₁, rName, rDev, pqRecvInputsFor] at hg
          exact sessDeserBounded_pqInputsFor (cmd := cmd) (coins := keyToBytes32 rc)
            (stdin := wireWhisper :: body) hlaws hpair hdomStFor nil_dirs_bundle bundleFlat_nil hg hne,
        ?_⟩
      intro prev curr hls
      have hls' := hload_s.symm.trans hls
      simp only [Option.map, Option.some.injEq] at hls'
      rcases hls' with ⟨rfl, rfl⟩
      have htr_seed : ∀ selfS tr, mutPopsTier1a.trExtract (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr →
          RcsSeedInv tr.ratchet.receiverChains ∧
          LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
            realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
        obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
        exact ⟨⟨hrcs_tr ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr] at hrc_c
          exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
          hpqr_tr ▸ LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨hb.1, hb.2.1, hb.2.2.1, trivial, trivial, fun pt sd'' rik hev =>
        hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
          (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt
            (sessionDataParts_reachPqFor hR rfl) htr_seed hlaws.consumeMkEval_eq hev)),
        fun selfS tr htr => ?_⟩
      obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      have _ : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ inv.receiverChains_len
      have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet :=
        chainsOk_of_rcsSeedInv (htr_seed selfS tr htr).1
      refine ⟨hb.2.2.2.2.2.2.1, by
          dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
          rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨g.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetIsSelfSend
          cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
              (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).localIdentityPublic
          · rfl
          · split_ifs
            · rfl
            · cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
                  (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic
              · rfl
              · exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair st1.party _ _),
        fun rs1 ck hst => (LibsignalBinary.Proofs.Cli.MainBridge3.chainsOk_of_ratEvalDhRatchetStep hok_tr hst).2,
        by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (htr_seed selfS tr htr).2, by omega,
        fun rc_ch hrc_ch mkg hmkg => by
          rw [hrcs_tr] at hrc_ch
          have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32],
        Or.inr ⟨⟨bytesToKey32 (ofU8 dk.pqrKey), hpqr_tr.trans hpqr_init⟩, rfl⟩,
        trivial, trivial, trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    have hev_dec : ∃ pt sd'',
        LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalEval
          realCrypto.F realPqxdhPrims.K mutPopsTier1a mutSopsTier1a fs1.entries sm
          rName rDev lName lDev [] [] [] (keyToBytes32 rc) =
          .ok (pt, [], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
            [(addressTextBytes rName rDev, encodeRecordStructure [] (some sd''))]) ∧
        (encodeRecordStructure [] (some sd'')).length ≤ FS_SAFE_MAX_FILESIZE := by
      unfold LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalEval
      have hload_s' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
          mutSopsTier1a.sessDec fs1.entries [] rName rDev =
          some (some ([], some (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)))) :=
        hload_s
      rw [hload_s']; dsimp only
      have hsd_sv : (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).sessionVersion = 4#32 := by
        dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]; exact hsv4
      rw [hsd_sv]
      have hver_f : ((if (4#32 == 0#32) = true then 2#32 else 4#32) != sm.messageVersion.zeroExtend 32) = false := by
        dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]; decide
      simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
      have htd : ∃ pt sd'',
          LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
            realCrypto.F realPqxdhPrims.K mutPopsTier1a
            (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
            sm rName rDev lName lDev (keyToBytes32 rc) = .ok (pt, sd'', ⟨⟨b.idPub⟩⟩) := by
        unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
        have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
            (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).localIdentityPublic =
            .ok g.session.localIdentity := decodeIdentityKey_serialize _
        have hrem_ne : (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
          dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
          rw [hrem0]; rfl
        have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
            (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic =
            .ok ⟨⟨b.idPub⟩⟩ := by
          dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
          rw [hrem0]; exact decodeIdentityKey_serialize _
        simp only [hloc_dec, hrem_ne, hrem_dec, Bool.false_eq_true, ↓reduceIte, Except.map]
        have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
            g.session.localIdentity lName ⟨⟨b.idPub⟩⟩ rName = false :=
          LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair st1.party _ _
        rw [hself_f]
        have htr_eq : mutPopsTier1a.trExtract
            (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) false =
            (CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session).1 :=
          hlaws.trExtract_false x g (reachPqFor_senderChainClamped hR)
        rw [htr_eq]
        have htr_ok : ∃ tr, (CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session).1 = .ok tr ∧
            tr.remoteIdentityKey = ⟨⟨b.idPub⟩⟩ ∧
            tr.pqrState = g.session.pqRatchetState ∧
            tr.ratchet = { rootKey := g.session.rootKey
                           previousCounter := g.session.previousCounter
                           senderChain := g.session.senderChain
                           receiverChains := g.session.receiverChains
                           maxForwardJumps := 25000 } := by
          have hex : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session =
              match g.session.remoteIdentity with
              | none => (.error (.invalidSessionStructure .missingRemoteIdentity),
                  { g.session with receiverChains := [], pqRatchetState := [] })
              | some rem => (.ok ⟨⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
                  g.session.previousCounter, 25000⟩, g.session.pqRatchetState, g.session.localIdentity, rem⟩,
                  { g.session with receiverChains := [], pqRatchetState := [] }) := by
            rcases g.session with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl
          rw [hex, hrem0]
          exact ⟨_, rfl, rfl, rfl, rfl⟩
        rcases htr_ok with ⟨tr, htr_val, htr_rem, htr_pqr, htr_rat⟩
        rw [htr_val]; dsimp only
        have htail : ∀ (rs1 : RatchetState) (recvCk : ChainKey),
            recvCk.index = 0#32 →
            recvCk = forgedWhisperChainKey g.session →
            (∃ idx c, rs1.findReceiverChainIndex forgedRatchetKey = some idx ∧
              rs1.receiverChains[idx]? = some c) →
            ∃ pt sd'',
               (let cmk := mutPopsTier1a.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1
                match cmk.1 with
                | .error .panic => HrmEval.panic
                | .error _ => HrmEval.err
                | .ok mkg =>
                  match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
                      tr.pqrState sm.pqRatchet with
                  | .error (.panic _) => HrmEval.panic
                  | .error (.err _) => HrmEval.err
                  | .ok rOut =>
                    match recvKeyToSalt? rOut.key with
                    | none => HrmEval.panic
                    | some salt =>
                      let mks := LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
                      let serAddrs :=
                        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses uuidTryParse
                          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
                      if !mutPopsTier1a.verifyMacEval realCrypto.F sm serAddrs
                          tr.remoteIdentityKey tr.localIdentityKey mks.macKey then HrmEval.err
                      else
                        match aesCbcDecrypt CryptoGames.AES256.aes256Dec
                            (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 mks.cipherKey))
                            (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
                        | none => HrmEval.err
                        | some pt =>
                          let tr' : TripleRatchet (List (BitVec 8)) :=
                            { tr with ratchet := cmk.2, pqrState := rOut.state }
                          let sd'' : ProtoSessionData :=
                            { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr'
                                (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) with
                              pendingPreKey := none
                              pendingKyberPreKey := none }
                          HrmEval.ok (pt, sd'', tr.remoteIdentityKey)) = .ok (pt, sd'', ⟨⟨b.idPub⟩⟩) := by
          intro rs1 recvCk hcmk_idx hck_eq hfind
          have hcmk : ∃ rs2,
              mutPopsTier1a.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1 =
              (.ok (recvCk.messageKeys realCrypto.F), rs2) := by
            rcases hfind with ⟨idx, c, hidx, hc⟩
            have hce : mutPopsTier1a.consumeMkEval = RatchetState.consumeMessageKey := hlaws.consumeMkEval_eq
            rw [hce]
            unfold RatchetState.consumeMessageKey
            dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
            rw [hcmk_idx]
            have hjump : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
            have hnot_lt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
            have hnext : ∃ ck', recvCk.nextChainKey realCrypto.F = .ok ck' := by
              unfold ChainKey.nextChainKey; rw [hcmk_idx]
              simp only [show (0#32 : BitVec 32) ≠ BitVec.allOnes 32 by decide, ↓reduceIte]
              exact ⟨_, rfl⟩
            rcases hnext with ⟨ck', hnext_eq⟩
            have hget : (getThe RatchetState : ExceptT CryptoGames.LibsignalSession.SignalProtocolError (StateM RatchetState) RatchetState) rs1 =
                (Except.ok rs1, rs1) := rfl
            have hset : ∀ s', (set s' : ExceptT CryptoGames.LibsignalSession.SignalProtocolError (StateM RatchetState) PUnit) rs1 =
                (Except.ok PUnit.unit, s') := fun _ => rfl
            simp only [hnot_lt, hjump, ↓reduceIte, Nat.not_lt_zero,
              get, MonadState.get, RatchetState.advanceChain,
              Pure.pure, Bind.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont,
              StateT.pure, ExceptT.pure, ExceptT.mk, CryptoGames.LibsignalSession.liftE,
              RatchetState.setReceiverChainKey, hget, hnext_eq, hidx, hc, hset]
            exact ⟨_, rfl⟩
          rcases hcmk with ⟨rs2, hcmk_eq⟩
          dsimp only; rw [hcmk_eq]; dsimp only
          obtain ⟨_, st', hspqr_ok, _⟩ := pqxdhSpqrSession_recv_forged_ok realPEParams (bytesToKey32 (ofU8 dk.pqrKey))
          have hspqr_eq : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
              tr.pqrState sm.pqRatchet = .ok { state := st', key := some [] } := by
            rw [htr_pqr, hpqr_init]; exact hspqr_ok
          rw [hspqr_eq]; dsimp only
          rw [CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?_some_nil]; dsimp only
          have hvm_true : mutPopsTier1a.verifyMacEval realCrypto.F sm
              (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses uuidTryParse
                rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
              tr.remoteIdentityKey tr.localIdentityKey
              (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                (.seed (recvCk.messageKeys realCrypto.F)) none).macKey = true := rfl
          rw [hvm_true]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hckey_eq : CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32
              (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                (.seed (recvCk.messageKeys realCrypto.F)) none).cipherKey) =
              forgedWhisperCipherKey g.session := by
            change CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32
              ((recvCk.messageKeys realCrypto.F).generateKeys realCrypto.F none).cipherKey) = _
            rw [bytesToKey_keyToBytes32, hck_eq]; rfl
          rw [hckey_eq, CryptoGames.CBC.bytesToBlock_blockToBytesLE]
          have hwin := aesCbcDecrypt_forgedCiphertext_winning realPEParams.C.D
            (forgedWhisperCipherKey g.session)
            (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
              (.seed (recvCk.messageKeys realCrypto.F)) none).iv
          obtain ⟨pt, hpt⟩ := Option.isSome_iff_exists.mp hwin
          have hpt' : aesCbcDecrypt CryptoGames.AES256.aes256Dec (forgedWhisperCipherKey g.session)
              (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                (.seed (recvCk.messageKeys realCrypto.F)) none).iv
              (forgedCiphertext vStar) = some pt := hpt
          dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
          rw [hpt', htr_rem]
          exact ⟨pt, _, rfl⟩
        by_cases hspk : (⟨b.spkPub⟩ : PublicKey) = forgedRatchetKey
        · have hfind_ok : tr.ratchet.findReceiverChainKey forgedRatchetKey =
              .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
            rw [htr_rat, hrcs_eq, hspk]
            unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
            simp
          have hfind_opt : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption =
              some (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
            dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]; rw [hfind_ok]; rfl
          rw [hfind_opt]; dsimp only
          have hck_eq : ({ key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 } : ChainKey) =
              forgedWhisperChainKey g.session := by
            unfold forgedWhisperChainKey
            have hf0 : ({ rootKey := g.session.rootKey
                          previousCounter := g.session.previousCounter
                          senderChain := g.session.senderChain
                          receiverChains := g.session.receiverChains
                          maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey =
                .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
              rw [hrcs_eq, hspk]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp
            dsimp only; rw [hf0]
          have hfind1 : ∃ idx c, tr.ratchet.findReceiverChainIndex forgedRatchetKey = some idx ∧
              tr.ratchet.receiverChains[idx]? = some c := by
            rw [htr_rat, hrcs_eq, hspk]
            exact ⟨0, _, by unfold RatchetState.findReceiverChainIndex; simp, rfl⟩
          exact htail tr.ratchet { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 } rfl hck_eq hfind1
        · have hbeq_f : ((⟨b.spkPub⟩ : PublicKey) == forgedRatchetKey) = false :=
            beq_false_of_ne hspk
          have hfind_ok : tr.ratchet.findReceiverChainKey forgedRatchetKey = .ok none := by
            rw [htr_rat, hrcs_eq]
            unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
            simp [hbeq_f]
          have hfind_opt : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none := by
            dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]; rw [hfind_ok]; rfl
          rw [hfind_opt]; dsimp only
          obtain ⟨rk1, recvCk, hcc1_eval, hcc1_mod⟩ :=
            forgedWhisper_createChainEval_ok g.session.rootKey sc.ratchetKey.privateKey
          have h32 : ((keyToBytes32 rc).take 32).length = 32 := by simp [keyToBytes32]
          let clamped := clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩
          obtain ⟨rk2, sendCk, hcc2_eval, _⟩ :=
            forgedWhisper_createChainEval_ok rk1 ⟨clamped⟩
          have hdh : LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep mutPopsTier1a tr.ratchet
              sm.senderRatchetKey (keyToBytes32 rc) =
              some ({ tr.ratchet with
                      rootKey := bytesToKey32 (keyToBytes32 rk2)
                      senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                              LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                            ⟨clamped⟩⟩, sendCk⟩
                      receiverChains := (tr.ratchet.receiverChains ++
                          [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                            CryptoGames.LibsignalSession.ReceiverChain)]).drop
                        ((tr.ratchet.receiverChains ++
                          [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                            CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                      previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 },
                    recvCk) := by
            unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep
            rw [htr_rat, hsc_eq]
            dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
            rw [hcc1_eval]
            simp only [h32, ↓reduceDIte]
            dsimp only [clamped]
            rw [hcc2_eval]
            rfl
          rw [hdh]; dsimp only
          have hcmk_idx : recvCk.index = 0#32 := by
            unfold rootCreateChain CryptoGames.Ratchet.createChain at hcc1_mod
            dsimp only at hcc1_mod
            split at hcc1_mod
            · cases hcc1_mod
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hcc1_mod
              rw [← hcc1_mod.2]; rfl
          have hck_eq : recvCk = forgedWhisperChainKey g.session := by
            unfold forgedWhisperChainKey
            have hf0 : ({ rootKey := g.session.rootKey
                          previousCounter := g.session.previousCounter
                          senderChain := g.session.senderChain
                          receiverChains := g.session.receiverChains
                          maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey = .ok none := by
              rw [hrcs_eq]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp [hbeq_f]
            dsimp only; rw [hf0]; dsimp only; rw [hsc_eq]; dsimp only; rw [hcc1_mod]
          have hfind2 : ∃ idx c,
              ({ tr.ratchet with
                 rootKey := bytesToKey32 (keyToBytes32 rk2)
                 senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                         LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                       ⟨clamped⟩⟩, sendCk⟩
                 receiverChains := (tr.ratchet.receiverChains ++
                     [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                       CryptoGames.LibsignalSession.ReceiverChain)]).drop
                   ((tr.ratchet.receiverChains ++
                     [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                       CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                 previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 } : RatchetState).findReceiverChainIndex forgedRatchetKey = some idx ∧
              ({ tr.ratchet with
                 rootKey := bytesToKey32 (keyToBytes32 rk2)
                 senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                         LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                       ⟨clamped⟩⟩, sendCk⟩
                 receiverChains := (tr.ratchet.receiverChains ++
                     [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                       CryptoGames.LibsignalSession.ReceiverChain)]).drop
                   ((tr.ratchet.receiverChains ++
                     [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                       CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                 previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 } : RatchetState).receiverChains[idx]? = some c := by
            rw [htr_rat, hrcs_eq]
            dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
            refine ⟨1, _, ?_, rfl⟩
            unfold RatchetState.findReceiverChainIndex
            simp [List.findIdx?_cons, hbeq_f]
          exact htail _ recvCk hcmk_idx hck_eq hfind2
      rcases htd with ⟨pt, sd'', htd_eq⟩
      have htr_seed : ∀ selfS tr, mutPopsTier1a.trExtract (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr →
          RcsSeedInv tr.ratchet.receiverChains ∧
          LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
            realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
        obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
        exact ⟨⟨hrcs_tr ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr] at hrc_c
          exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
          hpqr_tr ▸ LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
      have hser_b := hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
        (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt
          (sessionDataParts_reachPqFor hR rfl) htr_seed hlaws.consumeMkEval_eq htd_eq))
      have hlen_le : (encodeRecordStructure [] (some sd'')).length ≤ FS_SAFE_MAX_FILESIZE := by
        have h2fc : (encodeRecordStructure [] (some sd'')).length ≤ 2 * LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP :=
          hser_b.2.2.2.1
        unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h2fc
        unfold FS_SAFE_MAX_FILESIZE
        omega
      refine ⟨pt, sd'', ?_, hlen_le⟩
      rw [htd_eq]; dsimp only
      have hpeer_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
          fs1.entries [] rName = some (some ⟨⟨b.idPub⟩⟩) := hpeer
      rw [hpeer_eq]; dsimp only
      have hbeq_t : ((⟨⟨b.idPub⟩⟩ : IdentityKey) == ⟨⟨b.idPub⟩⟩) = true := beq_self_eq_true _
      simp only [hbeq_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    rcases hev_dec with ⟨pt, sd'', hev_dec_eq, hsd_len⟩
    have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs1.entries [] =
        some (lName, lDev) := hres_own
    have hres_own_t : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs1.tree.entries [] =
        some (lName, lDev) := hres_own
    have hdom2 : cliRunDom mutHopsTier1a fs1.tree (.recv rName rDev) {} (2#8 :: body) (keyToBytes32 rc) =
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead fs1.tree [] []
            LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
          ∀ sm', SignalMessage.tryFrom protoSignalCodec body = .ok sm' →
            mutHopsTier1a.decSignalDom fs1.tree sm' rName rDev lName lDev [] [] [] (keyToBytes32 rc)) := by
      unfold cliRunDom; dsimp only; rw [hres_own_t]; rfl
    have hev2 : cliRunEval mutHopsTier1a fs1.entries (.recv rName rDev) {} (2#8 :: body) (keyToBytes32 rc) =
        (match SignalMessage.tryFrom protoSignalCodec body with
         | .error _ => .err
         | .ok sm' => match mutHopsTier1a.decSignalEval fs1.entries sm' rName rDev lName lDev [] [] [] (keyToBytes32 rc) with
           | .panic => .panic | .err => .err
           | .ok (pt', c1, c2, c3) => .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt')) := by
      unfold cliRunEval; dsimp only; rw [hres_own']; rfl
    have hcom_base := (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB)
      (st := st1) (cmd := cmd) (extra := []) (coins := keyToBytes32 rc)
      (stdin := wireWhisper :: body) hpair nil_dirs_bundle bundleFlat_nil ⟨⟨b.idPub⟩⟩ x g
      (by unfold FS_SAFE_MAX_FILESIZE; omega)).1
    obtain ⟨hpre1, hev1⟩ := cliExec_valid_of_run (rd := cliRunDom mutHopsTier1a) (re := cliRunEval mutHopsTier1a)
      cmd (addrOfParty aA aB st1.party.other) fs1 (keyToBytes32 rc) (wireWhisper :: body)
      (validCliAddress_of_pair hpair st1.party.other) rfl
      (by simp [keyToBytes32, FILE_CAP])
      (by dsimp only [cmdWithinStdinCap, cmd]
          change decide ((wireWhisper :: body).length ≤ stdinCapBytes) = true
          exact decide_eq_true hcap_in)
      (by simp [cmd, cmdIsSend])
      (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hdom2]
          exact ⟨hdvr.1 [] nofun, fun sm' htf' => by
            rw [htf] at htf'; injection htf' with hEq; subst hEq; exact hdom_dec⟩)
      (by intro st' out hok
          dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
          rw [hev2] at hok
          dsimp only [mutHopsTier1a, defaultHrmModelOps, concreteHrmModelOps, wireWhisper] at hok
          rw [htf] at hok; dsimp only at hok
          rw [hev_dec_eq] at hok
          injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
          exact commitStoresValid_replace_session_bytes hcom_base hsd_len)
    have hev_mut1 : ∃ tr', cliExecEval (cliRunEval mutHopsTier1a) cmd fs1 (keyToBytes32 rc) (wireWhisper :: body) =
        .exited 0 pt (fsView { fs1 with tree := tr' }) := by
      rw [hev1]
      dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
      rw [hev2]
      dsimp only [mutHopsTier1a, defaultHrmModelOps, concreteHrmModelOps, wireWhisper]
      rw [htf]; dsimp only; rw [hev_dec_eq]
      exact ⟨_, rfl⟩
    rcases hev_mut1 with ⟨tr', hev_mut1_eq⟩
    obtain ⟨hascii1, hfit1, _⟩ :=
      pqCmd_argv_valid_for (validCliAddress_of_pair hpair st1.party.other) cmd (Or.inr (Or.inr rfl))
    have hdirs1 : ∀ d ∈ i₁.dirs, CryptoVerification.SignalSession.LoadablePath d := by
      rw [← hi₁_eq]
      exact pqInputs_dirs_loadable realPEParams st1 _ [] (keyToBytes32 rc) (wireWhisper :: body) nofun
    have hfiles1 : ∀ f ∈ i₁.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f :=
      pqInputsFor_files_loadable hpair hdomStFor cmd (fun _ h => absurd h List.not_mem_nil)
        (by simp [keyToBytes32]) (wireWhisper :: body)
    have hcoins1 : fs1.entries
        (normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
        some (.file (keyToBytes32 rc)) :=
      pqInputsFor_coins_entry realPEParams hpair st1 cmd bundleFlat_nil (keyToBytes32 rc) (wireWhisper :: body)
    have hrun := mut_cli_run_tier1a_adequacy i₁ cmd (keyToBytes32 rc) rfl
      (fun _ _ h => by dsimp only [cmd] at h; cases h)
      hascii1 hfit1 hdirs1 hfiles1 hcoins1 hpre1
    change cliRun mutantCliElfImage i₁ =
      some (cliExecEval (cliRunEval mutHopsTier1a) cmd fs1 (keyToBytes32 rc) (wireWhisper :: body)) at hrun
    rw [hev_mut1_eq] at hrun
    exact ⟨pt, fsView { fs1 with tree := tr' }, hrun⟩
  -- (B) Prove honest model `pqRecvWhisperModel` rejects `body` (`= some none`, exit `1`).
  have hModRej : pqRecvWhisperModel realPEParams st1 body rc = some none := by
    unfold pqRecvWhisperModel
    dsimp only [st1]
    rw [htf]
    unfold pqxdhSessionDecryptModel SessionState.tryDecryptFromRecord
    have hver_eq : g.session.version.toNat = sm.messageVersion.toNat := by
      unfold SessionState.version
      rw [hsv4]
      dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
      decide
    simp only [hver_eq, ne_eq, not_true_eq_false, ↓reduceIte]
    have htd_err : (CryptoGames.LibsignalSession.Mut.exec
        (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc)
        g.session).1 = .error (.invalidMessage .whisper .macFailed) := by
      let tr0 : TripleRatchet Bytes :=
        ⟨⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
          g.session.previousCounter, 25000⟩, g.session.pqRatchetState, g.session.localIdentity,
          ⟨⟨b.idPub⟩⟩⟩
      have hfrom : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session =
          (.ok tr0, { g.session with receiverChains := [], pqRatchetState := [] }) := by
        have hex : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session =
            match g.session.remoteIdentity with
            | none => (.error (.invalidSessionStructure .missingRemoteIdentity),
                { g.session with receiverChains := [], pqRatchetState := [] })
            | some rem => (.ok ⟨⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
                g.session.previousCounter, 25000⟩, g.session.pqRatchetState, g.session.localIdentity, rem⟩,
                { g.session with receiverChains := [], pqRatchetState := [] }) := by
          rcases g.session with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl
        rw [hex, hrem0]
      have hdec_tr : (CryptoGames.LibsignalSession.Mut.exec
          (TripleRatchet.decrypt realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc)
          tr0).1 = .error (.invalidMessage .whisper .macFailed) := by
        have hens : ∃ rs1 recvCk,
            CryptoGames.LibsignalSession.Mut.exec
              (RatchetState.ensureReceiverChain realPEParams.C forgedRatchetKey rc) tr0.ratchet =
              (.ok recvCk, rs1) ∧
            recvCk.index = 0#32 ∧
            recvCk = forgedWhisperChainKey g.session ∧
            (∃ idx c, rs1.findReceiverChainIndex forgedRatchetKey = some idx ∧
              rs1.receiverChains[idx]? = some c) := by
          by_cases hspk : (⟨b.spkPub⟩ : PublicKey) = forgedRatchetKey
          · have hfind_ok : tr0.ratchet.findReceiverChainKey forgedRatchetKey =
                .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
              dsimp only [tr0]; rw [hrcs_eq, hspk]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp
            have hck_eq : ({ key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 } : ChainKey) =
                forgedWhisperChainKey g.session := by
              unfold forgedWhisperChainKey
              have hf0 : ({ rootKey := g.session.rootKey
                            previousCounter := g.session.previousCounter
                            senderChain := g.session.senderChain
                            receiverChains := g.session.receiverChains
                            maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey =
                  .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
                rw [hrcs_eq, hspk]
                unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
                simp
              dsimp only; rw [hf0]
            refine ⟨tr0.ratchet, { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }, ?_, rfl, hck_eq, ?_⟩
            · unfold RatchetState.ensureReceiverChain
              rw [mut_exec_bind, mut_exec_get]; dsimp only
              rw [mut_exec_bind, mut_exec_liftE, hfind_ok]; dsimp only
              exact mut_exec_pure _ _
            · dsimp only [tr0]; rw [hrcs_eq, hspk]
              exact ⟨0, _, by unfold RatchetState.findReceiverChainIndex; simp, rfl⟩
          · have hbeq_f : ((⟨b.spkPub⟩ : PublicKey) == forgedRatchetKey) = false :=
              beq_false_of_ne hspk
            have hfind_ok : tr0.ratchet.findReceiverChainKey forgedRatchetKey = .ok none := by
              dsimp only [tr0]; rw [hrcs_eq]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp [hbeq_f]
            obtain ⟨rk1, recvCk, _, hcc1_mod⟩ :=
              forgedWhisper_createChainEval_ok g.session.rootKey sc.ratchetKey.privateKey
            let newSenderKp := KeyPair.generate realPEParams.C rc
            obtain ⟨rk2, sendCk, _, hcc2_mod⟩ :=
              forgedWhisper_createChainEval_ok rk1 newSenderKp.privateKey
            have hcmk_idx : recvCk.index = 0#32 := by
              unfold rootCreateChain CryptoGames.Ratchet.createChain at hcc1_mod
              dsimp only at hcc1_mod
              split at hcc1_mod
              · cases hcc1_mod
              · simp only [Except.ok.injEq, Prod.mk.injEq] at hcc1_mod
                rw [← hcc1_mod.2]; rfl
            have hck_eq : recvCk = forgedWhisperChainKey g.session := by
              unfold forgedWhisperChainKey
              have hf0 : ({ rootKey := g.session.rootKey
                            previousCounter := g.session.previousCounter
                            senderChain := g.session.senderChain
                            receiverChains := g.session.receiverChains
                            maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey = .ok none := by
                rw [hrcs_eq]
                unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
                simp [hbeq_f]
              dsimp only; rw [hf0]; dsimp only; rw [hsc_eq]; dsimp only; rw [hcc1_mod]
            let rs_after : RatchetState :=
              { tr0.ratchet with
                rootKey := rk2
                previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
                receiverChains := RatchetState.evictReceiverChains
                  (tr0.ratchet.receiverChains ++ [⟨forgedRatchetKey, some recvCk, []⟩])
                senderChain := some ⟨newSenderKp, sendCk⟩ }
            refine ⟨rs_after, recvCk, ?_, hcmk_idx, hck_eq, ?_⟩
            · unfold RatchetState.ensureReceiverChain
              rw [mut_exec_bind, mut_exec_get]; dsimp only
              rw [mut_exec_bind, mut_exec_liftE, hfind_ok]; dsimp only
              unfold RatchetState.dhRatchetStep RatchetState.takeRootKey
              rw [mut_exec_bind, mut_exec_get]; dsimp only [tr0]
              rw [hsc_eq]; dsimp only
              rw [mut_exec_bind, mut_exec_modifyGet]; dsimp only
              rw [mut_exec_bind, mut_exec_liftE, hcc1_mod]; dsimp only
              rw [mut_exec_bind, mut_exec_liftE]
              have hcc2' : rootCreateChain realPEParams.C rk1 forgedRatchetKey
                  (KeyPair.generate realPEParams.C rc).privateKey = .ok (rk2, sendCk) := hcc2_mod
              rw [hcc2']; dsimp only
              rw [mut_exec_bind, mut_exec_modify]; dsimp only
              exact mut_exec_pure _ _
            · dsimp only [rs_after, tr0, RatchetState.evictReceiverChains,
                CryptoGames.LibsignalSession.maxReceiverChains]
              rw [hrcs_eq]
              refine ⟨1, _, ?_, rfl⟩
              unfold RatchetState.findReceiverChainIndex
              simp [List.findIdx?_cons, hbeq_f]
        rcases hens with ⟨rs1, recvCk, hens_eq, hcmk_idx, hck_eq, hfind⟩
        have hcmk : ∃ rs2,
            CryptoGames.LibsignalSession.Mut.exec
              (RatchetState.consumeMessageKey realPEParams.C.F forgedRatchetKey recvCk 0#32 .whisper) rs1 =
              (.ok (recvCk.messageKeys realPEParams.C.F), rs2) := by
          rcases hfind with ⟨idx, c, hidx, hc⟩
          unfold RatchetState.consumeMessageKey
          rw [hcmk_idx]
          have hjump : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
          have hnot_lt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
          have hnext : ∃ ck', recvCk.nextChainKey realPEParams.C.F = .ok ck' := by
            unfold ChainKey.nextChainKey; rw [hcmk_idx]
            simp only [show (0#32 : BitVec 32) ≠ BitVec.allOnes 32 by decide, ↓reduceIte]
            exact ⟨_, rfl⟩
          rcases hnext with ⟨ck', hnext_eq⟩
          dsimp only
          simp only [hnot_lt, hjump, ↓reduceIte]
          rw [mut_exec_bind, mut_exec_get]; dsimp only
          simp only [Nat.not_lt_zero, ↓reduceIte]
          rw [mut_exec_bind]
          unfold RatchetState.advanceChain
          rw [mut_exec_pure]; dsimp only
          rw [mut_exec_bind, mut_exec_liftE, hnext_eq]; dsimp only
          rw [mut_exec_bind]
          unfold RatchetState.setReceiverChainKey
          rw [mut_exec_bind, mut_exec_get]; dsimp only
          rw [hidx]; dsimp only; rw [hc]; dsimp only
          rw [mut_exec_set]; dsimp only
          exact ⟨_, mut_exec_pure _ _⟩
        rcases hcmk with ⟨rs2, hcmk_eq⟩
        obtain ⟨hspqr_np, st', _, hspqr_ok⟩ := pqxdhSpqrSession_recv_forged_ok realPEParams (bytesToKey32 (ofU8 dk.pqrKey))
        have hmac_false : sm.verifyMacWithAddresses realPEParams.C.F
            ((pqxdhSessionParams realPEParams).expectedAddrs g.party)
            tr0.remoteIdentityKey tr0.localIdentityKey
            ((recvCk.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none).macKey = false := by
          unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
            CryptoGames.LibsignalAead.addressCheckPasses
          dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage, tr0]
          rw [forgedWhisperBodyWithMac_take vStar hmac_len, forgedWhisperBodyWithMac_drop vStar hmac_len, hck_eq]
          change ((expectedMac == mac) && true) = false
          rw [hmac_ne]; rfl
        unfold TripleRatchet.decrypt TripleRatchet.onRatchet
        dsimp only [sm, forgedSignalMessageWithMac, forgedSignalMessage]
        rw [mut_exec_bind, mut_exec_zoom, hens_eq]; dsimp only
        rw [mut_exec_bind, mut_exec_zoom, hcmk_eq]; dsimp only
        rw [mut_exec_bind, mut_exec_get]; dsimp only [tr0]
        simp only [hpqr_init, hspqr_np, Bool.false_eq_true, ↓reduceIte]
        rw [hspqr_ok]; dsimp only
        rw [mut_exec_bind, mut_exec_pure]; dsimp only
        have hmac_false' : (forgedSignalMessageWithMac vStar mac).verifyMacWithAddresses realPEParams.C.F
            ((pqxdhSessionParams realPEParams).expectedAddrs g.party)
            ⟨⟨b.idPub⟩⟩ g.session.localIdentity
            ((recvCk.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none).macKey = false :=
          hmac_false
        dsimp only [forgedSignalMessageWithMac, forgedSignalMessage] at hmac_false'
        rw [hmac_false']; simp only [Bool.not_false, ↓reduceIte]
        rw [mut_exec_bind, mut_exec_throw]
      unfold SessionState.tryDecryptWithState
      rw [mut_exec_bind, hfrom]; dsimp only
      cases htr_res : CryptoGames.LibsignalSession.Mut.exec
          (TripleRatchet.decrypt realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc) tr0 with
      | mk r s =>
        rw [htr_res] at hdec_tr
        dsimp only at hdec_tr
        rw [hdec_tr, mut_exec_bind, mut_exec_liftE]
    cases hExec : CryptoGames.LibsignalSession.Mut.exec
        (SessionState.tryDecryptWithState realPEParams.C (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc) g.session with
    | mk res st' =>
      rw [hExec] at htd_err
      dsimp only at htd_err
      rw [htd_err]
      rfl
  -- (C) Contradict `CliPqxdhElfCorrect mutantCliElfImage` Clause 3 (`recv` of `2 ‖ body`).
  rcases hMutAcc with ⟨pt, fs', hMutRun⟩
  have hCl3 := ((hCorr X).1 st1 hdomSt1).2.2.1 body rc (by rw [hbody_len]; decide)
  rw [hi₁_eq] at hCl3
  have hnot_gt : ¬ ((wireWhisper :: body).length > stdinCapBytes) := by omega
  simp only [hnot_gt, ↓reduceIte, hModRej] at hCl3
  have hexp : pqxdhExpectedOutcome realPEParams i₁ (some none) = .exited 1 [] (filesOf i₁.files) := rfl
  rw [hexp] at hCl3
  rcases hCl3 with ⟨o, hrun, ho⟩ | ⟨hnone, _⟩
  · have hEq : o = .exited 0 pt fs' := Option.some.inj (hrun.symm.trans hMutRun)
    rw [hEq] at ho
    cases ho
  · have hEq := hnone.symm.trans hMutRun
    cases hEq

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipTier1a
