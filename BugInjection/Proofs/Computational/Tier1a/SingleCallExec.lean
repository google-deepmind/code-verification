/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecMain4
public import LibsignalBinary.Proofs.Cli.MainExec
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.RatchetEncrypt
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0A
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0B
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemRow0

/-!
# Zero-Excuse Single-Call Mutant ELF Execution Driver (`SingleCallExec`)

Image-free (zero `GeneratedLean.BugInjectionMutant*` and zero `Symbolic.*`
imports) whole-process `.gib2` execution drivers for Tier 1a computational
disproofs:

1. Zero-Keccak proof of `Mlkem768FromSeedTerminates sendCoins0` and
   `SpqrSendSampleNttTerminates` on any freshly initiated `.a2b` session
   (`spqrSendSampleNttTerminates_aliceSt0`).
2. `MutantCliStartupPlacement` adapter and vacuous HRM/SPQR contracts for
   unused command arms.
3. General zero-excuse single-call `.gib2` driver
   `cli_mutant_single_call_runsTo_gib2` over `MutantStartup`.
4. Turnkey `send` driver `cli_mutant_send_smBuild_aliceSt0_runsTo` for mutants
   that alter `SignalMessage::new` / `compute_mac` (`Bug25`, etc.).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SingleCallExec

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp
  StackBelow emp fdCredit fsEntries memPool ptsTo ptsToUninit pure_elim
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_sepConj_left stderrStream stdinStream stdoutStream false_elim
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Poly Shake128MatrixTerminates
  Shake128SeedTerminates parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.LibsignalSession (
  IdentityKey Mut OutgoingTripleRatchet PublicKey SessionState ShaCompress
  SignalMessage SignalProtocolError initializeInitiatorSession
)
open CryptoVerification.E2E (
  firstMessageBody initiateState pqxdhSpqrSession wirePrekey
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem States spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
  spqrV1 spqrV1Init toSpqrModel
)
open CryptoVerification.LibsignalSpqrV1.Proto (spqrDecodeState)
open CryptoVerification.LibsignalTripleRatchetRepr (
  addrBytes serviceIdParse uuidTryParse
)
open CryptoVerification.SignalSession (
  CliRunsTo Cmd Inputs Outcome OutcomeMatchesProcess PrintableAsciiArg
  ArgvFitsInitialStack LoadablePath cliProcessInputs cliRun filesOf fsView
  maxPlaintextBytes partyAddress pqSendInputs realCrypto realPEParams
  realPqxdhPrims
)
open CryptoVerification.SpqrV1Sync.TopSync (decodeState_topBytes topBytes vnOf)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliAllPlacement LibsignalCliCoreLoaded
  LibsignalCliFullPlacement LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (
  transparent_argvPtr_tail_bound
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCryptoCtx ProtocolRatchetPqxdhCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoSessionData RustVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv spqrOnceStorageInv_of_init
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsGlobalsOwn coinsDraw coinsDraw_fst_length
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement abiCallOk_of_pre_false cliMainRunLeafDeps_mk
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx handshakeDecryptPrekeySym handshakeInitiateSym
  ratchetDecryptSignalSym ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliCallVal CliHwStorageInv StoresState addressTextBytes parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses spqrRecvSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded optKyberLen)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps coinsTapePad
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets OtrValidAddrs SignalMessageBuilder otrEncryptPureWith
  signalMessageNewCallSpec
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps HrmEval
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores handshakeDecryptPrekeySpec
  handshakeInitiateSpec ratchetDecryptSignalSpec ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetEncDom ratchetEncEval ratchetEncFinish ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (
  ratchetEncFullDom ratchet_encrypt_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack cmSerializedLen
  encodeSendWire
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid MainCalleeDeps commitStoresEntries mainStackNeed
  mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  cliAbortRunEnv_with_fsEntries cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps concreteStoresSpqrOps hrmStackMax hrmStack_bounds
  mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty argv_valid_of_validCliAddress
  pqSendInputsFor pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for decodeIdentityKey_serialize
  evalLoadSession_pqInputsFor ext_dirValidRead_nil reachPqFor_spqr_send_some_or_panic
  sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64
  serializeAddrs_send_for storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_valid_of_run cmdAddrBytes
  cmdEffInput cmdIsSend cmdToCallVal cmdWithinStdinCap defaultHrmModelOps
  mainValidPhys_default_le mainValidSlots_default_le nil_dirs_bundle
  pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
  reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys
  cliDecodeMaxSlots cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys
  cliOtrMaxSlots cliProtocolOps cliSessCodecPhys cliSessCodecSlots
  cliSpqrSendBudgets cliStoresSpqrOps cli_add_phys_le cli_add_slots_le
  cli_dec_phys_le cli_dec_slots_le cli_otr_phys_le cli_otr_slots_le
  cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliExtProtocol_of_nonProtocol cliProtocolOpsWith
  cli_decode_varint_slow_of_nonProtocol cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
  cliStartupPlacement_of_full nonProtocol_to_core nonProtocol_to_runtime
  nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol
  cli_spqr_initial_state_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement MutantStartupCliCtx
  cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
  mutantMkMallocngGib2
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceInit0Pair aliceInit0_eq aliceMe aliceSt0 aliceSt0_inSpecDomain
  bobBundle helloBobBytes initCoins0 sendCoins0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq forceArrayBV64_eq forceListBV8_eq
  forceListNat_eq keccakAbsorbFast keccakAbsorbFast_eq keccakExtractRateFast
  keccakF1600Fast keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq
  sha3_512Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  checkMatrixRowFast checkSampleNttEntry forceMatrix_eq forcePolyVec_eq
  parseRej12CandidatesFast sampleNttFast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs (
  checkMlkemRowGivenMat mlkem768KeyPairGivenMat
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (
  compMlkemMat0Lit compMlkemRho0Lit mlkemDk0 mlkemSeed0 mlkemSeed0_length
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0A (
  mlkem_mat0_01_ok
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0B (
  mlkem_mat0_2_ok
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemRow0 (
  mlkem_row0_ok
)

/-! ## 1. Zero-Keccak `Mlkem768FromSeedTerminates` & `SpqrSendSampleNttTerminates` -/

private theorem parseRej12CandidatesFast_eq_local (bs : List (BitVec 8)) :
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
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map,
        List.map_cons, List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem sampleNttFast_snd_terminates {seed34 : List (BitVec 8)}
    (hok : (sampleNttFast seed34).2 = true) :
    Shake128SeedTerminates seed34 := by
  unfold sampleNttFast at hok
  simp only [forceArrayBV64_eq, forceListBV8_eq, forceListNat_eq,
    parseRej12CandidatesFast_eq_local] at hok
  set s0 := keccakAbsorbFast 21 0x1f#8 seed34
  have hs3 : keccakExtractRateFast 21 s0 ++
      (keccakExtractRateFast 21 (keccakF1600Fast s0) ++
        keccakExtractRateFast 21 (keccakF1600Fast (keccakF1600Fast s0))) =
      shake128FirstBlocks seed34 3 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 3 s0]
    simp only [keccakSqueezeBlocksFast, forceArrayBV64_eq]
  have hs4 : keccakExtractRateFast 21 s0 ++
      (keccakExtractRateFast 21 (keccakF1600Fast s0) ++
        (keccakExtractRateFast 21 (keccakF1600Fast (keccakF1600Fast s0)) ++
          keccakExtractRateFast 21
            (keccakF1600Fast (keccakF1600Fast (keccakF1600Fast s0))))) =
      shake128FirstBlocks seed34 4 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 4 s0]
    simp only [keccakSqueezeBlocksFast, forceArrayBV64_eq]
  have hs5 : keccakExtractRateFast 21 s0 ++
      (keccakExtractRateFast 21 (keccakF1600Fast s0) ++
        (keccakExtractRateFast 21 (keccakF1600Fast (keccakF1600Fast s0)) ++
          (keccakExtractRateFast 21
              (keccakF1600Fast (keccakF1600Fast (keccakF1600Fast s0))) ++
            keccakExtractRateFast 21
              (keccakF1600Fast
                (keccakF1600Fast (keccakF1600Fast (keccakF1600Fast s0))))))) =
      shake128FirstBlocks seed34 5 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 5 s0]
    simp only [keccakSqueezeBlocksFast, forceArrayBV64_eq]
  have hs6 : keccakExtractRateFast 21 s0 ++
      (keccakExtractRateFast 21 (keccakF1600Fast s0) ++
        (keccakExtractRateFast 21 (keccakF1600Fast (keccakF1600Fast s0)) ++
          (keccakExtractRateFast 21
              (keccakF1600Fast (keccakF1600Fast (keccakF1600Fast s0))) ++
            (keccakExtractRateFast 21
                (keccakF1600Fast
                  (keccakF1600Fast (keccakF1600Fast (keccakF1600Fast s0)))) ++
              keccakExtractRateFast 21
                (keccakF1600Fast
                  (keccakF1600Fast
                    (keccakF1600Fast
                      (keccakF1600Fast (keccakF1600Fast s0))))))))) =
      shake128FirstBlocks seed34 6 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 6 s0]
    simp only [keccakSqueezeBlocksFast, forceArrayBV64_eq]
  rw [hs3, hs4, hs5, hs6] at hok
  by_cases h3 : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 3)).length
  · exact ⟨0, h3⟩
  · simp only [h3, ↓reduceIte] at hok
    by_cases h4 :
        256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 4)).length
    · exact ⟨1, h4⟩
    · simp only [h4, ↓reduceIte] at hok
      by_cases h5 :
          256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 5)).length
      · exact ⟨2, h5⟩
      · simp only [h5, ↓reduceIte] at hok
        by_cases h6 :
            256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 6)).length
        · exact ⟨3, h6⟩
        · simp only [h6, ↓reduceIte] at hok; cases hok

private theorem checkSampleNttEntry_terminates {seed34 : List (BitVec 8)}
    {exp : Poly} (h : checkSampleNttEntry seed34 exp = true) :
    Shake128SeedTerminates seed34 := by
  unfold checkSampleNttEntry at h
  rcases hsn : sampleNttFast seed34 with ⟨p, ok⟩
  rw [hsn] at h
  cases ok with
  | false => cases h
  | true => exact sampleNttFast_snd_terminates (by rw [hsn])

private theorem checkMatrixRowFast_terminates {k r : Nat}
    {rho : List (BitVec 8)} {transpose : Bool} {rowExp : Array Poly}
    (h : checkMatrixRowFast k r rho transpose rowExp = true)
    (c : Nat) (hc : c < k) :
    Shake128SeedTerminates (rho.take 32 ++
      [BitVec.ofNat 8 (if transpose then c else r),
       BitVec.ofNat 8 (if transpose then r else c)]) := by
  unfold checkMatrixRowFast at h
  rw [forceListBV8_eq] at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨_, hall⟩
  have hent := List.all_eq_true.mp hall c (List.mem_range.mpr hc)
  cases transpose <;> exact checkSampleNttEntry_terminates hent

private theorem mlkem768FromSeedTerminates_of_rows
    (seed : List.Vector (BitVec 8) 64)
    {aMat : Array (Array Poly)} {rhoLit dkExp : List (BitVec 8)}
    (hm01 : (checkMatrixRowFast 3 0 rhoLit true
        (arrayGetDFast aMat 0 (Array.mk [])) &&
      checkMatrixRowFast 3 1 rhoLit true
        (arrayGetDFast aMat 1 (Array.mk []))) = true)
    (hm2 : checkMatrixRowFast 3 2 rhoLit true
      (arrayGetDFast aMat 2 (Array.mk [])) = true)
    (hrow : checkMlkemRowGivenMat aMat rhoLit seed.toList dkExp = true) :
    Mlkem768FromSeedTerminates seed := by
  have hrho : (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32 =
      rhoLit := by
    unfold checkMlkemRowGivenMat mlkem768KeyPairGivenMat at hrow
    simp only [forceListBV8_eq, forceMatrix_eq, forcePolyVec_eq, id_eq,
      Bool.and_eq_true] at hrow
    rw [← sha3_512Fast_eq]
    exact beq_iff_eq.mp hrow.1.1.1.1.1.1.2
  unfold Mlkem768FromSeedTerminates
  change Shake128MatrixTerminates
    ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 3
  rw [hrho]
  rcases (Bool.and_eq_true _ _).mp hm01 with ⟨hm0, hm1⟩
  intro i j hi hj
  rcases j with _ | _ | _ | j
  · exact checkMatrixRowFast_terminates hm0 i hi
  · exact checkMatrixRowFast_terminates hm1 i hi
  · exact checkMatrixRowFast_terminates hm2 i hi
  · omega

/-- Zero-Keccak certificate that `sendCoins0` (`mlkemSeed0`) terminates in
`ML-KEM-768` `SampleNTT`. -/
theorem mlkem768FromSeedTerminates_sendCoins0 :
    Mlkem768FromSeedTerminates sendCoins0 :=
  mlkem768FromSeedTerminates_of_rows sendCoins0
    (aMat := compMlkemMat0Lit) (rhoLit := compMlkemRho0Lit) (dkExp := mlkemDk0)
    mlkem_mat0_01_ok mlkem_mat0_2_ok mlkem_row0_ok

/-- `coinsDraw` of `64` bytes from `coinsTapePad sendCoins0.toList` equals
`sendCoins0.toList`. -/
private theorem coinsDraw_sendCoins0 :
    (coinsDraw (coinsTapePad sendCoins0.toList) 64).1 = sendCoins0.toList := by
  have hlen : sendCoins0.toList.length = 64 := sendCoins0.toList_length
  unfold coinsDraw coinsTapePad
  simp [hlen]

private theorem spqrSendSampleNttTerminates_init_a2b_gen
    (F : ShaCompress) (K : MlKem) (k : BitVec 256)
    (hseed : Mlkem768FromSeedTerminates sendCoins0) :
    SpqrSendSampleNttTerminates F
      (spqrV1Init F K .a2b k)
      (coinsTapePad sendCoins0.toList) := by
  let stA : States spqrPolyApi (spqrAuthApi F) :=
    .keysUnsampled
      { uc :=
          { epoch := 1#64
            auth := Authenticator.new F (keyToBytes32 k) 1#64 } }
  have hbytes : spqrV1Init F K .a2b k =
      topBytes F K stA (some (vnOf .a2b (keyToBytes32 k))) none := rfl
  have hsize : (topBytes F K stA (some (vnOf .a2b (keyToBytes32 k))) none).length <
      2 ^ 64 := by
    have hle := topStateTight_length_le F K
      (LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_init
        F K .a2b k)
    rw [hbytes] at hle; omega
  have hdec := decodeState_topBytes F K stA
    (some (vnOf .a2b (keyToBytes32 k))) none hsize
  intro stPb pb st0 hd hi hf
  rw [hbytes] at hd
  have hdt :
      CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb <$>
        CryptoVerification.LibsignalSpqrV1.spqrDecodeState
          (topBytes F K stA (some (vnOf .a2b (keyToBytes32 k))) none) =
        .ok (CryptoVerification.SpqrV1Sync.TopSync.topPb stA
          (some (vnOf .a2b (keyToBytes32 k))) none) := by
    rw [← LibsignalBinary.Proofs.Cli.SpqrSendPureBridge.decodeState_spqrDeps_eq F K]
    exact hdec
  change CryptoVerification.LibsignalSpqrV1.spqrDecodeState _ = _ at hd
  rw [hd] at hdt
  dsimp only [Functor.map, Except.map] at hdt
  injection hdt with hpb_eq
  have hin := congrArg CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB.inner hpb_eq
  simp only [CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb,
    hi, Option.map, CryptoVerification.SpqrV1Sync.TopSync.topPb] at hin
  injection hin with hv1
  subst hv1
  refine ⟨fun _ _ => ?_, fun s hs => ?_⟩
  · have hvec :
        (⟨(coinsDraw (coinsTapePad sendCoins0.toList) 64).1,
          coinsDraw_fst_length (coinsTapePad sendCoins0.toList) 64⟩ :
          List.Vector (BitVec 8) 64) = sendCoins0 := by
      apply Subtype.ext
      exact coinsDraw_sendCoins0
    rw [hvec]
    exact hseed
  · subst hs
    simp only [stA, States.into_pb, States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi] at hf
    cases hf

/-- Any freshly initialized `.a2b` SPQR V1 state (`spqrV1Init _ _ .a2b k`)
satisfies `SpqrSendSampleNttTerminates` under `coinsTapePad sendCoins0.toList`. -/
theorem spqrSendSampleNttTerminates_init_a2b (k : BitVec 256) :
    SpqrSendSampleNttTerminates realCrypto.F
      (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k)
      (coinsTapePad sendCoins0.toList) :=
  spqrSendSampleNttTerminates_init_a2b_gen realCrypto.F realPqxdhPrims.K k
    mlkem768FromSeedTerminates_sendCoins0

/-- `aliceInit0Pair.2.session.pqRatchetState` is a fresh `.a2b` `spqrV1Init`. -/
theorem aliceInit0_pqrState_init :
    ∃ k : BitVec 256,
      aliceInit0Pair.2.session.pqRatchetState =
        spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k := by
  have hinit := aliceInit0_eq
  unfold initiateState at hinit
  cases hik : SignalPqxdh.Model.initiateKeys
      (CryptoVerification.E2E.modelPrims
        BugInjection.Proofs.Computational.Tier1a.RefinementBridge.dummyUnreached
        realPEParams)
      (CryptoVerification.E2E.initiateInput realPEParams aliceMe bobBundle
        initCoins0) with
  | none => simp [hik] at hinit
  | some dkh =>
    rcases dkh with ⟨dk, hdr⟩
    simp only [hik] at hinit
    cases his : initializeInitiatorSession realPEParams.C
        (pqxdhSpqrSession realPEParams)
        ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C aliceMe.idPriv).publicKey⟩
        ⟨⟨bobBundle.idPub⟩⟩ ⟨bobBundle.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32
          ((initCoins0.toList.drop 160).take 32)) with
    | error _ => simp [his] at hinit
    | ok st =>
      simp only [his, Option.some.injEq] at hinit
      rw [← hinit]
      refine ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoVerification.E2E.ofU8 dk.pqrKey), ?_⟩
      unfold initializeInitiatorSession at his
      simp only [bind, Except.bind, pure, Except.pure] at his
      cases hcc : CryptoGames.LibsignalSession.rootCreateChain realPEParams.C
          (CryptoGames.HKDF.bytesToKey32
            (CryptoVerification.E2E.ofU8 dk.rootKey))
          ⟨bobBundle.spkPub⟩
          (CryptoGames.LibsignalSession.KeyPair.generate realPEParams.C
            (CryptoGames.HKDF.bytesToKey32
              ((initCoins0.toList.drop 160).take 32))).privateKey with
      | error _ => simp [hcc] at his
      | ok rkck =>
        simp only [hcc, Except.ok.injEq] at his
        rw [← his]
        rfl

theorem spqrSendSampleNttTerminates_aliceSt0 :
    SpqrSendSampleNttTerminates realCrypto.F
      aliceInit0Pair.2.session.pqRatchetState
      (coinsTapePad sendCoins0.toList) := by
  obtain ⟨k, hk⟩ := aliceInit0_pqrState_init
  rw [hk]
  exact spqrSendSampleNttTerminates_init_a2b k

/-! ## 2. `MutantCliStartupPlacement` Adapter & Vacuous Callee Helpers -/

/-- Projects `MutantCliStartupPlacement` from `CliStartupPlacement`, keeping
`mutantMkMallocngGib2` definitionally equal to `cliMkMallocngGib2`. -/
theorem mutantStartupPlacement_of_startup {pl : LinkPlacement}
    {entryAddr : BitVec 64} (hpl : CliStartupPlacement pl entryAddr) :
    MutantCliStartupPlacement pl entryAddr where
  startup := hpl.full.startup
  mallocng := hpl.full.mallocng
  cliAll := hpl.cliAll
  entry_eq := hpl.full.entry_eq
  entry_ge_mmap_min := hpl.full.entry_ge_mmap_min
  reg_frame_zero := hpl.full.reg_frame_zero
  cxa_fin_zero := hpl.full.cxa_fin_zero
  dereg_frame_zero := hpl.full.dereg_frame_zero
  init_arr0 := hpl.full.init_arr0
  init_arr1 := hpl.full.init_arr1
  init_arr2 := hpl.full.init_arr2
  fini_arr0 := hpl.full.fini_arr0
  sym_errno := hpl.sym_errno
  sym_getauxval := hpl.sym_getauxval
  ven_getauxval_errno := hpl.ven_getauxval_errno
  sym_memset := hpl.sym_memset

theorem mutantMkMallocngGib2_eq_cliMk {pl : LinkPlacement}
    {entryAddr : BitVec 64} (hpl : CliStartupPlacement pl entryAddr)
    (sp0 : BitVec 64) (i : Inputs) (P : Outcome → Prop)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    mutantMkMallocngGib2 (mutantStartupPlacement_of_startup hpl) sp0 i P
      phdrAddr phnum γ =
    cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ := rfl

theorem vacuous_initiate_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e rn rd ln ld c1 c2 c3 b t,
      ¬ hops.initDom e rn rd ln ld c1 c2 c3 b t)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (bundle : LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeyBundleData)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr
        idPtr bundlePtr nextPtr dqR dqL dqB dqFs dqTape dqSp entries rName rDev
        lName lDev chIdOwn chIdPeers chSess bundle tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun h =>
        pure_intro (hfalse _ _ _ _ _ _ _ _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem vacuous_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 t,
      ¬ hops.decPrekeyDom e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 t)
    (sretPtr pmPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqPm dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 c4 c5 c6 c7 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr pmPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqPm dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        c1 c2 c3 c4 c5 c6 c7 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun h =>
        pure_intro (hfalse _ _ _ _ _ _ _ _ _ _ _ _ _ _
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem vacuous_encrypt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e pt rn rd ln ld c1 c2 c3 t,
      ¬ hops.encDom e pt rn rd ln ld c1 c2 c3 t)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr
        sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName
        rDev lName lDev c1 c2 c3 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun h =>
        pure_intro (hfalse _ _ _ _ _ _ _ _ _ _
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem vacuous_decrypt_signal_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e sm rn rd ln ld c1 c2 c3 t,
      ¬ hops.decSignalDom e sm rn rd ln ld c1 c2 c3 t)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv sretPtr smPtr remotePtr
        localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape entries sm
        smAddrs rName rDev lName lDev c1 c2 c3 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun h =>
        pure_intro (hfalse _ _ _ _ _ _ _ _ _ _
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem vacuous_spqr_recv_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        (fun _ _ => False) m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
        stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots
        cliProtocolOps.callStack) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun h =>
        pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem vacuous_spqr_recv_panic {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp}
    (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps)
    (hfalse : ∀ s ms, ¬ pops.spqrRecvTerminates s ms) :
    ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
      rb.sp.toNat % 16 = 0 → pops.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → pops.trPqrValid stBs → msgBs.length ≤ 2097152 →
      (CryptoVerification.LibsignalSpqrV1.recv
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        stBs msgBs).isPanic = true →
      pops.spqrRecvTerminates stBs msgBs →
      pops.spqrRecvPhys ≤ pa → pops.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗
          RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
        (fun _ => ⌜False⌝) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ =>
    False.elim (hfalse _ _ ht)

/-! ## 3. General Zero-Excuse Single-Call `.gib2` Mutant ELF Driver -/

private def validArgvOfCmd : Cmd → LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv
  | .init peer b => .init peer.text b
  | .send peer => .send peer.text
  | .recv peer => .recv peer.text
  | .keygen me _ => .send me.text

private theorem validArgvOfCmd_props (cmd : Cmd) (stdin : List (BitVec 8))
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n) :
    (validArgvOfCmd cmd).rawArgs = cmd.argv ∧
    (validArgvOfCmd cmd).addrBytes = cmdAddrBytes cmd ∧
    LibsignalBinary.Proofs.Cli.MainExec.validEffInput (validArgvOfCmd cmd) stdin =
      cmdEffInput cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap (validArgvOfCmd cmd)
      stdin = cmdWithinStdinCap cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validIsSend (validArgvOfCmd cmd) =
      cmdIsSend cmd ∧
    (∀ pn pd, (validArgvOfCmd cmd).toCallVal pn pd = cmdToCallVal cmd pn pd) := by
  cases cmd with
  | init _ _ | send _ | recv _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | keygen me n => exact absurd rfl (hnot_kg me n)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (k : Nat) (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private def cliExecTarget
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (entries0 : FsPath → Option FsEntry)
    (coins origStdin : List (BitVec 8)) :
    List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => ([], entries0, false)
  | some (pn, pd) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then
        ([], entries0, false)
      else match re entries0 (cmdToCallVal cmd pn pd) {}
          (cmdEffInput cmd origStdin) coins with
        | .panic => ([], entries0, true)
        | .err => ([], entries0, false)
        | .ok (st', out) => (out, commitStoresEntries entries0 st', false)
    else ([], entries0, false)

private theorem cliAbort_pre_align
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8))
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin))
    (abortEnv : SepProp) :
    let v := validArgvOfCmd cmd
    (if (cliExecTarget re cmd fs0.entries coins origStdin).2.2 then abortEnv
      else emp) ⊢
      (match parseCliAddress uuidTryParse v.addrBytes with
       | some (pn, pd) =>
         if coins.length ≤ FILE_CAP ∧
             LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v
               origStdin = true ∧
             ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
               LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT <
                 origStdin.length) ∧
             (re fs0.entries (v.toCallVal pn pd) {}
               (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin)
               coins).isPanic
           then ⌜Q .aborted⌝ ∗ abortEnv else emp
       | none => emp) := by
  dsimp only
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
    validArgvOfCmd_props cmd origStdin hnot_kg
  rw [hv_addr, hv_win, hv_send, hv_eff]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    simp only [cliExecTarget, haddr, Bool.false_eq_true, ↓reduceIte]
    exact Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩
    have ht_eq : (cliExecTarget re cmd fs0.entries coins origStdin).2.2 =
        if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
          if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then
            false
          else (re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins).isPanic
        else false := by
      simp only [cliExecTarget, haddr]
      split_ifs with h1 h2
      · rfl
      · cases re fs0.entries (cmdToCallVal cmd pn pd) {}
          (cmdEffInput cmd origStdin) coins <;> rfl
      · rfl
    rw [ht_eq]; dsimp only; rw [hv_call]
    change _ ⊢ (if coins.length ≤ FILE_CAP ∧
      cmdWithinStdinCap cmd origStdin = true ∧
      ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length) ∧
      (re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin)
        coins).isPanic = true
      then ⌜Q .aborted⌝ ∗ abortEnv else emp)
    unfold cliExecEval at hQ; rw [haddr] at hQ; dsimp only at hQ
    by_cases hcap :
        coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · rcases hcap with ⟨hc1, hc2⟩
      by_cases hover :
          cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · simp only [hc1, hc2, and_self, true_and, hover, not_true_eq_false,
          false_and, Bool.false_eq_true, ↓reduceIte]
        exact Entails.rfl
      · cases hre : re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins with
        | panic =>
          simp only [hc1, hc2, and_self, hover, ↓reduceIte, hre] at hQ
          simp only [hc1, hc2, and_self, hover, not_false_eq_true,
            HrmEval.isPanic, ↓reduceIte]
          exact pure_sepConj_intro_left hQ Entails.rfl
        | err =>
          simp only [hc1, hc2, and_self, true_and, hover, not_false_eq_true,
            HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
          exact Entails.rfl
        | ok val =>
          simp only [hc1, hc2, and_self, true_and, hover, not_false_eq_true,
            HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
          exact Entails.rfl
    · have hnot : ¬ (coins.length ≤ FILE_CAP ∧
          cmdWithinStdinCap cmd origStdin = true ∧
          ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length) ∧
          (re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins).isPanic = true) :=
        fun ⟨h1, h2, _⟩ => hcap ⟨h1, h2⟩
      simp only [hcap, hnot, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl

private theorem cliMainPost_align {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8)) (pa sa : Nat)
    (rbOut : MachineRegs) {Q : Outcome → Prop}
    (hQ : Q (cliExecEval re cmd fs0 coins origStdin)) {abortEnv : SepProp}
    (herr_stream : abortEnv ⊢ stderrStream []) :
    let v := validArgvOfCmd cmd
    let t := cliExecTarget re cmd fs0.entries coins origStdin
    (LibsignalBinary.Proofs.Cli.MainExec.cliMainPost m re rp rs v fs0.entries
        (some coins) origStdin [] pa sa rbOut ∗
      emp ∗ (if t.2.2 then emp else abortEnv)) ⊢
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          Q (.exited code t.1 (fsView { fs0 with entries := t.2.1 }))⌝ ∗
        stdoutStream t.1 ∗ stderrStream [] ∗ fsEntries .full t.2.1 := by
  dsimp only
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop :=
    pa - mainValidPhys rp origStdin.length ≤ pa' ∧
    sa - mainValidSlots rs origStdin.length ≤ sa' ∧ rbOut.x0 = code
  have hmk : ∀ {Rest : SepProp} (code : Nat) (out : List (BitVec 8))
      (ent : FsPath → Option FsEntry),
      code < 256 → rbOut.x0 = BitVec.ofNat 64 code →
      Q (.exited code out (fsView { fs0 with entries := ent })) →
      (Rest ⊢ stdoutStream out ∗ stderrStream [] ∗ fsEntries .full ent) →
      Rest ⊢ ∃ₛ c : Nat,
        ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
          Q (.exited c out (fsView { fs0 with entries := ent }))⌝ ∗
        stdoutStream out ∗ stderrStream [] ∗ fsEntries .full ent :=
    fun code out ent hc hr hq hsp =>
      Entails.trans hsp (Entails.trans
        (pure_sepConj_intro_left (And.intro hc (And.intro hr hq)) Entails.rfl)
        (sepExists_intro (fun c =>
          ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
            Q (.exited c out (fsView { fs0 with entries := ent }))⌝ ∗
          stdoutStream out ∗ stderrStream [] ∗ fsEntries .full ent) code))
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
    validArgvOfCmd_props cmd origStdin hnot_kg
  unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost; unfold cliExecEval at hQ
  dsimp only [Option.getD, List.nil_append]
  rw [hv_addr, hv_eff, hv_win, hv_send]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    have ht : cliExecTarget re cmd fs0.entries coins origStdin =
        ([], fs0.entries, false) := by simp [cliExecTarget, haddr]
    rw [ht]; rw [haddr] at hQ; dsimp only at hQ ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
    refine Entails.trans (by sep_cancel :
      _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
    exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
      hmk 2 [] fs0.entries (by decide) hr0 hQ Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap :
        coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · simp only [hcap.1, hcap.2, and_self, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      by_cases hover :
          cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have ht : cliExecTarget re cmd fs0.entries coins origStdin =
            ([], fs0.entries, false) := by
          simp [cliExecTarget, haddr, hcap.1, hcap.2, hover.1, hover.2]
        have hover2 :
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT <
              origStdin.length := hover.2
        rw [ht]
        simp only [hover.1, hover.2, hover2, and_self, ↓reduceIte,
          Bool.false_eq_true] at hQ ⊢
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel :
          _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
            (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
          hmk 1 [] fs0.entries (by decide) hr0 hQ Entails.rfl
      · have hnover' :
            ¬ (cmdIsSend cmd = true ∧
              LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT <
                origStdin.length) := hover
        simp only [hover, hnover', ↓reduceIte] at hQ ⊢
        cases hre : re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins with
        | panic =>
          have ht : (cliExecTarget re cmd fs0.entries coins origStdin).2.2 =
              true := by
            simp [cliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          rw [ht]; simp only [↓reduceIte]
          exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
        | err =>
          have ht : cliExecTarget re cmd fs0.entries coins origStdin =
              ([], fs0.entries, false) := by
            simp [cliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          rw [ht]; rw [hre] at hQ; dsimp only at hQ
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
          refine Entails.trans (by sep_cancel :
            _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
              (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
            hmk 1 [] fs0.entries (by decide) hr0 hQ Entails.rfl
        | ok val =>
          rcases val with ⟨st', out⟩
          have ht : cliExecTarget re cmd fs0.entries coins origStdin =
              (out, commitStoresEntries fs0.entries st', false) := by
            simp [cliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          rw [ht]; rw [hre] at hQ; dsimp only at hQ
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
          refine Entails.trans (by sep_cancel :
            _ ⊢ ⌜bud 0#64 pa' sa'⌝ ∗
              (stdoutStream out ∗ stderrStream [] ∗
                fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
            hmk 0 out (commitStoresEntries fs0.entries st') (by decide) hr0 hQ
              Entails.rfl
    · have ht : cliExecTarget re cmd fs0.entries coins origStdin =
          ([], fs0.entries, false) := by
        simp [cliExecTarget, haddr, hcap]
      rw [ht]
      simp only [hcap, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      refine Entails.trans (by sep_cancel :
        _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
        hmk 2 [] fs0.entries (by decide) hr0 hQ Entails.rfl

/-- Unconditional (`0`-excuse) single-call `.gib2` execution theorem for any
mutant ELF and any non-`keygen` command `cmd`, parameterized by custom `runDom`
and `runEval` (e.g. `cliRunDomWith` / `cliRunEvalWith`). -/
theorem cli_mutant_single_call_runsTo_with_gib2 {elf : ElfImage} {i : Inputs}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes coins : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (hargv : i.argv = cmd.argv)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d)
    (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcoins : (initFsState (cliProcessInputs i)).entries
      (normalizePath (AtomSep.cStringOfBytes
        LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
      some (.file coins))
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) →
      LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval (StoresState × List (BitVec 8)))
    (hpa_ok : mainValidPhys (cliRunPhys pops hops) i.stdin.length ≤ 2 ^ 30)
    (hsa_ok : mainValidSlots (cliRunSlots pops hops) i.stdin.length ≤ 130800)
    (hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264)
    (hpre : cliExecPre runDom runEval cmd
      (initFsState (cliProcessInputs i)).entries coins i.stdin)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
      let fs0 := initFsState (cliProcessInputs i)
      let o := cliExecEval runEval cmd fs0 coins i.stdin
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp i phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      MainCalleeDeps onExit pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom runDom)
        runEval (cliRunPhys pops hops) (cliRunSlots pops hops)
        (cliRunStack m pops hops)
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)) :
    let o := cliExecEval runEval cmd
      (initFsState (cliProcessInputs i)) coins i.stdin
    CliRunsTo elf i o ∧ cliRun elf i = some o := by
  intro o
  let fs0 := initFsState (cliProcessInputs i)
  let t := cliExecTarget runEval cmd fs0.entries coins i.stdin
  have hQ0 : (· = o) (cliExecEval runEval cmd fs0 coins i.stdin) := rfl
  refine cli_mutant_runsTo_of_main_gib2 (o := o) (finalOut := t.1)
    (finalEntries := t.2.1) hpl htls hwf hentry hphdr hphent hphnum hbrk
    hascii hfit hdirs hfiles hcarve hloaded_core hloaded_cli hwritable
    fun s0 hload γ lseFlag featWord hnz => ?_
  let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
  let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let m := mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum γ
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
  let v := validArgvOfCmd cmd
  let pairs := transparentArgvPairs (cliInputs0 i)
  refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m runDom
      runEval (cliRunPhys pops hops) (cliRunSlots pops hops)
      (cliRunStack m pops hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
      fs0.entries (some coins) i.stdin [] (2 ^ 30) 130800,
    t.2.2, emp,
    LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _,
    ?_,
    LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok
      (hdeps s0 hload γ lseFlag featWord hnz) (execveArgvPtr s0.sp) v pairs
      fs0.entries (some coins) i.stdin []
      (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
    ?_, ?_⟩
  · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
    unfold mainStackNeed cliRunStack
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le
    have := m.freeStackNeed_le; omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd :
        (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    obtain ⟨hv_raw, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
      validArgvOfCmd_props cmd i.stdin hnot_kg
    have hplen : pairs.length = v.rawArgs.length := by
      rw [hv_raw, ← hargv]; exact transparentArgvPairs_cliInputs0_length i
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k] :=
      fun k hk hk' => by
        rw [transparentArgvPairs_cliInputs0_snd i k hk]
        exact congrArg bytesOfString (list_getElem_congr (hargv.trans hv_raw.symm)
          k (transparentArgvPairs_cliInputs0_length i ▸ hk) hk')
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP →
        LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v i.stdin = true →
        ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT <
            i.stdin.length) →
        runDom fs0.entries (v.toCallVal pn pd) {}
          (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins ∧
        (∀ st' out, runEval fs0.entries (v.toCallVal pn pd) {}
          (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins =
          .ok (st', out) → CommitStoresValid fs0.entries st') := by
      intro pn pd had hcf hwin hnover
      rw [hv_addr] at had; rw [hv_win] at hwin; rw [hv_send] at hnover
      rw [hv_call, hv_eff]
      exact hpre pn pd had hcf hwin hnover
    rw [sepConj_emp]
    dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
      CliMainSpatialPre, AtomSep.VaGranularity.initSupply]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, by rwa [hv_raw, ← hargv],
        by rwa [hv_raw, ← hargv], htail_bnd, hcoins, hpa_ok, hsa_ok, hpre_v⟩ ?_
    have hab_al := cliAbort_pre_align (Q := (· = o)) runEval cmd
      hnot_kg fs0 coins i.stdin hQ0 abortEnv
    refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
      LibsignalBinary.Proofs.Cli.MainExec.CliArgvCstrsOwn
        (execveArgvPtr s0.sp + 8#64) pairs ∗
      CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗
      AesHwStorageInv pl ∗ SpqrWritableInit pl ∗ fdCredit 1 ∗
      fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
      (by
        sep_rw [spqrOnceStorageInv_of_init pl]
        dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExec.CliArgvCstrsOwn
          (execveArgvPtr s0.sp + 8#64) pairs ∗
        CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries .full fs0.entries ∗ stdoutStream [] ∗
        m.Heap (2 ^ 30) 130800)) hab_al) ?_
    dsimp only [v, abortEnv, abortTidEnv, CliAbortTidEnv]
    repeat rw [sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    exact cliMainPost_align (Q := (· = o)) m runEval
      (cliRunPhys pops hops) (cliRunSlots pops hops) cmd hnot_kg fs0 coins
      i.stdin (2 ^ 30) 130800 rb_out hQ0 (by unfold CliAbortEnv; sep_cancel)

/-- Unconditional (`0`-excuse) single-call `.gib2` execution theorem for any
mutant ELF and any non-`keygen` command `cmd`. -/
theorem cli_mutant_single_call_runsTo_gib2 {elf : ElfImage} {i : Inputs}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes coins : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (hargv : i.argv = cmd.argv)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d)
    (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcoins : (initFsState (cliProcessInputs i)).entries
      (normalizePath (AtomSep.cStringOfBytes
        LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
      some (.file coins))
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hpa_ok : mainValidPhys (cliRunPhys pops hops) i.stdin.length ≤ 2 ^ 30)
    (hsa_ok : mainValidSlots (cliRunSlots pops hops) i.stdin.length ≤ 130800)
    (hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264)
    (hpre : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
      (initFsState (cliProcessInputs i)).entries coins i.stdin)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
      let fs0 := initFsState (cliProcessInputs i)
      let o := cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp i phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      MainCalleeDeps onExit pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom hops))
        (cliRunEval hops) (cliRunPhys pops hops) (cliRunSlots pops hops)
        (cliRunStack m pops hops)
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)) :
    let o := cliExecEval (cliRunEval hops) cmd
      (initFsState (cliProcessInputs i)) coins i.stdin
    CliRunsTo elf i o ∧ cliRun elf i = some o :=
  cli_mutant_single_call_runsTo_with_gib2 hpl htls hwf hentry hphdr hphent
    hphnum hbrk cmd hnot_kg hargv hascii hfit hdirs hfiles hcoins pops hops
    (cliRunDom hops) (cliRunEval hops) hpa_ok hsa_ok hstack_main hpre hcarve
    hloaded_core hloaded_cli hwritable hdeps

/-- On `.send`, `cliExecPre` under `cliRunDomWith`/`cliRunEvalWith` is
definitionally equal to `cliExecPre` under `cliRunDom`/`cliRunEval`. -/
theorem cliExecPre_with_send (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (peer : CryptoVerification.SignalSession.Address)
    (entries : FsPath → Option FsEntry) (coins stdin : List (BitVec 8)) :
    cliExecPre (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDomWith pops hops)
      (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEvalWith pops hops)
      (.send peer) entries coins stdin =
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.send peer) entries coins
      stdin := rfl

/-- On `.send`, `cliExecEval` under `cliRunEvalWith` is definitionally equal to
`cliExecEval` under `cliRunEval`. -/
theorem cliExecEval_with_send (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (peer : CryptoVerification.SignalSession.Address) (fs0 : FsState)
    (coins stdin : List (BitVec 8)) :
    cliExecEval (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEvalWith pops hops)
      (.send peer) fs0 coins stdin =
    cliExecEval (cliRunEval hops) (.send peer) fs0 coins stdin := rfl

/-! ## 4. Turnkey `send` Driver for `aliceSt0` Under Custom `smBuild` / `otrEval` -/

attribute [local irreducible]
  Witnesses.aliceInit0Pair Witnesses.cleanAliceSend0Pair

/-- `CliHrmModelOps` with only `encDom`/`encEval` active (all other arms
vacuously `False`), preserving identical numeric `.gib2` budgets to
`defaultHrmModelOps`. -/
noncomputable def sendOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops
  encEval := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops
  decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
  decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  initPhys := handshakeInitPhys pops sops
  initSlots := handshakeInitSlots pops sops
  hrmPhys := fun n => Nat.max (handshakeDecPrekeyPhys pops sops n)
    (ratchetPhys pops sops n)
  hrmSlots := fun n => Nat.max (handshakeDecPrekeySlots pops sops n)
    (ratchetSlots pops sops n)
  hrmStack := hrmStack

/-- Zero-excuse `CliProtocolModelOps` (`allowSampleNttExcuse = False`,
`allowSignalMsgVerifyMac = False`, `spqrRecvTerminates = False`). -/
noncomputable def sendMutProtocolOps : CliProtocolModelOps :=
  cliProtocolOpsWith False False (fun _ _ => False) (allowConsumeMk := False)
    (bobPre := fun _ _ _ _ _ _ _ => False)
    (signalMsgTryFromDom := fun _ => False)
    (allowPksmTryFrom := False)
    (allowSetUnack := False)

/-- `CliStoresSpqrOps` parameterized only by `smBuild`. -/
noncomputable def sendMutStoresSpqrOps
    (smBuild : ShaCompress → SignalMessageBuilder) : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded
    PoolSerializeBounded cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
    cliKeyCodecPhys cliKeyCodecSlots cliDecodeMaxPhys cliDecodeMaxSlots
    cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliHookStack smBuild

private theorem exec_otrFromSessionState_ok
    (s : SessionState (List (BitVec 8)))
    (sc : CryptoGames.LibsignalSession.SenderChain) (rem : IdentityKey)
    (hsc : s.senderChain = some sc) (hver : s.version.toNat < 256)
    (hrem : s.remoteIdentity = some rem) :
    Mut.exec OutgoingTripleRatchet.fromSessionState s =
      (.ok ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState,
            BitVec.ofNat 8 s.version.toNat, s.localIdentity, rem⟩,
       { s with pqRatchetState := [] }) := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc', rcs, ppk, pqs⟩
  · cases hsc
  · simp only at hsc hrem hver
    injection hsc with h1; subst h1; subst hrem
    have hge : ¬ 256 ≤ (if sv = 0 then 2 else sv).toNat := by
      dsimp only [SessionState.version] at hver; omega
    unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
    dsimp only [Mut.exec, StateT.run, ExceptT.run, bind, ExceptT.bind,
      ExceptT.bindCont, StateT.bind, pure, ExceptT.pure, StateT.pure,
      get, getThe, MonadStateOf.get, StateT.get,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, ExceptT.lift, ExceptT.mk, Functor.map, StateT.map,
      Id.run, Id.instMonad, Pure.pure, Bind.bind, SessionState.version]
    simp only [hge, ↓reduceIte]
    rfl

private theorem otr_encrypt_exec_sendPanics_true
    {PQ PQC : Type} (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (ptext : List (BitVec 8)) (addrs : Option (List (BitVec 8))) (coins : PQC)
    (o : OutgoingTripleRatchet PQ)
    (hp : spqr.sendPanics o.pqrState coins = true) :
    Mut.exec (OutgoingTripleRatchet.encrypt C codec spqr ptext addrs coins) o =
      (.error .panic, o) := by
  unfold OutgoingTripleRatchet.encrypt
  dsimp only [Mut.exec, StateT.run, ExceptT.run, bind, ExceptT.bind,
    ExceptT.bindCont, StateT.bind, pure, ExceptT.pure, StateT.pure,
    get, getThe, MonadStateOf.get, StateT.get,
    liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    StateT.lift, ExceptT.lift, throw, throwThe, MonadExceptOf.throw,
    ExceptT.mk, Functor.map, StateT.map, Id.run, Id.instMonad,
    Pure.pure, Bind.bind]
  simp only [hp, ↓reduceIte]
  rfl

theorem aliceInit0_session_facts :
    ∃ (sc : CryptoGames.LibsignalSession.SenderChain)
      (otr : OutgoingTripleRatchet (List (BitVec 8))),
      aliceInit0Pair.2.session.senderChain = some sc ∧
      aliceInit0Pair.2.session.remoteIdentity = some ⟨⟨bobBundle.idPub⟩⟩ ∧
      aliceInit0Pair.2.session.pendingPreKey = true ∧
      aliceInit0Pair.2.session.version.toNat < 256 ∧
      Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session =
        (.ok otr, { aliceInit0Pair.2.session with pqRatchetState := [] }) ∧
      otr.pqrState = aliceInit0Pair.2.session.pqRatchetState ∧
      otr.senderChainKey.index = 0#32 ∧
      otr.remoteIdentityKey = ⟨⟨bobBundle.idPub⟩⟩ := by
  have hinit := aliceInit0_eq
  unfold initiateState at hinit
  cases hik : SignalPqxdh.Model.initiateKeys
      (CryptoVerification.E2E.modelPrims
        BugInjection.Proofs.Computational.Tier1a.RefinementBridge.dummyUnreached
        realPEParams)
      (CryptoVerification.E2E.initiateInput realPEParams aliceMe bobBundle
        initCoins0) with
  | none => simp [hik] at hinit
  | some dkh =>
    rcases dkh with ⟨dk, hdr⟩
    simp only [hik] at hinit
    cases his : initializeInitiatorSession realPEParams.C
        (pqxdhSpqrSession realPEParams)
        ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C aliceMe.idPriv).publicKey⟩
        ⟨⟨bobBundle.idPub⟩⟩ ⟨bobBundle.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32
          ((initCoins0.toList.drop 160).take 32)) with
    | error _ => simp [his] at hinit
    | ok st =>
      simp only [his, Option.some.injEq] at hinit
      rw [← hinit]
      unfold initializeInitiatorSession at his
      simp only [bind, Except.bind, pure, Except.pure] at his
      cases hcc : CryptoGames.LibsignalSession.rootCreateChain realPEParams.C
          (CryptoGames.HKDF.bytesToKey32
            (CryptoVerification.E2E.ofU8 dk.rootKey))
          ⟨bobBundle.spkPub⟩
          (CryptoGames.LibsignalSession.KeyPair.generate realPEParams.C
            (CryptoGames.HKDF.bytesToKey32
              ((initCoins0.toList.drop 160).take 32))).privateKey with
      | error _ => simp [hcc] at his
      | ok rkck =>
        rcases rkck with ⟨rk1, ck1⟩
        simp only [hcc, Except.ok.injEq] at his
        rw [← his]
        have hver :
            (CryptoGames.LibsignalSession.currentVersion.zeroExtend 32).toNat <
              256 := by decide
        have hck0 : ck1.index = 0#32 := by
          unfold CryptoGames.LibsignalSession.rootCreateChain at hcc
          split at hcc
          · cases hcc
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hcc
            rw [← hcc.2]; rfl
        let kp := CryptoGames.LibsignalSession.KeyPair.generate realPEParams.C
          (CryptoGames.HKDF.bytesToKey32 ((initCoins0.toList.drop 160).take 32))
        let s0 := (((SessionState.new CryptoGames.LibsignalSession.currentVersion
            ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C aliceMe.idPriv).publicKey⟩
            ⟨⟨bobBundle.idPub⟩⟩ rk1
            ((pqxdhSpqrSession realPEParams).init
              CryptoGames.LibsignalSession.SpqrDirection.a2b
              (CryptoGames.HKDF.bytesToKey32
                (CryptoVerification.E2E.ofU8 dk.pqrKey)))).addReceiverChain
            ⟨bobBundle.spkPub⟩
            { key := CryptoGames.HKDF.bytesToKey32
                (CryptoVerification.E2E.ofU8 dk.chainKey), index := 0 }).setSenderChain
            kp ck1).setUnacknowledgedPreKeyMessage
        have hsc0 : s0.senderChain = some ⟨kp, ck1⟩ := rfl
        have hrem0 : s0.remoteIdentity = some ⟨⟨bobBundle.idPub⟩⟩ := rfl
        have hpend0 : s0.pendingPreKey = true := rfl
        have hver0 : s0.version.toNat < 256 := hver
        exact ⟨⟨kp, ck1⟩, _, hsc0, hrem0, hpend0, hver0,
          exec_otrFromSessionState_ok s0 ⟨kp, ck1⟩ ⟨⟨bobBundle.idPub⟩⟩ hsc0 hver0
            hrem0,
          rfl, hck0, rfl⟩

/-- Concrete `OutgoingTripleRatchet` extracted from `aliceSt0`. -/
noncomputable def aliceOtr0 : OutgoingTripleRatchet (List (BitVec 8)) :=
  Classical.choose (Classical.choose_spec aliceInit0_session_facts)

theorem aliceOtr0_spec :
    Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session =
      (.ok aliceOtr0, { aliceInit0Pair.2.session with pqRatchetState := [] }) ∧
    aliceOtr0.pqrState = aliceInit0Pair.2.session.pqRatchetState ∧
    aliceOtr0.senderChainKey.index = 0#32 ∧
    aliceOtr0.remoteIdentityKey = ⟨⟨bobBundle.idPub⟩⟩ ∧
    aliceOtr0.sessionVersion =
      BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
    aliceOtr0.localIdentityKey = aliceInit0Pair.2.session.localIdentity := by
  have h := Classical.choose_spec (Classical.choose_spec aliceInit0_session_facts)
  have hfrom_eq :
      Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session =
        (.ok ⟨(Classical.choose aliceInit0_session_facts).ratchetKey,
              (Classical.choose aliceInit0_session_facts).chainKey,
              aliceInit0Pair.2.session.previousCounter,
              aliceInit0Pair.2.session.pqRatchetState,
              BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat,
              aliceInit0Pair.2.session.localIdentity,
              ⟨⟨bobBundle.idPub⟩⟩⟩,
         { aliceInit0Pair.2.session with pqRatchetState := [] }) :=
    exec_otrFromSessionState_ok aliceInit0Pair.2.session
      (Classical.choose aliceInit0_session_facts) ⟨⟨bobBundle.idPub⟩⟩
      h.1 h.2.2.2.1 h.2.1
  have hfrom_val : aliceOtr0.sessionVersion =
      BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
      aliceOtr0.localIdentityKey = aliceInit0Pair.2.session.localIdentity := by
    have hboth := h.2.2.2.2.1.symm.trans hfrom_eq
    injection hboth with hok _
    injection hok with hotr
    change aliceOtr0 = _ at hotr
    rw [hotr]; exact ⟨rfl, rfl⟩
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
    hfrom_val.1, hfrom_val.2⟩

/-- Serialized `(A, B)` protocol addresses (`36` bytes) for `aliceSt0` `send`. -/
def aliceSendAddrs0 : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse
    (bytesOfString (partyAddress .A).name)
    ((BitVec.ofNat 8 (partyAddress .A).device).zeroExtend 32)
    (bytesOfString (partyAddress .B).name)
    ((BitVec.ofNat 8 (partyAddress .B).device).zeroExtend 32)

private theorem aliceSendAddrs0_len_le :
    ∀ a, aliceSendAddrs0 = some a → a.length ≤ 64 := by
  intro a ha
  unfold aliceSendAddrs0 serializeProtocolAddresses at ha
  rcases h1 : serviceIdParse uuidTryParse (bytesOfString (partyAddress .A).name) with _ | s <;>
    rcases h2 : serviceIdParse uuidTryParse (bytesOfString (partyAddress .B).name) with _ | r <;>
    simp [h1, h2, Option.bind] at ha
  subst ha; simp [addrBytes]

private theorem commitStoresValid_replace_session
    {entries : FsPath → Option FsEntry}
    {peers : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges}
    {k v0 v1 : List (BitVec 8)}
    (h : CommitStoresValid entries
      { identityOwn := [], signed := [], kyberOneTime := [],
        kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers := peers, sessions := [(k, v0)] })
    (hlen : v1.length ≤ FS_SAFE_MAX_FILESIZE) :
    CommitStoresValid entries
      { identityOwn := [], signed := [], kyberOneTime := [],
        kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers := peers, sessions := [(k, v1)] } := by
  rcases h with ⟨htot, h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨htot, h0, h1, h2, h3, h4, h5, ?_, trivial⟩
  rcases h6 with ⟨⟨c1, c2, c3, c4, c5, _, c7, c8, c9⟩, _⟩
  exact ⟨⟨c1, c2, c3, c4, c5, hlen, c7, c8, c9⟩, trivial⟩

/-- Discharges `cliExecPre` and evaluates `cliExecEval` on `aliceSt0` `send` for
any `sops` whose `otrEncryptEval` succeeds with bounded `(smMut, otrMut)`. -/
theorem aliceSt0_send_pre_and_eval_of_otrEval
    (sops : CliStoresSpqrOps)
    (hdec : sops.sessDec = cliStoresSpqrOps.sessDec)
    (henc : sops.sessEnc = cliStoresSpqrOps.sessEnc)
    (hdb : sops.sessDeserBounded = cliStoresSpqrOps.sessDeserBounded)
    (hsb : sops.sessSerBounded = cliStoresSpqrOps.sessSerBounded)
    (hpqr : TopStateTight realCrypto.F realPqxdhPrims.K aliceOtr0.pqrState →
      sops.otrPqrValid aliceOtr0.pqrState)
    (hterm : SpqrSendSampleNttTerminates realCrypto.F aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList) →
      sops.spqrSendTerminates aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList))
    (hrmStack : Nat)
    {smMut : SignalMessage} {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval_otr : sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok (smMut, otrMut))
    (hotr_meta :
      otrMut.sessionVersion =
        BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
      otrMut.localIdentityKey = aliceInit0Pair.2.session.localIdentity)
    (hotr_pre : sops.otrSendPre aliceOtr0 helloBobBytes aliceSendAddrs0
      (coinsTapePad sendCoins0.toList))
    (hotr_all : ∀ serAddrs sm otr',
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
        helloBobBytes serAddrs (coinsTapePad sendCoins0.toList) =
        .ok (sm, otr') →
      otr'.pqrState.length ≤ 286196 ∧
      ((∀ a, serAddrs = some a → a.length ≤ 64) →
        sm.serialized.length ≤ helloBobBytes.length + 512)) :
    let pops := sendMutProtocolOps
    let hops := sendOnlyHrmOps pops sops hrmStack
    let inp := pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.send (partyAddress .B)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let sd0 := ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf aliceInit0Pair.1
        aliceInit0Pair.2)
    let sd' := LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otrMut sd0
    ∃ serBs : List (BitVec 8),
      sops.sessEnc [] (some sd') = some serBs ∧
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        sendCoins0.toList helloBobBytes ∧
      cliExecEval (cliRunEval hops) cmd fs0 sendCoins0.toList helloBobBytes =
        .exited 0
          (wirePrekey :: firstMessageBody aliceInit0Pair.1
            aliceInit0Pair.2.session smMut)
          (fsView { fs0 with
            entries := commitStoresEntries fs0.entries
              { identityPeers :=
                  [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
                    CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)]
                sessions := [(addressTextBytes rName rDev, serBs)] } }) := by
  intro pops hops inp fs0 cmd rName rDev sd0 sd'
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) aliceSt0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr aliceSt0_inSpecDomain
  have hlaws := cliProtocolFullLawsFor_holds
  have hA : addrOfParty (partyAddress .A) (partyAddress .B) aliceSt0.party =
      partyAddress .A := rfl
  have hB : addrOfParty (partyAddress .A) (partyAddress .B)
      aliceSt0.party.other = partyAddress .B := rfl
  have hinp_eq : inp = pqSendInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) aliceSt0 helloBobBytes sendCoins0 :=
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor_partyAddress
      realPEParams aliceSt0 helloBobBytes sendCoins0).symm
  have hinp_raw : inp = LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor
      realPEParams (partyAddress .A) (partyAddress .B) aliceSt0 cmd []
      sendCoins0.toList helloBobBytes := by
    rw [hinp_eq]; unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor
    rw [hB]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := aliceSt0)
    (cmd := cmd) (coins := sendCoins0.toList) (stdin := helloBobBytes)
    hpair nil_dirs_bundle bundleFlat_nil
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd)
    (coins := sendCoins0.toList) (stdin := helloBobBytes)
    nil_dirs_bundle bundleFlat_nil
  have hres_own := hstores.1
  have hpeer := hstores.2.2.2.1
  have hload_clean := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd)
    (coins := sendCoins0.toList) (stdin := helloBobBytes)
    nil_dirs_bundle bundleFlat_nil
  have hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      sops.sessDec fs0.entries [] rName rDev =
      some (some ([], some sd0)) := by
    rw [hdec]
    dsimp only [fs0, rName, rDev, sd0]
    rw [hinp_raw]
    exact hload_clean
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom.1 aliceInit0Pair.1 aliceInit0Pair.2
    (show aliceSt0.session = some (aliceInit0Pair.1, aliceInit0Pair.2) from rfl)
  have hb := reachPqFor_session_clone_bounds hR hsess
  have hparts := sessionDataParts_reachPqFor hR hsess
  have hcl := reachPqFor_senderChainClamped hR
  have hotr_ext : pops.otrExtract sd0 = .ok aliceOtr0 := by
    unfold pops sendMutProtocolOps cliProtocolOpsWith
    dsimp only
    rw [hlaws.otrExtract_ofSession aliceInit0Pair.1 aliceInit0Pair.2 (hsess ▸ hcl),
      aliceOtr0_spec.1]
  have htop_tight : TopStateTight realCrypto.F realPqxdhPrims.K
      aliceOtr0.pqrState := by
    rw [aliceOtr0_spec.2.1, ← hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR
  obtain ⟨hpqr_le, hsm_le_fn⟩ := hotr_all aliceSendAddrs0 smMut otrMut heval_otr
  have hsm_le : smMut.serialized.length ≤ helloBobBytes.length + 512 :=
    hsm_le_fn aliceSendAddrs0_len_le
  have hsp_not_pan :
      CryptoVerification.LibsignalSpqrV1.sendPanicsB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        aliceOtr0.pqrState (coinsTapePad sendCoins0.toList) = false := by
    have h64 : 64 ≤ sendCoins0.toList.length := by decide
    have hok := Witnesses.clean_aliceSt0_send_eq
    unfold CryptoVerification.SignalSession.pqSendModel at hok
    dsimp only [aliceSt0] at hok
    unfold SessionState.messageEncrypt at hok
    rw [show realPEParams.C = realCrypto from rfl, aliceOtr0_spec.1] at hok
    dsimp only at hok
    cases hp : (pqxdhSpqrSession realPEParams).sendPanics
        aliceOtr0.pqrState sendCoins0.toList with
    | true =>
      rw [otr_encrypt_exec_sendPanics_true _ _ _ _ _ _ _ hp] at hok
      simp at hok
    | false =>
      rw [sendPanicsB_eq_sendPanicsPureB]
      change CryptoVerification.LibsignalSpqrV1.sendPanicsPureB _ _ _ _ = false
      unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
      rw [send_fst_coinsTapePad_64 _ _ _ _ h64]
      exact hp
  have hsp_some :
      ((spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList)).isSome = true := by
    have h64 : 64 ≤ sendCoins0.toList.length := by decide
    have hpan0 : (pqxdhSpqrSession realPEParams).sendPanics
        g0.session.pqRatchetState sendCoins0.toList = false := by
      rw [hsess, ← aliceOtr0_spec.2.1]
      rw [sendPanicsB_eq_sendPanicsPureB] at hsp_not_pan
      change CryptoVerification.LibsignalSpqrV1.sendPanicsPureB _ _ _ _ = false
        at hsp_not_pan
      unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB at hsp_not_pan
      rw [send_fst_coinsTapePad_64 _ _ _ _ h64] at hsp_not_pan
      exact hsp_not_pan
    have hsm := reachPqFor_spqr_send_some_or_panic hR h64 hpan0
    change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
    unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢
    rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, aliceOtr0_spec.2.1, ← hsess]
  have hsp_term : sops.spqrSendTerminates aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList) := by
    apply hterm
    rw [aliceOtr0_spec.2.1]
    exact spqrSendSampleNttTerminates_aliceSt0
  have hunack : pops.unackEval sd0 =
      some (some (aliceInit0Pair.1.pending.preKeyId,
        aliceInit0Pair.1.kyber.map (·.preKeyId),
        aliceInit0Pair.1.pending.timestamp, 0#32,
        aliceInit0Pair.1.pending.baseKey,
        aliceInit0Pair.1.kyber.map (·.ciphertext),
        aliceInit0Pair.1.pending.signedPreKeyId)) := by
    unfold pops sendMutProtocolOps cliProtocolOpsWith
    dsimp only
    rw [hlaws.unackEval_ofSession hR hsess]
    simp only [aliceInit0_session_facts.choose_spec.choose_spec.2.2.1, ↓reduceIte]
  have hkyb_opt :
      (match aliceInit0Pair.1.kyber.map (·.preKeyId),
          aliceInit0Pair.1.kyber.map (·.ciphertext) with
      | some id, some bs =>
          (some ⟨id, bs⟩ : Option CryptoGames.LibsignalSessionApi.KyberPayload)
      | _, _ => none) =
      aliceInit0Pair.1.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩ := by
    cases aliceInit0Pair.1.kyber <;> rfl
  have hpksm_ok : pops.pksmBuild
      (BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat)
      aliceInit0Pair.1.localRegistrationId
      aliceInit0Pair.1.pending.preKeyId
      aliceInit0Pair.1.pending.signedPreKeyId
      (aliceInit0Pair.1.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩)
      aliceInit0Pair.1.pending.baseKey
      aliceInit0Pair.2.session.localIdentity smMut =
      .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
        (BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat)
        aliceInit0Pair.1.localRegistrationId
        aliceInit0Pair.1.pending.preKeyId
        aliceInit0Pair.1.pending.signedPreKeyId
        (aliceInit0Pair.1.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩)
        aliceInit0Pair.1.pending.baseKey
        aliceInit0Pair.2.session.localIdentity smMut) := by
    unfold pops sendMutProtocolOps cliProtocolOpsWith
    dsimp only
    exact hlaws.pksmBuild_eq _ _ _ _ _ _ _ _
  have hser_enc : ∃ serBs, sops.sessEnc [] (some sd') = some serBs ∧
      serBs.length ≤ FS_SAFE_MAX_FILESIZE := by
    have hsb_sd' : PoolSerializeBounded [] (some sd') :=
      hlaws.sessSerBounded_of_bounded [] sd' (by simp) nofun
        (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hpqr_le))
    have henc_ok :
        (LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd')).isSome = true := by
      unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc
      rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp henc_ok
    refine ⟨bs, by rw [henc]; exact hbs, ?_⟩
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc at hbs
    injection hbs with hbs'
    subst hbs'
    have hle :
        (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure
          [] (some sd')).length ≤ 2 * FILE_CAP := hsb_sd'.2.2.2.1
    have hcap : 2 * FILE_CAP ≤ FS_SAFE_MAX_FILESIZE := by decide
    omega
  obtain ⟨serBs, hserBs, hserBs_le⟩ := hser_enc
  refine ⟨serBs, hserBs, ?_⟩
  have hrem_ne : sd0.remoteIdentityPublic.isEmpty = false := by
    have hrem := aliceInit0_session_facts.choose_spec.choose_spec.2.1
    dsimp only [sd0, ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hrem]; rfl
  have hrem_dec : decodeIdentityKey sd0.remoteIdentityPublic =
      .ok ⟨⟨bobBundle.idPub⟩⟩ := by
    have hrem := aliceInit0_session_facts.choose_spec.choose_spec.2.1
    dsimp only [sd0, ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hrem]; exact decodeIdentityKey_serialize ⟨⟨bobBundle.idPub⟩⟩
  have haddrs_eq : serializeProtocolAddresses uuidTryParse
      (bytesOfString (partyAddress .A).name)
      ((BitVec.ofNat 8 (partyAddress .A).device).zeroExtend 32)
      rName (rDev.zeroExtend 32) = aliceSendAddrs0 := rfl
  let pmMut := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
    (BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat)
    aliceInit0Pair.1.localRegistrationId
    aliceInit0Pair.1.pending.preKeyId
    aliceInit0Pair.1.pending.signedPreKeyId
    (aliceInit0Pair.1.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩)
    aliceInit0Pair.1.pending.baseKey
    aliceInit0Pair.2.session.localIdentity smMut
  let cmMut := LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageVal.preKey
    pmMut smMut.addresses
  have hcm_eq :
      ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries
        helloBobBytes rName rDev (bytesOfString (partyAddress .A).name)
        (BitVec.ofNat 8 (partyAddress .A).device) [] [] [] sendCoins0.toList =
      .ok (cmMut, [],
        [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
          CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)],
        [(addressTextBytes rName rDev, serBs)]) := by
    unfold ratchetEncEval
    rw [hload]; dsimp only
    rw [hotr_ext]; dsimp only
    rw [hrem_ne, hrem_dec]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.map, hunack]
    have hts_not_neg :
        ((aliceInit0Pair.1.pending.timestamp + 2592000#64).slt 0#64) = false := by
      rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
    rw [hts_not_neg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [aliceOtr0_spec.2.2.1, hsp_not_pan]
    simp only [show (0#32 == BitVec.allOnes 32) = false by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [haddrs_eq, heval_otr]
    dsimp only
    have hreg_eq : sd0.localRegistrationId = aliceInit0Pair.1.localRegistrationId := rfl
    rw [hotr_meta.1, hotr_meta.2, hreg_eq]
    have hpksm_eq : ∀ k,
        pops.pksmBuild
          (BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat)
          aliceInit0Pair.1.localRegistrationId
          aliceInit0Pair.1.pending.preKeyId
          aliceInit0Pair.1.pending.signedPreKeyId k
          aliceInit0Pair.1.pending.baseKey
          aliceInit0Pair.2.session.localIdentity smMut =
        .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
          (BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat)
          aliceInit0Pair.1.localRegistrationId
          aliceInit0Pair.1.pending.preKeyId
          aliceInit0Pair.1.pending.signedPreKeyId k
          aliceInit0Pair.1.pending.baseKey
          aliceInit0Pair.2.session.localIdentity smMut) := by
      intro k
      unfold pops sendMutProtocolOps cliProtocolOpsWith; dsimp only
      exact hlaws.pksmBuild_eq _ _ _ _ _ _ _ _
    rw [hpksm_eq]
    dsimp only [cmMut, pmMut]
    have hcm_fin : ∀ pm,
        ratchetEncFinish sops fs0.entries rName rDev [] [] [] [] sd0
          (.preKey pm smMut.addresses) ⟨⟨bobBundle.idPub⟩⟩ otrMut =
        HrmEval.ok (.preKey pm smMut.addresses, [],
          [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
            CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)],
          [(addressTextBytes rName rDev, serBs)]) := by
      intro pm
      unfold ratchetEncFinish
      have hpeer' := hpeer
      rw [← hinp_raw] at hpeer'
      dsimp only [aliceSt0, addrOfParty, Party.other] at hpeer'
      dsimp only [fs0, rName]
      rw [hpeer']
      simp only [show (({ publicKey := { bytes := Witnesses.bobIdPub } } :
        CryptoGames.LibsignalSession.IdentityKey) ==
        ⟨⟨bobBundle.idPub⟩⟩) = true by decide,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (match sops.sessEnc [] (some sd') with | none => _ | some serBs => _) = _
      rw [hserBs]; rfl
    rw [hcm_fin]
    cases aliceInit0Pair.1.kyber <;> rfl
  have hcm_len_le : cmSerializedLen cmMut ≤ helloBobBytes.length + 65536 := by
    have hhb_len : helloBobBytes.length = 9 := by decide
    unfold cmSerializedLen cmMut
    dsimp only [pmMut]
    unfold CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
      CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
      IdentityKey.serialize
    dsimp only
    simp only [List.length_cons, List.length_append]
    have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤
          11 := by
      cases o with
      | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
      | some v =>
        unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
        rw [List.length_append,
          LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
          LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint
            (by have := v.isLt; omega)]
        have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
          (BitVec.ofNat 64 v.toNat)
        unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField t
          (some pk.serialize)).length ≤ 45 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append,
        LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one ht,
        show pk.serialize.length = 33 by simp [PublicKey.serialize],
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_len_one (by omega)]
      omega
    have hf4 :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField 4
          (some smMut.serialized)).length ≤ smMut.serialized.length + 11 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append,
        LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by omega)]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
        (BitVec.ofNat 64 smMut.serialized.length)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
      aliceInit0Pair.1.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
    have hf78 :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7
          (kybPay.map (·.preKeyId))).length +
        (CryptoGames.LibsignalSessionApi.Prost.bytesField 8
          (kybPay.map (·.ciphertext))).length ≤ 1600 := by
      dsimp only [kybPay]
      cases hxk : aliceInit0Pair.1.kyber with
      | none =>
        simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field,
          CryptoGames.LibsignalSessionApi.Prost.bytesField]
      | some ky =>
        dsimp only [Option.map]
        have := hu 7 (by omega) (some ky.preKeyId)
        unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
        rw [List.length_append, List.length_append,
          LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
          hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk,
          LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by decide),
          show (CryptoVerification.LibsignalProtoCodec.encodeVarint
            (BitVec.ofNat 64 1569)).length = 2 from rfl]
        omega
    have hu1 := hu 1 (by omega) aliceInit0Pair.1.pending.preKeyId
    have hb2 := hb33 2 (by omega) aliceInit0Pair.1.pending.baseKey
    have hb3 := hb33 3 (by omega) aliceInit0Pair.2.session.localIdentity.publicKey
    have hu5 := hu 5 (by omega) (some aliceInit0Pair.1.localRegistrationId)
    have hu6 := hu 6 (by omega) (some aliceInit0Pair.1.pending.signedPreKeyId)
    dsimp only [kybPay] at hf78
    omega
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops
      fs0.entries helloBobBytes rName rDev (bytesOfString (partyAddress .A).name)
      (BitVec.ofNat 8 (partyAddress .A).device) [] [] [] sendCoins0.toList := by
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hdb]
        exact sessDeserBounded_pqInputsFor (cmd := cmd)
          (coins := sendCoins0.toList) (stdin := helloBobBytes)
          hlaws hpair hdom nil_dirs_bundle bundleFlat_nil hg hne, ?_⟩
    intro prev curr hls
    rw [hload] at hls
    injection hls with hp'; injection hp' with hp''
    rcases Prod.mk.inj hp'' with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    have hrem_len : sd0.remoteIdentityPublic.length = 33 := by
      have hrem := aliceInit0_session_facts.choose_spec.choose_spec.2.1
      dsimp only [sd0, ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
      rw [hrem]; simp [IdentityKey.serialize, PublicKey.serialize]
    refine ⟨by omega, fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
    · dsimp only [sd0, ProtoSessionData.ofSession,
        LibsignalBinary.Proofs.Cli.Spec.pqSessionOf] at hp0
      split_ifs at hp0
      · injection hp0 with hp0'; subst hp0'
        dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
        rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
      · cases hp0
    · rw [hotr_ext] at hotr; injection hotr with hotr'; subst hotr'
      refine ⟨hb.2.2.2.2.2.2.1, ?_,
        (fun hnone => by rw [hunack] at hnone; cases hnone),
        (fun _ => by rw [haddrs_eq]; exact hotr_pre),
        fun serAddrs sm otr' henc_o => ?_⟩
      · have hle : aliceInit0Pair.2.session.pqRatchetState.length ≤ 286196 :=
          hb.2.2.2.1
        rw [aliceOtr0_spec.2.1]; omega
      · obtain ⟨hpqr', hsm'_fn⟩ := hotr_all serAddrs sm otr' henc_o
        have hser_sd : sops.sessSerBounded []
            (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr' sd0)) := by
          rw [hsb]
          exact hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
            (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hpqr'))
        refine ⟨by rw [show pops.otrSessionAfter sd0 = cliProtocolOps.otrSessionAfter sd0 from rfl,
                  hlaws.otrSessionAfter_apply]; exact hser_sd,
          hser_sd,
          fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun haddr_le => ?_⟩
        have hsm'_le := hsm'_fn haddr_le
        have hhb_len : helloBobBytes.length = 9 := by decide
        unfold PksmNewBounded optKyberLen
        rw [hunack] at hun
        simp only [Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
        have hopt_le :
            (match kpkId, kyberCtOpt with
            | some id, some bs => 16 + bs.length
            | _, _ => 0) ≤ 1600 := by
          rw [← hkpk, ← hkyb]
          cases hxk : aliceInit0Pair.1.kyber with
          | none => simp
          | some ky =>
            dsimp only [Option.map]
            rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
        cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      rw [hunack] at hun
      simp only [Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htv, hnsec, _, hkyb, _⟩
      rw [← htv, hb.2.2.2.2.2.2.2.2.2.1, ← hnsec]
      refine ⟨by decide, by decide, by decide, fun bs hbs => ?_⟩
      rw [← hkyb] at hbs
      cases hxk : aliceInit0Pair.1.kyber <;>
        simp only [hxk, Option.map, Option.some.injEq] at hbs
      · cases hbs
      · subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hxk]; decide
  have hrec0_le :
      (CryptoVerification.E2E.encodeRecordUnderExtras
        (fun _ => aliceInit0Pair.1) aliceInit0Pair.2).length ≤
        FS_SAFE_MAX_FILESIZE := by
    have h1 := reachPqFor_encodeRecord_le_1209331_of_eq hR hsess
    unfold FS_SAFE_MAX_FILESIZE; omega
  have hcom0' := (commit_peer_session_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := aliceSt0)
    (cmd := cmd) (coins := sendCoins0.toList) (stdin := helloBobBytes)
    hpair nil_dirs_bundle bundleFlat_nil ⟨⟨bobBundle.idPub⟩⟩
    aliceInit0Pair.1 aliceInit0Pair.2 hrec0_le).1
  have hcom0 : CommitStoresValid fs0.entries
      { identityOwn := [], signed := [], kyberOneTime := [],
        kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers :=
          [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
            CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)],
        sessions :=
          [(addressTextBytes rName rDev,
            CryptoVerification.E2E.encodeRecordUnderExtras
              (fun _ => aliceInit0Pair.1) aliceInit0Pair.2)] } := by
    dsimp only [fs0, rName, rDev]; rw [hinp_raw]; exact hcom0'
  have hcom_mut : CommitStoresValid fs0.entries
      { identityPeers :=
          [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
            CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)]
        sessions := [(addressTextBytes rName rDev, serBs)] } :=
    commitStoresValid_replace_session hcom0 hserBs_le
  have hres_own' := hres_own
  rw [← hinp_raw] at hres_own'
  have hdvr0 := hdvr.1 [] nofun
  rw [← hinp_raw] at hdvr0
  have hvalid := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (partyAddress .B) fs0 sendCoins0.toList helloBobBytes
    (validCliAddress_of_pair hpair .B) rfl
    (by decide) (by decide) (by decide)
    (by
      dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, hops, sendOnlyHrmOps]
      rw [hres_own']; dsimp only
      refine ⟨hdvr0, ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩, ?_⟩
      · rw [hload] at hls
        injection hls with h1; injection h1 with h2
        rcases Prod.mk.inj h2 with ⟨_, hsd⟩
        injection hsd with hsd'; subst hsd'
        rw [hotr_ext] at hotr; injection hotr with hotr'; subst hotr'
        exact ⟨hpqr htop_tight, fun _ => Or.inr hsp_some, Or.inr hsp_term⟩
      · intro cm c1 c2 c3 hok
        dsimp only [cmd, aliceSt0, addrOfParty] at hok
        rw [hcm_eq] at hok; injection hok with hp
        rcases Prod.mk.inj hp with ⟨rfl, _⟩
        exact hcm_len_le)
    (by
      intro st' out hok
      dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, sendOnlyHrmOps] at hok
      rw [hres_own'] at hok; dsimp only [cmd, aliceSt0, addrOfParty] at hok
      rw [hcm_eq] at hok; injection hok with hp
      rcases Prod.mk.inj hp with ⟨rfl, _⟩
      exact hcom_mut)
  refine ⟨hvalid.1, ?_⟩
  rw [hvalid.2]
  dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, sendOnlyHrmOps]
  rw [hres_own']; dsimp only [cmd, aliceSt0, addrOfParty]; rw [hcm_eq]
  rfl

/-- Turnkey zero-excuse live-ELF `send` execution theorem on `aliceSt0` for any
mutant whose `SignalMessage::new` implements `smBuild` (while keeping all
non-protocol, `ProtocolCoreSubCtxs`, `CliRuntimeFmtCtx`, and `CliAllLoadedCtx`
atoms intact — e.g. `Natural/Bug25`). -/
theorem cli_mutant_send_smBuild_aliceSt0_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hsyms : CliStoresTraitSymPlacement pl)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (smBuild : ShaCompress → SignalMessageBuilder)
    (hsm_len_le : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      (smBuild realCrypto.F ver mk addrs srk ctr pctr ct sIk rIk pq).serialized.length ≤
        ct.length + 496)
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_rat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hloaded_set : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSetSessionStateCtx pl)
    (hloaded_find : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCtx pl)
    (hloaded_ser : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsm_new :
      let inp := pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0
      let pops := sendMutProtocolOps
      let sops := sendMutStoresSpqrOps smBuild
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
        (initFsState (cliProcessInputs inp)) sendCoins0.toList helloBobBytes
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        ∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
          (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8)
          (macKey : BitVec 256) (addrOwn : SepProp)
          (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
          (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
          (localIk remoteIk : IdentityKey) (pa sa : Nat),
          OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
            addrOwn →
          AbiCallOk onExit (pl.symAddr signalMessageNewSym) mainCtx
            (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr
              localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
              addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
              remoteIk pa sa
              (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
              (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
              cliSpqrSendBudgets.signalMsgNewStack (smBuild realCrypto.F))) :
    let inp := pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let sd0 := ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf aliceInit0Pair.1
        aliceInit0Pair.2)
    ∃ (smMut : SignalMessage)
      (otrMut : OutgoingTripleRatchet (List (BitVec 8)))
      (serBs : List (BitVec 8)),
      otrEncryptPureWith realCrypto.F realPqxdhPrims.K (smBuild realCrypto.F)
        aliceOtr0 helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
        .ok (smMut, otrMut) ∧
      sessEnc [] (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto
        otrMut sd0)) = some serBs ∧
      cliRun elf inp = some (.exited 0
        (wirePrekey :: firstMessageBody aliceInit0Pair.1
          aliceInit0Pair.2.session smMut)
        (fsView { fs0 with
          entries := commitStoresEntries fs0.entries
            { identityPeers :=
                [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
                  CryptoGames.LibsignalSession.IdentityKey).publicKey.serialize)]
              sessions := [(addressTextBytes rName rDev, serBs)] } })) := by
  intro inp fs0 rName rDev sd0
  let pops := sendMutProtocolOps
  let sops := sendMutStoresSpqrOps smBuild
  let hrmStk := hrmStackMax pops sops
  let hops := sendOnlyHrmOps pops sops hrmStk
  let cmd := Cmd.send (partyAddress .B)
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) aliceSt0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr aliceSt0_inSpecDomain
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom.1 aliceInit0Pair.1 aliceInit0Pair.2
    (show aliceSt0.session = some (aliceInit0Pair.1, aliceInit0Pair.2) from rfl)
  have htop_tight : TopStateTight realCrypto.F realPqxdhPrims.K
      aliceOtr0.pqrState := by
    rw [aliceOtr0_spec.2.1, ← hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR
  have hsp_some :
      ((spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList)).isSome = true := by
    have h64 : 64 ≤ sendCoins0.toList.length := by decide
    have hok := Witnesses.clean_aliceSt0_send_eq
    unfold CryptoVerification.SignalSession.pqSendModel at hok
    dsimp only [aliceSt0] at hok
    unfold SessionState.messageEncrypt at hok
    rw [show realPEParams.C = realCrypto from rfl, aliceOtr0_spec.1] at hok
    dsimp only at hok
    cases hp : (pqxdhSpqrSession realPEParams).sendPanics
        aliceOtr0.pqrState sendCoins0.toList with
    | true =>
      rw [otr_encrypt_exec_sendPanics_true _ _ _ _ _ _ _ hp] at hok
      simp at hok
    | false =>
      have hsm := reachPqFor_spqr_send_some_or_panic hR h64 (by
        rw [hsess, ← aliceOtr0_spec.2.1]; exact hp)
      change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
      unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢
      rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, aliceOtr0_spec.2.1, ← hsess]
  obtain ⟨⟨newPqr, pqKey, pqMsg⟩, hsp⟩ := Option.isSome_iff_exists.mp hsp_some
  have hotr_eval_any : ∀ serAddrs,
      ∃ sm otr',
        otrEncryptPureWith realCrypto.F realPqxdhPrims.K (smBuild realCrypto.F)
          aliceOtr0 helloBobBytes serAddrs (coinsTapePad sendCoins0.toList) =
          .ok (sm, otr') ∧
        otr'.pqrState = newPqr ∧
        otr'.sessionVersion = aliceOtr0.sessionVersion ∧
        otr'.localIdentityKey = aliceOtr0.localIdentityKey ∧
        ((∀ a, serAddrs = some a → a.length ≤ 64) →
          sm.serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs
    unfold otrEncryptPureWith
    rw [hsp]; dsimp only
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun haddr_le => ?_⟩
    have hfb : ∀ l : List CryptoGames.CBC.Block,
        (l.flatMap CryptoGames.CBC.blockToBytesLE).length = 16 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have hbl : (CryptoGames.CBC.blockToBytesLE b).length = 16 := by
          simp [CryptoGames.CBC.blockToBytesLE]
        omega
    have hct_le :
        (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
          ((aliceOtr0.senderChainKey.messageKeys realCrypto.F).generateKeys
            realCrypto.F pqKey).cipherKey
          ((aliceOtr0.senderChainKey.messageKeys realCrypto.F).generateKeys
            realCrypto.F pqKey).iv helloBobBytes).length ≤
          helloBobBytes.length + 16 := by
      unfold CryptoGames.LibsignalSession.aesCbcEncrypt
      rw [hfb, List.Vector.toList_length]
      unfold CryptoGames.CBC.nBlocks; omega
    have hsm_ct := hsm_len_le aliceOtr0.sessionVersion
      ((aliceOtr0.senderChainKey.messageKeys realCrypto.F).generateKeys
        realCrypto.F pqKey).macKey
      serAddrs aliceOtr0.senderRatchetKey.publicKey
      aliceOtr0.senderChainKey.index aliceOtr0.previousCounter
      (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        ((aliceOtr0.senderChainKey.messageKeys realCrypto.F).generateKeys
          realCrypto.F pqKey).cipherKey
        ((aliceOtr0.senderChainKey.messageKeys realCrypto.F).generateKeys
          realCrypto.F pqKey).iv helloBobBytes)
      aliceOtr0.localIdentityKey aliceOtr0.remoteIdentityKey pqMsg
      (Nat.le_trans
        (CryptoVerification.E2E.V1.spqrV1Send_msg_len_le
          realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp)
        (by decide))
      haddr_le
    omega
  have hnew_pqr_le : newPqr.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _ htop_tight hsp)
  obtain ⟨smMut, otrMut, heval_otr, _, hmeta_v, hmeta_ik, _⟩ :=
    hotr_eval_any aliceSendAddrs0
  have hotr_all : ∀ serAddrs sm otr',
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
        helloBobBytes serAddrs (coinsTapePad sendCoins0.toList) =
        .ok (sm, otr') →
      otr'.pqrState.length ≤ 286196 ∧
      ((∀ a, serAddrs = some a → a.length ≤ 64) →
        sm.serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs sm otr' heq
    obtain ⟨sm0, otr0, he0, hpqr0, _, _, hsm0⟩ := hotr_eval_any serAddrs
    change otrEncryptPureWith realCrypto.F realPqxdhPrims.K (smBuild realCrypto.F)
      _ _ _ _ = _ at heq
    rw [he0] at heq; injection heq with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨hpqr0 ▸ hnew_pqr_le, hsm0⟩
  obtain ⟨serBs, hserBs, hpre, heval⟩ :=
    aliceSt0_send_pre_and_eval_of_otrEval sops rfl rfl rfl rfl id id hrmStk
      heval_otr ⟨hmeta_v.trans aliceOtr0_spec.2.2.2.2.1,
        hmeta_ik.trans aliceOtr0_spec.2.2.2.2.2⟩ trivial hotr_all
  have hplStart := cliStartupPlacement_of_full hfull
  have hplMut := mutantStartupPlacement_of_startup hplStart
  have hargv_ok := LibsignalBinary.Proofs.Cli.MainBridge8.pqCmd_argv_valid_for
    (validCliAddress_of_pair hpair .B) cmd (Or.inr (Or.inl rfl))
  have hinp_raw : inp = LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor
      realPEParams (partyAddress .A) (partyAddress .B) aliceSt0 cmd []
      sendCoins0.toList helloBobBytes := by
    have h1 := (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor_partyAddress
      realPEParams aliceSt0 helloBobBytes sendCoins0).symm
    have hB : addrOfParty (partyAddress .A) (partyAddress .B)
        aliceSt0.party.other = partyAddress .B := rfl
    change pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0 = _
    rw [h1]; unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor
    rw [hB]
  have hdirs_ok : ∀ d ∈ inp.dirs, LoadablePath d :=
    pqInputs_dirs_loadable realPEParams aliceSt0 cmd [] sendCoins0.toList
      helloBobBytes nil_dirs_bundle
  have hfiles_ok : ∀ f ∈ inp.files, LoadableFile f := by
    rw [hinp_raw]
    exact pqInputsFor_files_loadable hpair hdom (cmd := cmd) (extra := [])
      (coins := sendCoins0.toList) (stdin := helloBobBytes)
      (by intro _ h; cases h) (by decide)
  have hcoins_ok :
      (initFsState (cliProcessInputs inp)).entries
        (normalizePath (AtomSep.cStringOfBytes
          LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
        some (.file sendCoins0.toList) := by
    rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair aliceSt0 cmd
      bundleFlat_nil sendCoins0.toList helloBobBytes
  have hstdin : inp.stdin = helloBobBytes := rfl
  have hpa_ok : mainValidPhys (cliRunPhys pops hops) inp.stdin.length ≤ 2 ^ 30 := by
    change mainValidPhys (cliRunPhys cliProtocolOps
      (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
        (hrmStackMax cliProtocolOps cliStoresSpqrOps))) inp.stdin.length ≤ 2 ^ 30
    exact mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le inp.stdin.length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) inp.stdin.length ≤ 130800 := by
    change mainValidSlots (cliRunSlots cliProtocolOps
      (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
        (hrmStackMax cliProtocolOps cliStoresSpqrOps))) inp.stdin.length ≤ 130800
    exact mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le inp.stdin.length
  have hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264 :=
    cli_stack_main_le
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_with_gib2 (i := inp) hplMut htls
    hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    rfl hargv_ok.1 hargv_ok.2.1 hdirs_ok hfiles_ok hcoins_ok
    pops hops
    (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDomWith pops hops)
    (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEvalWith pops hops)
    hpa_ok hsa_ok hstack_main (hstdin.symm ▸ hpre) hcarve
    (nonProtocol_to_core hloaded_np)
    (Entails.trans hloaded_cli cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 hload γ lseFlag featWord hnz => by
      dsimp only
      rw [hstdin]
      let o := cliExecEval
        (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEvalWith pops hops) cmd
        fs0 sendCoins0.toList helloBobBytes
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp inp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
        Entails.trans hload_proj hloaded_cli
      have hnp_ctx : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr
          phdrBytes tdataBytes := Entails.trans hload_proj hloaded_np
      have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
        nonProtocol_to_runtime hnp_ctx
      have hw_ctx : mainCtx ⊢ WireLoadedCtx pl :=
        nonProtocol_to_wire hnp_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hlse_ctx : mainCtx ⊢
          AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded
            lseFlag := by
        rw [hfull.extra.sym_lse]
        dsimp only [mainCtx, CliMainStartupCtx]; sep_frame
      have hlog_ctx : mainCtx ⊢ MaxLogOffCtx pl :=
        LibsignalBinary.Proofs.Cli.LinkExtProtocol1.mainCtx_to_maxLogOff
      have hcrypto_ctx : mainCtx ⊢ ProtocolCryptoCtx pl :=
        Entails.trans hload_proj hloaded_prot.crypto
      have hrat_ctx : mainCtx ⊢ ProtocolRatchetPqxdhCtx pl :=
        Entails.trans hload_proj hloaded_rat
      have hhrm_ctx : mainCtx ⊢ CliHrmLoadedCtx pl :=
        Entails.trans hload_proj hloaded_hrm
      have hproto : CliExtProtocol onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops (CliAbortPre abortTidEnv) :=
        LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliExtProtocol_of_ratchetCore
          (allowExcuse := False) (allowVerifyMac := False)
          (spqrRecvTerm := fun _ _ => False) (allowSetSessionState := True)
          (allowAllocFormat := True) (allowConsumeMk := False)
          (dhRatchetEvict := true) (bobPre := fun _ _ _ _ _ _ _ => False)
          (commitSpqrState := true)
          (signalMsgTryFromDom := fun _ => False)
          (allowPksmTryFrom := False) (allowSetUnack := False)
          hplStart hplFmt hrt hwire rfl hloaded_np hloaded_prot
          (fun _ => hloaded_fmt) (fun hf => False.elim hf)
          (fun _ _ _ _ _ _ hf => False.elim hf)
          (fun hf => False.elim hf) (fun hf => False.elim hf)
          (fun _ => LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_set_session_state_of_ctx
            hplStart hloaded_np hloaded_prot hloaded_set)
          (fun hf => False.elim hf)
          (LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_handshake_keys_derive_of_ctx
            hplStart hloaded_np hloaded_prot
            (Entails.trans hloaded_rat
              LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            AtomSep.Reaches.assert_pure (φ := False)
              (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.initializeBobSessionSpec]
                  exact (AtomSep.sepConj_elim_right _ _).trans
                    ((AtomSep.sepConj_elim_right _ _).trans
                      ((AtomSep.sepConj_elim_right _ _).trans
                        ((sepConj_elim_left _ _).trans
                          (pure_elim fun h => pure_intro h.2.2.2.2.2.2.1)))))
              False.elim)
          (fun hf => False.elim hf)
          (LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_root_key_create_chain_of_ctx
            hplStart hrt hwire hloaded_np hloaded_prot
            (Entails.trans hloaded_rat
              LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
          (fun hf => False.elim hf)
          (LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_ratchet_find_recv_ck_of_ctx
            hplStart hwire hloaded_np hloaded_prot hloaded_find)
          (fun hf => False.elim hf)
          (fun pPtr aPtr sPtr dqP dqK params ePre pa sa =>
            LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_spqr_initial_state_of_nonProtocol
              hfull hrt inp (· = o) s0.sp γ hnp_ctx hlog_ctx hm_ctx
              pPtr aPtr sPtr dqP dqK params ePre pa sa)
          (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
            vacuous_spqr_recv_ok m stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
              pa sa)
          (fun hf => False.elim hf)
      have hpanic := cliPanicLocContracts_of_nonProtocol hfull htls inp (· = o)
        s0.sp γ lseFlag featWord
        (Entails.trans (by sep_cancel : (LoadedCtx ∗ emp) ⊢ LoadedCtx) hloaded_np)
      have hspqr_send := cliSpqrSendExtDeps_of_nonProtocol (allowOtr := True)
        hfull hrt inp (· = o) s0.sp γ lseFlag hnp_ctx (fun _ => hcrypto_ctx)
        (fun _ => hrat_ctx) hlse_ctx hlog_ctx hm_ctx
        (fun _ => hsm_new s0 hload γ lseFlag featWord hnz)
      have hspqr_panic := cliSpqrSendPanicExtDeps_of_nonProtocol (allowOtr := True)
        hfull hrt inp (· = o) s0.sp γ lseFlag hnp_ctx (fun _ => hcrypto_ctx)
        (fun _ => hrat_ctx) hlse_ctx hm_ctx hpanic
      have hext : CliExternalSubsystemDeps onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops sops cliSpqrSendBudgets
          cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
          cliCallocStack cliHookStack (CliAbortPre abortTidEnv)
          (smBuild realCrypto.F) :=
        { runtime := hrt
          runtimeCtx := hrt_ctx
          wire := hwire
          wireCtx := hw_ctx
          protocolWire := cli_protocolExtWire_of_nonProtocol hplStart hrt hwire
            hloaded_np hloaded_prot.core
          decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol hplStart
            hrt hwire hloaded_np hloaded_prot.core
          kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol hplStart hrt
            hwire hloaded_np hloaded_prot.core
          service_id_parse_ok := cli_service_id_parse_of_nonProtocol hplStart hrt
            hwire hloaded_np hloaded_prot.core
          protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol hplStart
            hplFmt hrt hloaded_np hloaded_fmt hloaded_prot.fmtPrimary
          protocol := hproto
          spqrSend := hspqr_send
          spqrSendPanic := hspqr_panic
          identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol hplStart
            hloaded_prot.core
          public_key_eq_ok := cli_public_key_eq_of_nonProtocol hplStart hwire
            hloaded_np hloaded_prot.core
          public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol hplStart
            hrt hloaded_np hloaded_prot.core
          identity_key_pair_try_from_ok :=
            cli_identity_key_pair_try_from_of_nonProtocol hplStart hrt hwire
              hloaded_np hloaded_prot
          session_record_deserialize_ok :=
            cli_session_record_deserialize_of_nonProtocol hplStart hrt hwire
              hloaded_np hloaded_prot
          session_record_serialize_ok :=
            cli_session_record_serialize_of_nonProtocol hplStart hrt hwire
              hloaded_np hloaded_prot hloaded_ser
          pre_key_record_deserialize_ok :=
            cli_pre_key_record_deserialize_of_nonProtocol hplStart hrt hwire
              hloaded_np hloaded_prot
          spqr_recv_panic := vacuous_spqr_recv_panic m pops (fun _ _ h => h) }
      have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx hext
      have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx hext
      have hs := mkCliExtStoresSpqr hplStart.cliAll hsyms hcli_ctx
        (Entails.trans hload_proj hloaded_dirPut) hm_ctx hlog_al
        cli_dec_phys_le cli_dec_slots_le
        cli_add_phys_le cli_add_slots_le hext
      have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
        hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
        fun s dP nP dqD dqN d n pa sa =>
          LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
            pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
            hrt_ctx hm_ctx
      obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m pops sops
      have hrm : CliHrmContracts onExit pl mainCtx m hops
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv) :=
        { initiate_ok := vacuous_initiate_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := vacuous_decrypt_prekey_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
          encrypt_ok := fun sr pt r l s id nx dqP dqR dqL dqF dqT dqS ent ptx
              rn rd ln ld c1 c2 c3 tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.RatchetEncrypt.ratchet_encrypt_ok m
              realCrypto.F realPqxdhPrims.K pops sops hops
              (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
              sr pt r l s id nx dqP dqR dqL dqF dqT
              dqS ent ptx rn rd ln ld c1 c2 c3 tp_ pa sa hplStart.cliAll.hrm
              hhrm_ctx hm_ctx hproto hs
              (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl
              (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt
          decrypt_signal_ok := vacuous_decrypt_signal_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h) }
      exact
        { placement := hplStart.cliAll
          loadedCtx := hcli_ctx
          mainCode := Entails.trans (nonProtocol_to_core hnp_ctx)
            (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
          runtime := hrt
          runtimeCtx := hrt_ctx
          mallocCtx := hm_ctx
          address_ok := hleaf.cli_address_ok
          run_ok := fun sr cp sp ip np di df dt ent c st inp_ tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.MainRun.cli_run_with_ok m pops hops hproto
              hleaf hrm hplStart.cliAll hcli_ctx hrt_ctx hm_ctx
              sr cp sp ip np di df dt ent c st inp_ tp_ pa sa }
  refine ⟨smMut, otrMut, serBs, heval_otr, hserBs, ?_⟩
  rw [hstdin, cliExecEval_with_send, heval] at hruns
  exact hruns.2

end BugInjection.Proofs.Computational.Tier1a.SingleCallExec
