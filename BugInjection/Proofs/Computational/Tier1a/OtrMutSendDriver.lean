/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
public import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew
public import BugInjection.Proofs.Computational.Tier1a.WrongSenderNew
public import BugInjection.Proofs.Computational.Tier1a.SendMutPure
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.SpqrSend
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.RatchetEncrypt
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import GeneratedLean.ProtocolAtoms
import BugInjection.Proofs.Computational.Tier1a.SessionDecode
import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp
import BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp

/-!
# Generalized Zero-Excuse `OtrMutOps` `send` Driver (`OtrMutSendDriver`)

Image-free (zero `GeneratedLean.BugInjectionMutant*`, zero `Symbolic.*`)
whole-process `.gib2` `send` driver over `OtrEncryptMutant` + `Hooks v2`'s
`cliExtProtocol_of_ratchetCore` and `allowOtr := False` `spqr_send_coins_*`.

Serves all three remaining Tier 1a `send` bugs:
1. `Natural/Bug18` (`ChainKey::{message_keys,next_chain_key}`)
2. `Historical/WrongReceiverUks` (`SignalMessage::new`)
3. `Historical/WrongSenderUks` (`SignalMessage::new`)
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp StackBelow emp memPool ptsTo ptsToU8 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_mono_left
  sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey OutgoingTripleRatchet PublicKey ShaCompress
  SignalMessage
)
open CryptoVerification.E2E (firstMessageBody pqxdhSpqrSession wirePrekey)
open CryptoVerification.LibsignalSpqrV1 (
  Send sendPanicsB spqrDeps spqrHkdfWith spqrV1 toSpqrModel
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess cliProcessInputs cliRun fsView
  partyAddress pqSendInputs realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliStaticWritable
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_spqrSend
  cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  CliPanicLocContracts PanicConstLocationCtx
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolCryptoCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolPqxdhAcceptCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OutgoingTripleRatchetOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacAtom compute_mac_atom_of_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliHwStorageInv addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps coinsTapePad
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  chainKeyMessageKeysSym chainKeyNextChainKeySym otrEncryptCoinsAtom
  signalMessageNewSym
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets OtrValidAddrs
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainKeyNextChainKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend (
  spqrSendPhysNeed spqrSendSlotsNeed spqrSendStackNeed
  spqr_send_coins_ok spqr_send_coins_panic
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  ctext_length_eq_outLen otrEncryptPhysNeed otrEncryptSlotsNeed
  otrEncryptStackNeed
)
open LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement cliMainRunLeafDeps_mk
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmContracts)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunEval cliRunPhys cliRunSlots)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  commitStoresEntries mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainDeps (
  hrmStackMax hrmStack_bounds otrEncryptStackNeed_le_max storesPollStack_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys
  cliDecodeMaxSlots cliHookStack cliKeyCodecPhys cliKeyCodecSlots
  cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le
  cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliExtProtocol_of_ratchetCore
  cli_decode_varint_slow_of_nonProtocol cli_handshake_keys_derive_of_ctx
  cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol
  cli_initialize_bob_session_of_ctxs cli_kem_pub_key_len_of_nonProtocol
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cliProtocolOpsWith
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
  cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  cli_memset_uninit_of_nonProtocol nonProtocol_to_core nonProtocol_to_runtime
  nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendPanicExtDeps_of_core
  cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx
  cli_mkg_generate_keys_of_ctx cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  reachPqFor_spqr_send_some_or_panic send_fst_coinsTapePad_64
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval defaultHrmModelOps mainValidPhys_default_le
  mainValidSlots_default_le nil_dirs_bundle pqInputsFor_coins_entry
  pqInputsFor_files_loadable pqInputs_dirs_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  cliAllLoadedCtx_to_mutantStartupCli
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  CliSpqrSendMutExtDeps OtrMutOps otrEncryptCoinsSpecOf otrEncryptPureOf
  otr_encrypt_mutant_ok otr_encrypt_mutant_panic
)
open BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey (
  bug18MsgKeysAtom bug18NextCkAtom bug18_message_keys_atom_ok
  bug18_next_chain_key_atom_ok bug18_next_chain_key_panic_loc_ok
)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp (
  wrongReceiverNewAtom
)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew (
  wrong_receiver_signal_message_new_ok
)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp (
  wrongSenderNewAtom
)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNew (
  wrong_sender_signal_message_new_ok
)
open BugInjection.Proofs.Computational.Tier1a.SendMutPure (
  aliceOtr0_spqr_msg_ne_nil bug18OtrOps wrongReceiverOtrOps wrongSenderOtrOps
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring (
  smNewOfMac_len_le
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  aliceOtr0 aliceOtr0_spec aliceSendAddrs0
  aliceSt0_send_pre_and_eval_of_otrEval cli_mutant_single_call_runsTo_gib2
  mutantStartupPlacement_of_startup sendOnlyHrmOps vacuous_decrypt_prekey_ok
  vacuous_decrypt_signal_ok vacuous_initiate_ok vacuous_spqr_recv_ok
  vacuous_spqr_recv_panic
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceInit0Pair aliceSt0 aliceSt0_inSpecDomain bobBundle helloBobBytes
  sendCoins0
)

/-! ## 1. `OtrMutOps` Model Ops & Pure Length/Domain Helpers -/

/-- Zero-excuse `CliProtocolModelOps` for `OtrMutOps` `send` drivers
(disables unused `set_session_state`, `verify_mac`, and `consume_message_key`
hooks so `Bug18`'s mutated `ChainKey` does not block `CliExtProtocol`). -/
noncomputable def otrMutProtocolOps : CliProtocolModelOps :=
  cliProtocolOpsWith (allowExcuse := False) (allowVerifyMac := False)
    (spqrRecvTerm := fun _ _ => False) (allowSetSessionState := False)
    (allowAllocFormat := True) (allowConsumeMk := False)
    (bobPre := fun _ _ _ _ _ _ _ => False)
    (signalMsgTryFromDom := fun _ => False)
    (allowPksmTryFrom := False) (allowSetUnack := False)

/-- `CliStoresSpqrOps` specialized to an `OtrMutOps realCrypto.F` and pinned to
`aliceOtr0` / `sendCoins0` for `otrPqrValid` & `spqrSendTerminates`. -/
noncomputable def otrMutStoresSpqrOps (ops : OtrMutOps realCrypto.F) :
    CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrPqrValid := fun pqr =>
      TopStateTight realCrypto.F realPqxdhPrims.K pqr ∧
      pqr = aliceOtr0.pqrState
    spqrSendTerminates := fun pqr padded =>
      SpqrSendSampleNttTerminates realCrypto.F pqr padded ∧
      pqr = aliceOtr0.pqrState ∧ padded = coinsTapePad sendCoins0.toList
    otrEncryptEval := fun _ K otr pt addrs tape =>
      (otrEncryptPureOf ops K otr pt addrs tape).map fun ((sm, _), otr') =>
        (sm, otr')
    otrSendPre := fun otr pt addrs padded =>
      ∀ (s : Send) pqrKey,
        (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState padded =
          some (s.state, pqrKey, s.msg) →
        let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys
          realCrypto.F pqrKey
        let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt
          CryptoGames.AES256.aes256Enc mks.cipherKey mks.iv pt
        ops.smDom otr.sessionVersion mks.macKey addrs
          otr.senderRatchetKey.publicKey otr.senderChainKey.index
          otr.previousCounter ctext otr.localIdentityKey
          otr.remoteIdentityKey s.msg }

theorem bug18_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((bug18OtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct sIk rIk
        pq).1.serialized.length ≤ ct.length + 496 :=
  fun ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha =>
    smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
      ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha

theorem wrongReceiver_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((wrongReceiverOtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct
        sIk rIk pq).1.serialized.length ≤ ct.length + 496 :=
  fun ver mk _addrs srk ctr pctr ct sIk rIk pq hpq _ =>
    smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
      ver mk none srk ctr pctr ct sIk rIk pq hpq (fun _ h => by cases h)

theorem wrongSender_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((wrongSenderOtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct
        sIk rIk pq).1.serialized.length ≤ ct.length + 496 := by
  intro ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha
  refine smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
    ver mk (addrs.map (·.drop 18)) srk ctr pctr ct sIk rIk pq hpq ?_
  intro a hmap
  cases addrs with
  | none => cases hmap
  | some orig =>
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    have hle := ha orig rfl
    simp only [List.length_drop]
    omega

theorem ctext_length_ne_zero (ck : BitVec 256) (iv : CryptoGames.CBC.Block)
    (pt : List (BitVec 8)) :
    (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
      ck iv pt).length ≠ 0 := by
  rw [ctext_length_eq_outLen]; omega

/-! ## 2. Turnkey `OtrMutOps` Live-ELF `send` Driver (`0-sorry`) -/

attribute [local irreducible] Witnesses.aliceInit0Pair

/-- Turnkey zero-excuse live-ELF `send` execution theorem on `aliceSt0` for any
mutant modeled by `OtrMutOps realCrypto.F` (`Bug18`, `WrongReceiverUks`,
`WrongSenderUks`). -/
theorem cli_mutant_send_otrMut_aliceSt0_runsTo {elf : ElfImage}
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
    (ops : OtrMutOps realCrypto.F)
    (hsm_addrs : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).2 =
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).1.addresses)
    (hsm_len_le : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).1.serialized.length ≤
        ct.length + 496)
    (hsmDom_alice : ∀ (s : Send) pqrKey,
      (spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList) = some (s.state, pqrKey, s.msg) →
      let mks := (ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
        realCrypto.F pqrKey
      let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt
        CryptoGames.AES256.aes256Enc mks.cipherKey mks.iv helloBobBytes
      ops.smDom aliceOtr0.sessionVersion mks.macKey aliceSendAddrs0
        aliceOtr0.senderRatchetKey.publicKey aliceOtr0.senderChainKey.index
        aliceOtr0.previousCounter ctext aliceOtr0.localIdentityKey
        aliceOtr0.remoteIdentityKey s.msg)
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
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hloaded_derive : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hloaded_pqxdh : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hloaded_bob : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hloaded_rc : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmut_ext :
      let inp := pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0
      let pops := otrMutProtocolOps
      let sops := otrMutStoresSpqrOps ops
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
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliSpqrSendMutExtDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
          cliSpqrSendBudgets ops ∧
        (∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
            (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
            (pt : List (BitVec 8)) (ao : SepProp)
            (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
            (pa sa cap : Nat),
          OtrValidAddrs m.Block lap rap sa_opt ao →
          rb.sp.toNat % 16 = 0 → sops.otrStack ≤ cap →
          rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp →
          rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
          sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 →
          sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
          ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 →
          otr.pqrState.length ≤ 300000 →
          sops.otrPqrValid otr.pqrState →
          sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
          (sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
              (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad tape) = true ∨
            (((spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
                (coinsTapePad tape)).isSome = true ∧
              otr.senderChainKey.index = BitVec.allOnes 32)) →
          sops.otrSendPre otr pt sa_opt (coinsTapePad tape) →
          sops.otrPhys pt.length ≤ pa → sops.otrSlots pt.length ≤ sa →
          (∀ sretS : BitVec 64,
            AbiCallOk onExit
              (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
              mainCtx
              (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.spqrSendCoinsSpec pl
                realCrypto.F realPqxdhPrims.K m.Heap m.Block sretS sfp np .full
                dqt otr.pqrState tape pa sa
                (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
                (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
                (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack))) →
          (∀ (rbS : MachineRegs) (sretS : BitVec 64),
            rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = sfp →
            sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
            CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
              (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
              otr.pqrState (coinsTapePad tape) = true →
            Reaches onExit
              (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
              (mainCtx ∗ regsOwn rbS ∗
                StackBelow rbS.sp
                  (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack) ∗
                ptsToUninit sretS 0x48 ∗
                LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own m.Block
                  sfp .full otr.pqrState ∗
                CoinsState pl dqt np tape ∗ m.Heap pa sa ∗
                LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl ∗
                abortPre) (fun _ => ⌜False⌝)) →
          Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
            (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
              OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
              ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
              CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
            (fun _ => ⌜False⌝))) :
    let inp := pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let sd0 := ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf aliceInit0Pair.1
        aliceInit0Pair.2)
    ∃ (smMut : SignalMessage) (outAddrs : Option (List (BitVec 8)))
      (otrMut : OutgoingTripleRatchet (List (BitVec 8)))
      (serBs : List (BitVec 8)),
      otrEncryptPureOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes
        aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
        .ok ((smMut, outAddrs), otrMut) ∧
      sessEnc [] (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto
        otrMut sd0)) = some serBs ∧
      cliRun elf inp = some (.exited 0
        (wirePrekey :: firstMessageBody aliceInit0Pair.1
          aliceInit0Pair.2.session smMut)
        (fsView { fs0 with
          entries := commitStoresEntries fs0.entries
            { identityPeers :=
                [(rName, (⟨⟨bobBundle.idPub⟩⟩ :
                  IdentityKey).publicKey.serialize)]
              sessions := [(addressTextBytes rName rDev, serBs)] } })) := by
  intro inp fs0 rName rDev sd0
  let pops := otrMutProtocolOps
  let sops := otrMutStoresSpqrOps ops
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
    unfold CryptoGames.LibsignalSession.SessionState.messageEncrypt at hok
    rw [show realPEParams.C = realCrypto from rfl, aliceOtr0_spec.1] at hok
    dsimp only at hok
    cases hp : (pqxdhSpqrSession realPEParams).sendPanics
        aliceOtr0.pqrState sendCoins0.toList with
    | true =>
      have hpan_ex : ∀ addrs, CryptoGames.LibsignalSession.Mut.exec
          (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
            realCrypto CryptoVerification.LibsignalProtoCodec.protoSignalCodec
            (pqxdhSpqrSession realPEParams) helloBobBytes addrs
            sendCoins0.toList) aliceOtr0 =
          (.error CryptoGames.LibsignalSession.SignalProtocolError.panic,
            aliceOtr0) := by
        intro addrs
        unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
        dsimp only [CryptoGames.LibsignalSession.Mut.exec, StateT.run,
          ExceptT.run, bind, ExceptT.bind, ExceptT.bindCont, StateT.bind,
          pure, ExceptT.pure, StateT.pure, get, getThe, MonadStateOf.get,
          StateT.get, liftM, monadLift, MonadLiftT.monadLift,
          MonadLift.monadLift, StateT.lift, ExceptT.lift, throw, throwThe,
          MonadExceptOf.throw, ExceptT.mk, Functor.map, StateT.map, Id.run,
          Id.instMonad, Pure.pure, Bind.bind]
        simp only [hp, ↓reduceIte]
        rfl
      rw [hpan_ex] at hok
      simp at hok
    | false =>
      have hsm := reachPqFor_spqr_send_some_or_panic hR h64 (by
        rw [hsess, ← aliceOtr0_spec.2.1]; exact hp)
      change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
      unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢
      rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, aliceOtr0_spec.2.1, ← hsess]
  obtain ⟨⟨newPqr, pqKey, pqMsg⟩, hsp⟩ := Option.isSome_iff_exists.mp hsp_some
  have hotr_eval_any : ∀ serAddrs,
      ∃ sm outAddrs otr',
        otrEncryptPureOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes serAddrs
          (coinsTapePad sendCoins0.toList) = .ok ((sm, outAddrs), otr') ∧
        otr'.pqrState = newPqr ∧
        otr'.sessionVersion = aliceOtr0.sessionVersion ∧
        otr'.localIdentityKey = aliceOtr0.localIdentityKey ∧
        ((∀ a, serAddrs = some a → a.length ≤ 64) →
          sm.serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs
    unfold otrEncryptPureOf
    rw [hsp]; dsimp only
    refine ⟨_, _, _, rfl, rfl, rfl, rfl, fun haddr_le => ?_⟩
    have hct_le :
        (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
          ((ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
            realCrypto.F pqKey).cipherKey
          ((ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
            realCrypto.F pqKey).iv helloBobBytes).length ≤
          helloBobBytes.length + 16 := by
      rw [ctext_length_eq_outLen]; omega
    have hsm_ct := hsm_len_le aliceOtr0.sessionVersion
      ((ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
        realCrypto.F pqKey).macKey
      serAddrs aliceOtr0.senderRatchetKey.publicKey
      aliceOtr0.senderChainKey.index aliceOtr0.previousCounter
      (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        ((ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
          realCrypto.F pqKey).cipherKey
        ((ops.ckMessageKeys aliceOtr0.senderChainKey).generateKeys
          realCrypto.F pqKey).iv helloBobBytes)
      aliceOtr0.localIdentityKey aliceOtr0.remoteIdentityKey pqMsg
      (Nat.le_trans
        (CryptoVerification.E2E.V1.spqrV1Send_msg_len_le
          realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp)
        (by decide))
      haddr_le
    exact Nat.le_trans hsm_ct (Nat.add_le_add_right hct_le 496)
  have hnew_pqr_le : newPqr.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _ htop_tight hsp)
  obtain ⟨smMut, outAddrs, otrMut, heval_otr_raw, _, hmeta_v, hmeta_ik, _⟩ :=
    hotr_eval_any aliceSendAddrs0
  have heval_otr : sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok (smMut, otrMut) := by
    change (otrEncryptPureOf ops realPqxdhPrims.K _ _ _ _).map _ = _
    rw [heval_otr_raw]; rfl
  have hotr_all : ∀ serAddrs sm otr',
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
        helloBobBytes serAddrs (coinsTapePad sendCoins0.toList) =
        .ok (sm, otr') →
      otr'.pqrState.length ≤ 286196 ∧
      ((∀ a, serAddrs = some a → a.length ≤ 64) →
        sm.serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs sm otr' heq
    obtain ⟨sm0, oa0, otr0, he0, hpqr0, _, _, hsm0⟩ := hotr_eval_any serAddrs
    change (otrEncryptPureOf ops realPqxdhPrims.K _ _ _ _).map _ = _ at heq
    rw [he0] at heq; dsimp only [Except.map] at heq
    injection heq with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨hpqr0 ▸ hnew_pqr_le, hsm0⟩
  obtain ⟨serBs, hserBs, hpre, heval⟩ :=
    aliceSt0_send_pre_and_eval_of_otrEval sops rfl rfl rfl rfl
      (fun ht => ⟨ht, rfl⟩) (fun ht => ⟨ht, rfl, rfl⟩) hrmStk
      heval_otr ⟨hmeta_v.trans aliceOtr0_spec.2.2.2.2.1,
        hmeta_ik.trans aliceOtr0_spec.2.2.2.2.2⟩ hsmDom_alice hotr_all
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
  have hdirs_ok :=
    pqInputs_dirs_loadable realPEParams aliceSt0 cmd [] sendCoins0.toList
      helloBobBytes nil_dirs_bundle
  have hfiles_ok := by
    have hf := pqInputsFor_files_loadable hpair hdom (cmd := cmd) (extra := [])
      (coins := sendCoins0.toList) (stdin := helloBobBytes)
      (by intro _ h; cases h) (by decide)
    rwa [← hinp_raw] at hf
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
    rw [hstdin]
    change mainValidPhys (cliRunPhys cliProtocolOps
      (defaultHrmModelOps cliProtocolOps
        cliStoresSpqrOps (hrmStackMax cliProtocolOps cliStoresSpqrOps)))
        helloBobBytes.length ≤ 2 ^ 30
    exact mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le helloBobBytes.length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) inp.stdin.length ≤ 130800 := by
    rw [hstdin]
    change mainValidSlots (cliRunSlots cliProtocolOps
      (defaultHrmModelOps cliProtocolOps
        cliStoresSpqrOps (hrmStackMax cliProtocolOps cliStoresSpqrOps)))
        helloBobBytes.length ≤ 130800
    exact mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le helloBobBytes.length
  have hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264 :=
    cli_stack_main_le
  have hpre_inp : LibsignalBinary.Proofs.Cli.MainBridge8.cliExecPre
      (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDom hops) (cliRunEval hops)
      cmd fs0.entries sendCoins0.toList inp.stdin := by
    rw [hstdin]; exact hpre
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have _ := hloaded_pqxdh; have _ := hloaded_bob
  have hruns := SingleCallExec.cli_mutant_single_call_runsTo_with_gib2 (i := inp) hplMut htls
    hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    rfl hargv_ok.1 hargv_ok.2.1 hdirs_ok hfiles_ok hcoins_ok
    pops hops
    (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDomWith pops hops)
    (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEvalWith pops hops)
    hpa_ok hsa_ok hstack_main hpre_inp hcarve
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
      let abortPre := CliAbortPre abortTidEnv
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
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded
            lseFlag := by
        rw [hfull.extra.sym_lse]
        dsimp only [mainCtx, CliMainStartupCtx]; sep_frame
      have hlog_ctx : mainCtx ⊢ MaxLogOffCtx pl :=
        LibsignalBinary.Proofs.Cli.LinkExtProtocol1.mainCtx_to_maxLogOff
      have hhrm_ctx : mainCtx ⊢ CliHrmLoadedCtx pl :=
        Entails.trans hload_proj hloaded_hrm
      have hproto : CliExtProtocol onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops abortPre :=
        cliExtProtocol_of_ratchetCore (allowExcuse := False)
          (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
          (allowSetSessionState := False) (allowAllocFormat := True)
          (allowConsumeMk := False) (bobPre := fun _ _ _ _ _ _ _ => False)
          (commitSpqrState := true)
          (signalMsgTryFromDom := fun _ => False)
          (allowPksmTryFrom := False) (allowSetUnack := False)
          hplStart hplFmt hrt hwire rfl hloaded_np hloaded_prot
          (fun _ => hloaded_fmt) (fun hf => False.elim hf)
          (fun _ _ _ _ _ _ hf => False.elim hf)
          (fun hf => False.elim hf) (fun hf => False.elim hf)
          (fun hf => False.elim hf) (fun hf => False.elim hf)
          (cli_handshake_keys_derive_of_ctx hplStart hloaded_np hloaded_prot
            hloaded_derive)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            AtomSep.Reaches.assert_pure (φ := False)
              (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.initializeBobSessionSpec]
                  exact (AtomSep.sepConj_elim_right _ _).trans
                    ((AtomSep.sepConj_elim_right _ _).trans
                      ((AtomSep.sepConj_elim_right _ _).trans
                        ((AtomSep.sepConj_elim_left _ _).trans
                          (AtomSep.pure_elim fun h =>
                            AtomSep.pure_intro h.2.2.2.2.2.2.1)))))
              False.elim)
          (fun hf => False.elim hf)
          (cli_root_key_create_chain_of_ctx hplStart hrt hwire hloaded_np
            hloaded_prot hloaded_rc)
          (fun hf => False.elim hf)
          (cli_ratchet_find_recv_ck_of_ctx hplStart hwire hloaded_np
            hloaded_prot hloaded_find)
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
      have hspqr_send0 := cliSpqrSendExtDeps_of_core (allowOtr := False)
        (smBuild := SignalMessage.new realCrypto.F CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
        (mkgGen := fun g s => g.generateKeys realCrypto.F s)
        hfull hrt inp (· = o) s0.sp γ lseFlag hnp_ctx hlse_ctx hlog_ctx hm_ctx
        (fun hf => False.elim hf) (fun hf => False.elim hf)
        (fun hf => False.elim hf) (fun hf => False.elim hf)
      have hspqr_panic0 := cliSpqrSendPanicExtDeps_of_core (allowOtr := False)
        hfull hrt inp (· = o) s0.sp γ lseFlag hnp_ctx hlse_ctx hm_ctx hpanic
        (fun hf => False.elim hf)
      have hioCtx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx pl :=
        Entails.trans (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_mainCore
          hcli_ctx)
          (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
      have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit
          pl mainCtx m :=
        { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
          wire := cli_protocolExtWire_of_nonProtocol hplStart hrt hwire
            hloaded_np hloaded_prot.core
          decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol
            hplStart hrt hwire hloaded_np hloaded_prot.core
          kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol hplStart hrt
            hwire hloaded_np hloaded_prot.core
          service_id_parse_ok := cli_service_id_parse_of_nonProtocol hplStart
            hrt hwire hloaded_np hloaded_prot.core
          read_file_missing_ok := fun sr pp df dp ent pb =>
            LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp
              ent pb hplStart.cliAll.io hioCtx
          read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
            LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df
              dp ent pb ct pa sa hplStart.cliAll.io hioCtx hm_ctx }
      have hsExt : LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresExtDeps
          onExit pl mainCtx m sops.sessDec sops.sessEnc sops.sessDeserBounded
          sops.sessSerBounded cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys
          cliKeyCodecSlots :=
        { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
          read_file_missing_ok := hpExt.read_file_missing_ok
          read_file_existing_ok := hpExt.read_file_existing_ok
          identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol
            hplStart hloaded_prot.core
          public_key_eq_ok := cli_public_key_eq_of_nonProtocol hplStart hwire
            hloaded_np hloaded_prot.core
          public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol
            hplStart hrt hloaded_np hloaded_prot.core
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
              hloaded_np hloaded_prot }
      have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        (Entails.trans hload_proj hloaded_dirPut) hsExt
        (fun s dP nP dqD dqN d n pa sa =>
          LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
            pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
            hrt_ctx hm_ctx)
        (fun s sP dq bs pa sa hne =>
          LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
            hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt s sP
            dq bs pa sa hne)
      have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
        hplStart.cliAll.stores hsyms (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
        hintra (storesPollStack_le m) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      obtain ⟨hextMut, hotr_panic⟩ := hmut_ext s0 hload γ lseFlag featWord hnz
      have hotr_stk := otrEncryptStackNeed_le_max m cliSpqrSendBudgets
        cliCallocStack cliHookStack
      have hspqr_ctx := cliAllLoadedCtx_to_spqrSend hcli_ctx
      have hsend_ok_fn : ∀ (sretS sfp np : BitVec 64) (dqSt dqt : Dfrac)
          (pqr tape : List (BitVec 8)) (pa sa : Nat),
          AbiCallOk onExit
            (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
            mainCtx
            (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.spqrSendCoinsSpec pl
              realCrypto.F realPqxdhPrims.K m.Heap m.Block sretS sfp np dqSt
              dqt pqr tape pa sa
              (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
              (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
              (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)) :=
        fun sretS sfp np dqSt dqt pqr tape pa sa =>
          spqr_send_coins_ok m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
            cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys
            cliAddEpochMaxSlots cliCallocStack cliHookStack abortPre
            hplStart.cliAll.spqrSend hspqr_ctx hrt_ctx hm_ctx hspqr_send0
            hspqr_panic0 cli_dec_phys_le cli_dec_slots_le cli_add_phys_le
            cli_add_slots_le hlog_al sretS sfp np dqSt dqt pqr tape pa sa
      have hsend_panic_fn : ∀ (sfp np : BitVec 64) (dqt : Dfrac)
          (pqr tape : List (BitVec 8)) (pa sa : Nat)
          (hpqr_len : pqr.length ≤ 300000)
          (htight : TopStateTight realCrypto.F realPqxdhPrims.K pqr)
          (hterm : SpqrSendSampleNttTerminates realCrypto.F pqr (coinsTapePad tape))
          (hpa : spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys ≤ pa)
          (hsa : spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots ≤ sa)
          (hsfp_al : sfp.toNat % 8 = 0) (hsfp_bnd : sfp.toNat + 24 ≤ 2 ^ 64)
          (rbS : MachineRegs) (sretS : BitVec 64),
          rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = sfp →
          sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
          CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
            (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
            pqr (coinsTapePad tape) = true →
          Reaches onExit
            (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
            (mainCtx ∗ regsOwn rbS ∗
              StackBelow rbS.sp
                (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack) ∗
              ptsToUninit sretS 0x48 ∗
              LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own m.Block
                sfp .full pqr ∗
              CoinsState pl dqt np tape ∗ m.Heap pa sa ∗
              LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl ∗
              abortPre) (fun _ => ⌜False⌝) :=
        fun sfp np dqt pqr tape pa sa hpqr_len htight hterm hpa hsa hsfp_al
            hsfp_bnd rbS sretS hspS hx0S hx1S hsret_al hsret_bnd hpanP =>
          spqr_send_coins_panic m realCrypto.F realPqxdhPrims.K
            LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.mlkem768Incremental_encaps1Total
            cliSpqrSendBudgets cliDecodeMaxPhys cliDecodeMaxSlots
            cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliHookStack
            abortPre hplStart.cliAll.spqrSend hspqr_ctx hrt_ctx hm_ctx
            hspqr_send0 hspqr_panic0 cli_dec_phys_le cli_dec_slots_le
            cli_add_phys_le cli_add_slots_le rbS sretS sfp np .full dqt pqr
            tape pa sa _ hspS (Nat.le_refl _) hx0S hx1S hsret_al hsret_bnd
            hsfp_al hsfp_bnd hpqr_len htight hterm hpanP hpa hsa
      have hs : CliExtStoresSpqr onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops sops abortPre :=
        { runtime := hrt, runtimeCtx := hrt_ctx, wire := hwire, wireCtx := hw_ctx
          decode_varint_slow_ok := hpExt.decode_varint_slow_ok
          protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol hplStart
            hplFmt hrt hloaded_np hloaded_fmt hloaded_prot.fmtPrimary
          fut_drop_noop_ok := hstores.fut_drop_noop_ok
          vt_load_session := hstores.vt_load_session
          vt_store_session := hstores.vt_store_session
          vt_get_id_kp := hstores.vt_get_id_kp
          vt_get_local_reg := hstores.vt_get_local_reg
          vt_save_identity := hstores.vt_save_identity
          vt_is_trusted_id := hstores.vt_is_trusted_id
          vt_get_identity := hstores.vt_get_identity
          vt_get_spk := hstores.vt_get_spk
          vt_get_opk := hstores.vt_get_opk
          vt_remove_opk := hstores.vt_remove_opk
          vt_get_kpk := hstores.vt_get_kpk
          vt_mark_kpk := hstores.vt_mark_kpk
          load_session_ok := hstores.load_session_ok
          store_session_ok := hstores.store_session_ok
          get_id_kp_ok := hstores.get_id_kp_ok
          get_local_reg_ok := hstores.get_local_reg_ok
          save_identity_ok := hstores.save_identity_ok
          is_trusted_id_ok := hstores.is_trusted_id_ok
          get_identity_ok := hstores.get_identity_ok
          get_spk_ok := hstores.get_spk_ok
          get_opk_ok := hstores.get_opk_ok
          remove_opk_ok := hstores.remove_opk_ok
          get_kpk_ok := hstores.get_kpk_ok
          mark_kpk_ok := hstores.mark_kpk_ok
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
          otr_encrypt_coins_ok := fun sr sfp ptp lap rap np dqp dqt otr pt ao
              sa_opt tape pa sa haddr => by
            intro rb cap hsp_al hcap
            dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.otrEncryptCoinsSpec,
              sops, otrMutStoresSpqrOps]
            refine Reaches.mono_pre
              (P' := ⌜rb.x0 = sr ∧ rb.x1 = sfp ∧ rb.x2 = ptp ∧
                  rb.x3 = BitVec.ofNat 64 pt.length ∧ rb.x4 = lap ∧ rb.x5 = rap ∧
                  sr.toNat % 8 = 0 ∧ sr.toNat + 120 ≤ 2 ^ 64 ∧
                  sfp.toNat % 8 = 0 ∧ sfp.toNat + 200 ≤ 2 ^ 64 ∧
                  ptp.toNat + pt.length < 2 ^ 64 ∧ pt.length < 2 ^ 30 ∧
                  otr.pqrState.length ≤ 300000 ∧
                  (TopStateTight realCrypto.F realPqxdhPrims.K otr.pqrState ∧
                    otr.pqrState = aliceOtr0.pqrState) ∧
                  otr.senderChainKey.index ≠ BitVec.allOnes 32 ∧
                  (SpqrSendSampleNttTerminates realCrypto.F otr.pqrState
                      (coinsTapePad tape) ∧
                    otr.pqrState = aliceOtr0.pqrState ∧
                    coinsTapePad tape = coinsTapePad sendCoins0.toList) ∧
                  sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
                    (spqrHkdfWith realCrypto.F) otr.pqrState
                    (coinsTapePad tape) = false ∧
                  (∀ (s : Send) pqrKey,
                    (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
                      (coinsTapePad tape) = some (s.state, pqrKey, s.msg) →
                    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys
                      realCrypto.F pqrKey
                    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt
                      CryptoGames.AES256.aes256Enc mks.cipherKey mks.iv pt
                    ops.smDom otr.sessionVersion mks.macKey sa_opt
                      otr.senderRatchetKey.publicKey otr.senderChainKey.index
                      otr.previousCounter ctext otr.localIdentityKey
                      otr.remoteIdentityKey s.msg) ∧
                  (otrMutStoresSpqrOps ops).otrPhys pt.length ≤ pa ∧
                  (otrMutStoresSpqrOps ops).otrSlots pt.length ≤ sa⌝ ∗
                (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                  ptsToUninit sr 120 ∗
                  OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
                  ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
                  CliHwStorageInv pl ∗ m.Heap pa sa))
              (by sep_perm) ?_
            refine Reaches.pure_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
                h10, h11, h12, h13, h14, h15, h16, h17, hsendPre, h19, h20⟩ => ?_
            have hmut_ok := otr_encrypt_mutant_ok hplStart.cliAll.spqrSend
              hspqr_ctx hm_ctx hrt_ctx hextMut sr sfp ptp lap rap np dqp dqt
              otr pt ao sa_opt tape pa sa
              (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
              (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
              (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)
              haddr hsendPre hsend_ok_fn
            refine Reaches.mono_post (fun _ => ?_)
              (Reaches.mono_pre ?_
                (hmut_ok rb cap hsp_al (Nat.le_trans hotr_stk hcap)))
            · dsimp only [otrEncryptCoinsSpecOf]
              refine sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
                sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _
                    (AtomSep.sepExists_mono fun _ =>
                      AtomSep.sepExists_mono fun _ =>
                      AtomSep.sepExists_mono fun _ =>
                      sepConj_mono_right _ (sepConj_mono_left _ ?_)))))
              unfold otrEncryptPureOf
              rw [show LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.coinsTapePad tape =
                  coinsTapePad tape from rfl]
              cases (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
                  (coinsTapePad tape) with
              | none => exact Entails.rfl
              | some v =>
                rcases v with ⟨st', k', msg'⟩
                dsimp only [Except.map]
                rw [← hsm_addrs]; exact Entails.rfl
            · dsimp only [otrEncryptCoinsSpecOf, CliHwStorageInv]
              refine Entails.trans ?_
                (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _
                    (pure_sepConj_intro_left
                      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                       h14.1, h15, h16.1, h17, h19, h20⟩ Entails.rfl))))
              sep_perm
          otr_encrypt_coins_stuck := fun hf => False.elim hf
          otr_encrypt_coins_panic := fun rb sr sfp ptp lap rap np dqp dqt otr pt
              ao sa_opt tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5
              hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hpqr_len hval hterm hpan hsendPre
              hpa hsa =>
            hotr_panic rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa
              sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2
              hpt1 hpt2 hpqr_len hval hterm hpan hsendPre hpa hsa
              (fun sretS => hsend_ok_fn sretS sfp np .full dqt otr.pqrState tape pa sa)
              (hsend_panic_fn sfp np dqt otr.pqrState tape pa sa hpqr_len hval.1
                hterm.1
                (Nat.le_trans (by
                  dsimp only [sops, otrMutStoresSpqrOps, cliStoresSpqrOps,
                    LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
                    otrEncryptPhysNeed]; omega) hpa)
                (Nat.le_trans (by
                  dsimp only [sops, otrMutStoresSpqrOps, cliStoresSpqrOps,
                    LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
                    otrEncryptSlotsNeed]; omega) hsa)
                hsf1 (by omega))
          spqr_recv_panic := vacuous_spqr_recv_panic m pops (fun _ _ h => h) }
      have hleaf := cliMainRunLeafDeps_mk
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
              sr pt r l s id nx dqP dqR dqL dqF dqT dqS ent ptx rn rd ln ld
              c1 c2 c3 tp_ pa sa hplStart.cliAll.hrm hhrm_ctx hm_ctx hproto hs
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
  refine ⟨smMut, outAddrs, otrMut, serBs, heval_otr_raw, hserBs, ?_⟩
  have hrun_eq : cliRunEval hops =
      cliRunEval (sendOnlyHrmOps SingleCallExec.sendMutProtocolOps sops hrmStk) := rfl
  rw [hstdin, SingleCallExec.cliExecEval_with_send, hrun_eq, heval] at hruns
  exact hruns.2

/-! ## 3. Turnkey `Bug18` & `WrongReceiverUks` `OtrMutExtDeps` Builders -/

/-- Generic panic-branch adapter from `CliSpqrSendMutExtDeps` + `hck_panic` when
`ops.smDom` holds whenever `ct.length ≠ 0 ∧ pq.length ≠ 0` (covers `Bug18` and
`WrongReceiverUks`). -/
theorem otrMut_panic_of_nzDom {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ops : OtrMutOps realCrypto.F}
    (hpl : LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ops)
    (hck_panic : ∀ ckPtr sretPtr dqCk ck pa sa,
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
          pa sa cliSpqrSendBudgets.ckNextChainKeyStack))
    (hdom_nz : ∀ ver mk addrs srk ctr pctr ct lik rik pq,
      ct.length ≠ 0 → pq.length ≠ 0 →
      ops.smDom ver mk addrs srk ctr pctr ct lik rik pq)
    (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
    (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pt : List (BitVec 8)) (ao : SepProp)
    (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa cap : Nat)
    (haddr : OtrValidAddrs m.Block lap rap sa_opt ao)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : (otrMutStoresSpqrOps ops).otrStack ≤ cap)
    (hx0 : rb.x0 = sr) (hx1 : rb.x1 = sfp) (hx2 : rb.x2 = ptp)
    (hx3 : rb.x3 = BitVec.ofNat 64 pt.length) (hx4 : rb.x4 = lap)
    (hx5 : rb.x5 = rap) (hsf1 : sfp.toNat % 8 = 0)
    (hsf2 : sfp.toNat + 200 ≤ 2 ^ 64) (hpt1 : ptp.toNat + pt.length < 2 ^ 64)
    (hpt2 : pt.length < 2 ^ 30) (hpqr_len : otr.pqrState.length ≤ 300000)
    (hval : (otrMutStoresSpqrOps ops).otrPqrValid otr.pqrState)
    (hterm : (otrMutStoresSpqrOps ops).spqrSendTerminates otr.pqrState
      (coinsTapePad tape))
    (hpan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
        (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad tape) = true ∨
      (((spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
          (coinsTapePad tape)).isSome = true ∧
        otr.senderChainKey.index = BitVec.allOnes 32))
    (hpa : (otrMutStoresSpqrOps ops).otrPhys pt.length ≤ pa)
    (hsa : (otrMutStoresSpqrOps ops).otrSlots pt.length ≤ sa)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit
        (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
        ctx
        (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.spqrSendCoinsSpec pl
          realCrypto.F realPqxdhPrims.K m.Heap m.Block sretS sfp np .full dqt
          otr.pqrState tape pa sa
          (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
          (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
          (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)))
    (hsend_panic : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = sfp →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        otr.pqrState (coinsTapePad tape) = true →
      Reaches onExit
        (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗
          StackBelow rbS.sp
            (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack) ∗
          ptsToUninit sretS 0x48 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own m.Block sfp
            .full otr.pqrState ∗
          CoinsState pl dqt np tape ∗ m.Heap pa sa ∗
          LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl ∗
          abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
        OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
        ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) := by
  have hotr_stk := otrEncryptStackNeed_le_max m cliSpqrSendBudgets
    cliCallocStack cliHookStack
  refine otr_encrypt_mutant_panic hpl hctx hext hck_panic rb sr sfp ptp lap rap
    np dqp dqt otr pt ao sa_opt tape pa sa
    (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
    (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
    (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)
    cap haddr ?_ hsp (Nat.le_trans hotr_stk hcap) hx0 hx1 hx2 hx3 hx4 hx5
    hsf1 hsf2 hpt1 hpt2 hpqr_len hval.1 hterm.1 hpan hpa hsa hsend_ok
    hsend_panic
  intro s pqrKey hsp
  change (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
      (coinsTapePad tape) = some (s.state, pqrKey, s.msg) at hsp
  have hmsg_nz : s.msg.length ≠ 0 := by
    rw [hterm.2.1, hterm.2.2] at hsp
    exact aliceOtr0_spqr_msg_ne_nil hsp
  exact hdom_nz _ _ _ _ _ _ _ _ _ _ (ctext_length_ne_zero _ _ pt) hmsg_nz

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Natural/Bug18`. -/
theorem cli_bug18_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcode_mk : ctx ⊢ CodeAtomLoaded bug18MsgKeysAtom pl)
    (hcode_nx : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hloc321 : ctx ⊢ PanicConstLocationCtx
      (bytesOfString "attempt to add with overflow")
      (pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_mk : pl.symAddr chainKeyMessageKeysSym =
      pl.atomAddr bug18MsgKeysAtom.id)
    (hsym_nx : pl.symAddr chainKeyNextChainKeySym =
      pl.atomAddr bug18NextCkAtom.id)
    (hnoVen_mk : ∀ off, pl.veneerAt bug18MsgKeysAtom.id off = none)
    (hnoVen_nx : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets (bug18OtrOps realCrypto.F) ∧
    (∀ ckPtr sretPtr dqCk ck pa sa,
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
          pa sa cliSpqrSendBudgets.ckNextChainKeyStack)) := by
  intro onExit m
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hw_ctx := nonProtocol_to_wire hnp
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hspqr0 := cliSpqrSendExtDeps_of_core (allowOtr := False)
    (smBuild := SignalMessage.new realCrypto.F CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
    (mkgGen := fun g s => g.generateKeys realCrypto.F s)
    hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm (fun hf => False.elim hf)
    (fun hf => False.elim hf) (fun hf => False.elim hf)
    (fun hf => False.elim hf)
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hhmac : ∀ (pa sa : Nat) (dst kptr dptr : BitVec 64) (dqK dqD : Dfrac)
      (k d : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx (LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec
          realCrypto.F (m.Heap pa sa) dst kptr dptr dqK dqD k d) :=
    fun pa sa dst kptr dptr dqK dqD k d =>
      LibsignalBinary.Proofs.Protocol.CryptoHmac.hmac_sha256_atom_ok
        realCrypto.F (m.Heap pa sa) dst kptr dptr dqK dqD k d hprot.crypto
        hfull.protocolFull.core.no_veneers (hsha pa sa) hmc hms_
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm
    (by rw [hrs]; decide)
  have hprost := LibsignalBinary.Proofs.Protocol.CodecsProst.protocolProstPrimitives_ok
    m hfull.protocolFull.core hprot.codecsCore hprot.allocDrop hrt_ctx hm
    hwire_ext
    (LibsignalBinary.Proofs.Cli.LinkExtProtocol1.cliExtMal_gib2_of_nonProtocol
      (cliStartupPlacement_of_full hfull) hrt hwire hnp hprot.core hm).2.2.2
  refine ⟨?_, ?_⟩
  · exact
      { runtime := hrt
        ck_message_keys_ok := fun ckPtr sretPtr dqCk ck pa sa => by
          rw [hsym_mk]
          have hok := bug18_message_keys_atom_ok realCrypto.F m ckPtr sretPtr dqCk ck
            pa sa cliSpqrSendBudgets.ckMessageKeysStack
            (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide)
            hcode_mk hnoVen_mk (hrt.rust_alloc_ok m pa sa hrt_ctx hm)
            (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
            (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _)
          exact LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok
            (Nat.le_refl _)
            (fun _ => by
              dsimp only [Bug18ChainKey.bug18MsgKeysCallSpec,
                OtrEncryptMutant.chainKeyMessageKeysCallSpecOf]
              sep_perm)
            (fun _ _ => by
              dsimp only [Bug18ChainKey.bug18MsgKeysCallSpec,
                OtrEncryptMutant.chainKeyMessageKeysCallSpecOf, bug18OtrOps]
              exact Entails.rfl)
        mkg_generate_keys_ok :=
          cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hmkg hm
        ck_next_chain_key_ok := fun ckPtr sretPtr dqCk ck pa sa => by
          rw [hsym_nx]
          have hok := bug18_next_chain_key_atom_ok realCrypto.F m.Heap ckPtr sretPtr
            dqCk ck pa sa cliSpqrSendBudgets.ckNextChainKeyStack
            (by dsimp only [cliSpqrSendBudgets]; decide)
            hcode_nx hnoVen_nx
            (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _)
          exact LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok
            (Nat.le_refl _)
            (fun _ => by
              dsimp only [Bug18ChainKey.bug18NextCkCallSpec,
                OtrEncryptMutant.chainKeyNextChainKeyCallSpecOf]
              sep_perm)
            (fun _ _ => by
              dsimp only [Bug18ChainKey.bug18NextCkCallSpec,
                OtrEncryptMutant.chainKeyNextChainKeyCallSpecOf, bug18OtrOps]
              sep_perm)
        signal_message_new_ok := fun macKeyPtr localAddrOptPtr remoteAddrPtr
            srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk
            dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
            prevCounter ct pqMsg localIk remoteIk pa sa haddr _ =>
          let hok := signal_message_new_valid_sym_ok realCrypto.F m hwire_ext
            hprost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
            localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik
            dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
            prevCounter ct pqMsg localIk remoteIk pa sa haddr
            hfull.protocolFull.core hrt hprot.core hprot.crypto hcodecs hrt_ctx
            hm hsha hmc hms_
          LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok
            (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
              dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        aes256_cbc_encrypt_ok := hspqr0.aes256_cbc_encrypt_ok
        fmt_inner_err_ok := hspqr0.fmt_inner_err_ok }
  · intro ckPtr sretPtr dqCk ck pa sa
    rw [hsym_nx]
    exact bug18_next_chain_key_panic_loc_ok realCrypto.F ckPtr sretPtr dqCk ck
      abortPre pa sa cliSpqrSendBudgets.ckNextChainKeyStack
      (by dsimp only [LibsignalBinary.Proofs.Runtime.PanicHookSpec.PANIC_HOOK_STACK,
            cliSpqrSendBudgets]; decide)
      hcode_nx hnoVen_nx hloc321
      (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _) hpanic

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Historical/WrongReceiverUks`. -/
theorem cli_wrongReceiver_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hck_nx : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcode_new : ctx ⊢ CodeAtomLoaded wrongReceiverNewAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_new : pl.symAddr signalMessageNewSym =
      pl.atomAddr wrongReceiverNewAtom.id)
    (hnoVen_new : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets (wrongReceiverOtrOps realCrypto.F) ∧
    (∀ ckPtr sretPtr dqCk ck pa sa,
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
          pa sa cliSpqrSendBudgets.ckNextChainKeyStack)) := by
  intro onExit m
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hspqr0 := cliSpqrSendExtDeps_of_core (allowOtr := False)
    (smBuild := SignalMessage.new realCrypto.F CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
    (mkgGen := fun g s => g.generateKeys realCrypto.F s)
    hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm (fun hf => False.elim hf)
    (fun hf => False.elim hf) (fun hf => False.elim hf)
    (fun hf => False.elim hf)
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hckp := (LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliSpqrSendPanicExtDeps_of_ckNext
    (allowOtr := True) hfull hrt i Q sp0 γ lseFlag hnp (fun _ => hprot.crypto)
    (fun _ => hck_nx) hlse hm hpanic).ck_next_chain_key_panic trivial
  refine ⟨?_, hckp⟩
  exact
    { runtime := hrt
      ck_message_keys_ok :=
        cli_ck_message_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_mk hm
      mkg_generate_keys_ok :=
        cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hmkg hm
      ck_next_chain_key_ok :=
        cli_ck_next_chain_key_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_nx hm
      signal_message_new_ok := fun macKeyPtr localAddrOptPtr remoteAddrPtr
          srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk
          dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
          prevCounter ct pqMsg localIk remoteIk pa sa _ hdom => by
        rw [hsym_new]
        have hok := wrong_receiver_signal_message_new_ok realCrypto.F m
          macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
          remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
          macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
          localIk remoteIk pa sa hdom.1 hdom.2 hcode_new hnoVen_new
          (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm)
          (fun ptr sz pa' sa' =>
            LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
              m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm)
          (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
          (fun pkPtr dq pk pa' sa' =>
            LibsignalBinary.Proofs.Protocol.CoreCurve.public_key_serialize_sym_ok
              m pkPtr dq pk pa' sa' hfull.protocolFull.core hrt hprot.core
              hrt_ctx hm)
          hmc
          (fun val vecPtr bufPtr cap bs =>
            LibsignalBinary.Proofs.Protocol.CodecsProst1.prost_encode_varint_cap_code_ok
              val vecPtr bufPtr cap bs
              (Entails.trans hprot.codecsCore
                (by unfold LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx; sep_cancel)))
          (fun sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV
              pa' sa' =>
            compute_mac_atom_of_code_ok realCrypto.F m sr sIk rIk mkPtr msgPtr
              dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa'
              hfull.protocolFull.core hrt hprot.core hprot.crypto hcode_mac
              hrt_ctx hm hsha hmc hms_)
          (fun ptr dq hdr =>
            LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.wire_signal_message_encoded_len_ctx_ok
              ptr dq hdr hprot.codecsCore)
        exact LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      aes256_cbc_encrypt_ok := hspqr0.aes256_cbc_encrypt_ok
      fmt_inner_err_ok := hspqr0.fmt_inner_err_ok }

/-- Generic panic-branch adapter directly forwarding `sops.otrSendPre`
(`WrongSenderUks`, `WrongReceiverUks`, `Bug18`). -/
theorem otrMut_panic_of_sendPre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ops : OtrMutOps realCrypto.F}
    (hpl : LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ops)
    (hck_panic : ∀ ckPtr sretPtr dqCk ck pa sa,
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
          pa sa cliSpqrSendBudgets.ckNextChainKeyStack))
    (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
    (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pt : List (BitVec 8)) (ao : SepProp)
    (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa cap : Nat)
    (haddr : OtrValidAddrs m.Block lap rap sa_opt ao)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : (otrMutStoresSpqrOps ops).otrStack ≤ cap)
    (hx0 : rb.x0 = sr) (hx1 : rb.x1 = sfp) (hx2 : rb.x2 = ptp)
    (hx3 : rb.x3 = BitVec.ofNat 64 pt.length) (hx4 : rb.x4 = lap)
    (hx5 : rb.x5 = rap) (hsf1 : sfp.toNat % 8 = 0)
    (hsf2 : sfp.toNat + 200 ≤ 2 ^ 64) (hpt1 : ptp.toNat + pt.length < 2 ^ 64)
    (hpt2 : pt.length < 2 ^ 30) (hpqr_len : otr.pqrState.length ≤ 300000)
    (hval : (otrMutStoresSpqrOps ops).otrPqrValid otr.pqrState)
    (hterm : (otrMutStoresSpqrOps ops).spqrSendTerminates otr.pqrState
      (coinsTapePad tape))
    (hpan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
        (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad tape) = true ∨
      (((spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
          (coinsTapePad tape)).isSome = true ∧
        otr.senderChainKey.index = BitVec.allOnes 32))
    (hsendPre : (otrMutStoresSpqrOps ops).otrSendPre otr pt sa_opt
      (coinsTapePad tape))
    (hpa : (otrMutStoresSpqrOps ops).otrPhys pt.length ≤ pa)
    (hsa : (otrMutStoresSpqrOps ops).otrSlots pt.length ≤ sa)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit
        (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
        ctx
        (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.spqrSendCoinsSpec pl
          realCrypto.F realPqxdhPrims.K m.Heap m.Block sretS sfp np .full dqt
          otr.pqrState tape pa sa
          (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
          (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
          (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)))
    (hsend_panic : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = sfp →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        otr.pqrState (coinsTapePad tape) = true →
      Reaches onExit
        (pl.atomAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗
          StackBelow rbS.sp
            (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack) ∗
          ptsToUninit sretS 0x48 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own m.Block sfp
            .full otr.pqrState ∗
          CoinsState pl dqt np tape ∗ m.Heap pa sa ∗
          LibsignalBinary.Proofs.Spqr.Gf16Accel.SpqrOnceStorageInv pl ∗
          abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
        OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
        ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) := by
  have hotr_stk := otrEncryptStackNeed_le_max m cliSpqrSendBudgets
    cliCallocStack cliHookStack
  exact otr_encrypt_mutant_panic hpl hctx hext hck_panic rb sr sfp ptp lap rap
    np dqp dqt otr pt ao sa_opt tape pa sa
    (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
    (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
    (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack)
    cap haddr hsendPre hsp (Nat.le_trans hotr_stk hcap) hx0 hx1 hx2 hx3 hx4 hx5
    hsf1 hsf2 hpt1 hpt2 hpqr_len hval.1 hterm.1 hpan hpa hsa hsend_ok
    hsend_panic

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Historical/WrongSenderUks`. -/
theorem cli_wrongSender_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hck_nx : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcode_new : ctx ⊢ CodeAtomLoaded wrongSenderNewAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_new : pl.symAddr signalMessageNewSym =
      pl.atomAddr wrongSenderNewAtom.id)
    (hnoVen_new : ∀ off, pl.veneerAt wrongSenderNewAtom.id off = none) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets (wrongSenderOtrOps realCrypto.F) ∧
    (∀ ckPtr sretPtr dqCk ck pa sa,
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
          pa sa cliSpqrSendBudgets.ckNextChainKeyStack)) := by
  intro onExit m
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hw_ctx := nonProtocol_to_wire hnp
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm
    (by rw [hrs]; decide)
  have hspqr0 := cliSpqrSendExtDeps_of_core (allowOtr := False)
    (smBuild := SignalMessage.new realCrypto.F CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
    (mkgGen := fun g s => g.generateKeys realCrypto.F s)
    hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm (fun hf => False.elim hf)
    (fun hf => False.elim hf) (fun hf => False.elim hf)
    (fun hf => False.elim hf)
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hckp := (LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliSpqrSendPanicExtDeps_of_ckNext
    (allowOtr := True) hfull hrt i Q sp0 γ lseFlag hnp (fun _ => hprot.crypto)
    (fun _ => hck_nx) hlse hm hpanic).ck_next_chain_key_panic trivial
  refine ⟨?_, hckp⟩
  exact
    { runtime := hrt
      ck_message_keys_ok :=
        cli_ck_message_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_mk hm
      mkg_generate_keys_ok :=
        cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hmkg hm
      ck_next_chain_key_ok :=
        cli_ck_next_chain_key_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_nx hm
      signal_message_new_ok := fun macKeyPtr localAddrOptPtr remoteAddrPtr
          srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk
          dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
          prevCounter ct pqMsg localIk remoteIk pa sa haddr hdom => by
        rw [hsym_new]
        rcases haddr with ⟨_, hnone, _⟩ | ⟨hlocalNz, dqL, dqR, lName, rName,
            lDev, rDev, hserEq, haddrEq⟩
        · rw [hnone] at hdom; cases hdom.2.2
        · subst haddrEq
          have hok := wrong_sender_signal_message_new_ok realCrypto.F m
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
            dqL dqR lName rName lDev rDev ver macKey serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa hlocalNz hserEq
            hdom.2.2 hdom.1 hdom.2.1 hcode_new hnoVen_new
            (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm)
            (fun ptr sz pa' sa' =>
              LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
                m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm)
            (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
            (fun pkPtr dq pk pa' sa' =>
              LibsignalBinary.Proofs.Protocol.CoreCurve.public_key_serialize_sym_ok
                m pkPtr dq pk pa' sa' hfull.protocolFull.core hrt hprot.core
                hrt_ctx hm)
            (fun sr strP dqStr str =>
              LibsignalBinary.Proofs.Protocol.CoreKeysAddr.service_id_parse_sym_ok
                sr strP dqStr str hfull.protocolFull.core hwire_ext hprot.core)
            hmc
            (fun val vecPtr bufPtr cap bs =>
              LibsignalBinary.Proofs.Protocol.CodecsProst1.prost_encode_varint_cap_code_ok
                val vecPtr bufPtr cap bs
                (Entails.trans hprot.codecsCore
                  (by unfold LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx; sep_cancel)))
            (fun sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV
                pa' sa' =>
              compute_mac_atom_of_code_ok realCrypto.F m sr sIk rIk mkPtr msgPtr
                dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa'
                hfull.protocolFull.core hrt hprot.core hprot.crypto hcode_mac
                hrt_ctx hm hsha hmc hms_)
            (fun ptr dq hdr =>
              LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.wire_signal_message_encoded_len_ctx_ok
                ptr dq hdr hprot.codecsCore)
          exact LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok
            (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
              dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      aes256_cbc_encrypt_ok := hspqr0.aes256_cbc_encrypt_ok
      fmt_inner_err_ok := hspqr0.fmt_inner_err_ok }

end BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver
