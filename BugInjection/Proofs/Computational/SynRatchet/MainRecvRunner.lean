/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.SynRatchet.SpqrRecvGreater

/-!
# Shared Whole-Process Whisper-`recv` Disproof Runner (`SynRatchet.MainRecvRunner`)

Image-free driver shared by `Synthetic/Bug03`, `Synthetic/Bug11`, and `Synthetic/Bug12`.
Given any mutant ELF carving satisfying `LibsignalCliFullPlacement`, `CliNonProtocolLoaded`,
clean `Protocol` sub-contexts, `LibsignalCliStaticWritable`, a pure separation witness on
`synRecvInp`, and a `ratchetDecryptSignalSpec` contract for `mkSynHops evalTry persistMut`,
drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `synRecvInp`
(using zero-ML-KEM `SpqrRecvGreater.cli_spqr_recv_greater_of_nonProtocol` and vacuous
`False`-domain stubs for `initiate` / `decrypt_prekey` / `encrypt`) and concludes
`BugInjection.Computational.BinaryRefinementRefuted bytes`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN bytesOfString initFsState)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp VaGranularity emp false_elim fsEntries
  memPool pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left
  sepConj_emp sepConj_mono sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_sepConj_left stdoutStream stderrStream
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey SignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView maxPlaintextBytes partyAddress
  pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
  stdinCapBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement
  ProtocolRatchetPqxdhCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx ProtocolSetSessionStateCtx
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok smNewStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval cliAllLoadedCtx_to_parse
  cliAllLoadedCtx_to_stores ratchetDecryptSignalSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunInitPhys cliRunInitSlots cliRunMsgSlots cliRunPhys cliRunRecvPhys
  cliRunSendPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes commitStoresEntries mainStackNeed mainValidPhys mainValidSlots MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  cliAbortRunEnv_with_fsEntries cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre defaultHrmModelOps mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_coins_entry pqInputsFor_files_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliExtProtocol_of_nonProtocol cliExtProtocol_of_ratchetCore
  cli_decode_varint_slow_of_nonProtocol cli_handshake_keys_derive_of_ctx
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_initialize_bob_session_of_ctxs cli_initialize_bob_session_stuck_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_set_session_state_of_ctx
  cli_pksm_try_from_of_ctx cli_signal_msg_try_from_of_ctx
  cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliFullPlacement LibsignalCliStaticWritable
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  binaryRefinementRefuted_of_recv_whisper_ne mkSynHops synHrmStack synProtocolOps
  synRc synRecvInp synRecvInp_argv synRecv_stdin_within_cap synSm
  synSpqrRecvGreater synSpqrRecvGreater_not_panic synStA1 synStA1_in_domain
)
open BugInjection.Proofs.Computational.SynRatchet.SpqrRecvGreater (
  cli_spqr_recv_greater_of_nonProtocol
)

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem mainValidPhys_synHops_le
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) (stdinLen : Nat) :
    mainValidPhys (cliRunPhys synProtocolOps (mkSynHops evalTry persistMut)) stdinLen ≤ 2 ^ 30 := by
  have hdef := mainValidPhys_default_le synProtocolOps cliStoresSpqrOps synHrmStack
    cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinLen
  have hrun_le : ∀ n, cliRunPhys synProtocolOps (mkSynHops evalTry persistMut) n ≤
      cliRunPhys synProtocolOps (defaultHrmModelOps synProtocolOps cliStoresSpqrOps synHrmStack) n := by
    intro n
    dsimp only [cliRunPhys, cliRunInitPhys, cliRunSendPhys, cliRunRecvPhys,
      mkSynHops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
        (Nat.le_max_right _ _)⟩
  have h0 := hrun_le 0
  have hn := hrun_le (Nat.min LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP stdinLen)
  refine Nat.le_trans ?_ hdef
  dsimp only [mainValidPhys]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.max_le.mpr ⟨Nat.le_trans h0 (Nat.le_max_left _ _),
      Nat.le_trans hn (Nat.le_max_right _ _)⟩) _) _

private theorem mainValidSlots_synHops_le
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) (stdinLen : Nat) :
    mainValidSlots (cliRunSlots synProtocolOps (mkSynHops evalTry persistMut)) stdinLen ≤ 130800 := by
  have hdef := mainValidSlots_default_le synProtocolOps cliStoresSpqrOps synHrmStack
    cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinLen
  have hrun_le : ∀ n, cliRunSlots synProtocolOps (mkSynHops evalTry persistMut) n ≤
      cliRunSlots synProtocolOps (defaultHrmModelOps synProtocolOps cliStoresSpqrOps synHrmStack) n := by
    intro n
    dsimp only [cliRunSlots, cliRunInitSlots, cliRunMsgSlots,
      mkSynHops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.add_le_add_left (Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩) _)
        (Nat.le_max_right _ _)⟩
  have h0 := hrun_le 0
  have hn := hrun_le (Nat.min LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP stdinLen)
  refine Nat.le_trans ?_ hdef
  dsimp only [mainValidSlots]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.max_le.mpr ⟨Nat.le_trans h0 (Nat.le_max_left _ _),
      Nat.le_trans hn (Nat.le_max_right _ _)⟩) _) _

/-- Variant of `synProtocolOps` parameterizing `allowSetSessionState` (set to `False` when
`SessionRecord::set_session_state` is dead-code-eliminated as in `Synthetic/Bug12`) and
`allowConsumeMk` (set to `False` when `double_ratchet.rs` line shifts alter the panic-location
`.rodata` atoms as in `Synthetic/Bug11`). -/
@[expose] noncomputable def synProtocolOpsSet (allowSet : Prop)
    (allowConsumeMk : Prop := True) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps :=
  { synProtocolOps with
    allowSetSessionState := allowSet
    allowConsumeMk := allowConsumeMk }

/-- Shared whole-process whisper-`recv` disproof driver parameterized by `allowSet` and
`allowConsumeMk` (`True True` for `Bug03`, `False True` for `Bug12` where `set_session_state` is
dead-code-eliminated, and `True False` for `Bug11` where `double_ratchet.rs` line shifts alter
the panic-location `.rodata` atoms). -/
theorem syn_recv_binaryRefinementRefuted_set
    (allowSet allowConsumeMk : Prop)
    {bytes : List (BitVec 8)} {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (hparse : ElfImage.parse bytes = .ok elf)
    (hwf : elf.WellFormed = true)
    (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = 0x200040#64)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = 9)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout 0x200040#64 9 tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State},
      ElfImage.loadState elf inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : allowSet → LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser_ctx : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hpanicLoc : allowConsumeMk →
      LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hwr : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsep :
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let cmd := Cmd.recv (partyAddress .B)
      let hops := mkSynHops evalTry persistMut
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
      cliExecEval (cliRunEval hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
        pqxdhExpectedOutcome realPEParams synRecvInp
          (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc))
    (hdec_ok : ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
      let hops := mkSynHops evalTry persistMut
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let hplStart := cliStartupPlacement_of_full hfull
      let m := cliMkMallocngGib2 hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp synRecvInp
        0x200040#64 entryAddr tp 9 lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) (CliAbortPre abortTidEnv) →
      CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) cliStoresSpqrOps (CliAbortPre abortTidEnv) →
      (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
        AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
          (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
            nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
            synProtocolOps.callStack)) →
      ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
        entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) mainCtx
        (ratchetDecryptSignalSpec m hops (CliAbortRunEnv abortTidEnv)
          sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
          dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSess tape pa sa)) :
    BugInjection.Computational.BinaryRefinementRefuted bytes := by
  let hops := mkSynHops evalTry persistMut
  let cmd : Cmd := .recv (partyAddress .B)
  let stdinBs : List (BitVec 8) := wireWhisper :: synSm.serialized
  let fs0 := initFsState (cliProcessInputs synRecvInp)
  let oBug : Outcome := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 synRc) stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := hsep
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ synRecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [synRecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack synRecvInp.argv := by
    rw [synRecvInp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr synStA1_in_domain
  have hdirs : ∀ d ∈ synRecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStA1 cmd [] (keyToBytes32 synRc) stdinBs
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ synRecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStA1 stdinBs synRc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams synStA1
      stdinBs synRc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 synRc)) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStA1 stdinBs synRc
    dsimp only [fs0, synRecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStA1 cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 synRc) stdinBs
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 synRc) with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full hfull
  let hplFmt := cliRuntimeFmtPlacement_of_full hfull
  let hplMut : MutantCliStartupPlacement pl entryAddr :=
    { startup := hfull.startup, mallocng := hfull.mallocng,
      cliAll := hplStart.cliAll, entry_eq := hfull.entry_eq,
      entry_ge_mmap_min := hfull.entry_ge_mmap_min,
      reg_frame_zero := hfull.reg_frame_zero,
      cxa_fin_zero := hfull.cxa_fin_zero,
      dereg_frame_zero := hfull.dereg_frame_zero,
      init_arr0 := hfull.init_arr0, init_arr1 := hfull.init_arr1,
      init_arr2 := hfull.init_arr2, fini_arr0 := hfull.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies hfull.wire
  have hfmt_load : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx pl :=
    nonProtocol_to_cliRuntimeFmt hnp_load
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := synRecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut htls hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => hcarve hl)
    (nonProtocol_to_core hnp_load)
    (Entails.trans (nonProtocol_to_cliAll hnp_load) cliAllLoadedCtx_to_mutantStartupCli)
    hwr
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_whisper_ne hparse synStA1 synStA1_in_domain
      synSm.serialized synRecv_stdin_within_cap synRc hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp synRecvInp
      0x200040#64 entryAddr tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
    have hload_proj : mainCtx ⊢ LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes :=
      Entails.trans hload_proj hnp_load
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      rw [hfull.extra.sym_lse]; dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := True) (spqrRecvTerm := synSpqrRecvGreater)
        (allowSetSessionState := allowSet) (allowAllocFormat := True)
        (allowConsumeMk := allowConsumeMk)
        (dhRatchetEvict := true) (tryDecryptPred := synProtocolOps.tryDecryptPred)
        (bobPre := synProtocolOps.bobPre) (bobEval := synProtocolOps.bobEval)
        (createChainEval := synProtocolOps.createChainEval)
        (consumeMk := ⟨synProtocolOps.consumeMkEval, synProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := synProtocolOps.consumeMkDom)
        (verifyMacEval := synProtocolOps.verifyMacEval)
        (deriveKeys := synProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := synProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := synProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := synProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl hnp_load hprot (fun _ => hfmt_load)
        (fun h => False.elim h)
        (fun sretP sliceP dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            hnp_load hprot hcodecsCore sretP sliceP dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          hnp_load hprot hcodecsCore)
        (fun _ => hsessFull)
        (fun h => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot (hset_ctx h))
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hcodecs)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := synProtocolOps.bobPre)
          hplStart hrt hwire hplCanon hplTf hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession)
          hcanonCtx htfCtx
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt
              synRecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
              (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
        (fun _ => cli_initialize_bob_session_stuck_of_ctxs (ExtraCtx := emp)
          hplStart hwire hplCanon hplTf hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (hrat_full.trans protocolRatchetPqxdhCtx_to_initBobSession)
          hcanonCtx htfCtx)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart hnp_load hprot
          (hrat_full.trans protocolRatchetPqxdhCtx_to_mkgGen))
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire hnp_load hprot hfind_ctx)
        (fun hcmk => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := synProtocolOps.consumeMkDom)
          hplStart hrt hwire htls rfl hnp_load hprot hfind_ctx
          (hrat_full.trans protocolRatchetPqxdhCtx_to_consumeMk) (hpanicLoc hcmk))
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol hfull hrt
            synRecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stP msgP srP dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_greater_of_nonProtocol hfull synRecvInp Q0 s0.sp γ hnp hm_ctx
            stP msgP srP dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
    have hwire_ext : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire onExit pl mainCtx m :=
      cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot.core
    have hprost := protocolProstPrimitives_ok m hfull.protocolFull.core
      (mainCtx_to_loaded hprot.codecsCore) (mainCtx_to_loaded hprot.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot.core)
    have hsm_new : ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa,
        LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.OtrValidAddrs m.Block localAddrOptPtr
          remoteAddrPtr serializedAddrs addrOwn →
        AbiCallOk onExit
          (pl.symAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.signalMessageNewSym) mainCtx
          (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.signalMessageNewCallSpec realCrypto.F
            m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
            serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
            (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
            (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
            cliSpqrSendBudgets.signalMsgNewStack) :=
      fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
          counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter
            prevCounter ct pqMsg localIk remoteIk pa sa haddr hfull.protocolFull.core hrt
            (mainCtx_to_loaded hprot.core) (mainCtx_to_loaded hprot.crypto)
            (mainCtx_to_loaded hcodecs) (nonProtocol_to_runtime hnp) hm_ctx
            (cli_sha256_compress_of_nonProtocol hfull synRecvInp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol hfull hnp)
            (cli_memset_uninit_of_nonProtocol hfull hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    let ext : CliExternalSubsystemDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
        (synProtocolOpsSet allowSet allowConsumeMk) cliStoresSpqrOps cliSpqrSendBudgets
        cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots cliCallocStack
        cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := hwire_ext
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol hfull hrt synRecvInp Q0
          s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded hprot.crypto)
          (fun _ => mainCtx_to_loaded hrat_full)
          hlse mainCtx_to_maxLogOff hm_ctx (fun _ => hsm_new)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol hfull hrt
          synRecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded hprot.crypto)
          (fun _ => mainCtx_to_loaded hrat_full) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol hfull htls synRecvInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _) hnp_load))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire hnp_load hprot.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire hnp_load hprot.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire hnp_load hprot.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt hnp_load hfmt_load hprot.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprot.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire hnp_load hprot.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hnp_load hprot.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot hser_ctx
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
          absurd hpan (by rw [synSpqrRecvGreater_not_panic hterm]; decide) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll hfull.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj hdirPut) hm_ctx
      hfull.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    have hrm : CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro (by simp [hops, mkSynHops] at h))
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro (by simp [hops, mkSynHops] at h))
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun h => pure_intro (by simp [hops, mkSynHops] at h))
        decrypt_signal_ok := hdec_ok s0 γ lseFlag featWord hproto hs ext.protocol_addr_fmt_ok }
    have hmain_deps : MainCalleeDeps onExit pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom hops))
        (cliRunEval hops) (cliRunPhys synProtocolOps hops)
        (cliRunSlots synProtocolOps hops) (cliRunStack m synProtocolOps hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m (synProtocolOpsSet allowSet allowConsumeMk)
            hops ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 synRecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom hops) (cliRunEval hops)
        (cliRunPhys synProtocolOps hops) (cliRunSlots synProtocolOps hops)
        (cliRunStack m synProtocolOps hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 synRc)) stdinBs [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 synRc)) stdinBs []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + synProtocolOps.callStack + synHrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : hops.hrmStack = synHrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length synRecvInp, synRecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd synRecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr synRecvInp_argv k
            (transparentArgvPairs_cliInputs0_length synRecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_synHops_le evalTry persistMut stdinBs.length
      have hsa_ok := mainValidSlots_synHops_le evalTry persistMut stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 synRc).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
            (keyToBytes32 synRc) ∧
          (∀ st' out, cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
            (keyToBytes32 synRc) = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hcap : (keyToBytes32 synRc).length ≤ FILE_CAP := by
        simp [keyToBytes32]; exact show 32 ≤ FILE_CAP by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend, cmd]
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if (keyToBytes32 synRc).length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
                  (keyToBytes32 synRc)).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 synRc) with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
              stdinBs (keyToBytes32 synRc) with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : (keyToBytes32 synRc).length ≤ FILE_CAP := by
        simp [keyToBytes32]; exact show 32 ≤ FILE_CAP by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend, cmd]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {} stdinBs (keyToBytes32 synRc) with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
            stdinBs (keyToBytes32 synRc) with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - mainValidPhys (cliRunPhys synProtocolOps hops) stdinBs.length ≤ pa' ∧
            130800 - mainValidSlots (cliRunSlots synProtocolOps hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
            stdinBs (keyToBytes32 synRc) with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - mainValidPhys (cliRunPhys synProtocolOps hops) stdinBs.length ≤ pa' ∧
            130800 - mainValidSlots (cliRunSlots synProtocolOps hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

/-- Shared whole-process whisper-`recv` disproof driver with `allowSetSessionState := True`
(used by `Synthetic/Bug03`). -/
theorem syn_recv_binaryRefinementRefuted
    {bytes : List (BitVec 8)} {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr tdataVaddr : BitVec 64} {tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (hparse : ElfImage.parse bytes = .ok elf)
    (hwf : elf.WellFormed = true)
    (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = 0x200040#64)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = 9)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout 0x200040#64 9 tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State},
      ElfImage.loadState elf inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl 0x200040#64 tdataVaddr phdrBytes tdataBytes)
    (hdirPut : LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hcodecsCore : LoadedCtx ⊢ ProtocolCodecsCoreCtx pl)
    (hsessFull : LoadedCtx ⊢ ProtocolSessionCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hser_ctx : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hpanicLoc :
      LoadedCtx ⊢ LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hwr : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsep :
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let cmd := Cmd.recv (partyAddress .B)
      let hops := mkSynHops evalTry persistMut
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
      cliExecEval (cliRunEval hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
        pqxdhExpectedOutcome realPEParams synRecvInp
          (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc))
    (hdec_ok : ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
      let hops := mkSynHops evalTry persistMut
      let fs0 := initFsState (cliProcessInputs synRecvInp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let hplStart := cliStartupPlacement_of_full hfull
      let m := cliMkMallocngGib2 hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp synRecvInp
        0x200040#64 entryAddr tp 9 lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
      CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synProtocolOps
        (CliAbortPre abortTidEnv) →
      CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K synProtocolOps
        cliStoresSpqrOps (CliAbortPre abortTidEnv) →
      (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
        AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
          (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
            nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
            synProtocolOps.callStack)) →
      ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
        entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) mainCtx
        (ratchetDecryptSignalSpec m hops (CliAbortRunEnv abortTidEnv)
          sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
          dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSess tape pa sa)) :
    BugInjection.Computational.BinaryRefinementRefuted bytes :=
  syn_recv_binaryRefinementRefuted_set True True evalTry persistMut hparse hwf hentry hphdr hphent
    hphnum hbrk hfull htls hcarve hnp_load hdirPut hplCanon hplTf hprot hcodecsCore hsessFull hcanonCtx
    htfCtx hrat_full (fun _ => hset_ctx) hser_ctx hfind_ctx
    (fun _ => hpanicLoc) hcodecs hwr hsep hdec_ok

end BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
