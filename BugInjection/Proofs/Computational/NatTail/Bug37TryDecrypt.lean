/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk -- proof-setup: allow-public-import
import ProofLib.Arm64.VDec
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp

/-!
# Panic-Only `try_decrypt_with_state<Coins>` Proof for `Natural/Bug37` (`NatTail.Bug37TryDecrypt`)

Verifies the straight-line underflow-panic path of
`libsignal_protocol::session_management::try_decrypt_with_state::<Coins>`
(`blk 0 → blk 6 → blk 8 → blk 24 → blk 25 → Bug37ConsumeMk → SIGABRT`) directly over
`cliHandshakeTryDecryptIR` with a minimal 7-callee bundle (`Bug37TryDecryptCallees`, zero
`CliExtProtocol`, zero `spqr::recv`, zero `kyber_encaps`), then transports the theorem to
`RatchetDefs.tryDecryptWithStateAtom` via `rebindPlAtoms`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs SepPersistent SepProp
  emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  emp_sepConj sepConj_emp pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_nil sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (AtomId CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageType PublicKey RatchetState ReceiverChain
  ShaCompress SignalMessage TripleRatchet
)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt OptSenderChainAt
  ProtoChainData ProtoChainSliceOwn ProtocolAddressOwn ProtoSessionData
  PublicKeyAt RatchetStateOwn RustBoxSliceOwn RustVecU8Own
  SessionStructureOwn SignalMessageOwn TripleRatchetOwn TripleRatchetResultOwn
  VecProtoChainOwn OptBoxSliceOwn
  messageTypeByte vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn
  decodeIdentityKey identityKeyIsSameAccountSym ratchetConsumeMessageKeySym
  ratchetFindRecvChainKeySym sessionStateLocalIkSym sessionStateRemoteIkSym
  trFromSessionStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  identityKeyIsSameAccountSpec isSameAccountBool
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec trFromSessionStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  codeAtomLoaded_rebindAtoms rebindPlAtoms
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reloc_pair reloc_ptsTo reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  reloc_optSenderChain reloc_publicKey
)
open LibsignalBinary.Generated.Cli (
  cst8_off0Atom libsignal_cli_ratchet_cst8_off18Atom
  libsignal_cli_handshake_cst16_off0Atom libsignal_cli_ratchet_cst16_off70Atom
  libsignal_cli_handshake_cst16_off10Atom libsignal_cli_ratchet_cst16_off80Atom
  str1_1_off319Atom str1_1_off682Atom str1_1_off9fAtom str1_1_off2beAtom
  str1_1_off2faAtom str1_1_off5a8Atom str1_1_off89Atom str1_1_off24fAtom
  str1_1_off35Atom str1_1_off1fbAtom
  lanon_f338034f43cf1bed19add95adef97012_2Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom
  lanon_f338034f43cf1bed19add95adef97012_4Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom
  lanon_f338034f43cf1bed19add95adef97012_8Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom
  lanon_f338034f43cf1bed19add95adef97012_9Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom
  lanon_f338034f43cf1bed19add95adef97012_16Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom
  lanon_f338034f43cf1bed19add95adef97012_54Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom
  lanon_f338034f43cf1bed19add95adef97012_57Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom
  lanon_f338034f43cf1bed19add95adef97012_95Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  lanon_f338034f43cf1bed19add95adef97012_116Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162Atom
  lanon_f338034f43cf1bed19add95adef97012_118Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164Atom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
)
open VDec.IR (AllocaBaseBoundsMod16Ok AllocaId CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeEntryOk_abi calleeEntryOk_abi_sret
  calleeEntryOk_data liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp (
  cliHandshakeTryDecryptHints cliHandshakeTryDecryptIR cliHandshakeTryDecryptMachCFG
  cliHandshakeTryDecrypt_all64 cliHandshakeTryDecrypt_decompiled
)
open BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk (
  bug37ConsumeMkDom bug37ConsumeMkEval
)

/-! ## 1. Minimal 7-Callee Bundle & Panic-Only `AbiSpec` -/

/-- Exact 7-callee bundle required along `Bug37`'s underflow-panic path inside
`try_decrypt_with_state<Coins>` (zero `spqr::recv`, zero `kyber_encaps`, zero
`CliExtProtocol`). -/
structure Bug37TryDecryptCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : Prop where
  local_ik_ok : ∀ sretPtr selfPtr dq sd,
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)
  remote_ik_ok : ∀ sretPtr selfPtr dq sd,
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)
  same_account_ok : ∀ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
    AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB)
  tr_from_session_ok : ∀ sretPtr stPtr sd selfS pa sa,
    ((∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) →
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)
  find_recv_ck_ok : ∀ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) ctx
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)
  addr_fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)
  consume_mk_ok : ∀ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
        dqEk dqCk dqA rs ek ck ctr mt addr pa sa pops.consumeMkPhys pops.consumeMkSlots
        pops.callStack bug37ConsumeMkEval bug37ConsumeMkDom)

/-- Domain predicate selecting the straight-line `Natural/Bug37` underflow-panic trigger inside
`try_decrypt_with_state`: valid local & remote identity keys, valid `TripleRatchet`, existing
receiver chain key `ck`, and `sm.counter.toNat < ck.index.toNat`. -/
@[expose] def Bug37TryDecryptDom (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName recipientName : List (BitVec 8)) : Prop :=
  sd.localIdentityPublic.length < 2 ^ 63 ∧
  sd.remoteIdentityPublic.length < 2 ^ 63 ∧
  senderName.length ≤ 1048576 ∧
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
    pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
    ChainsOk tr.ratchet ∧
    tr.ratchet.maxForwardJumps ≤ 25000 ∧
    sm.counter.toNat < ck.index.toNat

@[expose] def bug37TdPhys (pops : CliProtocolModelOps) : Nat :=
  2 * pops.callPhys + pops.consumeMkPhys

@[expose] def bug37TdSlots (pops : CliProtocolModelOps) : Nat :=
  2 * pops.callSlots + pops.consumeMkSlots

@[expose] def bug37TdMcs (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack

@[expose] def bug37TdStack (pops : CliProtocolModelOps) : Nat :=
  1504 + bug37TdMcs pops

/-- Panic-only `AbiSpec` for `try_decrypt_with_state<Coins>` on `Bug37TryDecryptDom`
(`post := ⌜False⌝`: always diverges into `onExit` via `Bug37ConsumeMk`). -/
@[expose] def bug37TryDecryptSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug37TdStack pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      senderPtr ≠ 0#64 ∧ smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      Bug37TryDecryptDom pops sd sm senderName recipientName ∧
      bug37TdPhys pops ≤ physAvail ∧ bug37TdSlots pops ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    m.Heap physAvail slotsAvail ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem bug37TryDecryptSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqS dqR dqSm : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat) :
    (bug37TryDecryptSpec m pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
      dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bug37TryDecryptSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqS dqR dqSm : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat) :
    (bug37TryDecryptSpec m pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
      dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Minimal `CalleeEnv` (7 Live + 45 Dead Entries) -/

private def b37Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl cliHandshakeTryDecryptMachCFG.symSigs [
    fun _ => False, -- [0] __rust_alloc
    fun _ => False, -- [1] __rust_dealloc
    fun _ => False, -- [2] __rust_no_alloc_shim_is_unstable_v2
    fun _ => False, -- [3] spqr::recv
    -- [4] IdentityKey::is_same_account (4, 1)
    fun s => ∃ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
      s = abiCallSpec 4 1 (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB),
    fun _ => False, -- [5] PrivateKey::derive_public_key_bytes
    fun _ => False, -- [6] ChainKey::to_pb
    -- [7] RatchetState::consume_message_key (7, 0, sret)
    fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
      s = abiCallSpecSret 7 0 (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        pops.consumeMkPhys pops.consumeMkSlots pops.callStack
        bug37ConsumeMkEval bug37ConsumeMkDom),
    -- [8] RatchetState::find_receiver_chain_key (2, 0, sret)
    fun s => ∃ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      s = abiCallSpecSret 2 0 (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr
        dqRs dqEk rs ek pops.callStack),
    -- [9] SessionState::local_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [10] SessionState::remote_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    fun _ => False, -- [11] clear_unacknowledged_pre_key_message
    fun _ => False, -- [12] RootKey::create_chain
    fun _ => False, -- [13] PublicKey::serialize
    fun _ => False, -- [14] RawVec<Chain>::grow_one
    -- [15] TripleRatchet::from_session_state (2, 0, sret)
    fun s => ∃ sretPtr stPtr sd selfS pa sa,
      ((∃ tr, pops.trExtract sd selfS = .ok tr) →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
      s = abiCallSpecSret 2 0 (trFromSessionStateSpec m.Heap m.Block pops.trExtract
        pops.trSessionAfter sretPtr stPtr sd selfS pa sa
        pops.callPhys pops.callSlots pops.callStack),
    fun _ => False, -- [16] apply_to_session_state
    fun _ => False, -- [17] verify_mac_with_addresses
    fun _ => False, -- [18] generate_keys
    fun _ => False, -- [19] aes_256_cbc_decrypt
    fun _ => False, -- [20] format_inner
    fun _ => False, -- [21] GlobalLogger::log
    fun _ => False, -- [22] StaticSecret::drop
    -- [23] ProtocolAddress::fmt (2, 1)
    fun s => ∃ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      s = abiCallSpec 2 1 (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr
        dqAddr nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [24..27]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [28..31]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [32..35]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [36..39]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [40..43]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, -- [44..47]
    fun _ => False, fun _ => False, fun _ => False, fun _ => False  -- [48..51]
  ]

private theorem b37_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hnoVen : ∀ id off, pl.veneerAt id off = none)
    (hcal : Bug37TryDecryptCallees onExit pl ctx m F pops abortPre) :
    VDec.Lift.CalleeAbiEnv onExit tryDecryptWithStateAtom pl ctx (bug37TdMcs pops)
      cliHandshakeTryDecryptMachCFG.symSigs (b37Callees m F pops abortPre)
      cliHandshakeTryDecryptMachCFG.sretSyms := by
  refine callee_abi_env [
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    -- [4] IdentityKey::is_same_account
    calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, hs⟩ =>
        ⟨_, hs, {}, by dsimp [identityKeyIsSameAccountSpec, bug37TdMcs]; omega,
          hcal.same_account_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB⟩),
    calleeEntryOk_data, calleeEntryOk_data,
    -- [7] RatchetState::consume_message_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetConsumeMessageKeySpec, bug37TdMcs]; omega,
          hcal.consume_mk_ok sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa⟩),
    -- [8] RatchetState::find_receiver_chain_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetFindRecvChainKeySpec, bug37TdMcs]; omega,
          hcal.find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek⟩),
    -- [9] SessionState::local_identity_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateLocalIkSpec, bug37TdMcs]; omega,
          hcal.local_ik_ok sretPtr selfPtr dq sd⟩),
    -- [10] SessionState::remote_identity_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateRemoteIkSpec, bug37TdMcs]; omega,
          hcal.remote_ik_ok sretPtr selfPtr dq sd⟩),
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    -- [15] TripleRatchet::from_session_state
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trFromSessionStateSpec, bug37TdMcs]; omega,
          hcal.tr_from_session_ok sretPtr stPtr sd selfS pa sa hrc⟩),
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    -- [23] ProtocolAddress::fmt
    calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen _ r.offset)
      (fun _ ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [protocolAddressFmtSpec, bug37TdMcs]; omega,
          hcal.addr_fmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa⟩),
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data
  ]

/-! ## 3. Pure Layout & Relocation Helpers -/

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1380 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1380 rfl).2 (by decide)

private theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1380 rfl).1

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1380 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1380) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1380 := ab0_bound hab
  have hnz := ab0_ne_zero hab
  have hpos : 0 < (ab 0).toNat := by
    by_contra h0
    exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)] at hto
  omega

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1380 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 28 % 16 := hab.toMod16Ok.mod16 (i := 0) (off := 28) rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega

private theorem td_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab cliHandshakeTryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1380 := by
  simp [cliHandshakeTryDecryptIR, allocasUninit, sepConj_emp]

private theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

private theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

private theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

private theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by
  bv_omega

private theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by
  bv_omega

private theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by
  bv_omega

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
      decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬ (8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 4 by omega)] using this

private theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 8 by omega)] using this

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 16 by omega)] using this

private theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

private theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

private def SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64)
    (dqSm : Dfrac) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

private theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  dsimp only [VecProtoChainOwn]
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cap => sepExists_elim fun bp => ?_
  refine pure_sepConj_elim_left fun ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ => ?_
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hr_rk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hr_rk
  have hr_mfj := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] at hr_mfj
  have hr_pc := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] at hr_pc
  have hr_pad := reloc_ptsTo .full pad; rw [hpad] at hr_pad
  have hr256 := reloc_pair hr16
    (reloc_pair (reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (reloc_publicKey .full tr.localIdentityKey.publicKey)
            (reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_f : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
          (ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
        OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 172#64) .full pad ∗
        RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [IdentityKeyAt, ptsToU64, ptsToU32, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bp).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq_f src, heq_f dst] at hr256
  simp only [Nat.reduceAdd] at hr256
  let Back := if cap = 0 then emp else
    ProtoChainSliceOwn block bp .full (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) ∗
      (if True then
        ptsToUninit (bp + BitVec.ofNat 64 (104 * (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length))
          (104 * (cap - (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)) ∗ block bp (104 * cap)
      else emp)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ Back ∗ _) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hr256)) ?_
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun raw => ?_
  have hp_raw :
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ Back ∗
        (⌜raw.length = 256⌝ ∗ ptsTo (src + 8#64) .full raw ∗
          (ptsTo (dst + 8#64) .full raw -∗
            ptsToU64 (dst + 8#64) .full bp ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
            OptSenderChainAt (dst + 24#64) .full tr.ratchet.senderChain ∗
            ptsTo (dst + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            ptsToU64 (dst + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (dst + 168#64) .full tr.ratchet.previousCounter ∗
            ptsTo (dst + 172#64) .full pad ∗
            RustVecU8Own block (dst + 176#64) .full tr.pqrState ∗
            IdentityKeyAt (dst + 200#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (dst + 232#64) .full tr.remoteIdentityKey))) =
      (⌜raw.length = 256⌝ ∗
        (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw ∗
          (Back ∗
            (ptsTo (dst + 8#64) .full raw -∗
              ptsToU64 (dst + 8#64) .full bp ∗
              ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
              OptSenderChainAt (dst + 24#64) .full tr.ratchet.senderChain ∗
              ptsTo (dst + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
              ptsToU64 (dst + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
              ptsToU32 (dst + 168#64) .full tr.ratchet.previousCounter ∗
              ptsTo (dst + 172#64) .full pad ∗
              RustVecU8Own block (dst + 176#64) .full tr.pqrState ∗
              IdentityKeyAt (dst + 200#64) .full tr.localIdentityKey ∗
              IdentityKeyAt (dst + 232#64) .full tr.remoteIdentityKey)))) := by sep_perm
  rw [hp_raw]; refine pure_sepConj_elim_left fun hraw => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ raw)
  refine pure_sepConj_intro_left ⟨hw0_ne, hraw⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp_mp : ∀ (A B C D : SepProp), ((A ∗ B) ∗ C ∗ D) = (C ∗ A ∗ (B ∗ D)) := fun _ _ _ _ => by sep_perm
  rw [hp_mp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨by omega, hpad⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bp)
  refine pure_sepConj_intro_left ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ ?_
  sep_perm

private theorem packArgsAux_eq_some_7 (args : List VDec.IR.Val) (rb : MachineRegs)
    (h : VDec.Lift.packArgsAux {} 0 7 args = some rb) :
    ∃ v0 v1 v2 v3 v4 v5 v6, args = [.i64 v0, .i64 v1, .i64 v2, .i64 v3, .i64 v4, .i64 v5, .i64 v6] ∧
      rb.x0 = v0 ∧ rb.x1 = v1 ∧ rb.x2 = v2 ∧ rb.x3 = v3 ∧ rb.x4 = v4 ∧ rb.x5 = v5 ∧ rb.x6 = v6 := by
  cases args with | nil => simp [VDec.Lift.packArgsAux] at h | cons a0 r0 =>
  cases a0 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r0 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a1 r1 =>
  cases a1 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r1 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a2 r2 =>
  cases a2 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r2 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a3 r3 =>
  cases a3 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r3 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a4 r4 =>
  cases a4 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r4 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a5 r5 =>
  cases a5 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r5 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a6 r6 =>
  cases a6 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r6 with | cons _ _ => simp [VDec.Lift.packArgsAux] at h | nil =>
  simp only [VDec.Lift.packArgsAux, Option.some.injEq] at h
  subst h; exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Straight-Line IR Proof (`blk 0 → blk 6 → blk 8 → blk 24 → blk 25 → abort`) -/

private theorem b37_blk24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64)
    (post tailPost : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8)) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsnd_le : senderName.length ≤ 1048576)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hlt : sm.counter.toNat < ck.index.toNat)
    (hpa : pops.callPhys + pops.consumeMkPhys ≤ pa)
    (hsa : pops.callSlots + pops.consumeMkSlots ≤ sa) :
    IRReaches cliHandshakeTryDecryptIR (b37Callees m F pops abortPre) ab post 24
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        m.Heap pa sa ∗ abortPre ∗ Keep) tailPost := by
  have _hsym37 : (b37Callees m F pops abortPre).symAddr 37 =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  ir_enter
  ir_alloca_split (ab 0 + 692#64), [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, _hsym37, zext64_trunc32]
  rw [leBytes128_word128_exact hck_t16, leBytes128_word128_exact hck_d20,
      show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  have hck_pack : (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
      ptsToU32 (ab 0 + 708#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 712#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) ⊢
      ChainKeyAt (ab 0 + 692#64) .full ck := by
    dsimp only [ChainKeyAt, ptsToU32]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 692) (len := 36) (by omega)) ?_
    rw [leBytes32_word32_exact hck_m4, ptsTo_append (addr := ab 0 + 712#64) (by simp [hckb32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hckb32],
        show ab 0 + 712#64 + 12#64 = ab 0 + 724#64 by bv_omega,
        show ab 0 + 692#64 + 32#64 = ab 0 + 724#64 by bv_omega]
    have hjoin32 : (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
        ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) = ptsTo (ab 0 + 692#64) .full ckb := by
      rw [← sepConj_assoc,
          ptsTo_join_step (by rw [hck_t16]; bv_omega) (by omega),
          ptsTo_join_step (by simp [hck_t16, hck_m4]) (by simp [hck_t16, hck_m4, hckb32]),
          List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗ ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) ∗ ptsTo (ab 0 + 724#64) .full (leBytes32 ck.index)) ?_
    rw [hjoin32]; exact Entails.rfl
  ir_sep_rw [hck_pack]
  have hfmt_hc : (b37Callees m F pops abortPre).hasCall 23 (abiCallSpec 2 1
      (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
        (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
        dqS senderName senderDev32 pa sa pops.callPhys pops.callSlots pops.callStack)) :=
    ⟨senderPtr, ab 0 + 996#64, ab 0 + 948#64,
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id,
      dqS, senderName, senderDev32, pa, sa, rfl⟩
  ir_call hfmt_hc with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 948#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, _, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_alloca_reclaim (ab 0 + 660#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 292#64), 400, [368, 32]
      ir_alloca_split (ab 0 + 292#64), [80, 88, 232]
      ir_alloca_reclaim (ab 0 + 972#64), 408, [24, 24, 360]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      simp only [BitVec.add_assoc]
      have hcmk_pan : (bug37ConsumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic := by
        unfold bug37ConsumeMkEval; simp [hlt]
      have hcmk_hc : (b37Callees m F pops abortPre).hasCall 7 (abiCallSpecSret 7 0
          (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre
            (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr
            dqSm .full .full tr.ratchet sm.senderRatchetKey ck sm.counter msgType fmtBytes
            pa1 sa1 pops.consumeMkPhys pops.consumeMkSlots pops.callStack
            bug37ConsumeMkEval bug37ConsumeMkDom)) :=
        ⟨ab 0 + 372#64, ab 0 + 28#64, smPtr + 0x38#64, ab 0 + 692#64, fmtPtr,
          dqSm, .full, .full, tr.ratchet, sm.senderRatchetKey, ck, sm.counter, msgType,
          fmtBytes, pa1, sa1, rfl⟩
      ir_call hcmk_hc
      · ir_pure_left hf; exact False.elim hf
      · exact ⟨rfl, rfl, rfl, rfl, by bv_omega, by rw [← hmt]; bv_omega, rfl, rfl,
          ab0_align8 hab (off := 372) (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 0x58) (by omega),
          by omega, by omega, rfl, hch_ok, hmfj, hlt, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (off := 996) (by decide) (by omega),
      ab0_off_bound hab (off := 996) (len := 24) (by omega),
      ab0_align8 hab (off := 948) (by decide) (by omega),
      ab0_off_bound hab (off := 948) (len := 24) (by omega),
      Or.inr rfl, hsnd_le, by omega, by omega⟩

private theorem b37_blk8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64)
    (post tailPost : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsnd_le : senderName.length ≤ 1048576)
    (hrc_ex : ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck))
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hlt : sm.counter.toNat < ck.index.toNat)
    (hpa : bug37TdPhys pops ≤ pa) (hsa : bug37TdSlots pops ≤ sa) :
    IRReaches cliHandshakeTryDecryptIR (b37Callees m F pops abortPre) ab post 8
      [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32]
      (ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 1352 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        m.Heap pa sa ∗ abortPre ∗ Keep) tailPost := by
  ir_enter
  ir_alloca_split (ab 0 + 28#64), [344, 264, 616, 32, 16, 80]
  have htr_hc : (b37Callees m F pops abortPre).hasCall 15 (abiCallSpecSret 2 0
      (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        (ab 0 + 372#64) statePtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)) :=
    ⟨ab 0 + 372#64, statePtr, sd, selfS, pa, sa, fun _ => hrc_ex, rfl⟩
  ir_call htr_hc
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    ir_open_inv (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
        (ab0_off_bound hab (off := 28) (len := 264) (by omega))) as ⟨w0, tr256, hw0_ne, htr256⟩
    have hsp256 : ∀ p : BitVec 64, ptsTo p .full tr256 =
        (ptsTo p .full (tr256.take 16) ∗
          ptsTo (p + 16#64) .full ((tr256.drop 16).take 16) ∗
          ptsTo (p + 32#64) .full ((tr256.drop 32).take 16) ∗
          ptsTo (p + 48#64) .full ((tr256.drop 48).take 16) ∗
          ptsTo (p + 64#64) .full ((tr256.drop 64).take 16) ∗
          ptsTo (p + 80#64) .full ((tr256.drop 80).take 16) ∗
          ptsTo (p + 96#64) .full ((tr256.drop 96).take 16) ∗
          ptsTo (p + 112#64) .full ((tr256.drop 112).take 16) ∗
          ptsTo (p + 128#64) .full ((tr256.drop 128).take 16) ∗
          ptsTo (p + 144#64) .full ((tr256.drop 144).take 16) ∗
          ptsTo (p + 160#64) .full ((tr256.drop 160).take 16) ∗
          ptsTo (p + 176#64) .full ((tr256.drop 176).take 16) ∗
          ptsTo (p + 192#64) .full ((tr256.drop 192).take 16) ∗
          ptsTo (p + 208#64) .full ((tr256.drop 208).take 16) ∗
          ptsTo (p + 224#64) .full ((tr256.drop 224).take 16) ∗
          ptsTo (p + 240#64) .full (tr256.drop 240)) := by
      intro p
      rw [ptsTo_split2 (bs := tr256) (n := 16) (by omega) (by omega),
          ptsTo_split2 (bs := tr256.drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (tr256.drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((tr256.drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((tr256.drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := ((((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (((((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256])]
      simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp256 (ab 0 + 380#64)]
    ir_steps; ir_branch_bv heq
    · exfalso; rw [beq_iff_eq] at heq; exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · ir_enter
      ir_alloca_split (ab 0), [12, 4, 4]
      ir_alloca_split (ab 0 + 28#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 636#64), [8, 8, 4, 1, 3, 592]
      dsimp only [SmUnpacked]
      ir_steps; ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp256 (ab 0 + 36#64)).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 372#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 412#64), 968,
        [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3, 592, 16, 16, 16, 80]
      dsimp only [TripleRatchetOwn]; ir_pure_left hb264
      have hfind_hc : (b37Callees m F pops abortPre).hasCall 8 (abiCallSpecSret 2 0
          (ratchetFindRecvChainKeySpec m.Block (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 56#64)
            .full dqSm tr.ratchet sm.senderRatchetKey pops.callStack)) :=
        ⟨ab 0 + 372#64, ab 0 + 28#64, smPtr + 56#64, .full, dqSm, tr.ratchet, sm.senderRatchetKey, rfl⟩
      ir_call hfind_hc
      · have hrepack_tr : (RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
            RustVecU8Own m.Block (ab 0 + 28#64 + 176#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 28#64 + 200#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 28#64 + 232#64) .full tr.remoteIdentityKey) ⊢
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr := by
          unfold TripleRatchetOwn; exact pure_sepConj_intro_left hb264 Entails.rfl
        ir_sep_rw [hrepack_tr]
        rw [hfind]; dsimp only [FindRecvChainKeyResultOwn, ChainKeyAt]; ir_pure_left _; ir_pure_left _
        ir_steps; ir_branch_bv hne
        · ir_enter
          let ckb := keyToBytes32 ck.key
          have hck32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
          have hsp_ck : (ptsTo (ab 0 + 376#64) .full ckb ∗ ptsToU32 (ab 0 + 408#64) .full ck.index) =
              (ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE (ckb.take 4) 0) ∗
                ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE ((ckb.drop 4).take 8) 0) ∗
                ptsToU32 (ab 0 + 388#64) .full (word32OfBytesLE ((ckb.drop 12).take 4) 0) ∗
                ptsToU32 (ab 0 + 392#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
                ptsTo (ab 0 + 396#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) := by
            dsimp only [ptsToU32, ptsToU64]
            rw [leBytes32_word32_exact (by simp [hck32]), leBytes64_word64_exact (by simp [hck32]),
                leBytes32_word32_exact (by simp [hck32]), leBytes32_word32_exact (by simp [hck32]),
                ptsTo_split2 (bs := ckb) (n := 4) (by omega) (by omega),
                ptsTo_split2 (bs := ckb.drop 4) (n := 8) (by simp [hck32]) (by simp [hck32]),
                ptsTo_split2 (bs := (ckb.drop 4).drop 8) (n := 4) (by simp [hck32]) (by simp [hck32]),
                ptsTo_split2 (bs := ((ckb.drop 4).drop 8).drop 4) (n := 4) (by simp [hck32]) (by simp [hck32]),
                ptsTo_append (addr := ab 0 + 396#64) (by simp [hck32, leBytes32]),
                show (ckb.drop 20).length = 12 by simp [hck32]]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
          ir_sep_rw [hsp_ck]
          ir_alloca_split (ab 0), [4, 8]
          ir_alloca_split (ab 0 + 412#64), [248, 16, 4, 8, 4, 176, 16, 496]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hne1
          · exfalso; revert hne1; decide
          · ir_enter; ir_steps
            simp only [zext64_trunc32]
            repeat rw [leBytes128_word128_exact (by simp [hck32, leBytes32])]
            have hjoin16 : (ptsToU32 (ab 0 + 676#64) .full (word32OfBytesLE (ckb.take 4) 0) ∗
                ptsToU64 (ab 0 + 680#64) .full (word64OfBytesLE ((ckb.drop 4).take 8) 0) ∗
                ptsToU32 (ab 0 + 688#64) .full (word32OfBytesLE ((ckb.drop 12).take 4) 0)) =
                ptsTo (ab 0 + 676#64) .full (ckb.take 16) := by
              dsimp only [ptsToU32, ptsToU64]
              rw [leBytes32_word32_exact (by simp [hck32]), leBytes64_word64_exact (by simp [hck32]),
                  leBytes32_word32_exact (by simp [hck32]), ← sepConj_assoc,
                  ptsTo_join_step (by simp [hck32]) (by simp [hck32]),
                  ptsTo_join_step (by simp [hck32]) (by simp [hck32])]
              have h16 : ckb.take 16 = ckb.take 4 ++ (ckb.drop 4).take 8 ++ (ckb.drop 12).take 4 := by
                rw [List.append_assoc, ← List.take_append_drop 4 (ckb.take 16), List.take_take,
                    Nat.min_eq_left (by omega), List.drop_take,
                    ← List.take_append_drop 8 ((ckb.drop 4).take 12), List.take_take,
                    Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
              rw [h16]
            ir_sep_rw [hjoin16]
            ir_alloca_reclaim (ab 0 + 292#64), 368, [80, 4, 4, 8, 4, 4, 16, 248]
            ir_alloca_reclaim (ab 0 + 692#64), 688, [176, 16, 496]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
              (b37_blk24_ok m F pops abortPre ab post tailPost Keep hab msgType32 smPtr sretPtr statePtr
                receiverPtr senderPtr dqS dqR dqSm tr ck (pops.trSessionAfter sd) sm smAddrs smPad
                msgType senderName senderDev32 recipientName recipientDev32 pa1 sa1
                hmt hsnd_le hch_ok hmfj hlt
                (by dsimp [bug37TdPhys] at hpa; omega)
                (by dsimp [bug37TdSlots] at hsa; omega))
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (off := 372) (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (off := 372) (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega),
      by dsimp [bug37TdPhys] at hpa; omega,
      by dsimp [bug37TdSlots] at hsa; omega⟩

private theorem b37_blk6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64)
    (post tailPost : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hk8 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName →
      IRReaches cliHandshakeTryDecryptIR (b37Callees m F pops abortPre) ab post 8
        [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
         .i64 sessType32, .i64 receiverPtr, .i64 msgType32]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) tailPost) :
    IRReaches cliHandshakeTryDecryptIR (b37Callees m F pops abortPre) ab post 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32]
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 344 ∗
        RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) ∗
        ptsToUninit (ab 0 + 428#64) 824 ∗
        IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗
        ptsToUninit (ab 0 + 1284#64) 96 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) tailPost := by
  ir_enter
  dsimp only [RemoteIkResultOwn]; ir_exists pad22; ir_pure_left ⟨_, h22⟩
  ir_sep_rw [show IdentityKeyAt (ab 0 + 372#64 + 2#64) .full remoteIk =
      (⌜(ab 0 + 374#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 374#64) .full remoteIk.publicKey.bytes.toList) by
    dsimp only [IdentityKeyAt, PublicKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_pure_left _
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4
  let r1 := (rb.drop 4).take 2
  let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8
  let r4 := rb.getD 22 0#8
  let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  have hsp32 : ptsTo (ab 0 + 374#64) .full rb =
      (ptsToU32 (ab 0 + 374#64) .full (word32OfBytesLE r0 0) ∗
        ptsToU16 (ab 0 + 378#64) .full (word16OfBytesLE r1 0) ∗
        ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE r2 0) ∗
        ptsToU64 (ab 0 + 388#64) .full (word64OfBytesLE r3 0) ∗
        ptsToU8 (ab 0 + 396#64) .full r4 ∗
        ptsToU64 (ab 0 + 397#64) .full (word64OfBytesLE r5 0) ∗
        ptsToU8 (ab 0 + 405#64) .full r6) := by
    dsimp only [ptsToU32, ptsToU16, ptsToU64, ptsToU8]
    rw [leBytes32_word32_exact hr0, leBytes16_word16_exact hr1, leBytes64_word64_exact hr2,
        leBytes64_word64_exact hr3, leBytes64_word64_exact hr5,
        ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rb.drop 4) (n := 2) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := (rb.drop 4).drop 2) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := ((rb.drop 4).drop 2).drop 8) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [hrb32]) (by simp [hrb32])]
    have hb22 : (rb.drop 22).take 1 = [r4] := list_take1_drop rb 22 0#8 (by omega)
    have hb31 : rb.drop 31 = [r6] := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact list_take1_drop rb 31 0#8 (by omega)
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31]; rfl
  ir_sep_rw [hsp32]
  ir_alloca_split (ab 0 + 28#64), [296, 8, 1, 39]
  ir_alloca_split (ab 0 + 428#64), [520, 4, 2, 298]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps; ir_branch_bv hbit
  · exfalso; revert hbit; decide
  · ir_enter
    ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
    ir_alloca_split (ab 0 + 372#64), [8, 1, 47]
    ir_alloca_split (ab 0 + 28#64), [4, 2, 1, 8, 8, 8, 1, 264]
    ir_steps
    have h372_resplit :
        (ptsToU64 (ab 0 + 372#64) .full (word64OfBytesLE r2 0) ∗
          ptsToU8 (ab 0 + 380#64) .full ((word64OfBytesLE r3 0).truncate 8)) =
        (ptsToU8 (ab 0 + 372#64) .full (r2.getD 0 0#8) ∗
          ptsToU64 (ab 0 + 373#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) := by
      dsimp only [ptsToU64, ptsToU8]
      rw [leBytes64_word64_exact hr2, word64_trunc8 hr3, leBytes64_word64_exact (by simp [hr2])]
      have hr2_eq : r2 = [r2.getD 0 0#8] ++ r2.drop 1 := by
        conv_lhs => rw [← List.take_append_drop 1 r2]
        congr 1; simpa using list_take1_drop r2 0 0#8 (by omega)
      rw [ptsTo_join_step (by rw [hr2]; bv_omega) (by simp [hr2]),
          show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
            rw [← List.append_assoc, ← hr2_eq],
          ptsTo_append (by simp [hr2])]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [h372_resplit]
    ir_steps
    simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
    have hpack_rik :
        (ptsToU32 (ab 0 + 28#64) .full (word32OfBytesLE r0 0) ∗
          ptsToU16 (ab 0 + 32#64) .full (word16OfBytesLE r1 0) ∗
          ptsToU8 (ab 0 + 34#64) .full ((word64OfBytesLE r2 0).truncate 8) ∗
          ptsToU64 (ab 0 + 35#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0) ∗
          ptsToU64 (ab 0 + 43#64) .full (BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 r4) ++ word64OfBytesLE r3 0) >>> 8)) ∗
          ptsToU64 (ab 0 + 51#64) .full (word64OfBytesLE r5 0) ∗
          ptsToU8 (ab 0 + 59#64) .full r6) ⊢
        IdentityKeyAt (ab 0 + 28#64) .full remoteIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU16, ptsToU8, ptsToU64]
      rw [word64_trunc8 hr2, extr64_8_bytes hr3, leBytes32_word32_exact hr0, leBytes16_word16_exact hr1,
          leBytes64_word64_exact (by simp [hr2]), leBytes64_word64_exact (by simp [hr3]),
          leBytes64_word64_exact hr5]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 32) (by omega)) ?_
      have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
        have hr2c : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
          conv_rhs => rw [← List.take_append_drop 1 r2]
          congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
        have hr3c : [r3.getD 0 0#8] ++ r3.drop 1 = r3 := by
          conv_rhs => rw [← List.take_append_drop 1 r3]
          congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
        have hb22 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
        have hb31 : [r6] = rb.drop 31 := by
          rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
          exact (list_take1_drop rb 31 0#8 (by omega)).symm
        have heq1 : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] =
            r0 ++ (r1 ++ (r2 ++ (r3 ++ ([r4] ++ (r5 ++ [r6]))))) := by
          simp only [List.append_assoc]; rw [← List.append_assoc [r2.getD 0 0#8], hr2c,
            ← List.append_assoc [r3.getD 0 0#8], hr3c]
        rw [heq1, hb22, hb31]; dsimp only [r0, r1, r2, r3, r5]
        rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
            List.take_append_drop]
      have hjoin_all :
          (ptsTo (ab 0 + 28#64) .full r0 ∗ ptsTo (ab 0 + 32#64) .full r1 ∗
            ptsTo (ab 0 + 34#64) .full [r2.getD 0 0#8] ∗
            ptsTo (ab 0 + 35#64) .full (r2.drop 1 ++ [r3.getD 0 0#8]) ∗
            ptsTo (ab 0 + 43#64) .full (r3.drop 1 ++ [r4]) ∗
            ptsTo (ab 0 + 51#64) .full r5 ∗ ptsTo (ab 0 + 59#64) .full [r6]) =
          ptsTo (ab 0 + 28#64) .full rb := by
        rw [← hcat]; simp only [← sepConj_assoc]
        rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
            ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
            ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
            ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
            ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
            ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5])]
      rw [hjoin_all]; exact Entails.rfl
    ir_sep_rw [hpack_rik]
    have hsame_hc : (b37Callees m F pops abortPre).hasCall 4 (abiCallSpec 4 1
        (identityKeyIsSameAccountSpec m.Block (ab 0 + 1252#64) receiverPtr (ab 0 + 28#64) senderPtr
          .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32)) :=
      ⟨ab 0 + 1252#64, receiverPtr, ab 0 + 28#64, senderPtr,
        .full, dqR, .full, dqS, localIk, recipientName, recipientDev32, remoteIk, senderName, senderDev32, rfl⟩
    ir_call hsame_hc with resW
    · ir_pure_left hresW
      ir_steps
      dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
      have hlik32 : localIk.publicKey.bytes.toList.length = 32 := localIk.publicKey.bytes.toList_length
      have hrik32 : remoteIk.publicKey.bytes.toList.length = 32 := remoteIk.publicKey.bytes.toList_length
      ir_alloca_reclaim (ab 0 + 28#64), 1352, [32, 264, 8, 1, 39, 1, 8, 47, 520, 4, 2, 298, 32, 96]
      have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
          isSameAccountBool localIk recipientName remoteIk senderName := by
        rw [hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
      exact IRReaches.conseq (by sep_perm) (hk8 (BitVec.zeroExtend 64 (resW.truncate 32)) hres_bool)
    · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem b37_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqS dqR dqSm : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (physAvail slotsAvail : Nat) :
    VDec.IR.IRFnOkAllocaBoundsMod16 cliHandshakeTryDecryptHints.layout.allocaOffs
      cliHandshakeTryDecryptIR (b37Callees m F pops abortPre)
      (abiCallSpec 7 0
        (bug37TryDecryptSpec m pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
          recipientName recipientDev32 physAvail slotsAvail)) := by
  intro ab args hab
  rw [td_allocas_eq]
  cases hpk : VDec.Lift.packArgsAux {} 0 7 args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb =>
    rcases packArgsAux_eq_some_7 args rb hpk with ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rx0, rx1, rx2, rx3, rx4, rx5, rx6⟩
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]
    dsimp only [Option.elim, bug37TryDecryptSpec]
    ir_pure_left ⟨h0, h1, h2, h3, h4, h5, h6, _, _, _, _, _, hdom, hpa, hsa⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3; rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hdom with ⟨hlik_len, hrik_len, hsnd_le, localIk, remoteIk, tr, ck, hlik, hrem_ne, hrik, hrc_ex, htr, hfind, hch_ok, hmfj, hlt⟩
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, _, _⟩
    ir_enter
    ir_alloca_split (ab 0), [20, 8, 344, 56, 952]
    ir_steps
    have hlik_hc : (b37Callees m F pops abortPre).hasCall 9 (abiCallSpecSret 1 0
        (sessionStateLocalIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)) :=
      ⟨ab 0 + 372#64, statePtr, .full, sd, rfl⟩
    ir_call hlik_hc
    · rw [hlik]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
      ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
      ir_steps; ir_branch_bv heq
      · exfalso; revert heq; decide
      · ir_enter
        let lb := localIk.publicKey.bytes.toList
        have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
        let l0 := lb.take 4
        let l1 := (lb.drop 4).take 3
        let l2 := (lb.drop 7).take 8
        let l3 := (lb.drop 15).take 8
        let l4 := (lb.drop 23).take 8
        let l5 := lb.getD 31 0#8
        have hl0 : l0.length = 4 := by simp [l0, hlb32]
        have hl1 : l1.length = 3 := by simp [l1, hlb32]
        have hl2 : l2.length = 8 := by simp [l2, hlb32]
        have hl3 : l3.length = 8 := by simp [l3, hlb32]
        have hl4 : l4.length = 8 := by simp [l4, hlb32]
        have hsp_l : ptsTo (ab 0 + 373#64) .full lb =
            (ptsToU32 (ab 0 + 373#64) .full (word32OfBytesLE l0 0) ∗
              ptsTo (ab 0 + 377#64) .full l1 ∗
              ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE l2 0) ∗
              ptsToU64 (ab 0 + 388#64) .full (word64OfBytesLE l3 0) ∗
              ptsToU64 (ab 0 + 396#64) .full (word64OfBytesLE l4 0) ∗
              ptsToU8 (ab 0 + 404#64) .full l5) := by
          dsimp only [ptsToU32, ptsToU64, ptsToU8]
          rw [leBytes32_word32_exact hl0, leBytes64_word64_exact hl2,
              leBytes64_word64_exact hl3, leBytes64_word64_exact hl4,
              ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
              ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32])]
          have hb31 : lb.drop 31 = [l5] := by
            rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
            exact list_take1_drop lb 31 0#8 (by omega)
          simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl
        ir_sep_rw [hsp_l]
        ir_alloca_split (ab 0 + 428#64), [648, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]
        ir_steps
        have h373_re : (ptsToU32 (ab 0 + 373#64) .full (word32OfBytesLE l0 0) ∗ ptsTo (ab 0 + 377#64) .full l1) =
            (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗
              ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0)) := by
          dsimp only [ptsToU32]
          rw [leBytes32_word32_exact hl0, leBytes32_word32_exact (by simp [hlb32]),
              ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
              show l0 ++ l1 = lb.take 3 ++ (lb.drop 3).take 4 by
                dsimp only [l0, l1]
                have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
                  rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
                have h7' : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
                  rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
                rw [← h7, h7'],
              ptsTo_append (by simp [hlb32])]
          simp [hlb32]
        ir_sep_rw [h373_re]
        ir_steps
        rw [leBytes32_word32_exact hl0, show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
        simp only [show BitVec.ofInt 64 1252 = 1252#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd, trunc8_zext32]
        ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
        ir_alloca_reclaim (ab 0 + 428#64), 824, [648, 8, 1, 167]
        have hpack_lik :
            (ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗
              ptsToU32 (ab 0 + 1255#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0) ∗
              ptsToU64 (ab 0 + 1259#64) .full (word64OfBytesLE l2 0) ∗
              ptsToU64 (ab 0 + 1267#64) .full (word64OfBytesLE l3 0) ∗
              ptsToU64 (ab 0 + 1275#64) .full (word64OfBytesLE l4 0) ∗
              ptsToU8 (ab 0 + 1283#64) .full l5) ⊢
            IdentityKeyAt (ab 0 + 1252#64) .full localIk := by
          dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64, ptsToU8]
          rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
              leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
          refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1252) (len := 32) (by omega)) ?_
          have hb31 : [l5] = lb.drop 31 := by
            rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
            exact (list_take1_drop lb 31 0#8 (by omega)).symm
          have hcat : lb.take 3 ++ (lb.drop 3).take 4 ++ l2 ++ l3 ++ l4 ++ [l5] = lb := by
            rw [hb31]; dsimp only [l2, l3, l4]; simp only [List.append_assoc]
            rw [show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
                List.take_append_drop]
          have hjoin_all :
              (ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗
                ptsTo (ab 0 + 1255#64) .full ((lb.drop 3).take 4) ∗
                ptsTo (ab 0 + 1259#64) .full l2 ∗ ptsTo (ab 0 + 1267#64) .full l3 ∗
                ptsTo (ab 0 + 1275#64) .full l4 ∗ ptsTo (ab 0 + 1283#64) .full [l5]) =
              ptsTo (ab 0 + 1252#64) .full lb := by
            conv_rhs => rw [← hcat]
            simp only [← sepConj_assoc]
            rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
                ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
                ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
                ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
                ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4])]
          rw [hjoin_all]; exact Entails.rfl
        ir_sep_rw [hpack_lik]
        have hrik_hc : (b37Callees m F pops abortPre).hasCall 10 (abiCallSpecSret 1 0
            (sessionStateRemoteIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)) :=
          ⟨ab 0 + 372#64, statePtr, .full, sd, rfl⟩
        have hrik_ev :
            (if sd.remoteIdentityPublic.isEmpty then Except.ok none
              else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remoteIk) := by
          simp [hrem_ne, hrik, Except.map]
        ir_call hrik_hc
        · rw [hrik_ev]
          dsimp only [RemoteIkResultOwn]
          ir_exists pad22; ir_pure_left ⟨hb56, h22⟩
          ir_steps; ir_branch_bv hne
          · have hrepack : (ptsToU8 (ab 0 + 372#64) .full 0#8 ∗ ptsToU8 (ab 0 + 372#64 + 1#64) .full 1#8 ∗
                IdentityKeyAt (ab 0 + 372#64 + 2#64) .full remoteIk ∗ ptsTo (ab 0 + 372#64 + 34#64) .full pad22) ⊢
                RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) := by
              unfold RemoteIkResultOwn
              refine Entails.trans ?_ (sepExists_intro _ pad22)
              exact pure_sepConj_intro_left ⟨hb56, h22⟩ Entails.rfl
            ir_sep_rw [hrepack]
            have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
              rw [← h5]; bv_omega
            refine IRReaches.conseq ?_
              (b37_blk6_ok m F pops abortPre ab _ _
                (ptsToUninit sretPtr 48 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
                  SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap physAvail slotsAvail ∗ abortPre)
                hab statePtr sretPtr smPtr (BitVec.zeroExtend 64 (sessType.truncate 32))
                receiverPtr (BitVec.zeroExtend 64 (v5.truncate 32)) senderPtr dqS dqR localIk remoteIk
                senderName senderDev32 recipientName recipientDev32
                (fun selfW hself => IRReaches.conseq (by sep_perm)
                  (b37_blk8_ok m F pops abortPre ab _ _ emp hab statePtr selfW sretPtr smPtr
                    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
                    (BitVec.zeroExtend 64 (v5.truncate 32)) senderPtr dqS dqR dqSm sd
                    (isSameAccountBool localIk recipientName remoteIk senderName) tr ck
                    sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
                    physAvail slotsAvail hself hmt_zext hsnd_le hrc_ex htr hfind hch_ok hmfj hlt hpa hsa)))
            dsimp only [SmUnpacked, PublicKeyAt]
            simp only [BitVec.ofNat_eq_ofNat]
            sep_perm
          · exfalso; revert hne; decide
        · exact ⟨rfl, rfl, ab0_align8 hab (off := 372) (by decide) (by omega),
            ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
    · exact ⟨rfl, rfl, ab0_align8 hab (off := 372) (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩

/-! ## 5. Transport to `RatchetDefs.tryDecryptWithStateAtom` -/

private def tryDecPairs : List (AtomId × AtomId) :=
  [ (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id,
     rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (libsignal_cli_handshake_cst16_off0Atom.id, libsignal_cli_ratchet_cst16_off70Atom.id),
    (libsignal_cli_handshake_cst16_off10Atom.id, libsignal_cli_ratchet_cst16_off80Atom.id),
    (str1_1_off319Atom.id, str1_1_off682Atom.id),
    (cst8_off0Atom.id, libsignal_cli_ratchet_cst8_off18Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_16Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom.id),
    (str1_1_off9fAtom.id, str1_1_off2beAtom.id),
    (rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_115Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_57Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_2Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id),
    (str1_1_off2faAtom.id, str1_1_off5a8Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_5Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_54Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (str1_1_off89Atom.id, str1_1_off24fAtom.id),
    (str1_1_off35Atom.id, str1_1_off1fbAtom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_9Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_8Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id),
    (rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_10Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_116Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_95Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_118Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_4Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id) ]

private def rebindMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (rebindPlAtoms pl tryDecPairs) :=
  ⟨m.Ctx, m.Heap, m.HeapCore, m.Block, m.heap_eq_errno_sep, m.Heap_mono, m.HeapCore_mono,
    m.mallocStackNeed, m.reallocStackNeed, m.freeStackNeed, m.mallocStackNeed_le,
    m.reallocStackNeed_le, m.freeStackNeed_le, m.malloc_ok, m.libc_malloc_impl_ok,
    m.realloc_null_ok, m.libc_realloc_null_ok, m.realloc_ok, m.libc_realloc_ok,
    m.free_ok, m.libc_free_ok⟩

private theorem b37_callees_rebind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress}
    {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hcal : Bug37TryDecryptCallees onExit pl ctx m F pops abortPre) :
    Bug37TryDecryptCallees onExit (rebindPlAtoms pl tryDecPairs) ctx (rebindMallocng m) F pops abortPre where
  local_ik_ok := hcal.local_ik_ok
  remote_ik_ok := hcal.remote_ik_ok
  same_account_ok := hcal.same_account_ok
  tr_from_session_ok := hcal.tr_from_session_ok
  find_recv_ck_ok := hcal.find_recv_ck_ok
  addr_fmt_ok := fun addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa => by
    refine AbiCallOk.conseq
      (spec := protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (hcal.addr_fmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa)
    dsimp only [protocolAddressFmtSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, hvt, hrest⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, Or.inl (hvt.elim id id), hrest⟩ Entails.rfl
  consume_mk_ok := hcal.consume_mk_ok

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
/-- Headline `AbiCallOk` proof for `RatchetDefs.tryDecryptWithStateAtom` on `Natural/Bug37`'s
underflow-panic trigger (`Bug37TryDecryptDom`): terminates in `onExit` via `Bug37ConsumeMk`. -/
theorem bug37_ratchet_try_decrypt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hnoVen : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Cli.RatchetDefs.tryDecryptWithStateAtom pl)
    (hcal : Bug37TryDecryptCallees onExit pl ctx m F pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqS dqR dqSm : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Cli.RatchetDefs.tryDecryptWithStateAtom.id) ctx
      (bug37TryDecryptSpec m pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
        recipientName recipientDev32 physAvail slotsAvail) := by
  have hcode_hs : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans hcode
      (codeAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl (by decide) (by decide) (by decide) (by decide))
  exact liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    tryDecryptWithStateAtom cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints
    cliHandshakeTryDecryptIR (b37Callees (rebindMallocng m) F pops abortPre)
    (bug37TryDecryptSpec (rebindMallocng m) pops abortPre sretPtr statePtr senderPtr
      receiverPtr smPtr dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 physAvail slotsAvail)
    7 0 (bug37TdMcs pops) hcode_hs cliHandshakeTryDecrypt_decompiled cliHandshakeTryDecrypt_all64
    rfl rfl rfl (by dsimp [bug37TryDecryptSpec, bug37TdStack, bug37TdMcs, cliHandshakeTryDecryptHints])
    {}
    (b37_callees_ok (rebindMallocng m) F pops abortPre (fun _ off => hnoVen _ off)
      (b37_callees_rebind hcal))
    (b37_ir_ok (rebindMallocng m) F pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
      dqS dqR dqSm sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 physAvail slotsAvail)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by dsimp [bug37TdMcs]; omega))

end BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt
