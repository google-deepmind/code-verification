/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp

/-!
# `Bug15` `try_decrypt_with_state<Coins>` Skipped-Key-Hit Proof (`SynSkipKey.Bug15TryDecrypt`)

Verifies `Synthetic/Bug15`'s mutated `try_decrypt_with_state<Coins>` atom on the skipped-key-hit
path (`sm.counter < ck.index`, `rc.messageKeys = mk0 :: mksTail`, `spqrOut.state = tr.pqrState`)
against `RatchetTryDecrypt0.tryDecryptWithStateSpec` via the pruned 19-block `Bug15TryDecryptDecomp`
(`decide +kernel`) and `Bug15ConsumeMk.bug15_consume_mk_hit_ok`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey ChainKey ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator
  aesCbcDecrypt
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte vecNoneNicheWord resultOkNeg2Word ResultNeg2AnyErrOwn
  RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  ProtoChainData ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findReceiverChainIndexSpec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses LocalIkResultOwn RemoteIkResultOwn
  FindRecvChainKeyResultOwn MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn
  SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec trFromSessionStateSpec trApplyToSessionStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalIsSelfSend evalTryDecryptWithStateGen applyTrProto_trSessionAfter_eq
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone (bug15MkCloneAtom bug15MkCloneStackNeed)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (
  bug15ConsumeMkAtom bug15FindRecvChainIdxAtomId bug15ConsumeMkStackNeed
  bug15ConsumeMkHitSpec bug15_consume_mk_hit_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp (
  bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR
  bug15TryDecrypt_decompiled bug15TryDecrypt_all64
  bug15TryDecrypt_ir_0 bug15TryDecrypt_ir_1 bug15TryDecrypt_ir_3 bug15TryDecrypt_ir_4
  bug15TryDecrypt_ir_5 bug15TryDecrypt_ir_6 bug15TryDecrypt_ir_9 bug15TryDecrypt_ir_10
  bug15TryDecrypt_ir_11 bug15TryDecrypt_ir_12 bug15TryDecrypt_ir_13 bug15TryDecrypt_ir_15
  bug15TryDecrypt_ir_18 bug15TryDecrypt_ir_19 bug15TryDecrypt_ir_20 bug15TryDecrypt_ir_21
  bug15TryDecrypt_ir_22 bug15TryDecrypt_ir_23 bug15TryDecrypt_ir_24 bug15TryDecrypt_ir_25
  bug15TryDecrypt_ir_26
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPost calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

abbrev bug15TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug15FmtVtableAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

/-- Skipped-key-hit precondition under which Bug15's `try_decrypt_with_state<Coins>` executes
its straight-line 19-block hit path (reusing the cached seed via `Bug15ConsumeMk` and skipping
`pqr_state` update since `sm.counter < ck.index` and `spqrOut.state = tr.pqrState`). -/
@[expose] def Bug15TryDecryptHitPre
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (ck : ChainKey) (idx : Nat) (rc : ReceiverChain)
    (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
    sm.counter < ck.index ∧
    tr.ratchet.receiverChains.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) = some idx ∧
    tr.ratchet.receiverChains[idx]? = some rc ∧
    rc.messageKeys = mk0 :: mksTail ∧
    mk0.counter = sm.counter ∧
    1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ MAX_MALLOC_REQ ∧
    mallocPhysCost mk0.seed.length ≤ pops.consumeMkPhys ∧
    mallocSlotsCost mk0.seed.length ≤ pops.consumeMkSlots ∧
    pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mk0, tr.ratchet) ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    spqrOut.state = tr.pqrState ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
        recipientName (recipientDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true ∧
    aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mk0) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mk0) salt).iv))
      sm.ciphertext = some pt

/-! ## 1. Callee Environment & `CalleeAbiEnv` -/

private def b15Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private def b15Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) : CalleeEnv :=
  calleeEnvOfList pl bug15TryDecryptMachCFG.symSigs [
    -- [0] __rust_dealloc (3, 0)
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- [1] spqr::recv (2, 0, sret)
    fun s => ∃ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
      s = abiCallSpecSret 2 0 (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack),
    -- [2] IdentityKey::is_same_account (4, 1)
    fun s => ∃ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
      s = abiCallSpec 4 1 (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB),
    -- [3] RatchetState::consume_message_key (7, 0, sret -> Bug15ConsumeMk)
    fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr idx rc mk0 tail pa sa,
      s = abiCallSpecSret 7 0 (bug15ConsumeMkHitSpec m.Heap m.Block
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr idx rc mk0 tail pa sa
        (bug15ConsumeMkStackNeed m.mallocStackNeed)),
    -- [4] RatchetState::find_receiver_chain_key (2, 0, sret)
    fun s => ∃ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      s = abiCallSpecSret 2 0 (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack),
    -- [5] SessionState::local_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [6] SessionState::remote_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [7] SessionState::clear_unacknowledged_pre_key_message (1, 1)
    fun s => ∃ selfPtr sd pa sa,
      s = abiCallSpec 1 1 (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed),
    -- [8] TripleRatchet::from_session_state (2, 0, sret)
    fun s => ∃ sretPtr stPtr sd selfS pa sa,
      ((∃ tr, pops.trExtract sd selfS = .ok tr) →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
      s = abiCallSpecSret 2 0 (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack),
    -- [9] TripleRatchet::apply_to_session_state (2, 0)
    fun s => ∃ trPtr stPtr tr sd pa sa,
      s = abiCallSpec 2 0 (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [10] SignalMessage::verify_mac_with_addresses (7, 0, sret)
    fun s => ∃ sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa,
      pops.allowSignalMsgVerifyMac ∧
      ((serA ≠ none ∨ sm.addresses ≠ none) →
        ∃ dqSa dqRa sName rName sDev rDev,
          serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                     ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) ∧
      s = abiCallSpecSret 7 0 (signalMessageVerifyMacSpec F m.Heap m.Block
        sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval),
    -- [11] MessageKeyGenerator::generate_keys (2, 0, sret)
    fun s => ∃ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      pops.allowSignalMsgVerifyMac ∧
      s = abiCallSpecSret 2 0 (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack),
    -- [12] aes_256_cbc_decrypt (6, 0, sret)
    fun s => ∃ sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa,
      s = abiCallSpecSret 6 0 (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
        dqCt dqK dqI ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack),
    -- [13] ProtocolAddress::fmt (2, 1)
    fun s => ∃ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      s = abiCallSpec 2 1 (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack),
    -- [14] memcpy (3, 1)
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- [15..37] data/rodata/cold symbols (23 entries)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem b15_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hrtPl hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem b15_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_cmk : pl.symAddr
      "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" =
      pl.atomAddr bug15ConsumeMkAtom.id)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_mkcl : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hno_ven_td : ∀ off, pl.veneerAt bug15TryDecryptAtom.id off = none)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_mkcl : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hfind_idx : ∀ bufPtr theirEkPtr dqEk rcs theirEk,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit bug15TryDecryptAtom pl ctx (b15Mcs m pops)
      bug15TryDecryptMachCFG.symSigs (b15Callees m F K pops)
      bug15TryDecryptMachCFG.sretSyms := by
  have hnv : ∀ (r : AtomSep.ObjLink.RelocSite),
      r ∈ bug15TryDecryptAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      ∀ tgt, r.target = tgt → pl.veneerAt bug15TryDecryptAtom.id r.offset = none :=
    fun r _ _ _ _ => hno_ven_td r.offset
  refine callee_abi_env [
    -- [0] __rust_dealloc
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, b15Mcs]; omega,
        b15_dealloc_no_refund_ok m ptr req pa sa hrtPl hrt hm⟩),
    -- [1] spqr::recv (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [spqrRecvSpec, b15Mcs]; omega,
          pext.spqr_recv_ok hmlkem stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa⟩),
    -- [2] IdentityKey::is_same_account
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, hs⟩ =>
        ⟨_, hs, {}, by dsimp [identityKeyIsSameAccountSpec, b15Mcs]; omega,
          pext.identity_key_same_account_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB⟩),
    -- [3] RatchetState::consume_message_key (sret -> Bug15ConsumeMk)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, idx, rc, mk0, tail, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp [bug15ConsumeMkHitSpec, bug15ConsumeMkStackNeed, bug15MkCloneStackNeed, b15Mcs]
            simp only [Nat.max_def]; split <;> split <;> omega,
          by
            rw [hsym_cmk]
            exact bug15_consume_mk_hit_ok m sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA
              rs ek ck ctr mt addr idx rc mk0 tail pa sa hrtPl hsym_mc
              hno_ven_cmk hno_ven_mkcl hcode_cmk hcode_mkcl hcode_mc hrt hm
              (fun bufPtr rcs => hfind_idx bufPtr ekPtr dqEk rcs ek)⟩),
    -- [4] RatchetState::find_receiver_chain_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetFindRecvChainKeySpec, b15Mcs]; omega,
          pext.ratchet_find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek⟩),
    -- [5] SessionState::local_identity_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateLocalIkSpec, b15Mcs]; omega,
          pext.session_state_local_ik_ok sretPtr selfPtr dq sd⟩),
    -- [6] SessionState::remote_identity_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateRemoteIkSpec, b15Mcs]; omega,
          pext.session_state_remote_ik_ok sretPtr selfPtr dq sd⟩),
    -- [7] SessionState::clear_unacknowledged_pre_key_message
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨selfPtr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [clearUnackPreKeyMsgSpec, b15Mcs]; omega,
          pext.session_state_clear_unack_ok selfPtr sd pa sa⟩),
    -- [8] TripleRatchet::from_session_state (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trFromSessionStateSpec, b15Mcs]; omega,
          pext.tr_from_session_ok sretPtr stPtr sd selfS pa sa hrc⟩),
    -- [9] TripleRatchet::apply_to_session_state
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨trPtr, stPtr, tr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trApplyToSessionStateSpec, b15Mcs]; omega,
          pext.tr_apply_to_session_ok trPtr stPtr tr sd pa sa⟩),
    -- [10] SignalMessage::verify_mac_with_addresses (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM, sm, smA, addrOwn, serA, sik, rik, mk, pa, sa, hvm, ha, hs⟩ =>
        ⟨_, hs, {}, by dsimp [signalMessageVerifyMacSpec, b15Mcs]; omega,
          pext.signal_msg_verify_mac_ok hvm sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa ha⟩),
    -- [11] MessageKeyGenerator::generate_keys (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, hs⟩ =>
        ⟨_, hs, {}, by dsimp [mkgGenerateKeysSpec, b15Mcs]; omega,
          pext.mkg_generate_keys_ok hvm selfPtr pqOptPtr sretPtr v pqKey salt pa sa⟩),
    -- [12] aes_256_cbc_decrypt (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp [aes256CbcDecryptSpec, b15Mcs]
            simp only [Nat.max_def]; split <;> split <;> split <;> omega,
          pext.aes256_cbc_decrypt_ok sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa⟩),
    -- [13] ProtocolAddress::fmt
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [protocolAddressFmtSpec, b15Mcs]; omega,
          hfmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa⟩),
    -- [14] memcpy
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨_, hs, {}, by dsimp [memcpyUninitSpec, b15Mcs]; omega,
          AbiCallOk.mono_ctx hcode_mc (memcpy_uninit_sym_ok dq srcBs hsym_mc)⟩),
    -- [15..37] dead/data entries
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data
  ]

/-! ## 2. Alloca Bounds, `hasCall` Shorthands, & Layout Helpers -/

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1408 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1408 rfl).2 (by decide)

private theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1408 rfl).1

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1408 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1408) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1408 := ab0_bound hab
  have hnz := ab0_ne_zero hab
  have hpos : 0 < (ab 0).toNat := by
    by_contra h0; exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)] at hto; omega

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 0) (hle : off < 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1408 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]; omega

private theorem b15_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab bug15TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1408 := by
  simp [bug15TryDecryptIR, allocasUninit, sepConj_emp]

private theorem b15_hc_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (b15Callees m F K pops).hasCall 0 (abiCallSpec 3 0
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  ⟨ptr, req, pa, sa, rfl⟩

private theorem b15_hc_spqr_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 1 (abiCallSpecSret 2 0
      (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr
        dqSt dqMsg stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)) :=
  ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, rfl⟩

private theorem b15_hc_same_account {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ikAPtr aAPtr ikBPtr aBPtr : BitVec 64) (dqIa dqAa dqIb dqAb : Dfrac)
    (ikA : IdentityKey) (nmA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nmB : List (BitVec 8)) (devB : BitVec 32) :
    (b15Callees m F K pops).hasCall 2 (abiCallSpec 4 1
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
        ikA nmA devA ikB nmB devB)) :=
  ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, rfl⟩

private theorem b15_hc_consume_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (idx : Nat) (rc : ReceiverChain)
    (mk0 : MessageKeyGenerator) (tail : List MessageKeyGenerator) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 3 (abiCallSpecSret 7 0
      (bug15ConsumeMkHitSpec m.Heap m.Block sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA
        rs ek ck ctr mt addr idx rc mk0 tail pa sa (bug15ConsumeMkStackNeed m.mallocStackNeed))) :=
  ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, idx, rc, mk0, tail, pa, sa, rfl⟩

private theorem b15_hc_find_recv_ck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    (b15Callees m F K pops).hasCall 4 (abiCallSpecSret 2 0
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)) :=
  ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, rfl⟩

private theorem b15_hc_local_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (b15Callees m F K pops).hasCall 5 (abiCallSpecSret 1 0
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem b15_hc_remote_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (b15Callees m F K pops).hasCall 6 (abiCallSpecSret 1 0
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem b15_hc_clear_unack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 7 (abiCallSpec 1 1
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  ⟨selfPtr, sd, pa, sa, rfl⟩

private theorem b15_hc_tr_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (selfS : Bool) (pa sa : Nat)
    (hrc : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
    (b15Callees m F K pops).hasCall 8 (abiCallSpecSret 2 0
      (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, rfl⟩

private theorem b15_hc_tr_apply {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 9 (abiCallSpec 2 0
      (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨trPtr, stPtr, tr, sd, pa, sa, rfl⟩

private theorem b15_hc_verify_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac)
    (ha : (serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :
    (b15Callees m F K pops).hasCall 10 (abiCallSpecSret 7 0
      (signalMessageVerifyMacSpec F m.Heap m.Block
        sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval)) :=
  ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM, sm, smA, addrOwn, serA, sik, rik, mk, pa, sa, hvm, ha, rfl⟩

private theorem b15_hc_mkg_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac) :
    (b15Callees m F K pops).hasCall 11 (abiCallSpecSret 2 0
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack)) :=
  ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, rfl⟩

private theorem b15_hc_aes_dec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 12 (abiCallSpecSret 6 0
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv
        MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack)) :=
  ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, rfl⟩

private theorem b15_hc_addr_fmt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    (b15Callees m F K pops).hasCall 13 (abiCallSpec 2 1
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, rfl⟩

private theorem b15_hc_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (b15Callees m F K pops).hasCall 14 (abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) :=
  ⟨dq, srcBs, rfl⟩

private abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

private theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

private theorem reclaim_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← hl]; exact ptsTo_uninit_of_full p bs

private theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

private theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by bv_omega
private theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
private theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 4 by omega)] using this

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
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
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

private theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

private theorem bv32_getLsbD_ge (x : BitVec 32) (k : Nat) (hk : 32 ≤ k) : x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem ptsToU32_pair_eq (p : BitVec 64) (lo hi : BitVec 32) :
    (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) =
      ptsToU64 p .full (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) := by
  dsimp only [ptsToU32, ptsToU64]
  have hle : leBytes64 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [show i < 64 by omega, show i < 32 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [show 8 + i < 64 by omega, show 8 + i < 32 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [show 16 + i < 64 by omega, show 16 + i < 32 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [show 24 + i < 64 by omega, show 24 + i < 32 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8
      simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8
      simp [show 40 + i < 64 by omega, show ¬(40 + i < 32) by omega, show 40 + i - 32 = 8 + i by omega,
        bv32_getLsbD_ge lo (40 + i) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8
      simp [show 48 + i < 64 by omega, show ¬(48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega,
        bv32_getLsbD_ge lo (48 + i) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8
      simp [show 56 + i < 64 by omega, show ¬(56 + i < 32) by omega, show 56 + i - 32 = 24 + i by omega,
        bv32_getLsbD_ge lo (56 + i) (by omega)]
  rw [hle, ptsTo_append (by simp [leBytes32])]
  simp [leBytes32]

private theorem two32_lo (lo hi : BitVec 32) :
    (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)).truncate 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp [hi32]

private theorem two32_hi (lo hi : BitVec 32) :
    ((BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) >>> 32).truncate 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp [hi32]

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
    (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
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
      (ptsToU64 (p + 8#64) .full bp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length) ∗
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
  rw [heq_f src, heq_f dst] at hr256; simp only [Nat.reduceAdd] at hr256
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

private theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16) src dst
      (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun raw => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block .full bs

private theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs) -∗
          RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 : (if bs.length = 0 then emp else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗ (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  rw [hct0]
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctPtr dq bs ∗ _)
    (Entails.trans (sepConj_mono_left _ hlt)
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hstrict => ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h63, hnz, hstrict⟩, emp_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
    (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_perm

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine Entails.trans (sepConj_mono_right _ (extract_pers (ptsToUninit_va_bound (by omega)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)))
    (pure_sepConj_elim_left fun hu => ?_)
  cases pt with
  | nil =>
    refine pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜outPtr.toNat + (b :: bs).length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (ptsTo outPtr .full (b :: bs) ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length)))
      (pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl)
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; omega

private theorem reclaim_messageKeys_84 (ab : AllocaId → BitVec 64) (mks : MessageKeys) :
    (ptsTo (ab 0 + 1280#64) .full (keyToBytes32 mks.cipherKey) ∗
     ptsTo (ab 0 + 1312#64) .full (keyToBytes32 mks.macKey) ∗
     ptsTo (ab 0 + 1344#64) .full (blockToBytesLE mks.iv) ∗
     ptsToU32 (ab 0 + 1360#64) .full mks.counter) ⊢ |==> ptsToUninit (ab 0 + 1280#64) 84 := by
  dsimp only [ptsToU32]
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32]),
      ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, blockToBytesLE]),
      ptsTo_join_step (by simp [keyToBytes32, blockToBytesLE]) (by simp [keyToBytes32, blockToBytesLE, leBytes32])]
  exact reclaim_ptsTo (by simp [keyToBytes32, blockToBytesLE, leBytes32])

private theorem serAddrs_trunc8_eq (sNm rNm : List (BitVec 8)) (sDv rDv : BitVec 32) :
    serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv =
      serializeProtocolAddresses uuidTryParse sNm ((sDv.truncate 8).zeroExtend 32)
        rNm ((rDv.truncate 8).zeroExtend 32) := by
  unfold serializeProtocolAddresses
  have hs : ((sDv.truncate 8).zeroExtend 32).truncate 8 = sDv.truncate 8 := by bv_omega
  have hr : ((rDv.truncate 8).zeroExtend 32).truncate 8 = rDv.truncate 8 := by bv_omega
  rw [hs, hr]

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
  rename_i v0 v1 v2 v3 v4 v5 v6
  simp only [VDec.Lift.packArgsAux, Option.some.injEq] at h; subst h
  refine ⟨v0, v1, v2, v3, v4, v5, v6, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]

/-! ## 3. Stage 1: `is_self_send` (Blocks 0, 1, 3, 4 -> 5) -/

private theorem b15_blk0_to_5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas bug15TryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hlik_ok : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hk5 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 5
        [.i64 statePtr, .i64 selfW, .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)),
         .i64 receiverPtr, .i64 sretPtr]
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ ptsToUninit (ab 0 + 56#64) 1352 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1408 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [8, 40, 8, 344, 56, 952]
  ir_steps
  ir_call (b15_hc_local_ik m F K pops (ab 0 + 400#64) statePtr .full sd)
  · rw [hlik_ok]
    dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · ir_enter
      let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      let l0 := lb.take 4; let l1 := (lb.drop 4).take 3
      let l2 := (lb.drop 7).take 8; let l3 := (lb.drop 15).take 8
      let l4 := (lb.drop 23).take 8; let l5 := lb.getD 31 0#8
      have hl0 : l0.length = 4 := by simp [l0, hlb32]
      have hl1 : l1.length = 3 := by simp [l1, hlb32]
      have hl2 : l2.length = 8 := by simp [l2, hlb32]
      have hl3 : l3.length = 8 := by simp [l3, hlb32]
      have hl4 : l4.length = 8 := by simp [l4, hlb32]
      have hsp_l : ptsTo (ab 0 + 401#64) .full lb =
          (ptsToU32 (ab 0 + 401#64) .full (word32OfBytesLE l0 0) ∗
            ptsTo (ab 0 + 405#64) .full l1 ∗
            ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE l2 0) ∗
            ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE l3 0) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE l4 0) ∗
            ptsToU8 (ab 0 + 432#64) .full l5) := by
        dsimp only [ptsToU32, ptsToU64, ptsToU8]
        rw [leBytes32_word32_exact hl0, leBytes64_word64_exact hl2,
            leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
        rw [ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
            ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32])]
        have hb31 : lb.drop 31 = [l5] := by
          rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
          exact list_take1_drop lb 31 0#8 (by omega)
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl
      ir_sep_rw [hsp_l]
      ir_alloca_split (ab 0 + 456#64), [648, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]
      ir_steps
      have h401_re : (ptsToU32 (ab 0 + 401#64) .full (word32OfBytesLE l0 0) ∗ ptsTo (ab 0 + 405#64) .full l1) =
          (ptsTo (ab 0 + 401#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0)) := by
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
      ir_sep_rw [h401_re]
      ir_steps
      rw [leBytes32_word32_exact hl0, show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, trunc8_zext32]
      ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      ir_alloca_reclaim (ab 0 + 456#64), 824, [648, 8, 1, 167]
      have hpack_lik :
          (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 1283#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0) ∗
            ptsToU64 (ab 0 + 1287#64) .full (word64OfBytesLE l2 0) ∗
            ptsToU64 (ab 0 + 1295#64) .full (word64OfBytesLE l3 0) ∗
            ptsToU64 (ab 0 + 1303#64) .full (word64OfBytesLE l4 0) ∗
            ptsToU8 (ab 0 + 1311#64) .full l5) ⊢
          IdentityKeyAt (ab 0 + 1280#64) .full localIk := by
        dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64, ptsToU8]
        rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
            leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
        refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1280) (len := 32) (by omega)) ?_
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
            (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗
              ptsTo (ab 0 + 1283#64) .full ((lb.drop 3).take 4) ∗
              ptsTo (ab 0 + 1287#64) .full l2 ∗ ptsTo (ab 0 + 1295#64) .full l3 ∗
              ptsTo (ab 0 + 1303#64) .full l4 ∗ ptsTo (ab 0 + 1311#64) .full [l5]) =
            ptsTo (ab 0 + 1280#64) .full lb := by
          conv_rhs => rw [← hcat]
          simp only [← sepConj_assoc]
          rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
              ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4])]
        rw [hjoin_all]; exact Entails.rfl
      ir_call (b15_hc_remote_ik m F K pops (ab 0 + 400#64) statePtr .full sd)
      · rw [show (if sd.remoteIdentityPublic.isEmpty then Except.ok none
              else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remoteIk) by
            simp [hrem_ne, hrik_ok, Except.map]]
        dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
        ir_exists pad22; ir_pure_left ⟨_, h22⟩; ir_pure_left _
        ir_steps; ir_branch_bv hne
        · ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          let rb := remoteIk.publicKey.bytes.toList
          have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
          let r0 := rb.take 4; let r1 := (rb.drop 4).take 2
          let r2 := (rb.drop 6).take 8; let r3 := (rb.drop 14).take 8
          let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8; let r6 := rb.getD 31 0#8
          have hr0 : r0.length = 4 := by simp [r0, hrb32]
          have hr1 : r1.length = 2 := by simp [r1, hrb32]
          have hr2 : r2.length = 8 := by simp [r2, hrb32]
          have hr3 : r3.length = 8 := by simp [r3, hrb32]
          have hr5 : r5.length = 8 := by simp [r5, hrb32]
          have hsp32 : ptsTo (ab 0 + 402#64) .full rb =
              (ptsToU32 (ab 0 + 402#64) .full (word32OfBytesLE r0 0) ∗
                ptsToU16 (ab 0 + 406#64) .full (word16OfBytesLE r1 0) ∗
                ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE r2 0) ∗
                ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE r3 0) ∗
                ptsToU8 (ab 0 + 424#64) .full r4 ∗
                ptsToU64 (ab 0 + 425#64) .full (word64OfBytesLE r5 0) ∗
                ptsToU8 (ab 0 + 433#64) .full r6) := by
            dsimp only [ptsToU32, ptsToU16, ptsToU64, ptsToU8]
            rw [leBytes32_word32_exact hr0, leBytes16_word16_exact hr1, leBytes64_word64_exact hr2,
                leBytes64_word64_exact hr3, leBytes64_word64_exact hr5]
            rw [ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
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
          ir_alloca_split (ab 0 + 56#64), [296, 8, 1, 39]
          ir_alloca_split (ab 0 + 456#64), [520, 4, 2, 298]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hbit
          · exfalso; revert hbit; decide
          · ir_enter
            ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
            ir_alloca_split (ab 0 + 400#64), [8, 1, 47]
            ir_alloca_split (ab 0 + 56#64), [4, 2, 1, 8, 8, 8, 1, 264]
            ir_steps
            have h400_re :
                (ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE r2 0) ∗
                  ptsToU8 (ab 0 + 408#64) .full ((word64OfBytesLE r3 0).truncate 8)) =
                (ptsToU8 (ab 0 + 400#64) .full (r2.getD 0 0#8) ∗
                  ptsToU64 (ab 0 + 401#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) := by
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
            ir_sep_rw [h400_re]
            ir_steps
            simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
            have hpack_rik :
                (ptsToU32 (ab 0 + 56#64) .full (word32OfBytesLE r0 0) ∗
                  ptsToU16 (ab 0 + 60#64) .full (word16OfBytesLE r1 0) ∗
                  ptsToU8 (ab 0 + 62#64) .full ((word64OfBytesLE r2 0).truncate 8) ∗
                  ptsToU64 (ab 0 + 63#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0) ∗
                  ptsToU64 (ab 0 + 71#64) .full (BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 r4) ++ word64OfBytesLE r3 0) >>> 8)) ∗
                  ptsToU64 (ab 0 + 79#64) .full (word64OfBytesLE r5 0) ∗
                  ptsToU8 (ab 0 + 87#64) .full r6) ⊢
                IdentityKeyAt (ab 0 + 56#64) .full remoteIk := by
              dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU16, ptsToU8, ptsToU64]
              rw [word64_trunc8 hr2, extr64_8_bytes hr3, leBytes32_word32_exact hr0, leBytes16_word16_exact hr1,
                  leBytes64_word64_exact (by simp [hr2]), leBytes64_word64_exact (by simp [hr3]),
                  leBytes64_word64_exact hr5]
              refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 32) (by omega)) ?_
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
                  (ptsTo (ab 0 + 56#64) .full r0 ∗ ptsTo (ab 0 + 60#64) .full r1 ∗
                    ptsTo (ab 0 + 62#64) .full [r2.getD 0 0#8] ∗
                    ptsTo (ab 0 + 63#64) .full (r2.drop 1 ++ [r3.getD 0 0#8]) ∗
                    ptsTo (ab 0 + 71#64) .full (r3.drop 1 ++ [r4]) ∗
                    ptsTo (ab 0 + 79#64) .full r5 ∗ ptsTo (ab 0 + 87#64) .full [r6]) =
                  ptsTo (ab 0 + 56#64) .full rb := by
                rw [← hcat]; simp only [← sepConj_assoc]
                rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
                    ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
                    ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
                    ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
                    ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
                    ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5])]
              rw [hjoin_all]; exact Entails.rfl
            ir_sep_rw [hpack_lik]
            ir_sep_rw [hpack_rik]
            ir_call (b15_hc_same_account m F K pops (ab 0 + 1280#64) receiverPtr (ab 0 + 56#64) senderPtr
                .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32) with resW
            · ir_pure_left hresW
              ir_steps
              dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
              have hlik32 : localIk.publicKey.bytes.toList.length = 32 := localIk.publicKey.bytes.toList_length
              have hrik32 : remoteIk.publicKey.bytes.toList.length = 32 := remoteIk.publicKey.bytes.toList_length
              ir_alloca_reclaim (ab 0 + 56#64), 344, [32, 264, 8, 1, 39]
              ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 8, 47]
              ir_alloca_reclaim (ab 0 + 456#64), 952, [520, 4, 2, 298, 32, 96]
              ir_alloca_reclaim (ab 0 + 56#64), 1352, [344, 56, 952]
              have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
                  isSameAccountBool localIk recipientName remoteIk senderName := by
                rw [hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
              exact IRReaches.conseq (by sep_perm) (hk5 (BitVec.zeroExtend 64 (resW.truncate 32)) hres_bool)
            · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 56) (by omega), hlik_len⟩

/-! ## 4. Stage 2: `from_session_state` + `find_receiver_chain_key` (Blocks 5, 6, 10, 11 -> 12) -/

private theorem b15_blk5_to_12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas bug15TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW msgType32 smPtr sessType32 receiverPtr sretPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8)) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck))
    (hrc_ex : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hk12 : ∀ pa1 sa1, pa - pops.callPhys ≤ pa1 → sa - pops.callSlots ≤ sa1 →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
          ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
          ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
          ptsToUninit (ab 0 + 320#64) 368 ∗
          ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
          ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ck.key).take 16) ∗
          ptsToUninit (ab 0 + 720#64) 688 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa1 sa1 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 5
      [.i64 statePtr, .i64 selfW, .i64 msgType32, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 sretPtr]
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ ptsToUninit (ab 0 + 56#64) 1352 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 56#64), [344, 264, 616, 32, 16, 80]
  ir_call (b15_hc_tr_from m F K pops (ab 0 + 400#64) statePtr sd selfS pa sa hrc_ex)
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    ir_open_inv (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 400#64) (ab 0 + 56#64)
        (ab0_off_bound hab (off := 56) (len := 264) (by omega))) as ⟨w0, tr256, hw0_ne, htr256⟩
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
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp256 (ab 0 + 408#64)]
    ir_steps; ir_branch_bv heq
    · exfalso; rw [beq_iff_eq] at heq; exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · ir_enter
      ir_alloca_split (ab 0 + 8#64), [24, 8, 4, 4]
      ir_alloca_split (ab 0 + 56#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 664#64), [8, 8, 4, 1, 3, 592]
      dsimp only [SmUnpacked]
      ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp256 (ab 0 + 64#64)).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 56#64) .full w0 ∗ ptsTo (ab 0 + 64#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 400#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 440#64), 128, [16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 568#64), 120, [16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3]
      ir_alloca_reclaim (ab 0 + 688#64), 720, [592, 16, 16, 16, 80]
      ir_alloca_reclaim (ab 0 + 440#64), 968, [128, 120, 720]
      dsimp only [TripleRatchetOwn]; ir_pure_left hb264
      ir_call (b15_hc_find_recv_ck m F K pops (ab 0 + 400#64) (ab 0 + 56#64) (smPtr + 56#64)
          .full dqSm tr.ratchet sm.senderRatchetKey)
      · have hrepack_tr : (RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
            RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey) ⊢
            TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr := by
          unfold TripleRatchetOwn; exact pure_sepConj_intro_left hb264 Entails.rfl
        ir_sep_rw [hrepack_tr]
        rw [hfind]; dsimp only [FindRecvChainKeyResultOwn, ChainKeyAt]
        ir_pure_left _; ir_pure_left _
        ir_steps; ir_branch_bv hne
        · ir_enter
          let ckb := keyToBytes32 ck.key
          have hck32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
          have hsp_ck : (ptsTo (ab 0 + 404#64) .full ckb ∗ ptsToU32 (ab 0 + 436#64) .full ck.index) =
              (ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE (ckb.take 4) 0) ∗
                ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE ((ckb.drop 4).take 8) 0) ∗
                ptsToU32 (ab 0 + 416#64) .full (word32OfBytesLE ((ckb.drop 12).take 4) 0) ∗
                ptsToU32 (ab 0 + 420#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
                ptsTo (ab 0 + 424#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) := by
            dsimp only [ptsToU32, ptsToU64]
            rw [leBytes32_word32_exact (by simp [hck32]), leBytes64_word64_exact (by simp [hck32]),
                leBytes32_word32_exact (by simp [hck32]), leBytes32_word32_exact (by simp [hck32])]
            rw [ptsTo_split2 (bs := ckb) (n := 4) (by omega) (by omega),
                ptsTo_split2 (bs := ckb.drop 4) (n := 8) (by simp [hck32]) (by simp [hck32]),
                ptsTo_split2 (bs := (ckb.drop 4).drop 8) (n := 4) (by simp [hck32]) (by simp [hck32]),
                ptsTo_split2 (bs := ((ckb.drop 4).drop 8).drop 4) (n := 4) (by simp [hck32]) (by simp [hck32]),
                ptsTo_append (addr := ab 0 + 424#64) (by simp [hck32, leBytes32]),
                show (ckb.drop 20).length = 12 by simp [hck32]]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
          ir_sep_rw [hsp_ck]
          ir_alloca_split (ab 0 + 440#64), [248, 16, 4, 8, 4, 176, 16, 496]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hne1
          · exfalso; revert hne1; decide
          · ir_enter; ir_steps
            simp only [zext64_trunc32]
            repeat rw [leBytes128_word128_exact (by simp [hck32, leBytes32])]
            have hjoin16 : (ptsToU32 (ab 0 + 704#64) .full (word32OfBytesLE (ckb.take 4) 0) ∗
                ptsToU64 (ab 0 + 708#64) .full (word64OfBytesLE ((ckb.drop 4).take 8) 0) ∗
                ptsToU32 (ab 0 + 716#64) .full (word32OfBytesLE ((ckb.drop 12).take 4) 0)) =
                ptsTo (ab 0 + 704#64) .full (ckb.take 16) := by
              dsimp only [ptsToU32, ptsToU64]
              rw [leBytes32_word32_exact (by simp [hck32]), leBytes64_word64_exact (by simp [hck32]),
                  leBytes32_word32_exact (by simp [hck32]), ← sepConj_assoc,
                  ptsTo_join_step (by simp [hck32]) (by simp [hck32]),
                  ptsTo_join_step (by simp [hck32]) (by simp [hck32])]
              have h16 : ckb.take 16 = ckb.take 4 ++ (ckb.drop 4).take 8 ++ (ckb.drop 12).take 4 := by
                rw [List.append_assoc, ← List.take_append_drop 4 (ckb.take 16), List.take_take, Nat.min_eq_left (by omega),
                    List.drop_take, ← List.take_append_drop 8 ((ckb.drop 4).take 12), List.take_take,
                    Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
              rw [h16]
            ir_sep_rw [hjoin16]
            ir_alloca_reclaim (ab 0 + 320#64), 368, [80, 4, 4, 8, 4, 4, 16, 248]
            ir_alloca_reclaim (ab 0 + 720#64), 688, [176, 16, 496]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) (hk12 pa1 sa1 hpa1 hsa1)
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 264) (by omega),
      hpa, hsa⟩

/-! ## 5. Stage 3: `fmt` + `Bug15ConsumeMk` + `spqr::recv` (Blocks 12, 13, 18, 19, 20 -> 21) -/

set_option maxHeartbeats 600000 in
private theorem b15_blk12_to_21_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas bug15TryDecryptHints.layout.allocaOffs ab)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (spqrOut : Recv) (sd1 : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hctr_lt : sm.counter < ck.index)
    (hidx : tr.ratchet.receiverChains.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) = some idx)
    (hrc : tr.ratchet.receiverChains[idx]? = some rc)
    (hmks : rc.messageKeys = mk0 :: mksTail) (hmk_ctr : mk0.counter = sm.counter)
    (hseed_lo : 1 ≤ mk0.seed.length) (hseed_hi : mk0.seed.length ≤ MAX_MALLOC_REQ)
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hpa : pops.callPhys + mallocPhysCost mk0.seed.length + pops.spqrRecvPhys ≤ pa)
    (hsa : pops.callSlots + mallocSlotsCost mk0.seed.length + pops.spqrRecvSlots ≤ sa)
    (hk21 : ∀ (mkgCap spqrCap pa3 sa3 : Nat) (mkgPtr spqrPtr : BitVec 64)
      (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8)),
      pad4.length = 4 → tail52.length = 52 →
      mk0.seed.length ≤ mkgCap → mkgCap < 2 ^ 63 → mkgPtr ≠ 0#64 →
      (mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64) →
      q0.length = 16 → q1.length = 16 → q2.length = 16 → q3.length = 16 →
      ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) →
      (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
        ptsToU32 (ab 0 + 432#64) .full mk0.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
        (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
         ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) →
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 →
      (spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64) →
      pa - (pops.callPhys + mallocPhysCost mk0.seed.length + pops.spqrRecvPhys) ≤ pa3 →
      sa - (pops.callSlots + mallocSlotsCost mk0.seed.length + pops.spqrRecvSlots) ≤ sa3 →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 21
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 mkgCap) ∗
          ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
          ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
          RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 88 ∗
          ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
          ptsToUninit (ab 0 + 756#64) 220 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
          ptsTo (ab 0 + 1104#64) .full q0 ∗ ptsTo (ab 0 + 1120#64) .full q1 ∗
          ptsTo (ab 0 + 1136#64) .full q2 ∗ ptsTo (ab 0 + 1152#64) .full q3 ∗
          ptsToUninit (ab 0 + 1168#64) 112 ∗
          ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 1328#64) 80 ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
            ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗
            m.Block mkgPtr mkgCap) ∗
          SessionStructureOwn m.Block statePtr .full sd1 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 12
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
        ptsToUninit (ab 0 + 320#64) 368 ∗
        ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 720#64) 688 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym23 : (b15Callees m F K pops).symAddr 23 = pl.atomAddr bug15FmtVtableAtomId := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  -- Block 12: assemble ChainKeyAt at ab 0 + 720, read ck.index at ab 0 + 752, call ProtocolAddress::fmt
  ir_enter
  ir_alloca_split (ab 0 + 720#64), [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  -- Split ab 0 + 740 (16 B = ckb.drop 20 ++ leBytes32 ck.index) so op 31 can load ck.index at ab 0 + 752!
  have h128_ck2 := leBytes128_word128_exact hck_d20
  rw [h128_ck2]
  have h740_sp : ptsTo (ab 0 + 740#64) .full (ckb.drop 20 ++ leBytes32 ck.index) =
      (ptsTo (ab 0 + 740#64) .full (ckb.drop 20) ∗ ptsToU32 (ab 0 + 752#64) .full ck.index) := by
    dsimp only [ptsToU32]
    rw [ptsTo_append (addr := ab 0 + 740#64) (by simp [hckb32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hckb32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [h740_sp]
  simp only [BitVec.add_assoc, _hsym23, zext64_trunc32]
  have h128_ck1 := leBytes128_word128_exact hck_t16
  rw [h128_ck1,
      show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  have hck_pack : (ptsTo (ab 0 + 720#64) .full (ckb.take 16) ∗
      ptsToU32 (ab 0 + 736#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 740#64) .full (ckb.drop 20) ∗ ptsToU32 (ab 0 + 752#64) .full ck.index) ⊢
      ChainKeyAt (ab 0 + 720#64) .full ck := by
    dsimp only [ChainKeyAt, ptsToU32]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 720) (len := 36) (by omega)) ?_
    rw [leBytes32_word32_exact hck_m4, show ab 0 + 720#64 + 32#64 = ab 0 + 752#64 by bv_omega]
    have hjoin32 : (ptsTo (ab 0 + 720#64) .full (ckb.take 16) ∗
        ptsTo (ab 0 + 736#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 740#64) .full (ckb.drop 20)) = ptsTo (ab 0 + 720#64) .full ckb := by
      rw [← sepConj_assoc,
          ptsTo_join_step (by rw [hck_t16]; bv_omega) (by omega),
          ptsTo_join_step (by simp [hck_t16, hck_m4]) (by simp [hck_t16, hck_m4, hckb32])]
      rw [List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 720#64) .full (ckb.take 16) ∗ ptsTo (ab 0 + 736#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 740#64) .full (ckb.drop 20)) ∗ ptsTo (ab 0 + 752#64) .full (leBytes32 ck.index)) ?_
    rw [hjoin32]; exact Entails.rfl
  ir_sep_rw [hck_pack]
  ir_call (b15_hc_addr_fmt m F K pops senderPtr (ab 0 + 1024#64) (ab 0 + 976#64)
      (pl.atomAddr bug15FmtVtableAtomId) dqS senderName senderDev32 pa sa) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · -- Block 13: Bug15ConsumeMk.bug15_consume_mk_hit_ok
      ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_alloca_reclaim (ab 0 + 688#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 320#64), 400, [368, 32]
      ir_alloca_split (ab 0 + 320#64), [80, 88, 232]
      ir_alloca_reclaim (ab 0 + 1000#64), 408, [24, 24, 360]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      -- Combine ab 0 + 40 (sm.counter) and ab 0 + 44 (msgType32.trunc32) into u64 for ldp w3, w4
      ir_sep_rw [ptsToU32_pair_eq (ab 0 + 40#64) sm.counter (msgType32.truncate 32)]
      ir_steps
      -- Split back into sm.counter + msgType32.trunc32 right away
      ir_sep_rw [(ptsToU32_pair_eq (ab 0 + 40#64) sm.counter (msgType32.truncate 32)).symm]
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      simp only [BitVec.add_assoc]
      ir_call (b15_hc_consume_mk m F K pops (ab 0 + 400#64) (ab 0 + 56#64) (smPtr + 0x38#64)
          (ab 0 + 720#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey ck sm.counter
          msgType fmtBytes idx rc mk0 mksTail pa1 sa1)
      · dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn,
          LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenValOwn]
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        ir_steps; ir_branch_bv hne2
        · -- Block 18 -> (Block 19 if fmtCap != 0) -> Block 20 (`spqr::recv`)
          ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
              RustVecU8Own m.Block (ab 0 + 408#64) .full mk0.seed ⊢ _)
            as ⟨mkgCap, mkgPtr, _, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
          let q0 := leBytes64 (BitVec.ofNat 64 mk0.seed.length) ++ leBytes32 mk0.counter ++ tail52.take 4
          let q1 := (tail52.drop 4).take 16
          let q2 := (tail52.drop 20).take 16
          let q3 := tail52.drop 36
          have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
          have hq1 : q1.length = 16 := by simp [q1, ht52]
          have hq2 : q2.length = 16 := by simp [q2, ht52]
          have hq3 : q3.length = 16 := by simp [q3, ht52]
          have hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
              ptsToU32 (ab 0 + 432#64) .full mk0.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
              (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
               ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) := by
            dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
            rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
                ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
                ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
            rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
                ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
          ir_sep_rw [hsp_mkg64]
          have hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) := by
            dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
          ir_sep_rw [hp4_eq]
          ir_alloca_reclaim (ab 0), 8, [8]
          ir_alloca_split (ab 0), [4, 4]
          ir_alloca_split (ab 0 + 8#64), [8, 16]
          ir_alloca_split (ab 0 + 1000#64), [104, 32, 32, 112, 32, 16, 80]
          have hrecl_ck : ChainKeyAt (ab 0 + 720#64) .full ck ⊢ |==> ptsToUninit (ab 0 + 720#64) 36 := by
            dsimp only [ChainKeyAt, ptsToU32]; refine pure_sepConj_elim_left fun _ => ?_
            rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])]
            exact reclaim_ptsTo (by simp [keyToBytes32, leBytes32])
          ir_sep_rw [hrecl_ck]
          simp only [BitVec.add_assoc]
          ir_steps
          have hck_idx_eq : word32OfBytesLE ((ckb.drop 20 ++ leBytes32 ck.index).drop 12) 0 = ck.index := by
            rw [List.drop_append_of_le_length (by simp [hckb32]), List.drop_drop,
                List.drop_eq_nil_of_le (by omega), List.nil_append]
            exact AtomSep.Pure.word32OfBytesLE_leBytes32 ck.index
          simp only [BitVec.add_assoc, zext64_trunc32, hck_idx_eq]
          rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
              leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
          -- Shared Block 20 (`spqr::recv`) continuation
          have hblk20 : IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 20
              [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
               .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 sretPtr, .i64 statePtr]
              (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
                ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗
                ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 mkgCap) ∗
                ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
                ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
                ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
                ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
                RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
                RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
                IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
                IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
                ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 88 ∗
                ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
                ptsToUninit (ab 0 + 756#64) 220 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
                ptsTo (ab 0 + 1104#64) .full q0 ∗ ptsTo (ab 0 + 1120#64) .full q1 ∗
                ptsTo (ab 0 + 1136#64) .full q2 ∗ ptsTo (ab 0 + 1152#64) .full q3 ∗
                ptsToUninit (ab 0 + 1168#64) 112 ∗
                ptsToUninit (ab 0 + 1280#64) 48 ∗ ptsToUninit (ab 0 + 1328#64) 80 ∗
                (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
                  ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗
                  m.Block mkgPtr mkgCap) ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
                CliHwStorageInv pl ∗
                m.Heap (pa1 - mallocPhysCost mk0.seed.length) (sa1 - mallocSlotsCost mk0.seed.length) ∗ Keep) := by
            ir_enter
            dsimp only [CliHwStorageInv, SmUnpacked]
            ir_call (b15_hc_spqr_recv m F K pops (ab 0 + 232#64) smPtr (ab 0 + 1280#64)
                .full dqSm tr.pqrState sm.pqRatchet
                (pa1 - mallocPhysCost mk0.seed.length) (sa1 - mallocSlotsCost mk0.seed.length))
            · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
              rw [hspqr_ok]; dsimp only [SpqrRecvResultOwn]
              ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
                  RustVecU8Own m.Block (ab 0 + 1280#64) .full spqrOut.state ⊢ _)
                as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
              simp only [BitVec.add_assoc, ↓reduceIte]
              ir_steps; ir_branch_bv hneg1
              · exfalso
                have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
                  simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
                have hne0 := ofNat64_add_one_ne_zero hspqr_63
                simp [this] at hne0
              · exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                  (hk21 mkgCap spqrCap pa3 sa3 mkgPtr spqrPtr pad4 tail52 q0 q1 q2 q3
                    hp4 ht52 hmkg_le hmkg_63 hmkg_nz (fun _ => hmkg_bnd) hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
                    hspqr_le hspqr_63 hspqr_nz (fun _ => hspqr_bnd) (by omega) (by omega))
            · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 232) (by omega),
                ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 232) (len := 24) (by omega),
                hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1280) (by omega),
                ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1280) (len := 48) (by omega),
                hpqr_len, hpqr_val, hsm_pqr, by rw [hspqr_ok]; rfl, hspqr_term, by omega, by omega⟩
          ir_branch_bv hfmtz
          · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 424#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 440#64) hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 456#64) hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 472#64) hq3]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1280#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1296#64) hq1]
            ir_alloca_reclaim (ab 0 + 400#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 976#64), 128, [8, 8, 8, 104]
            ir_alloca_reclaim (ab 0 + 1280#64), 48, [16, 16, 16]
            have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
            subst hc0
            have hnil : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil, ptsTo_nil]
            simp only [↓reduceIte, emp_sepConj]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk20
          · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 424#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 440#64) hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 456#64) hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 472#64) hq3]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1280#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1296#64) hq1]
            ir_alloca_reclaim (ab 0 + 400#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 976#64), 128, [8, 8, 8, 104]
            ir_alloca_reclaim (ab 0 + 1280#64), 48, [16, 16, 16]
            have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
            simp only [hcnz, ↓reduceIte]
            ir_enter
            ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
            ir_call (b15_hc_dealloc m F K pops fmtPtr fmtCap
              (pa1 - mallocPhysCost mk0.seed.length) (sa1 - mallocSlotsCost mk0.seed.length))
            · ir_steps
              exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk20
        · exfalso; revert hne2; decide
      · refine ⟨rfl, rfl, rfl, rfl, by bv_omega, by rw [show (BitVec.zeroExtend 64 (msgType32.truncate 32)).truncate 8 = msgType32.truncate 8 by bv_omega]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 88) (by omega),
          by omega, by omega,
          hctr_lt, hidx, hrc, hmks, hmk_ctr, hseed_lo, hseed_hi, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1024) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 976) (len := 24) (by omega),
      hvt, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

/-! ## 6. Stage 4: `generate_keys` + `verify_mac` + `aes_decrypt` + Bug15 `is_skipped` + Epilogue (Blocks 21..26, 15, 9) -/

private theorem b15_blk15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas bug15TryDecryptHints.layout.allocaOffs ab)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hret : (∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1408 ∗ Keep) ⊢ post []) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 15
      [.i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ptsToUninit (ab 0) 56 ∗
        TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
        ptsToUninit (ab 0 + 320#64) 40 ∗
        RustVecU8Own m.Block (ab 0 + 360#64) .full pt ∗
        ptsToUninit (ab 0 + 384#64) 1024 ∗
        m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 360#64) (sretPtr + 8#64) (by bv_omega))
    as [pt24, hpt24]
  let pt16 := pt24.take 16; let pt8 := pt24.drop 16
  have hpt16 : pt16.length = 16 := by simp [pt16, hpt24]
  have hpt8 : pt8.length = 8 := by simp [pt8, hpt24]
  have hpt_sp : ptsTo (ab 0 + 360#64) .full pt24 =
      (ptsTo (ab 0 + 360#64) .full pt16 ∗ ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE pt8 0)) := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24,
        ← ptsTo_join_step (q := ab 0 + 376#64) (by simp [hpt24]) (by simp [hpt24])]
  ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr
    (ab 0 + 56#64) (ab 0 + 400#64) (ab0_off_bound hab (off := 400) (len := 264) (by omega))) as [tr264, htr264]
  ir_sep_rw [hpt_sp]
  ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_alloca_split (ab 0 + 320#64), [16, 8, 16]
  ir_alloca_split (ab 0 + 384#64), [16, 264, 744]
  ir_steps
  rw [leBytes128_word128_exact hpt16, show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by bv_omega]
  ir_call (b15_hc_memcpy m F K pops .full tr264) with _mc
  · ir_pure_left _
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 400#64) .full tr264) (TripleRatchetOwn m.Block (ab 0 + 400#64) .full tr)]
    ir_steps
    ir_call (b15_hc_tr_apply m F K pops (ab 0 + 400#64) statePtr tr sd pa sa)
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_steps
      ir_call (b15_hc_clear_unack m F K pops statePtr (applyTrProto tr sd) pa1 sa1) with _cu
      ir_steps
      ir_materialize_uninit (sretPtr + 32#64), pad16, hpad16
      ir_alloca_reclaim (ab 0), 1408, [56, 264, 16, 8, 16, 16, 8, 16, 264, 744]
      have hsret_pt : (ptsTo (sretPtr + 8#64) .full pt16 ∗ ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0)) =
          ptsTo (sretPtr + 8#64) .full pt24 := by
        dsimp only [ptsToU64]; rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24]
        exact ptsTo_join_step (by rw [hpt16]; bv_omega) (by omega)
      refine IRReaches.conseq (Entails.trans ?_ hret) (by ir_enter; ir_ret)
      refine Entails.trans ?_ (sepExists_intro _ pa1)
      refine Entails.trans ?_ (sepExists_intro _ sa1)
      refine pure_sepConj_intro_left ⟨hpa1, hsa1⟩ ?_
      dsimp only [PollReadyVecResultOwn]
      have hres_pack : (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
          (ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 8#64) .full pt16 ∗ ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ⊢
          (∃ₛ tail16 : List (BitVec 8),
            ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
            ptsToU64 sretPtr .full resultOkNeg2Word ∗
            RustVecU8Own m.Block (sretPtr + 8#64) .full pt ∗ ptsTo (sretPtr + 32#64) .full tail16) := by
        refine Entails.trans ?_ (sepExists_intro _ pad16)
        refine pure_sepConj_intro_left ⟨hsret48, hpad16⟩ ?_
        refine Entails.trans (by rw [← hsret_pt]; sep_perm : _ ⊢
          ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ((ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
            ptsTo (sretPtr + 8#64) .full pt24) ∗ ptsTo (sretPtr + 32#64) .full pad16) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
          (ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 8#64) .full pt16 ∗ ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ∗
        (SessionStructureOwn m.Block statePtr .full
            { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 1408 ∗ Keep)) ?_
      exact sepConj_mono_left _ hres_pack
    · exact ⟨rfl, rfl, hpa, hsa⟩
  · exact ⟨htr264, ab0_off_bound hab (off := 400) (len := 264) (by omega),
      ab0_off_bound hab (off := 56) (len := 264) (by omega)⟩

private theorem b15_blk21_to_9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas bug15TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mk0 : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8))
    (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (hctr_lt : sm.counter < ck.index)
    (hmkg_seed_lt : mk0.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mk0.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
      ptsToU32 (ab 0 + 432#64) .full mk0.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
      (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
       ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3))
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_ok : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true)
    (haes_ok : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mk0) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mk0) salt).iv))
      sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd1 with pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1408 ∗ Keep) ⊢ post []) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 21
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
        ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
        RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 88 ∗
        ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
        ptsToUninit (ab 0 + 756#64) 220 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
        ptsTo (ab 0 + 1104#64) .full q0 ∗ ptsTo (ab 0 + 1120#64) .full q1 ∗
        ptsTo (ab 0 + 1136#64) .full q2 ∗ ptsTo (ab 0 + 1152#64) .full q3 ∗
        ptsToUninit (ab 0 + 1168#64) 112 ∗
        ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
        ptsToUninit (ab 0 + 1328#64) 80 ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
          m.Block spqrPtr spqrCap) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗
        ptsToUninit sretPtr 48 ∗ Keep) := by
  have hsm_pack : SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ smPad)
    rw [pure_eq_emp ⟨hsm120, hsmPad⟩, emp_sepConj]; exact Entails.rfl
  ir_enter
  ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1304#64) (ab 0 + 864#64)
    (ab0_off_bound hab (off := 864) (len := 24) (by omega))) as ⟨pq24, hpq24⟩
  have hpq_sp : ptsTo (ab 0 + 1304#64) .full pq24 =
      (ptsTo (ab 0 + 1304#64) .full (pq24.take 16) ∗
       ptsToU64 (ab 0 + 1320#64) .full (word64OfBytesLE (pq24.drop 16) 0)) := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact (by simp [hpq24]),
      ptsTo_split2 (bs := pq24) (n := 16) (by omega) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hpq_sp]
  ir_alloca_split (ab 0 + 400#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 756#64), [108, 16, 8, 88]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact (by simp [hpq24] : (pq24.take 16).length = 16),
      leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
      leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
  have hpq_pack : (ptsTo (ab 0 + 864#64) .full (pq24.take 16) ∗
      ptsToU64 (ab 0 + 880#64) .full (word64OfBytesLE (pq24.drop 16) 0)) =
      ptsTo (ab 0 + 864#64) .full pq24 := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact (by simp [hpq24]),
      ptsTo_join_step (by simp [hpq24]) (by simp [hpq24]), List.take_append_drop]
  ir_sep_rw [hpq_pack]
  ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 864#64) .full pq24) (OptVecU8Own m.Block (ab 0 + 864#64) .full spqrOut.key)]
  have hmkg_pack : (ptsToU32 (ab 0 + 400#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 mkgCap) ∗
      ptsToU64 (ab 0 + 416#64) .full mkgPtr ∗
      ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
      ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗ m.Block mkgPtr mkgCap)) ⊢
      MessageKeyGenValOwn m.Block (ab 0 + 400#64) .full (.seed mk0) := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
       ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) ∗ _) ?_
    rw [← hsp_mkg64, ← hp4_eq]; dsimp only [MessageKeyGenValOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 400) (len := 88) (by omega), hp4, ht52⟩, emp_sepConj]
    have hv : (ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 416#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗ m.Block mkgPtr mkgCap)) ⊢
        RustVecU8Own m.Block (ab 0 + 408#64) .full mk0.seed := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ mkgCap)
      refine Entails.trans ?_ (sepExists_intro _ mkgPtr)
      rw [pure_eq_emp ⟨ab0_off_bound hab (off := 408) (len := 24) (by omega), hmkg_le, hmkg_63, hmkg_nz,
          if hc : mkgCap = 0 then hc ▸ Nat.le_of_lt mkgPtr.isLt else hmkg_bnd hc⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 mkgCap) ∗
       ptsToU64 (ab 0 + 416#64) .full mkgPtr ∗
       ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
       (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
         ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗ m.Block mkgPtr mkgCap)) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hv) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  ir_sep_rw [hmkg_pack]
  ir_alloca_reclaim (ab 0 + 1280#64), 128, [8, 8, 8, 16, 8, 80]
  ir_alloca_split (ab 0 + 1280#64), [84, 44]
  ir_alloca_reclaim (ab 0 + 1104#64), 176, [16, 16, 16, 16, 112]
  ir_call (b15_hc_mkg_gen m F K pops (ab 0 + 400#64) (ab 0 + 864#64) (ab 0 + 1280#64)
      (.seed mk0) spqrOut.key salt pa3 sa3 hvm)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mk0) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_alloca_split (ab 0 + 400#64), [48, 40]
    ir_steps
    ir_sep_rw [hsm_pack]
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    have hser_some : serAddrs ≠ none := by
      have hs := LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.serializeProtocolAddresses_isSome
        senderDev32 recipientDev32 hsnd_sid hrcp_sid
      intro hn; simp [serAddrs, hn] at hs
    let Frm21 : SepProp :=
      ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗ ptsToU64 (ab 0 + 24#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
      ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
      ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
      ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 448#64) 40 ∗
      ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
      ptsToUninit (ab 0 + 756#64) 108 ∗ ptsToUninit (ab 0 + 864#64) 24 ∗
      ptsToUninit (ab 0 + 888#64) 88 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
      ptsToUninit (ab 0 + 1104#64) 176 ∗
      ptsTo (ab 0 + 1280#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (ab 0 + 1344#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (ab 0 + 1360#64) .full mks.counter ∗
      ptsToUninit (ab 0 + 1364#64) 44 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ Keep
    refine VDec.IR.wpOps_call0 (R := Frm21)
      (b15_hc_verify_mac m F K pops (ab 0 + 400#64) smPtr senderPtr receiverPtr
        (ab 0 + 288#64) (ab 0 + 256#64) (ab 0 + 1312#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 hvm
        (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩))
      (by
        dsimp only [abiCallSpecSret, signalMessageVerifyMacSpec, VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64]
        refine Entails.trans (by dsimp only [Frm21]; sep_perm)
          (sepConj_mono_left Frm21 (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ab0_align8 hab (by decide) (by omega),
              ab0_off_bound hab (off := 400) (len := 48) (by omega),
              ab0_off_bound hab (off := 1312) (len := 32) (by omega),
              hsm_ser_lo, hsm_ser_hi, hsm_addrs,
              ⟨fun h0 => absurd h0 hsender_nz, fun hn => absurd hn hser_some⟩,
              by omega, by omega⟩ Entails.rfl))) ?_
    · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, signalMessageVerifyMacSpec,
          VDec.IR.envGetList, VDec.IR.envGet, Frm21]
      rw [AtomSep.sepExists_sepConj_left]; ir_exists pa5
      rw [AtomSep.sepExists_sepConj_left]; ir_exists sa5
      ir_pure_left ⟨hpa5, hsa5⟩
      rw [hmac_ok]; simp only [↓reduceIte, ResultNeg2AnyErrOwn]
      ir_exists macPad; ir_pure_left ⟨_, _, hmacPad⟩
      ir_steps; ir_branch_bv hne_mac
      · exfalso
        have : (resultOkNeg2Word + 2#64 : BitVec 64) = 0#64 := by decide
        exact absurd this (by simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hne_mac)
      · -- Block 22 -> Block 23 (`aes_256_cbc_decrypt`)
        ir_enter; ir_branch_bv hbit0
        · exfalso; revert hbit0; decide
        · ir_enter
          ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smP7, hsm120', hsmP7⟩
          ir_open_inv (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)
            as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
          ir_alloca_split (ab 0 + 976#64), [24, 104]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          let Frm23 : SepProp :=
            ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
            ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗ ptsToU64 (ab 0 + 24#64) .full spqrPtr ∗
            ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
            ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
            ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
            RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
            RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 320#64) 80 ∗
            ptsToU64 (ab 0 + 400#64) .full resultOkNeg2Word ∗
            ptsToU8 (ab 0 + 408#64) .full 1#8 ∗
            ptsTo (ab 0 + 409#64) .full macPad ∗
            ptsToUninit (ab 0 + 448#64) 40 ∗ ptsToUninit (ab 0 + 488#64) 232 ∗
            ptsToUninit (ab 0 + 720#64) 36 ∗ ptsToUninit (ab 0 + 756#64) 108 ∗
            ptsToUninit (ab 0 + 864#64) 24 ∗ ptsToUninit (ab 0 + 888#64) 88 ∗
            ptsToUninit (ab 0 + 1000#64) 104 ∗ ptsToUninit (ab 0 + 1104#64) 176 ∗
            ptsTo (ab 0 + 1312#64) .full (keyToBytes32 mks.macKey) ∗
            ptsToU32 (ab 0 + 1360#64) .full mks.counter ∗ ptsToUninit (ab 0 + 1364#64) 44 ∗
            (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
              ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
              m.Block spqrPtr spqrCap) ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
            ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
            ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
            ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
              ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
              ptsTo ctPtr dqSm sm.ciphertext) -∗ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
            RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
            ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) dqSm smP7 ∗
            SpqrOnceStorageInv pl ∗ Keep
          refine VDec.IR.wpOps_call0 (R := Frm23)
            (b15_hc_aes_dec m F K pops (ab 0 + 976#64) ctPtr (ab 0 + 1280#64)
              (ab 0 + 1344#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
              (blockToBytesLE mks.iv) pa5 sa5)
            (by
              dsimp only [abiCallSpecSret, aes256CbcDecryptSpec, VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64]
              refine Entails.trans (by dsimp only [Frm23]; simp only [show BitVec.ofNat 64 (8 + 1) = 9#64 from rfl]; sep_perm)
                (sepConj_mono_left Frm23 (pure_sepConj_intro_left
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    by simp [keyToBytes32], by simp [blockToBytesLE],
                    hct63, hsm_ct, hct_lt, by omega, by omega⟩ Entails.rfl))) ?_
          · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, aes256CbcDecryptSpec,
                VDec.IR.envGetList, VDec.IR.envGet, Frm23]
            rw [AtomSep.sepExists_sepConj_left]; ir_exists pa6
            rw [AtomSep.sepExists_sepConj_left]; ir_exists sa6
            ir_pure_left ⟨hpa6, hsa6⟩
            have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
                ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                ptsTo ctPtr dqSm sm.ciphertext ∗
                ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                  ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                  ptsTo ctPtr dqSm sm.ciphertext) -∗ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
                RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
                PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
                OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
                ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
                ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) dqSm smP7) ⊢
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
              dsimp only [SignalMessageOwn]
              refine Entails.trans ?_ (sepExists_intro _ smP7)
              rw [pure_eq_emp ⟨hsm120', hsmP7⟩, emp_sepConj]
              refine Entails.trans (by sep_perm : _ ⊢
                (((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                   ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                   ptsTo ctPtr dqSm sm.ciphertext) -∗ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
                 (ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                  ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                  ptsTo ctPtr dqSm sm.ciphertext)) ∗ _) ?_
              exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (by sep_perm)
            ir_sep_rw [hsm_repack]
            ir_sep_rw [reclaim_messageKeys_84 ab mks]
            ir_alloca_reclaim (ab 0 + 400#64), 576, [8, 1, 39, 40, 232, 36, 108, 24, 88]
            ir_alloca_reclaim (ab 0 + 1000#64), 408, [104, 176, 84, 44]
            dsimp only [AesCbcDecResultOwn]; rw [haes_ok]; dsimp only
            rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
            ir_steps; ir_branch_bv hneg1
            · exfalso
              have : BitVec.ofNat 64 sm.ciphertext.length + 1#64 = 0#64 := by
                simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
              have hne0 := ofNat64_add_one_ne_zero hct63
              simp [this] at hne0
            · -- Block 24 (`is_skipped`: ck.index > sm.counter => LS is FALSE => Block 25!)
              ir_enter
              ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
              ir_sep_rw [ptsToU64_pair_eq (ab 0 + 976#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              ir_alloca_split (ab 0 + 400#64), [368, 16, 8, 184]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              have h128_out := leBytes128_word128_exact
                (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16)
              rw [h128_out]
              ir_branch_bv hls
              · exact absurd (decide_eq_true_eq.mp hls) (BitVec.not_le.mpr hctr_lt)
              · -- Block 25 -> (Block 26 if spqrCap != 0) -> Block 15 (`memcpy` + `apply` + `clear`) -> Block 9 (`ret`)
                ir_enter
                ir_alloca_split (ab 0 + 320#64), [40, 16, 8, 16]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_steps
                rw [h128_out, ← ptsToU64_pair_eq (ab 0 + 360#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
                -- Repack TripleRatchetOwn at ab 0 + 56 (unchanged!) and pt RustVecU8Own at ab 0 + 360
                have htr_pack : (RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
                    RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
                    IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
                    IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
                    TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr := by
                  unfold TripleRatchetOwn
                  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 264) (by omega)) ?_
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
                have hpt_pack : (ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 sm.ciphertext.length) ∗
                    ptsToU64 (ab 0 + 368#64) .full outPtr ∗
                    ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 pt.length) ∗
                    m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
                    ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length)) ⊢
                    RustVecU8Own m.Block (ab 0 + 360#64) .full pt := by
                  dsimp only [RustVecU8Own]
                  refine Entails.trans ?_ (sepExists_intro _ sm.ciphertext.length)
                  refine Entails.trans ?_ (sepExists_intro _ outPtr)
                  rw [pure_eq_emp ⟨ab0_off_bound hab (off := 360) (len := 24) (by omega),
                    by omega, hct63, hout_nz, hout_bnd⟩, emp_sepConj]
                  have hct_nz : sm.ciphertext.length ≠ 0 := by omega
                  simp only [hct_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                have hgo15 : IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 15
                    [.i64 sretPtr, .i64 statePtr]
                    (ptsToUninit sretPtr 48 ∗
                      SessionStructureOwn m.Block statePtr .full sd1 ∗
                      ptsToUninit (ab 0) 56 ∗
                      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
                      ptsToUninit (ab 0 + 320#64) 40 ∗
                      RustVecU8Own m.Block (ab 0 + 360#64) .full pt ∗
                      ptsToUninit (ab 0 + 384#64) 1024 ∗
                      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                      AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
                      m.Heap pa6 sa6 ∗ Keep) :=
                  IRReaches.conseq (by sep_perm)
                    (b15_blk15_ok m F K pops ab post _ sretPtr statePtr tr sd1 pt pa6 sa6 hab hsret48
                      (by omega) (by omega)
                      (sepExists_elim fun pa7 => sepExists_elim fun sa7 => pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ =>
                        Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                          (hret_ok pa7 sa7 (by omega) (by omega))))
                ir_branch_bv hspz
                · ir_sep_rw [htr_pack]; ir_sep_rw [hpt_pack]
                  ir_alloca_reclaim (ab 0 + 384#64), 1024, [16, 368, 16, 8, 184, 16, 8, 408]
                  have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
                  simp only [hc0, ↓reduceIte]
                  ir_alloca_reclaim (ab 0), 56, [4, 4, 8, 8, 8, 8, 4, 4, 8]
                  exact IRReaches.conseq (by sep_perm) hgo15
                · ir_sep_rw [htr_pack]; ir_sep_rw [hpt_pack]
                  ir_alloca_reclaim (ab 0 + 384#64), 1024, [16, 368, 16, 8, 184, 16, 8, 408]
                  have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
                  simp only [hcnz, ↓reduceIte]
                  ir_enter
                  ir_sep_rw [reclaim_vec_backing hspqr_le (hspqr_bnd hcnz)]
                  ir_steps
                  ir_call (b15_hc_dealloc m F K pops spqrPtr spqrCap pa6 sa6)
                  · ir_steps
                    ir_alloca_reclaim (ab 0), 56, [4, 4, 8, 8, 8, 8, 4, 4, 8]
                    exact IRReaches.conseq (by sep_perm) hgo15
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 400) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 864) (len := 24) (by omega),
      ab0_off_bound hab (off := 1280) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

/-! ## 7. Headline `AbiCallOk` Theorem (`bug15_try_decrypt_hit_ok`) -/

private theorem b15_eval_hit_eq (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (tape : List (BitVec 8))
    {localIk remoteIk : IdentityKey} {tr : TripleRatchet (List (BitVec 8))}
    {ck : ChainKey} {mk0 : MessageKeyGenerator} {spqrOut : Recv}
    {salt : CryptoGames.HKDF.Salt} {pt : List (BitVec 8)}
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (htr : pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck))
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mk0, tr.ratchet))
    (hspqr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hspqr_st : spqrOut.state = tr.pqrState)
    (hmac : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true)
    (haes : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mk0) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mk0) salt).iv))
      sm.ciphertext = some pt) :
    evalTryDecryptWithStateGen F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape =
      .ok (pt, { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey) := by
  have hself : evalIsSelfSend sd recipientName senderName =
      isSameAccountBool localIk recipientName remoteIk senderName := by
    unfold evalIsSelfSend; rw [hlik, hrem_ne]; simp [hrik]
  unfold evalTryDecryptWithStateGen
  rw [hself]; dsimp only; rw [htr]; dsimp only; rw [hfind]; dsimp only
  simp only [hcmk, hspqr, hsalt, hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes, hspqr_st,
    ite_self]

private theorem b15_td_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug15TryDecryptHitPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8)) :
    VDec.IR.IRFnOkAllocaBoundsMod16 bug15TryDecryptHints.layout.allocaOffs
      bug15TryDecryptIR (b15Callees m F K pops)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [b15_allocas_eq]
  cases hpk : VDec.Lift.packArgsAux {} 0 7 args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb =>
    rcases packArgsAux_eq_some_7 args rb hpk with ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rx0, rx1, rx2, rx3, rx4, rx5, rx6⟩
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]
    dsimp only [Option.elim, tryDecryptWithStateSpec]
    ir_pure_left ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _, hsm_nz, hsm_al,
        hsm_addrs, hbd, hpred_in, hpa_tot, hsa_tot⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3; rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
    rcases hpred hpred_in with ⟨localIk, remoteIk, tr, ck, idx, rc, mk0, mksTail, spqrOut, salt, pt,
      hlik_ok, hrem_ne, hrik_ok, htr_ok, hfind_ok, hctr_lt, hidx, hrc_at, hmks, hmk_ctr,
      hseed_lo, hseed_hi, hcmk_phys, hcmk_slots, hcmk_eval, hspqr_term, hspqr_ok, hsalt, hspqr_st,
      hmac_8, haes_ok⟩
    have hmac_ok : pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true := by
      rw [serAddrs_trunc8_eq]; exact hmac_8
    have heval := b15_eval_hit_eq F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
      hlik_ok hrem_ne hrik_ok htr_ok hfind_ok hcmk_eval hspqr_ok hsalt hspqr_st hmac_ok haes_ok
    have hpan : (evalTryDecryptWithStateGen F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [heval]; rfl
    rw [hpan]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    rcases htr_all _ tr htr_ok with ⟨hrc_map, _, _, _, hpqr_len, hpqr_val, _, hseed_lt, _, _, hvm, _, _, _, _⟩
    have hmk0_lt : mk0.seed.length < 2 ^ 61 :=
      hseed_lt rc (List.mem_of_getElem? hrc_at) mk0 (by rw [hmks]; exact List.mem_cons_self)
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [show (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = v5.truncate 8 by bv_omega]; exact h5
    refine IRReaches.change_tailPost_of_noTailCall
      (tailPost1 := fun retVals =>
        VDec.Lift.abiCallPost
          (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
            smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
            senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
          [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr, .i64 v5, .i64 sessType] 0 retVals ∗
        ptsToUninit (ab 0) 1408)
      (by decide) ?_
    refine IRReaches.conseq (by sep_perm)
      (b15_blk0_to_5_ok m F K pops ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr v5 sessType
        dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
        hlik_len hrik_len hlik_ok hrem_ne hrik_ok fun selfW hself => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk5_to_12_ok m F K pops ab _ _ hab statePtr selfW (BitVec.zeroExtend 64 (v5.truncate 32))
        smPtr (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr sretPtr senderPtr
        dqSm sd (isSameAccountBool localIk recipientName remoteIk senderName) tr ck sm smAddrs smPad
        physAvail slotsAvail hself htr_ok hfind_ok (fun _ => hrc_map)
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun pa1 sa1 hpa1 hsa1 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk12_to_21_ok m F K pops ab _ _ hab hvt
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm tr ck idx rc mk0 mksTail spqrOut (pops.trSessionAfter sd) sm smAddrs smPad
        msgType senderName senderDev32 recipientName recipientDev32 pa1 sa1
        hmt_zext hsm_nz hsm_al hsm120 hsnd_sid hsm_pqr hpqr_len hpqr_val hctr_lt hidx hrc_at hmks hmk_ctr
        hseed_lo hseed_hi hspqr_term hspqr_ok
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun mkgCap spqrCap pa3 sa3 mkgPtr spqrPtr pad4 tail52 q0 q1 q2 q3
          hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa3 hsa3 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk21_to_9_ok m F K pops ab _ (CoinsState pl dqTape nextPtr tape) hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr
        dqS dqR dqSm tr ck (pops.trSessionAfter sd) sm smAddrs smPad
        senderName senderDev32 recipientName recipientDev32
        mk0 mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut spqrCap salt pt pa3 sa3
        hsret48 hsend_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
        hvm hctr_lt hmk0_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
        hspqr_le hspqr_63 hspqr_nz hspqr_bnd hsalt hmac_ok haes_ok
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun pa' sa' hpa' hsa' => ?_)
    dsimp only [abiCallPost, tryDecryptWithStateSpec]
    rw [heval]; dsimp only
    rw [applyTrProto_trSessionAfter_eq tr sd hafter]
    refine Entails.trans (by sep_perm : _ ⊢
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ ptsToUninit (ab 0) 1408) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ nextPtr)
    refine Entails.trans ?_ (sepExists_intro _ tape)
    rw [pure_eq_emp ⟨by dsimp [tryDecryptPhysCost] at hpa_tot ⊢; omega,
      by dsimp [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩, emp_sepConj]
    exact Entails.rfl

/-- End-to-end AAPCS64 contract for Bug15's mutated `try_decrypt_with_state<Coins>` on the
skipped-key-hit path (`Bug15TryDecryptHitPre`). -/
theorem bug15_try_decrypt_hit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_td : ctx ⊢ CodeAtomLoaded bug15TryDecryptAtom pl)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_mkcl : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_cmk : pl.symAddr
      "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" =
      pl.atomAddr bug15ConsumeMkAtom.id)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug15TryDecryptAtom.id off = none)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_mkcl : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hfind_idx : ∀ bufPtr theirEkPtr dqEk rcs theirEk,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug15TryDecryptHitPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8))
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr bug15TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
        tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug15TryDecryptAtom bug15TryDecryptMachCFG bug15TryDecryptHints
    bug15TryDecryptIR (b15Callees m F K pops)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail)
    7 0 (b15Mcs m pops)
    hcode_td bug15TryDecrypt_decompiled bug15TryDecrypt_all64
    rfl rfl rfl (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, b15Mcs, bug15TryDecryptHints]; omega)
    {}
    (b15_callees_ok m F K pops abortPre hrtPl hsym_mc hsym_cmk hcode_cmk hcode_mkcl hcode_mc
      hno_ven_td hno_ven_cmk hno_ven_mkcl hfind_idx hrt hm pext hfmt_ok hmlkem)
    (b15_td_ir_ok m F K pops abortPre hvt sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail (pext.tr_session_after_eq sd) hpred)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [b15Mcs]; omega))

end BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
