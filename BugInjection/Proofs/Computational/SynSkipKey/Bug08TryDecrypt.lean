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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.Cli.MainBridge5
import BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp

/-!
# `Bug08` `try_decrypt_with_state<Coins>` No-Eviction DH-Ratchet Proof (`SynSkipKey.Bug08TryDecrypt`)

Verifies `Synthetic/Bug08`'s mutated `try_decrypt_with_state<Coins>` atom (where
`RatchetState::dh_ratchet_step` omits `MAX_RECEIVER_CHAINS` eviction) on the DH-ratchet
path (`find_receiver_chain_key = Ok(None)`) via the pruned 28-block `Bug08TryDecryptDecomp`
(`decide +kernel`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches StackBelow regsOwn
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
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator
  aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
  rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte vecNoneNicheWord resultOkNeg2Word ResultNeg2AnyErrOwn
  RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt OptSenderChainAt
  ProtoChainKeyData OptProtoChainKeyOwn ProtoMessageKeyData ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx CoinsState coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses BoxSliceRegsOwn LocalIkResultOwn RemoteIkResultOwn
  FindRecvChainKeyResultOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn
  ConsumeMessageKeyResultOwn CreateChainResultOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
  privateKeyDerivePubBytesSpec publicKeySerializeSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto mkgGenerateKeysSpec
  ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec chainKeyToPbSpec
  rootKeyCreateChainSpec rawVecGrowOneSpec x25519Drop32CallSpec
  trFromSessionStateSpec trApplyToSessionStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (hs_x25519Pubkey_len)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open LibsignalBinary.Proofs.Cli.MainBridge5 (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.RatchetDefs (evalDhRatchetStep)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalIsSelfSend evalTryDecryptWithStateGen applyTrProto_trSessionAfter_eq
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp (
  bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR
  bug08TryDecrypt_decompiled bug08TryDecrypt_all64
  bug08TryDecrypt_ir_0 bug08TryDecrypt_ir_1 bug08TryDecrypt_ir_3 bug08TryDecrypt_ir_4
  bug08TryDecrypt_ir_5 bug08TryDecrypt_ir_6 bug08TryDecrypt_ir_9 bug08TryDecrypt_ir_10
  bug08TryDecrypt_ir_12 bug08TryDecrypt_ir_13 bug08TryDecrypt_ir_15 bug08TryDecrypt_ir_16
  bug08TryDecrypt_ir_17 bug08TryDecrypt_ir_20 bug08TryDecrypt_ir_21 bug08TryDecrypt_ir_22
  bug08TryDecrypt_ir_23 bug08TryDecrypt_ir_24 bug08TryDecrypt_ir_25 bug08TryDecrypt_ir_26
  bug08TryDecrypt_ir_27 bug08TryDecrypt_ir_28 bug08TryDecrypt_ir_30 bug08TryDecrypt_ir_31
  bug08TryDecrypt_ir_35 bug08TryDecrypt_ir_39 bug08TryDecrypt_ir_40 bug08TryDecrypt_ir_41
  bug08TryDecrypt_ir_44 bug08TryDecrypt_ir_45 bug08TryDecrypt_ir_46 bug08TryDecrypt_ir_47
  bug08TryDecrypt_ir_48
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPost calleeEnvOfList
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

abbrev bug08TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug08FmtVtableAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId

/-! ## 1. Pure No-Eviction DH-Ratchet Predicate & Callee Environment -/

/-- Pure no-eviction DH ratchet step modeling Bug08's omitted `MAX_RECEIVER_CHAINS` eviction loop. -/
@[expose] def bug08EvalDhRatchetStep (pops : CliProtocolModelOps) (rs : RatchetState)
    (theirEk : PublicKey) (tape : List (BitVec 8)) : Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1, recvCk) =>
      if h32 : (tape.take 32).length = 32 then
        let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
        match pops.createChainEval rk1 theirEk newPriv with
        | .error _ => none
        | .ok (rk2, sendCk) =>
          let prevCtr : BitVec 32 :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let newRc : ReceiverChain := ⟨theirEk, some recvCk, []⟩
          some ({ rs with
            rootKey := bytesToKey32 rk2
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := rs.receiverChains ++ [newRc]
            previousCounter := prevCtr }, recvCk)
      else none

/-- Witness-scoped DH-ratchet hit precondition for Bug08's `try_decrypt_with_state<Coins>`:
`find_receiver_chain_key = Ok(None)`, `senderChain = some oldSc`, both `create_chain` calls
succeed, no receiver chain is evicted, and clean `consume_message_key`, `spqr::recv`,
`verify_mac_with_addresses`, and `aes_256_cbc_decrypt` succeed. -/
@[expose] def Bug08TryDecryptDhPre (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 rk2 : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (rs1 rs2 : RatchetState) (mkg : MessageKeyGenerator)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    32 ≤ tape.length ∧
    (∀ (h32 : (tape.take 32).length = 32),
      pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk)) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk) ∧
    ChainsOk rs1 ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs1 = (.ok mkg, rs2) ∧
    mkg.seed.length < 2 ^ 61 ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
        recipientName (recipientDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true ∧
    aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt

private theorem serAddrs_trunc8_eq (sNm rNm : List (BitVec 8)) (sDv rDv : BitVec 32) :
    serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv =
    serializeProtocolAddresses uuidTryParse sNm ((sDv.truncate 8).zeroExtend 32)
      rNm ((rDv.truncate 8).zeroExtend 32) := by
  unfold serializeProtocolAddresses
  rw [show ((sDv.truncate 8).zeroExtend 32).truncate 8 = sDv.truncate 8 by bv_omega,
      show ((rDv.truncate 8).zeroExtend 32).truncate 8 = rDv.truncate 8 by bv_omega]

private def b08AllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

@[simp] private theorem b08AllocSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req align pa sa sn : Nat) :
    (b08AllocSpec heap block req align pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] private theorem b08AllocSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req align pa sa sn : Nat) :
    (b08AllocSpec heap block req align pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem b08_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (b08AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [b08AllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hrtPl hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

private theorem b08_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (req pa sa : Nat) (hrtPl : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hrtPl hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private def b08Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  48 + 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private def b08Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl bug08TryDecryptMachCFG.symSigs [
    -- [0] __rust_alloc (2, 1)
    fun s => ∃ req align pa sa, s = abiCallSpec 2 1 (b08AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed),
    -- [1] __rust_dealloc (3, 0)
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- [2] __rust_no_alloc_shim_is_unstable_v2 (0, 0)
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- [3] spqr::recv (2, 0, sret)
    fun s => ∃ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
      s = abiCallSpecSret 2 0 (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack),
    -- [4] IdentityKey::is_same_account (4, 1)
    fun s => ∃ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
      s = abiCallSpec 4 1 (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB),
    -- [5] PrivateKey::derive_public_key_bytes (1, 0, sret)
    fun s => ∃ sretPtr skPtr dq skBs,
      s = abiCallSpecSret 1 0 (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack),
    -- [6] ChainKey::to_pb (1, 0, sret)
    fun s => ∃ sretPtr ckPtr dq ck pa sa,
      s = abiCallSpecSret 1 0 (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed),
    -- [7] RatchetState::consume_message_key (7, 0, sret)
    fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
      pops.allowConsumeMk ∧
      s = abiCallSpecSret 7 0 (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        pops.consumeMkPhys pops.consumeMkSlots pops.callStack pops.consumeMkEval pops.consumeMkDom),
    -- [8] RatchetState::find_receiver_chain_key (2, 0, sret)
    fun s => ∃ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      s = abiCallSpecSret 2 0 (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack),
    -- [9] SessionState::local_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [10] SessionState::remote_identity_key (1, 0, sret)
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [11] SessionState::clear_unacknowledged_pre_key_message (1, 1)
    fun s => ∃ selfPtr sd pa sa,
      s = abiCallSpec 1 1 (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed),
    -- [12] RootKey::create_chain (3, 0, sret)
    fun s => ∃ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
      s = abiCallSpecSret 3 0 (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval
        sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [13] PublicKey::serialize (1, 2)
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    -- [14] RawVec<Chain>::grow_one (1, 0)
    fun s => ∃ hdrPtr oldBuf cap used pa sa, cap ≤ 1000 ∧
      s = abiCallSpec 1 0 (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [15] TripleRatchet::from_session_state (2, 0, sret)
    fun s => ∃ sretPtr stPtr sd selfS pa sa,
      ((∃ tr, pops.trExtract sd selfS = .ok tr) →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
      s = abiCallSpecSret 2 0 (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack),
    -- [16] TripleRatchet::apply_to_session_state (2, 0)
    fun s => ∃ trPtr stPtr tr sd pa sa,
      s = abiCallSpec 2 0 (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [17] SignalMessage::verify_mac_with_addresses (7, 0, sret)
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
    -- [18] MessageKeyGenerator::generate_keys (2, 0, sret)
    fun s => ∃ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      pops.allowSignalMsgVerifyMac ∧
      s = abiCallSpecSret 2 0 (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack),
    -- [19] aes_256_cbc_decrypt (6, 0, sret)
    fun s => ∃ sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa,
      s = abiCallSpecSret 6 0 (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
        dqCt dqK dqI ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack),
    -- [20] StaticSecret::drop (1, 0)
    fun s => ∃ ptr bs, s = abiCallSpec 1 0 (x25519Drop32CallSpec pops.callStack ptr bs),
    -- [21] ProtocolAddress::fmt (2, 1)
    fun s => ∃ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      s = abiCallSpec 2 1 (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack),
    -- [22] memcpy (3, 1)
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- [23] signal_session_coins_fill (2, 0)
    fun s => ∃ dqTape dstPtr nextPtr len tape,
      s = abiCallSpec 2 0 (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape),
    -- [24..46] dead data/rodata/fn-ptr entries (23 entries)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem b08_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hcode_coins : ctx ⊢ CoinsCodeCtx pl)
    (hrtPl : RuntimePlacement pl)
    (hcoinsPl : CoinsPlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug08TryDecryptAtom.id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit bug08TryDecryptAtom pl ctx (b08Mcs m pops)
      bug08TryDecryptMachCFG.symSigs (b08Callees m F K pops abortPre)
      bug08TryDecryptMachCFG.sretSyms := by
  have hnv : ∀ (r : AtomSep.ObjLink.RelocSite),
      r ∈ bug08TryDecryptAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      ∀ tgt, r.target = tgt → pl.veneerAt bug08TryDecryptAtom.id r.offset = none :=
    fun r _ _ _ _ => hno_ven_td r.offset
  refine callee_abi_env [
    -- [0] __rust_alloc
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨req, align, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [b08AllocSpec, b08Mcs]; omega, b08_alloc_ok m req align pa sa hrtPl hrt hm⟩),
    -- [1] __rust_dealloc
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨ptr, req, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, b08Mcs]; omega,
        b08_dealloc_no_refund_ok m ptr req pa sa hrtPl hrt hm⟩),
    -- [2] __rust_no_alloc_shim_is_unstable_v2
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ hs =>
      ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec, b08Mcs]; omega, rust_no_alloc_shim_in_runtime_ctx hrtPl hrt⟩),
    -- [3] spqr::recv (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [spqrRecvSpec, b08Mcs]; omega,
          pext.spqr_recv_ok hmlkem stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa⟩),
    -- [4] IdentityKey::is_same_account
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, hs⟩ =>
        ⟨_, hs, {}, by dsimp [identityKeyIsSameAccountSpec, b08Mcs]; omega,
          pext.identity_key_same_account_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB⟩),
    -- [5] PrivateKey::derive_public_key_bytes (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨sretPtr, skPtr, dq, skBs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [privateKeyDerivePubBytesSpec, b08Mcs]; omega,
        pext.private_key_derive_pub_ok sretPtr skPtr dq skBs⟩),
    -- [6] ChainKey::to_pb (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨sretPtr, ckPtr, dq, ck, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [chainKeyToPbSpec, b08Mcs]; omega,
        pext.chain_key_to_pb_ok sretPtr ckPtr dq ck pa sa⟩),
    -- [7] RatchetState::consume_message_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, pa, sa, hcmk, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetConsumeMessageKeySpec, b08Mcs]; omega,
          pext.ratchet_consume_mk_ok hcmk sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa⟩),
    -- [8] RatchetState::find_receiver_chain_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetFindRecvChainKeySpec, b08Mcs]; omega,
          pext.ratchet_find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek⟩),
    -- [9] SessionState::local_identity_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateLocalIkSpec, b08Mcs]; omega,
          pext.session_state_local_ik_ok sretPtr selfPtr dq sd⟩),
    -- [10] SessionState::remote_identity_key (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateRemoteIkSpec, b08Mcs]; omega,
          pext.session_state_remote_ik_ok sretPtr selfPtr dq sd⟩),
    -- [11] SessionState::clear_unacknowledged_pre_key_message
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨selfPtr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [clearUnackPreKeyMsgSpec, b08Mcs]; omega,
          pext.session_state_clear_unack_ok selfPtr sd pa sa⟩),
    -- [12] RootKey::create_chain (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, rkPtr, tRkPtr, oPrivPtr, dqRk, dqT, dqP, rk, tRk, oPriv, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [rootKeyCreateChainSpec, b08Mcs]; omega,
          pext.root_key_create_chain_ok sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa⟩),
    -- [13] PublicKey::serialize
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ =>
      ⟨_, hs, {}, by dsimp [publicKeySerializeSpec, b08Mcs]; omega,
        pext.public_key_serialize_ok pkPtr dq pk pa sa⟩),
    -- [14] RawVec<Chain>::grow_one
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨hdrPtr, oldBuf, cap, used, pa, sa, hcap, hs⟩ =>
        ⟨_, hs, {}, by dsimp [rawVecGrowOneSpec, b08Mcs]; omega,
          pext.grow_one_chain_ok hdrPtr oldBuf cap used pa sa hcap⟩),
    -- [15] TripleRatchet::from_session_state (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trFromSessionStateSpec, b08Mcs]; omega,
          pext.tr_from_session_ok sretPtr stPtr sd selfS pa sa hrc⟩),
    -- [16] TripleRatchet::apply_to_session_state
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨trPtr, stPtr, tr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trApplyToSessionStateSpec, b08Mcs]; omega,
          pext.tr_apply_to_session_ok trPtr stPtr tr sd pa sa⟩),
    -- [17] SignalMessage::verify_mac_with_addresses (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM,
              sm, smA, addrOwn, serA, sik, rik, mk, pa, sa, hvm, ha, hs⟩ =>
        ⟨_, hs, {}, by dsimp [signalMessageVerifyMacSpec, b08Mcs]; omega,
          pext.signal_msg_verify_mac_ok hvm sretPtr smPtr sAddr rAddr sIk rIk mPtr
            dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa ha⟩),
    -- [18] MessageKeyGenerator::generate_keys (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, hs⟩ =>
        ⟨_, hs, {}, by dsimp [mkgGenerateKeysSpec, b08Mcs]; omega,
          pext.mkg_generate_keys_ok hvm selfPtr pqOptPtr sretPtr v pqKey salt pa sa⟩),
    -- [19] aes_256_cbc_decrypt (sret)
    calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp [aes256CbcDecryptSpec, b08Mcs]
            simp only [Nat.max_def]; split <;> split <;> split <;> omega,
          pext.aes256_cbc_decrypt_ok sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa⟩),
    -- [20] StaticSecret::drop
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨ptr, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [x25519Drop32CallSpec, b08Mcs]; omega, pext.x25519_static_drop_ok ptr bs⟩),
    -- [21] ProtocolAddress::fmt
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl)
      (fun _ ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [protocolAddressFmtSpec, b08Mcs]; omega,
          hfmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa⟩),
    -- [22] memcpy
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨dq, srcBs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec, b08Mcs]; omega,
        AbiCallOk.mono_ctx hcode_mc (memcpy_uninit_sym_ok dq srcBs hsym_mc)⟩),
    -- [23] signal_session_coins_fill
    calleeEntryOk_abi rfl (fun r hr hk _ => hnv r hr hk _ rfl) (fun _ ⟨dqTape, dstPtr, nextPtr, len, tape, hs⟩ =>
      ⟨_, hs, {}, by dsimp [coinsFillUninitSpec, b08Mcs]; omega,
        AbiCallOk.mono_ctx hcode_coins
          (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape hcoinsPl Entails.rfl)⟩),
    -- [24..46] dead data/rodata/fn-ptr entries (23 entries)
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data
  ]

/-! ## 2. Alloca Bounds, `hasCall` Shorthands, & Pure Layout/DH-Ratchet Helpers -/

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1332 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (hab.toBoundsOk 0 1332 rfl).2 (by decide)

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1332) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hb := ab0_bound hab
  have ho : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, ofNat64_toNat ho, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (h4 : off % 8 = 4) (hle : off ≤ 1332) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hb := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 12 := by simpa [bug08TryDecryptHints] using hab.2 0 28 rfl
  have ho : off < 2 ^ 64 := by omega
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, ofNat64_toNat ho, Nat.mod_eq_of_lt hlt]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hpos : 1 ≤ off) (hle : off ≤ 1332) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have hb := ab0_bound hab
  intro heq
  have h0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
  omega

private theorem b08_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab bug08TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1332 := by
  simp [bug08TryDecryptIR, allocasUninit, sepConj_emp]

private theorem packArgsAux_eq_some_7 (args : List VDec.IR.Val) (rb : MachineRegs)
    (h : VDec.Lift.packArgsAux {} 0 7 args = some rb) :
    ∃ v0 v1 v2 v3 v4 v5 v6,
      args = [.i64 v0, .i64 v1, .i64 v2, .i64 v3, .i64 v4, .i64 v5, .i64 v6] ∧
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

private theorem b08_hc_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (req align pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 0
      (abiCallSpec 2 1 (b08AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed)) :=
  ⟨req, align, pa, sa, rfl⟩

private theorem b08_hc_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ptr : BitVec 64) (req pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 1
      (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  ⟨ptr, req, pa, sa, rfl⟩

private theorem b08_hc_no_alloc_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) :
    (b08Callees m F K pops abortPre).hasCall 2 (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

private theorem b08_hc_spqr_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 3 (abiCallSpecSret 2 0
      (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)) :=
  ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, rfl⟩

private theorem b08_hc_same_account {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ikAPtr aAPtr ikBPtr aBPtr : BitVec 64) (dqIa dqAa dqIb dqAb : Dfrac)
    (ikA : IdentityKey) (nmA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nmB : List (BitVec 8)) (devB : BitVec 32) :
    (b08Callees m F K pops abortPre).hasCall 4 (abiCallSpec 4 1
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB)) :=
  ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, rfl⟩

private theorem b08_hc_derive_pub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr skPtr : BitVec 64) (dq : Dfrac) (skBs : List (BitVec 8)) :
    (b08Callees m F K pops abortPre).hasCall 5 (abiCallSpecSret 1 0
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)) :=
  ⟨sretPtr, skPtr, dq, skBs, rfl⟩

private theorem b08_hc_ck_to_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 6 (abiCallSpecSret 1 0
      (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)) :=
  ⟨sretPtr, ckPtr, dq, ck, pa, sa, rfl⟩

private theorem b08_hc_consume_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (mt : MessageType) (addr : List (BitVec 8)) (pa sa : Nat)
    (hcmk : pops.allowConsumeMk) :
    (b08Callees m F K pops abortPre).hasCall 7 (abiCallSpecSret 7 0
      (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        pops.consumeMkPhys pops.consumeMkSlots pops.callStack pops.consumeMkEval pops.consumeMkDom)) :=
  ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, pa, sa, hcmk, rfl⟩

private theorem b08_hc_find_ck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (ek : PublicKey) :
    (b08Callees m F K pops abortPre).hasCall 8 (abiCallSpecSret 2 0
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)) :=
  ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, rfl⟩

private theorem b08_hc_local_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (b08Callees m F K pops abortPre).hasCall 9 (abiCallSpecSret 1 0
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem b08_hc_remote_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (b08Callees m F K pops abortPre).hasCall 10 (abiCallSpecSret 1 0
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem b08_hc_clear_unack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 11 (abiCallSpec 1 1
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  ⟨selfPtr, sd, pa, sa, rfl⟩

private theorem b08_hc_create_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac)
    (rk : List (BitVec 8)) (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 12 (abiCallSpecSret 3 0
      (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval
        sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨sretPtr, rkPtr, tRkPtr, oPrivPtr, dqRk, dqT, dqP, rk, tRk, oPriv, pa, sa, rfl⟩

private theorem b08_hc_pk_ser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 13 (abiCallSpec 1 2
      (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  ⟨pkPtr, dq, pk, pa, sa, rfl⟩

private theorem b08_hc_grow_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8))
    (pa sa : Nat) (hcap : cap ≤ 1000) :
    (b08Callees m F K pops abortPre).hasCall 14 (abiCallSpec 1 0
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨hdrPtr, oldBuf, cap, used, pa, sa, hcap, rfl⟩

private theorem b08_hc_tr_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (selfS : Bool)
    (pa sa : Nat)
    (hrc : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
    (b08Callees m F K pops abortPre).hasCall 15 (abiCallSpecSret 2 0
      (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, rfl⟩

private theorem b08_hc_tr_apply {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 16 (abiCallSpec 2 0
      (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨trPtr, stPtr, tr, sd, pa, sa, rfl⟩

private theorem b08_hc_verify_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp)
    (serA : Option (List (BitVec 8))) (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac)
    (ha : (serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :
    (b08Callees m F K pops abortPre).hasCall 17 (abiCallSpecSret 7 0
      (signalMessageVerifyMacSpec F m.Heap m.Block
        sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval)) :=
  ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM,
    sm, smA, addrOwn, serA, sik, rik, mk, pa, sa, hvm, ha, rfl⟩

private theorem b08_hc_mkg_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (pqKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt)
    (pa sa : Nat) (hvm : pops.allowSignalMsgVerifyMac) :
    (b08Callees m F K pops abortPre).hasCall 18 (abiCallSpecSret 2 0
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack)) :=
  ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, rfl⟩

private theorem b08_hc_aes_dec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 19 (abiCallSpecSret 6 0
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv
        MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack)) :=
  ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, rfl⟩

private theorem b08_hc_x25519_drop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (b08Callees m F K pops abortPre).hasCall 20
      (abiCallSpec 1 0 (x25519Drop32CallSpec pops.callStack ptr bs)) :=
  ⟨ptr, bs, rfl⟩

private theorem b08_hc_addr_fmt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    (b08Callees m F K pops abortPre).hasCall 21 (abiCallSpec 2 1
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, rfl⟩

private theorem b08_hc_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (b08Callees m F K pops abortPre).hasCall 22 (abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) :=
  ⟨dq, srcBs, rfl⟩

private theorem b08_hc_coins_fill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat)
    (tape : List (BitVec 8)) :
    (b08Callees m F K pops abortPre).hasCall 23
      (abiCallSpec 2 0 (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) :=
  ⟨dqTape, dstPtr, nextPtr, len, tape, rfl⟩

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

private theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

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

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsToU8 (p + 31#64) .full (bs.getD 31 0#8)) := by
  dsimp only [ptsToU8]
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

private theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bfm32_0_5_clamp (b : BitVec 8) :
    ((Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 32).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

private theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    (ptsToU8 p .full (raw.getD 0 0#8 &&& 0xf8#8) ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30) ∗
      ptsToU8 (p + 31#64) .full ((raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8)) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  dsimp only [ptsToU8]
  rw [← sepConj_assoc,
      ptsTo_join_step (by simp) (by simp [h32]),
      ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take,
        List.getElem_drop, show 1 + (i - 1) = i by omega, List.Vector.set, List.Vector.toList,
        List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

private theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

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
    (ptsTo (ab 0 + 740#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (ab 0 + 772#64) .full (keyToBytes32 mks.macKey) ∗
      ptsTo (ab 0 + 804#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (ab 0 + 820#64) .full mks.counter) ⊢ |==> ptsToUninit (ab 0 + 740#64) 84 := by
  dsimp only [ptsToU32]
  have hc : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hm : (keyToBytes32 mks.macKey).length = 32 := by simp [keyToBytes32]
  have hi : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_join_step (by rw [hc]; bv_omega) (by simp [hc, hm]),
      ptsTo_join_step (by simp [hc, hm]) (by simp [hc, hm, hi]),
      ptsTo_join_step (by simp [hc, hm, hi]) (by simp [hc, hm, hi, leBytes32])]
  exact reclaim_ptsTo (by simp [hc, hm, hi, leBytes32])

private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => heq dst ▸ hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only
  refine pure_sepConj_elim_left fun _ => Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp hd, emp_sepConj]; exact hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp) (h : IndepReloc P n) :
    IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left H (h src)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
  have hp0 : ∀ (φ : Prop) (A B' : SepProp), ((⌜φ⌝ ∗ A ∗ B') ∗ H) = (⌜φ⌝ ∗ A ∗ (B' ∗ H)) := by intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr dst hd)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only
  refine sepExists_elim fun x => Entails.trans (h x src) (sepExists_mono fun bs => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => Entails.trans (hr dst hd) (sepExists_intro (fun y => F y dst) x)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left _ (h1 src)) (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ ptsTo src .full bs1 ∗ S1) ∗ (⌜φ2⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2 ∗ S2)) =
      (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2) ∗ (S1 ∗ S2)) := by intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    intro p; have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  have hpost_d : ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
      (ptsTo dst .full (bs1 ++ bs2) ∗ (B1 ∗ B2) ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)) := by
    intro dst hd
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    have hp2 : ((ptsTo dst .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) .full bs2) ∗ (B1 ∗ B2)) =
        ((ptsTo dst .full bs1 ∗ B1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ B2)) := by sep_perm
    rw [hp2]; exact Entails.trans (sepConj_mono_left _ (hr1 dst (by omega))) (sepConj_mono_right _ (hr2 _ hdst2))
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src, pure_eq_emp ⟨by simp [hl1, hl2], hpost_d⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp) (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let H := if cap = 0 then emp else (ptsTo bp .full bs ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length)) src; dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hle, hc63, hne, hbnd⟩, emp_sepConj]; exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp else (ProtoMessageKeySliceOwn block bp .full mks ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗ block bp (104 * cap) else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length)) src; dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hlen⟩, emp_sepConj]; exact hr dst hd⟩, emp_sepConj]; exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index)) (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]
    refine Entails.trans h32 (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hpad⟩, emp_sepConj, heq dst]; exact hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

private theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

private theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

/-! ## 3. Stage 1: Identity Keys & `is_same_account` (Blocks 0, 1, 3, 4 → 5) -/

set_option maxHeartbeats 400000 in
private theorem b08_blk0_to_5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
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
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 5
        [.i64 statePtr, .i64 selfW, .i64 smPtr,
         .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
         .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32)), .i64 sretPtr]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1304 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1332 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [20, 8, 344, 56, 904]
  ir_steps
  ir_call (b08_hc_local_ik m F K pops abortPre (ab 0 + 372#64) statePtr .full sd)
  · rw [hlik_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · -- Block 1: copy localIk -> ab 0 + 740..772, call remote_ik
      ir_enter
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
      have hsp_l : ptsTo (ab 0 + 373#64) .full lb =
          (ptsToU32 (ab 0 + 373#64) .full (word32OfBytesLE l0 0) ∗
            ptsTo (ab 0 + 377#64) .full l1 ∗
            ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE l2 0) ∗
            ptsToU64 (ab 0 + 388#64) .full (word64OfBytesLE l3 0) ∗
            ptsToU64 (ab 0 + 396#64) .full (word64OfBytesLE l4 0) ∗
            ptsToU8 (ab 0 + 404#64) .full l5) := by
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
      ir_alloca_split (ab 0 + 428#64), [312, 3, 1, 3, 8, 8, 8, 1, 320, 8, 1, 231]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      have h373_re :
          (ptsToU32 (ab 0 + 373#64) .full (word32OfBytesLE l0 0) ∗ ptsTo (ab 0 + 377#64) .full l1) =
          (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0)) := by
        dsimp only [ptsToU32]
        rw [leBytes32_word32_exact hl0, leBytes32_word32_exact (by simp [hlb32])]
        rw [ptsTo_join_step (by rw [hl0]; bv_omega) (by omega),
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32])]
        congr 1
        have h7 : lb.take 7 = l0 ++ l1 := by
          dsimp only [l0, l1]
          rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by decide), List.drop_take]
        rw [← h7, ← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by decide), List.drop_take]
      ir_sep_rw [h373_re]
      ir_steps
      rw [show (ab 0 + BitVec.ofInt 64 676 + 67#64 : BitVec 64) = ab 0 + 743#64 by bv_omega,
          leBytes32_word32_exact hl0, show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
      ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      simp only [BitVec.add_assoc]
      have hpack_lik :
          (ptsTo (ab 0 + 740#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 743#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0) ∗
            ptsToU64 (ab 0 + 747#64) .full (word64OfBytesLE l2 0) ∗
            ptsToU64 (ab 0 + 755#64) .full (word64OfBytesLE l3 0) ∗
            ptsToU64 (ab 0 + 763#64) .full (word64OfBytesLE l4 0) ∗
            ptsToU8 (ab 0 + 771#64) .full l5) ⊢
          IdentityKeyAt (ab 0 + 740#64) .full localIk := by
        dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64, ptsToU8]
        rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
            leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
        refine pure_sepConj_intro_left (ab0_off_bound hab (off := 740) (len := 32) (by omega)) ?_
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
            (ptsTo (ab 0 + 740#64) .full (lb.take 3) ∗
              ptsTo (ab 0 + 743#64) .full ((lb.drop 3).take 4) ∗
              ptsTo (ab 0 + 747#64) .full l2 ∗ ptsTo (ab 0 + 755#64) .full l3 ∗
              ptsTo (ab 0 + 763#64) .full l4 ∗ ptsTo (ab 0 + 771#64) .full [l5]) =
            ptsTo (ab 0 + 740#64) .full lb := by
          conv_rhs => rw [← hcat]
          simp only [← sepConj_assoc]
          rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
              ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4])]
        rw [hjoin_all]; exact Entails.rfl
      ir_call (b08_hc_remote_ik m F K pops abortPre (ab 0 + 372#64) statePtr .full sd)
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
          ir_alloca_split (ab 0 + 428#64), [264, 4, 2, 42]
          ir_alloca_split (ab 0 + 772#64), [160, 8, 1, 151]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hbit
          · exfalso; revert hbit; decide
          · ir_enter
            ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
            ir_alloca_split (ab 0 + 372#64), [8, 1, 47]
            ir_alloca_split (ab 0 + 28#64), [4, 2, 1, 8, 8, 8, 1, 312]
            ir_steps
            have h372_re :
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
            ir_sep_rw [h372_re]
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
            ir_sep_rw [hpack_lik]
            ir_sep_rw [hpack_rik]
            ir_call (b08_hc_same_account m F K pops abortPre (ab 0 + 740#64) receiverPtr (ab 0 + 28#64) senderPtr
                .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32) with resW
            · ir_pure_left hresW
              ir_steps
              dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
              have hlik32 : localIk.publicKey.bytes.toList.length = 32 := localIk.publicKey.bytes.toList_length
              have hrik32 : remoteIk.publicKey.bytes.toList.length = 32 := remoteIk.publicKey.bytes.toList_length
              ir_alloca_reclaim (ab 0 + 28#64), 344, [32, 312]
              ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 8, 47]
              ir_alloca_reclaim (ab 0 + 428#64), 312, [264, 4, 2, 42]
              ir_alloca_reclaim (ab 0 + 740#64), 592, [32, 160, 8, 1, 151, 8, 1, 231]
              ir_alloca_reclaim (ab 0 + 28#64), 1304, [344, 56, 312, 592]
              have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
                  isSameAccountBool localIk recipientName remoteIk senderName := by
                rw [hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
              exact IRReaches.conseq (by sep_perm) (hk5 (BitVec.zeroExtend 64 (resW.truncate 32)) hres_bool)
            · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩

/-! ## 4. Stage 2: `from_session_state` + `find_receiver_chain_key = Ok(None)` + `create_chain` #1 (Blocks 5, 6, 10, 16, 17 → 30) -/

set_option maxHeartbeats 600000 in
private theorem b08_blk5_to_30_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW smPtr sessType32 receiverPtr msgType32 sretPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hrc_map : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hk30 : ∀ pa2 sa2, pa - 2 * pops.callPhys ≤ pa2 → sa - 2 * pops.callSlots ≤ sa2 →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 30
        [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
          ptsToUninit (ab 0 + 200#64) 4 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 448 ∗
          CreateChainResultOwn m.Block (ab 0 + 740#64) .full (.ok (rk1, recvCk)) ∗
          ptsToUninit (ab 0 + 812#64) 520 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          m.Heap pa2 sa2 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 5
      [.i64 statePtr, .i64 selfW, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32, .i64 sretPtr]
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 1304 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 28#64), [344, 264, 104, 48, 544]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_call (b08_hc_tr_from m F K pops abortPre (ab 0 + 372#64) statePtr sd selfS pa sa hrc_map)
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
    ir_alloca_split (ab 0 + 740#64), [32, 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps; ir_branch_bv heq
    · exfalso
      have : w0 + 1#64 = 0#64 := by
        simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using heq
      exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · -- Block 6: move TripleRatchet to ab 0 + 28, call find_receiver_chain_key
      ir_enter
      ir_alloca_split (ab 0), [4, 8, 4, 4]
      ir_alloca_split (ab 0 + 28#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 636#64), [8, 8, 4, 1, 3, 80]
      dsimp only [SmUnpacked]
      ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp256 (ab 0 + 36#64)).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 372#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 412#64), 128, [16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 540#64), 120, [16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3]
      ir_alloca_reclaim (ab 0 + 660#64), 672, [80, 16, 16, 16, 544]
      ir_alloca_reclaim (ab 0 + 412#64), 920, [128, 120, 672]
      dsimp only [TripleRatchetOwn]; ir_pure_left hb264
      ir_call (b08_hc_find_ck m F K pops abortPre (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64)
          .full dqSm tr.ratchet sm.senderRatchetKey)
      · rw [hfind]; dsimp only [FindRecvChainKeyResultOwn]
        ir_exists tail36; ir_pure_left ⟨_, ht36⟩
        ir_steps; ir_branch_bv hne2
        · -- Block 10: store receiverPtr at ab 0 + 4, scratch-read tail36, jump to Block 16
          ir_enter
          have hsp36 : ptsTo (ab 0 + 376#64) .full tail36 =
              (ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE (tail36.take 4) 0) ∗
                ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE ((tail36.drop 4).take 8) 0) ∗
                ptsToU32 (ab 0 + 388#64) .full (word32OfBytesLE ((tail36.drop 12).take 4) 0) ∗
                ptsToU32 (ab 0 + 392#64) .full (word32OfBytesLE ((tail36.drop 16).take 4) 0) ∗
                ptsTo (ab 0 + 396#64) .full (tail36.drop 20)) := by
            dsimp only [ptsToU32, ptsToU64]
            rw [leBytes32_word32_exact (by simp [ht36]), leBytes64_word64_exact (by simp [ht36]),
                leBytes32_word32_exact (by simp [ht36]), leBytes32_word32_exact (by simp [ht36])]
            rw [ptsTo_split2 (bs := tail36) (n := 4) (by omega) (by omega),
                ptsTo_split2 (bs := tail36.drop 4) (n := 8) (by simp [ht36]) (by simp [ht36]),
                ptsTo_split2 (bs := (tail36.drop 4).drop 8) (n := 4) (by simp [ht36]) (by simp [ht36]),
                ptsTo_split2 (bs := ((tail36.drop 4).drop 8).drop 4) (n := 4) (by simp [ht36]) (by simp [ht36])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_rw [hsp36]
          ir_alloca_split (ab 0 + 412#64), [600, 16, 304]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hne1
          · -- Block 16 -> Block 17: unpack RatchetStateOwn, call create_chain #1
            ir_enter
            have ht36_d20 : (tail36.drop 20).length = 16 := by simp [ht36]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 396#64) ht36_d20]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1012#64)
              (show (leBytes128 (word128OfBytesLE (tail36.drop 20) 0)).length = 16 from rfl)]
            ir_alloca_reclaim (ab 0 + 292#64), 1040, [80, 4, 4, 8, 4, 4, 16, 600, 16, 304]
            dsimp only [RatchetStateOwn]
            ir_exists pad4; ir_pure_left ⟨_, hpad4⟩
            rw [hsc]
            simp only [BitVec.add_assoc]
            have hosc_open : OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ⊢
                ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
                ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                ptsTo (ab 0 + 88#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
                ptsTo (ab 0 + 104#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
                ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index := by
              dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
              refine pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_
              refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ =>
                Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl))
                  (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)))) ?_
              refine Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
              have hpr32 := oldSc.ratchetKey.privateKey.bytes.toList_length
              rw [ptsTo_split2 (p := (ab 0 + 52#64 + 4#64) + 32#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList)
                    (n := 16) (by omega) (by omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
            ir_sep_rw [hosc_open]
            ir_steps; ir_branch_bv htag1
            · exfalso; revert htag1; decide
            · -- Block 17: copy oldSc.priv -> 1028, rk -> 1060, zero 156..188, call create_chain #1 at 740
              ir_enter
              let rkb := keyToBytes32 tr.ratchet.rootKey
              let prb := oldSc.ratchetKey.privateKey.bytes.toList
              have hrkb32 : rkb.length = 32 := by simp [rkb, keyToBytes32]
              have hprb32 : prb.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
              have hpr_t16 : (oldSc.ratchetKey.privateKey.bytes.toList.take 16).length = 16 := by simp [hprb32, prb]
              have hpr_d16 : (oldSc.ratchetKey.privateKey.bytes.toList.drop 16).length = 16 := by simp [hprb32, prb]
              have hrk_t16 : (rkb.take 16).length = 16 := by simp [hrkb32]
              have hrk_d16 : (rkb.drop 16).length = 16 := by simp [hrkb32]
              have hrk_sp : ptsTo (ab 0 + 156#64) .full rkb =
                  (ptsTo (ab 0 + 156#64) .full (rkb.take 16) ∗ ptsTo (ab 0 + 172#64) .full (rkb.drop 16)) := by
                rw [ptsTo_split2 (p := ab 0 + 156#64) (bs := rkb) (n := 16) (by omega) (by omega)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_sep_rw [hrk_sp]
              ir_alloca_split (ab 0 + 292#64), [448, 72, 216, 16, 16, 16, 16, 240]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              rw [leBytes128_word128_exact hpr_t16, leBytes128_word128_exact hpr_d16,
                  leBytes128_word128_exact hrk_t16, leBytes128_word128_exact hrk_d16]
              have hpriv_1028 : (ptsTo (ab 0 + 1028#64) .full (prb.take 16) ∗
                  ptsTo (ab 0 + 1044#64) .full (prb.drop 16)) ⊢
                  PrivateKeyAt (ab 0 + 1028#64) .full oldSc.ratchetKey.privateKey := by
                dsimp only [PrivateKeyAt]
                refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1028) (len := 32) (by omega)) ?_
                rw [ptsTo_join_step (by simp [hprb32]) (by simp [hprb32]), List.take_append_drop]; exact Entails.rfl
              have hrk_1060 : (ptsTo (ab 0 + 1060#64) .full (rkb.take 16) ∗
                  ptsTo (ab 0 + 1076#64) .full (rkb.drop 16)) =
                  ptsTo (ab 0 + 1060#64) .full rkb := by
                rw [ptsTo_join_step (by simp [hrkb32]) (by simp [hrkb32]), List.take_append_drop]
              have hzero_156 : (ptsTo (ab 0 + 156#64) .full (leBytes128 0#128) ∗
                  ptsTo (ab 0 + 172#64) .full (leBytes128 0#128)) =
                  ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) := by
                rw [ptsTo_join_step (by rw [show (leBytes128 0#128).length = 16 from rfl]; bv_omega) (by decide)]; rfl
              have hosc_repack : (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
                  ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                  ptsTo (ab 0 + 88#64) .full (prb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (prb.drop 16) ∗
                  ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                  ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index) ⊢
                  OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) := by
                dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
                refine pure_sepConj_intro_left (ab0_off_bound hab (off := 52) (len := 104) (by omega)) ?_
                refine sepConj_mono_right _ ?_
                have hkp : (ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                    ptsTo (ab 0 + 88#64) .full (prb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (prb.drop 16)) ⊢
                    ⌜(ab 0 + 52#64 + 4#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
                    (⌜(ab 0 + 52#64 + 4#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
                      ptsTo (ab 0 + 52#64 + 4#64) .full oldSc.ratchetKey.publicKey.bytes.toList) ∗
                    (⌜((ab 0 + 52#64 + 4#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
                      ptsTo ((ab 0 + 52#64 + 4#64) + 32#64) .full prb) := by
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 64) (by omega)) ?_
                  refine sepConj_mono_left _ (pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 32) (by omega)) Entails.rfl)
                    |>.trans (sepConj_mono_right _ (pure_sepConj_intro_left (ab0_off_bound hab (off := 88) (len := 32) (by omega)) ?_))
                  rw [ptsTo_join_step (by simp [hprb32]) (by simp [hprb32]), List.take_append_drop]; exact Entails.rfl
                have hck : (ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                    ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index) ⊢
                    ⌜(ab 0 + 52#64 + 68#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
                    ptsTo (ab 0 + 52#64 + 68#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                    ptsToU32 ((ab 0 + 52#64 + 68#64) + 32#64) .full oldSc.chainKey.index := by
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  exact pure_sepConj_intro_left (ab0_off_bound hab (off := 120) (len := 36) (by omega)) Entails.rfl
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                    ptsTo (ab 0 + 88#64) .full (prb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (prb.drop 16)) ∗
                  (ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                    ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index)) ?_
                exact Entails.trans (sepConj_mono_left _ hkp) (sepConj_mono_right _ hck)
              ir_sep_rw [hpriv_1028]; ir_sep_rw [hrk_1060]; ir_sep_rw [hzero_156]; ir_sep_rw [hosc_repack]
              ir_sep_rw [reclaim_ptsTo (p := ab 0 + 200#64) hpad4]
              ir_call (b08_hc_create_chain m F K pops abortPre (ab 0 + 740#64) (ab 0 + 1060#64)
                  (smPtr + 0x38#64) (ab 0 + 1028#64) .full dqSm .full rkb sm.senderRatchetKey
                  oldSc.ratchetKey.privateKey pa1 sa1)
              · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                rw [hcc1]
                dsimp only [PrivateKeyAt]; ir_pure_left _
                ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1028#64) hprb32]
                ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1060#64) hrkb32]
                ir_alloca_reclaim (ab 0 + 812#64), 520, [216, 32, 32, 240]
                dsimp only [CreateChainResultOwn]; ir_pure_left ⟨h740, hrk1⟩
                ir_steps; ir_branch_bv hbit0
                · simp only [BitVec.add_assoc]
                  have hcc_repack : (ptsToU32 (ab 0 + 740#64) .full 0#32 ∗
                      ptsTo (ab 0 + 744#64) .full rk1 ∗ ChainKeyAt (ab 0 + 776#64) .full recvCk) ⊢
                      CreateChainResultOwn m.Block (ab 0 + 740#64) .full (.ok (rk1, recvCk)) := by
                    dsimp only [CreateChainResultOwn]
                    refine pure_sepConj_intro_left ⟨h740, hrk1⟩ ?_
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
                  ir_sep_rw [hcc_repack]
                  exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                    (hk30 pa2 sa2 (by omega) (by omega))
                · exfalso; revert hbit0; decide
              · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (by omega) (by omega), hrkb32,
                  ab0_off_bound hab (off := 1060) (len := 32) (by omega),
                  by have h8 := ab0_align8 hab (off := 740) (by decide) (by omega); omega,
                  ab0_off_bound hab (off := 740) (len := 72) (by omega), by omega, by omega⟩
          · exfalso; revert hne1; decide
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 264) (by omega),
      by omega, by omega⟩

/-! ## 5. Stage 3: Bug08 No-Eviction DH Ratchet Step (Blocks 30..48 → 12) -/

private theorem b08_blk48_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (msgType32 : BitVec 32) (smCtr : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32)
    (hk12 :
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := newRcs
          previousCounter := prevCtr }
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 640 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 48
      [.i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 104 ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 800 ∗
        ptsTo (ab 0 + 1092#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 1124#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1156#64) 48 ∗
        ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 1252#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1268#64) 64 ∗ Keep) := by
  ir_enter
  let npb := newPub.bytes.toList
  let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key
  let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  ir_sep_rw [ptsTo_split2 (p := ab 0 + 1092#64) (bs := npb) (n := 16) (by omega) (by omega)]
  ir_sep_rw [ptsTo_split2 (p := ab 0 + 1124#64) (bs := nsb) (n := 16) (by omega) (by omega)]
  ir_alloca_split (ab 0 + 52#64), [4, 16, 16, 16, 16, 16, 4, 16]
  ir_alloca_split (ab 0 + 292#64), [80, 16, 16, 16, 16, 16, 208, 16, 16, 400]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [zext64_trunc32]
  ir_alloca_reclaim (ab 0 + 292#64), 368, [80, 16, 16, 16, 16, 16, 208]
  have h128_1 := leBytes128_word128_exact (by simp [hnp32] : (npb.take 16).length = 16)
  have h128_2 := leBytes128_word128_exact (by simp [hnp32] : (npb.drop 16).length = 16)
  have h128_3 := leBytes128_word128_exact (by simp [hns32] : (nsb.take 16).length = 16)
  have h128_4 := leBytes128_word128_exact (by simp [hns32] : (nsb.drop 16).length = 16)
  have h128_5 := leBytes128_word128_exact (by simp [hsck32, leBytes32] : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16)
  have h128_6 := leBytes128_word128_exact (by simp [hsck32] : (sckb.take 16).length = 16)
  have h128_7 := leBytes128_word128_exact (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
  have h128_8 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
  rw [h128_1, h128_2, h128_3, h128_4, h128_5, h128_6, h128_7, h128_8]
  have hnp_t16 : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d16 : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t16 : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d16 : (nsb.drop 16).length = 16 := by simp [hns32]
  have hrck_d20 : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  have hrck_t16 : (rckb.take 16).length = 16 := by simp [hrck32]
  have hsck_d20 : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  have hsck_t16 : (sckb.take 16).length = 16 := by simp [hsck32]
  ir_sep_rw [reclaim_ptsTo (p := ab 0) (n := 4) (by rfl : (leBytes32 msgType32).length = 4)]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1092#64) hnp_t16]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1108#64) hnp_d16]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1124#64) hns_t16]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1140#64) hns_d16]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1204#64) hrck_d20]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1220#64) hrck_t16]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1236#64) hsck_d20]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1252#64) hsck_t16]
  ir_alloca_reclaim (ab 0 + 692#64), 640, [400, 16, 16, 16, 16, 48, 16, 16, 16, 16, 64]
  ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
  have hpack_tr :
      (VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
        ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16) ∗
        ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16) ∗
        ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
        ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsTo (ab 0 + 200#64) .full pad4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full
        { tr with ratchet :=
          { tr.ratchet with
            rootKey := bytesToKey32 rk2Bs
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := newRcs
            previousCounter := prevCtr } } := by
    dsimp only [TripleRatchetOwn, RatchetStateOwn]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd, keyToBytes32_bytesToKey32 hrk2]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad4))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨ab0_off_bound hab (off := 28) (len := 176) (by omega), hpad4⟩ Entails.rfl))
    have hpk : (ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ⊢
        PublicKeyAt (ab 0 + 56#64) .full newPub := by
      dsimp only [PublicKeyAt]; refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 32) (by omega)) ?_
      rw [ptsTo_join_step (by simp [hnp32]) (by simp [hnp32]), List.take_append_drop]; exact Entails.rfl
    have hsk : (ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ⊢
        PrivateKeyAt (ab 0 + 88#64) .full newPriv := by
      dsimp only [PrivateKeyAt]; refine pure_sepConj_intro_left (ab0_off_bound hab (off := 88) (len := 32) (by omega)) ?_
      rw [ptsTo_join_step (by simp [hns32]) (by simp [hns32]), List.take_append_drop]; exact Entails.rfl
    have hck : (ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
        ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) ⊢
        ChainKeyAt (ab 0 + 120#64) .full sendCk := by
      dsimp only [ChainKeyAt, ptsToU32]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 120) (len := 36) (by omega)) ?_
      rw [leBytes32_word32_exact (by simp [hsck32]),
          ptsTo_append (addr := ab 0 + 140#64) (by simp [hsck32, leBytes32]),
          show (sckb.drop 20).length = 12 by simp [hsck32],
          show (ab 0 + 140#64) + 12#64 = ab 0 + 152#64 by bv_omega,
          ← sepConj_assoc, ← sepConj_assoc,
          ptsTo_join_step (by simp [hsck32]) (by simp [hsck32]),
          ptsTo_join_step (by simp [hsck32]) (by simp [hsck32])]
      have hcat : sckb.take 16 ++ (sckb.drop 16).take 4 ++ sckb.drop 20 = sckb := by
        rw [List.append_assoc, show sckb.drop 20 = (sckb.drop 16).drop 4 by rw [List.drop_drop],
            List.take_append_drop, List.take_append_drop]
      rw [hcat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hosc : (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
        ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16) ∗
        ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16) ∗
        ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
        ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) ⊢
        OptSenderChainAt (ab 0 + 52#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) := by
      dsimp only [OptSenderChainAt, KeyPairAt]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 52) (len := 104) (by omega)) ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
        ((ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ∗
         (ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16))) ∗
        (ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
         ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
         ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index))) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ ?_) (sepConj_mono_right _ hck))
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 64) (by omega)) ?_
      exact Entails.trans (sepConj_mono_left _ hpk) (sepConj_mono_right _ hsk)
    refine Entails.trans (by sep_perm : _ ⊢
      (VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
          ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16) ∗
          ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16) ∗
          ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
          ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
          ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsTo (ab 0 + 200#64) .full pad4) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hosc))
  ir_sep_rw [hpack_tr]
  exact IRReaches.conseq (by sep_perm) hk12

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
private theorem b08_blk30_to_12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 rk2 : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length)
    (hcc2 : ∀ h32 : (tape.take 32).length = 32,
      pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk))
    (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hk12 : ∀ rs' pa' sa',
      bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) →
      pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 640 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          m.Heap pa' sa' ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 30
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
        ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 448 ∗
        CreateChainResultOwn m.Block (ab 0 + 740#64) .full (.ok (rk1, recvCk)) ∗
        ptsToUninit (ab 0 + 812#64) 520 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa sa ∗ Keep) := by
  ir_enter
  dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk1⟩; ir_pure_left _
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hsp_rk1 : ptsTo (ab 0 + 744#64) .full rk1 =
      (ptsToU32 (ab 0 + 744#64) .full (word32OfBytesLE (rk1.take 4) 0) ∗
        ptsToU64 (ab 0 + 748#64) .full (word64OfBytesLE ((rk1.drop 4).take 8) 0) ∗
        ptsTo (ab 0 + 756#64) .full ((rk1.drop 12).take 16) ∗
        ptsToU32 (ab 0 + 772#64) .full (word32OfBytesLE (rk1.drop 28) 0)) := by
    dsimp only [ptsToU32, ptsToU64]
    rw [leBytes32_word32_exact (by simp [hrk1]), leBytes64_word64_exact (by simp [hrk1]),
        leBytes32_word32_exact (by simp [hrk1])]
    rw [ptsTo_split2 (bs := rk1) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rk1.drop 4) (n := 8) (by simp [hrk1]) (by simp [hrk1]),
        ptsTo_split2 (bs := (rk1.drop 4).drop 8) (n := 16) (by simp [hrk1]) (by simp [hrk1])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hsp_rck : (ptsTo (ab 0 + 776#64) .full rckb ∗ ptsToU32 (ab 0 + 808#64) .full recvCk.index) =
      (ptsTo (ab 0 + 776#64) .full (rckb.take 16) ∗
        ptsToU32 (ab 0 + 792#64) .full (word32OfBytesLE ((rckb.drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 796#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index)) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact (by simp [hrck32])]
    rw [ptsTo_split2 (bs := rckb) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := rckb.drop 16) (n := 4) (by simp [hrck32]) (by simp [hrck32]),
        ptsTo_append (addr := ab 0 + 796#64) (by simp [hrck32, leBytes32]),
        show (rckb.drop 20).length = 12 by simp [hrck32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsp_rk1]; ir_sep_rw [hsp_rck]
  ir_alloca_split (ab 0 + 812#64), [120, 16, 4, 16, 124, 16, 48, 16, 4, 8, 16, 4, 32, 32, 32, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr128_1 := leBytes128_word128_exact (by simp [hrk1] : ((rk1.drop 12).take 16).length = 16)
  have hr128_2 := leBytes128_word128_exact (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
  have hr128_3 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
  rw [hr128_1, hr128_2, hr128_3]
  ir_alloca_reclaim (ab 0 + 740#64), 32, [4, 4, 8, 16]
  ir_steps
  ir_alloca_reclaim (ab 0 + 740#64), 32, [16, 16]
  ir_call (b08_hc_coins_fill m F K pops abortPre dqTape (ab 0 + 740#64) nextPtr 32 tape)
  · rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    rw [hdraw, hmin]
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    ir_sep_rw [ptsTo_split_1_30_1 (ab 0 + 740#64) (tape.take 32) hraw32]
    ir_steps
    simp only [BitVec.add_assoc, and32_0xf8_clamp, bfm32_0_5_clamp]
    ir_sep_rw [clampScalar_merge_1_30_1 (ab 0 + 740#64) (tape.take 32) hraw32]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 740#64) (bs := cl) (n := 16) (by omega) (by omega)]
    ir_alloca_reclaim (ab 0 + 1268#64), 32, [16, 16]
    simp only [BitVec.add_assoc]
    ir_steps
    -- Block 31: derive_public_key_bytes -> StaticSecret::drop -> create_chain #2
    ir_enter
    ir_alloca_split (ab 0 + 1108#64), [16, 32]
    ir_alloca_reclaim (ab 0 + 1092#64), 32, [16, 16]
    ir_call (b08_hc_derive_pub m F K pops abortPre (ab 0 + 1092#64) (ab 0 + 1268#64) .full cl)
    · ir_sep_rw [ptsTo_split2 (p := ab 0 + 1268#64) (bs := cl) (n := 16) (by omega) (by omega)]
      simp only [BitVec.add_assoc]
      ir_steps
      have hjoin_cl : (ptsTo (ab 0 + 1268#64) .full (cl.take 16) ∗
          ptsTo (ab 0 + 1284#64) .full (cl.drop 16)) = ptsTo (ab 0 + 1268#64) .full cl := by
        rw [ptsTo_join_step (by simp [hcl32]) (by simp [hcl32]), List.take_append_drop]
      simp only [BitVec.add_assoc]
      ir_sep_rw [hjoin_cl]
      ir_call (b08_hc_x25519_drop m F K pops abortPre (ab 0 + 1268#64) cl)
      · let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
        have h1124_priv : ptsTo (ab 0 + 1124#64) .full cl ⊢
            PrivateKeyAt (ab 0 + 1124#64) .full newPriv := by
          dsimp only [PrivateKeyAt, newPriv]
          exact pure_sepConj_intro_left (ab0_off_bound hab (off := 1124) (len := 32) (by omega)) Entails.rfl
        have h1172_rk1 : (ptsToU32 (ab 0 + 1172#64) .full (word32OfBytesLE (rk1.take 4) 0) ∗
            ptsToU64 (ab 0 + 1176#64) .full (word64OfBytesLE ((rk1.drop 4).take 8) 0) ∗
            ptsTo (ab 0 + 1184#64) .full ((rk1.drop 12).take 16) ∗
            ptsToU32 (ab 0 + 1200#64) .full (word32OfBytesLE (rk1.drop 28) 0)) =
            ptsTo (ab 0 + 1172#64) .full rk1 := by
          dsimp only [ptsToU32, ptsToU64]
          rw [leBytes32_word32_exact (by simp [hrk1]), leBytes64_word64_exact (by simp [hrk1]),
              leBytes32_word32_exact (by simp [hrk1]), ← sepConj_assoc, ← sepConj_assoc,
              ptsTo_join_step (by simp [hrk1]) (by simp [hrk1]),
              ptsTo_join_step (by simp [hrk1]) (by simp [hrk1]),
              ptsTo_join_step (by simp [hrk1]) (by simp [hrk1])]
          congr 1
          rw [List.append_assoc, List.append_assoc,
              show rk1.drop 28 = (rk1.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop,
              show rk1.drop 12 = (rk1.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop,
              List.take_append_drop]
        ir_sep_rw [h1124_priv]; ir_sep_rw [h1172_rk1]
        ir_alloca_reclaim (ab 0 + 740#64), 72, [16, 16, 4, 16, 4, 16]
        ir_steps
        have h128_r1 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
        have h128_r2 := leBytes128_word128_exact (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
        rw [h128_r1, h128_r2]
        dsimp only [SmUnpacked]
        ir_call (b08_hc_create_chain m F K pops abortPre (ab 0 + 740#64) (ab 0 + 1172#64)
            (smPtr + 0x38#64) (ab 0 + 1124#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa)
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PrivateKeyAt]; ir_pure_left _
          rw [hcc2 hraw32]
          dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk2⟩; ir_pure_left _
          ir_steps; ir_branch_bv hne
          · -- Block 35: prevCtr, store rk2, serialize senderRatchetKey
            ir_enter
            let sckb := keyToBytes32 sendCk.key
            have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
            have hunf_old : OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ⊢
                ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
                ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                ptsTo (ab 0 + 88#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
                ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index := by
              dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
              refine pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_
              refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ =>
                Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl))
                  (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)))) ?_
              refine Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
            ir_sep_rw [hunf_old]
            simp only [BitVec.add_assoc]
            have hsp_rk2 : ptsTo (ab 0 + 744#64) .full rk2 =
                (ptsToU32 (ab 0 + 744#64) .full (word32OfBytesLE (rk2.take 4) 0) ∗
                  ptsToU64 (ab 0 + 748#64) .full (word64OfBytesLE ((rk2.drop 4).take 8) 0) ∗
                  ptsTo (ab 0 + 756#64) .full ((rk2.drop 12).take 16) ∗
                  ptsToU32 (ab 0 + 772#64) .full (word32OfBytesLE (rk2.drop 28) 0)) := by
              dsimp only [ptsToU32, ptsToU64]
              rw [leBytes32_word32_exact (by simp [hrk2]), leBytes64_word64_exact (by simp [hrk2]),
                  leBytes32_word32_exact (by simp [hrk2])]
              rw [ptsTo_split2 (bs := rk2) (n := 4) (by omega) (by omega),
                  ptsTo_split2 (bs := rk2.drop 4) (n := 8) (by simp [hrk2]) (by simp [hrk2]),
                  ptsTo_split2 (bs := (rk2.drop 4).drop 8) (n := 16) (by simp [hrk2]) (by simp [hrk2])]
              simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
            have hsp_sck : (ptsTo (ab 0 + 776#64) .full sckb ∗ ptsToU32 (ab 0 + 808#64) .full sendCk.index) =
                (ptsTo (ab 0 + 776#64) .full (sckb.take 16) ∗
                  ptsToU32 (ab 0 + 792#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
                  ptsTo (ab 0 + 796#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) := by
              dsimp only [ptsToU32]; rw [leBytes32_word32_exact (by simp [hsck32])]
              rw [ptsTo_split2 (bs := sckb) (n := 16) (by omega) (by omega),
                  ptsTo_split2 (bs := sckb.drop 16) (n := 4) (by simp [hsck32]) (by simp [hsck32]),
                  ptsTo_append (addr := ab 0 + 796#64) (by simp [hsck32, leBytes32]),
                  show (sckb.drop 20).length = 12 by simp [hsck32]]
              simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
            ir_sep_rw [hsp_rk2]; ir_sep_rw [hsp_sck]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 156#64) (n := 32) (by decide : (List.replicate 32 0#8).length = 32)]
            ir_alloca_split (ab 0 + 156#64), [4, 8, 16, 4]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_steps
            simp only [BitVec.add_assoc, BitVec.reduceAdd, prevCtr_csinc_eq]
            rw [leBytes128_word128_exact (by simp [hrk2]),
                leBytes128_word128_exact (by simp [hsck32]),
                leBytes128_word128_exact (by simp [hsck32])]
            have h156_rk2 : (ptsToU32 (ab 0 + 156#64) .full (word32OfBytesLE (rk2.take 4) 0) ∗
                ptsToU64 (ab 0 + 160#64) .full (word64OfBytesLE ((rk2.drop 4).take 8) 0) ∗
                ptsTo (ab 0 + 168#64) .full ((rk2.drop 12).take 16) ∗
                ptsToU32 (ab 0 + 184#64) .full (word32OfBytesLE (rk2.drop 28) 0)) =
                ptsTo (ab 0 + 156#64) .full rk2 := by
              dsimp only [ptsToU32, ptsToU64]
              rw [leBytes32_word32_exact (by simp [hrk2]), leBytes64_word64_exact (by simp [hrk2]),
                  leBytes32_word32_exact (by simp [hrk2]), ← sepConj_assoc, ← sepConj_assoc,
                  ptsTo_join_step (by simp [hrk2]) (by simp [hrk2]),
                  ptsTo_join_step (by simp [hrk2]) (by simp [hrk2]),
                  ptsTo_join_step (by simp [hrk2]) (by simp [hrk2])]
              congr 1
              rw [List.append_assoc, List.append_assoc,
                  show rk2.drop 28 = (rk2.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop,
                  show rk2.drop 12 = (rk2.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop,
                  List.take_append_drop]
            ir_sep_rw [h156_rk2]
            ir_call (b08_hc_pk_ser m F K pops abortPre (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1)
              with serPtr serLen
            · dsimp only [BoxSliceRegsOwn]; ir_pure_left ⟨_, hserNz, hserBnd, hserLen⟩
              have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
                unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
              rw [hser33] at hserLen hserBnd
              have hserLen33 : serLen = 33#64 := hserLen
              subst hserLen33
              ir_steps; ir_branch_bv hbit
              · -- Blocks 39 -> 40 -> 41 -> 44
                ir_enter; ir_branch_bv hz33
                · exfalso; revert hz33; decide
                · ir_enter
                  ir_call (b08_hc_no_alloc_shim m F K pops abortPre)
                  · ir_steps
                    ir_call (b08_hc_alloc m F K pops abortPre 33 1
                      (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)) with newBuf
                    · ir_pure_left ⟨hnb_nz, _, hnb_bnd⟩
                      ir_steps; ir_branch_bv hnz_b
                      · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
                      · ir_enter
                        rw [hser33]; simp only [Nat.reduceEqDiff, ↓reduceIte]
                        ir_call (b08_hc_memcpy m F K pops abortPre .full sm.senderRatchetKey.serialize) with _mc
                        · ir_steps; ir_enter
                          have h932_rck : (ptsTo (ab 0 + 932#64) .full (rckb.take 16) ∗
                              ptsToU32 (ab 0 + 948#64) .full (word32OfBytesLE ((rckb.drop 16).take 4) 0) ∗
                              ptsTo (ab 0 + 952#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index)) ⊢
                              ChainKeyAt (ab 0 + 932#64) .full recvCk := by
                            dsimp only [ChainKeyAt, ptsToU32]
                            refine pure_sepConj_intro_left (ab0_off_bound hab (off := 932) (len := 36) (by omega)) ?_
                            rw [leBytes32_word32_exact (by simp [hrck32]),
                                ptsTo_append (addr := ab 0 + 952#64) (by simp [hrck32, leBytes32]),
                                show (rckb.drop 20).length = 12 by simp [hrck32],
                                show (ab 0 + 952#64) + 12#64 = ab 0 + 964#64 by bv_omega,
                                ← sepConj_assoc, ← sepConj_assoc,
                                ptsTo_join_step (by simp [hrck32]) (by simp [hrck32]),
                                ptsTo_join_step (by simp [hrck32]) (by simp [hrck32])]
                            have hcat : rckb.take 16 ++ (rckb.drop 16).take 4 ++ rckb.drop 20 = rckb := by
                              rw [List.append_assoc, show rckb.drop 20 = (rckb.drop 16).drop 4 by rw [List.drop_drop],
                                  List.take_append_drop, List.take_append_drop]
                            rw [hcat, show ab 0 + 932#64 + 32#64 = ab 0 + 964#64 by bv_omega]; exact Entails.rfl
                          ir_sep_rw [h932_rck]
                          ir_alloca_reclaim (ab 0 + 740#64), 72, [4, 4, 8, 16, 4, 16, 4, 16]
                          ir_alloca_split (ab 0 + 740#64), [32, 40]
                          ir_call (b08_hc_ck_to_pb m F K pops abortPre (ab 0 + 740#64) (ab 0 + 932#64) .full recvCk
                              (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33))
                          · -- Shared continuation at Block 46 (after optional Block 45 grow_one)
                            let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
                            let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
                            let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
                            let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
                            let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
                            let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
                            have hcont46 : ∀ (rcCap' : Nat) (rcBuf' : BitVec 64) (pa4 sa4 : Nat),
                                oldChs.length < rcCap' → rcCap' < 2 ^ 63 → 104 * rcCap' < 2 ^ 63 →
                                rcBuf' ≠ 0#64 → rcBuf'.toNat % 8 = 0 → rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64 →
                                pa3 - pops.callPhys ≤ pa4 → sa3 - pops.callSlots ≤ sa4 →
                                IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 46
                                  [.i64 (BitVec.ofNat 64 oldChs.length), .i64 33#64, .i64 newBuf,
                                   .i32 (word32OfBytesLE ((sckb.drop 16).take 4) 0), .i64 serPtr,
                                   .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ((rckb.drop 16).take 4) 0)),
                                   .i64 smPtr, .i64 sretPtr, .i64 statePtr]
                                  (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap') ∗
                                    ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
                                    ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
                                    ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
                                    ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap' - oldChs.length)) ∗
                                    m.Block rcBuf' (104 * rcCap') ∗
                                    OptProtoChainKeyOwn m.Block (ab 0 + 740#64) .full (some (.ofChainKey recvCk)) ∗
                                    ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
                                    ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
                                    ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                                    ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
                                    ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                                    ptsToUninit (ab 0 + 52#64) 104 ∗ ptsTo (ab 0 + 156#64) .full rk2 ∗
                                    ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
                                    ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
                                    RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                                    IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                                    IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                                    ptsToUninit (ab 0 + 292#64) 448 ∗ ptsToUninit (ab 0 + 772#64) 320 ∗
                                    ptsTo (ab 0 + 1092#64) .full newPub.bytes.toList ∗
                                    ptsTo (ab 0 + 1124#64) .full newPriv.bytes.toList ∗
                                    ptsToUninit (ab 0 + 1156#64) 48 ∗
                                    ptsTo (ab 0 + 1204#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
                                    ptsTo (ab 0 + 1220#64) .full (rckb.take 16) ∗
                                    ptsTo (ab 0 + 1236#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index) ∗
                                    ptsTo (ab 0 + 1252#64) .full (sckb.take 16) ∗
                                    ptsToUninit (ab 0 + 1268#64) 64 ∗
                                    SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
                                    CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
                                    m.Heap pa4 sa4 ∗ Keep) := by
                              intro rcCap' rcBuf' pa4 sa4 hlt_cap hc63' h104' hbnz' hbal' hbbnd' hpa4 hsa4
                              ir_enter
                              let elemPtr := rcBuf' + BitVec.ofNat 64 (104 * oldChs.length)
                              have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
                                have h1 : (104 * oldChs.length) < 2 ^ 64 := by simp [oldChs]; omega
                                have h2 : elemPtr.toNat = rcBuf'.toNat + 104 * oldChs.length := by
                                  dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
                                omega
                              have hsplit_un : ptsToUninit elemPtr (104 * (rcCap' - oldChs.length)) =
                                  (ptsToUninit elemPtr 16 ∗ ptsToUninit (elemPtr + 16#64) 16 ∗
                                    ptsToUninit (elemPtr + 32#64) 16 ∗ ptsToUninit (elemPtr + 48#64) 16 ∗
                                    ptsToUninit (elemPtr + 64#64) 8 ∗ ptsToUninit (elemPtr + 72#64) 16 ∗
                                    ptsToUninit (elemPtr + 88#64) 16 ∗
                                    ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap' - (oldChs.length + 1)))) := by
                                have hrem : 104 * (rcCap' - oldChs.length) = 104 + 104 * (rcCap' - (oldChs.length + 1)) := by omega
                                have ha104 : elemPtr + BitVec.ofNat 64 104 = rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1)) := by
                                  dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
                                      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                                rw [hrem, ptsToUninit_add (by omega), ha104]
                                rw [show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16))))) by decide]
                                repeat rw [ptsToUninit_add (by omega)]
                                simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                              ir_sep_rw [hsplit_un]
                              ir_open_inv (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk))
                                (ab 0 + 740#64) (elemPtr + 72#64) (by bv_omega)) as ⟨ckBs, hckBs⟩
                              ir_sep_rw [ptsTo_split2 (p := ab 0 + 740#64) (bs := ckBs) (n := 16) (by omega) (by omega)]
                              have hmadd_eq : rcBuf' + BitVec.ofNat 64 oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
                                dsimp only [elemPtr]; congr 1
                                exact mul_104_bv (n := oldChs.length) (by simp [oldChs]; omega)
                              simp only [BitVec.add_assoc]
                              ir_steps
                              rw [hmadd_eq]
                              ir_steps
                              ir_branch_bv hz33'
                              · exfalso; revert hz33'; decide
                              · rw [leBytes128_word128_exact (by simp [hckBs]), leBytes128_word128_exact (by simp [hckBs])]
                                have hck_join : (ptsTo (elemPtr + 72#64) .full (ckBs.take 16) ∗
                                    ptsTo (elemPtr + 88#64) .full (ckBs.drop 16)) = ptsTo (elemPtr + 72#64) .full ckBs := by
                                  rw [ptsTo_join_step (by simp [hckBs]) (by simp [hckBs]), List.take_append_drop]
                                ir_sep_rw [hck_join]
                                ir_sep_rw [sepImp_mp (ptsTo (elemPtr + 72#64) .full ckBs)
                                  (OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk)))]
                                have hpack_ch :
                                    (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                      ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
                                      ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                      ptsToU64 (elemPtr + 40#64) .full 0#64 ∗
                                      ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                      ptsToU64 (elemPtr + 64#64) .full 0#64 ∗
                                      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
                                    ProtoChainOwn m.Block elemPtr .full newCh := by
                                  dsimp only [ProtoChainOwn, newCh, ProtoChainData.ofReceiverChain, newRc]
                                  refine pure_sepConj_intro_left helem_bnd ?_
                                  have hsrk : (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                      ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33) ⊢
                                      RustVecU8Own m.Block elemPtr .full sm.senderRatchetKey.serialize := by
                                    dsimp only [RustVecU8Own]
                                    refine Entails.trans ?_ (sepExists_intro _ 33)
                                    refine Entails.trans ?_ (sepExists_intro _ newBuf)
                                    refine pure_sepConj_intro_left ⟨by omega, by omega, by decide, hnb_nz, by omega⟩ ?_
                                    rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]
                                    sep_perm
                                  have hpriv : (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                      ptsToU64 (elemPtr + 40#64) .full 0#64) ⊢
                                      RustVecU8Own m.Block (elemPtr + 24#64) .full [] := by
                                    dsimp only [RustVecU8Own]
                                    refine Entails.trans ?_ (sepExists_intro _ 0)
                                    refine Entails.trans ?_ (sepExists_intro _ 1#64)
                                    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide⟩ ?_
                                    simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
                                    exact Entails.rfl
                                  have hmks : (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                      ptsToU64 (elemPtr + 64#64) .full 0#64) ⊢
                                      VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full [] := by
                                    dsimp only [VecProtoMessageKeyOwn]
                                    refine Entails.trans ?_ (sepExists_intro _ 0)
                                    refine Entails.trans ?_ (sepExists_intro _ 8#64)
                                    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
                                    simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
                                    exact Entails.rfl
                                  refine Entails.trans (by sep_perm : _ ⊢
                                      (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                        ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                        ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33) ∗
                                      (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                        ptsToU64 (elemPtr + 40#64) .full 0#64) ∗
                                      (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                        ptsToU64 (elemPtr + 64#64) .full 0#64) ∗
                                      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ?_
                                  exact Entails.trans (sepConj_mono_left _ hsrk)
                                    (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hpriv)
                                      (sepConj_mono_right _ (sepConj_mono_left _ hmks))))
                                ir_sep_rw [hpack_ch]
                                ir_sep_rw [protoChainSlice_append_singleton m.Block oldChs rcBuf' newCh (by omega)]
                                ir_alloca_reclaim (ab 0 + 740#64), 32, [16, 16]
                                -- Block 47: dealloc serPtr, jump STRAIGHT to Block 48 (NO EVICTION!)
                                ir_enter
                                ir_sep_rw [reclaim_ptsTo (p := serPtr) (n := 33) hser33]
                                ir_call (b08_hc_dealloc m F K pops abortPre serPtr 33 pa4 sa4)
                                · ir_steps
                                  let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
                                  let appendedChs := oldChs ++ [newCh]
                                  have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
                                    simp [appendedRcs, appendedChs, oldChs, newCh]
                                  have happ_len : appendedChs.length = oldChs.length + 1 := by simp [appendedChs]
                                  have hlen1 : BitVec.ofNat 64 oldChs.length + OfNat.ofNat 1 = BitVec.ofNat 64 appendedChs.length := by
                                    rw [happ_len]; bv_omega
                                  rw [hlen1]
                                  have heval_dh : bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape =
                                      some ({ tr.ratchet with
                                        rootKey := bytesToKey32 rk2
                                        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                                        receiverChains := appendedRcs
                                        previousCounter := prevCtr }, recvCk) := by
                                    unfold bug08EvalDhRatchetStep
                                    rw [hsc]; dsimp only; rw [hcc1]; dsimp only
                                    simp only [hraw32, ↓reduceDIte]
                                    dsimp only [newPriv] at *
                                    rw [hcc2 hraw32]
                                  have hpack_v : (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap') ∗
                                      ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
                                      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 appendedChs.length) ∗
                                      ProtoChainSliceOwn m.Block rcBuf' .full appendedChs ∗
                                      ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap' - (oldChs.length + 1))) ∗
                                      m.Block rcBuf' (104 * rcCap')) ⊢
                                      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (appendedRcs.map .ofReceiverChain) := by
                                    rw [happ_map]; dsimp only [VecProtoChainOwn]
                                    refine Entails.trans ?_ (sepExists_intro _ rcCap')
                                    refine Entails.trans ?_ (sepExists_intro _ rcBuf')
                                    refine pure_sepConj_intro_left ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega),
                                      by omega, hc63', h104', hbnz', hbal', hbbnd'⟩ ?_
                                    have hcne : rcCap' ≠ 0 := by omega
                                    simp only [hcne, ↓reduceIte, happ_len]; sep_perm
                                  ir_sep_rw [hpack_v]
                                  ir_alloca_reclaim (ab 0 + 292#64), 800, [448, 32, 320]
                                  exact IRReaches.conseq (by sep_perm)
                                    (b08_blk48_ok m F K pops abortPre ab post _ hab smPtr sretPtr statePtr
                                      receiverPtr senderPtr (msgType32.truncate 32) sm.counter
                                      tr newPub newPriv rk2 sendCk recvCk appendedRcs prevCtr hrk2
                                      (IRReaches.conseq (by sep_perm) (hk12 _ pa4 sa4 heval_dh (by omega) (by omega))))
                            -- Branch on rcLen != rcCap at Block 44!
                            dsimp only [VecProtoChainOwn]
                            ir_exists rcCap; ir_exists rcBuf
                            ir_pure_left ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
                            ir_pure_left _
                            ir_steps
                            have hrecl_old : (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
                                ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                                ptsTo (ab 0 + 88#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
                                ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                                ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index) ⊢ |==> ptsToUninit (ab 0 + 52#64) 104 := by
                              dsimp only [ptsToU32]
                              have h1 := oldSc.ratchetKey.publicKey.bytes.toList_length
                              have h2 := oldSc.ratchetKey.privateKey.bytes.toList_length
                              have h3 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
                              rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
                                  ptsTo_join_step (by simp [leBytes32]) (by simp [leBytes32, h1]),
                                  ptsTo_join_step (by simp [leBytes32, h1]) (by simp [leBytes32, h1, h2]),
                                  ptsTo_join_step (by simp [leBytes32, h1, h2]) (by simp [leBytes32, h1, h2, h3]),
                                  ptsTo_join_step (by simp [leBytes32, h1, h2, h3]) (by simp [leBytes32, h1, h2, h3, leBytes32])]
                              exact reclaim_ptsTo (by simp [leBytes32, h1, h2, h3])
                            have hrecl_932 : ChainKeyAt (ab 0 + 932#64) .full recvCk ⊢ |==> ptsToUninit (ab 0 + 932#64) 36 := by
                              dsimp only [ChainKeyAt, ptsToU32]; refine pure_sepConj_elim_left fun _ => ?_
                              rw [ptsTo_join_step (by simp) (by simp [leBytes32])]
                              exact reclaim_ptsTo (by simp [leBytes32])
                            ir_branch_bv hne_cap
                            · ir_sep_rw [hrecl_old]; ir_sep_rw [hrecl_932]
                              ir_alloca_reclaim (ab 0 + 772#64), 320, [40, 120, 36, 124]
                              ir_alloca_reclaim (ab 0 + 1156#64), 48, [16, 32]
                              ir_alloca_reclaim (ab 0 + 1268#64), 64, [32, 32]
                              have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                              have hlt_c : oldChs.length < rcCap := by
                                have hne' : oldChs.length ≠ rcCap := fun heq => by
                                  simp [oldChs] at heq; simp [heq] at hne_cap
                                dsimp only [oldChs] at hne' ⊢; omega
                              have hcnz : rcCap ≠ 0 := by omega
                              have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) = ab 0 + 36#64 := by bv_omega
                              have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) = ab 0 + 44#64 := by bv_omega
                              have h1252_n : ab 0 + (OfNat.ofNat 1236 + OfNat.ofNat 16) = ab 0 + 1252#64 := by bv_omega
                              simp only [hcnz, ↓reduceIte, zext64_trunc32, BitVec.add_assoc, h36_n, h44_n, h1252_n]
                              refine IRReaches.conseq (Entails.trans ?_ (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                (hcont46 rcCap rcBuf pa3 sa3 hlt_c hcap63 h104 hbnz hbal hbbnd (by omega) (by omega))
                              dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub, List.Vector.toList]; sep_perm
                            · -- Block 45: RawVec<Chain>::grow_one
                              have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                              have heq_c : oldChs.length = rcCap := by
                                have hbv : BitVec.ofNat 64 tr.ratchet.receiverChains.length = BitVec.ofNat 64 rcCap := by
                                  simpa [List.length_map] using hne_cap
                                have ht := congrArg BitVec.toNat hbv
                                rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega
                              ir_enter
                              ir_sep_rw [hrecl_old]; ir_sep_rw [hrecl_932]
                              ir_alloca_reclaim (ab 0 + 772#64), 320, [40, 120, 36, 124]
                              ir_alloca_reclaim (ab 0 + 1156#64), 48, [16, 32]
                              ir_alloca_reclaim (ab 0 + 1268#64), 64, [32, 32]
                              have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) = ab 0 + 36#64 := by bv_omega
                              have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) = ab 0 + 44#64 := by bv_omega
                              have h1252_n : ab 0 + (OfNat.ofNat 1236 + OfNat.ofNat 16) = ab 0 + 1252#64 := by bv_omega
                              simp only [BitVec.add_assoc, h36_n, h44_n, h1252_n]
                              have hrcCap_le : rcCap ≤ 1000 := by omega
                              have h36_eq : ab 0 + 36#64 = (ab 0 + 28#64) + 8#64 := by bv_omega
                              have h36_eq' : ab 0 + OfNat.ofNat 36 = (ab 0 + 28#64) + 8#64 := by bv_omega
                              by_cases hcz : rcCap = 0
                              · have hold_nil : oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
                                subst hcz; rw [h36_eq]
                                have hwrap0 : (if (0 : Nat) = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
                                    ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (0 - oldChs.length)) ∗
                                    m.Block rcBuf (104 * 0)) ⊢
                                    (if (0 : Nat) = 0 then emp else ptsTo rcBuf .full [] ∗
                                      ptsToUninit (rcBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (104 * 0 - ([] : List (BitVec 8)).length) ∗
                                      m.Block rcBuf (104 * 0)) := Entails.rfl
                                ir_sep_rw [hwrap0]
                                ir_call (b08_hc_grow_chain m F K pops abortPre (ab 0 + 28#64) rcBuf 0 [] pa3 sa3 (by omega))
                                · ir_exists newCap; ir_exists newBuf'; ir_exists pa4; ir_exists sa4
                                  ir_pure_left ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                                  have hnil_sl : ptsTo newBuf' .full [] ⊢ ProtoChainSliceOwn m.Block newBuf' .full oldChs := by
                                    rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil]; exact Entails.rfl
                                  ir_sep_rw [hnil_sl]
                                  rw [show ([] : List (BitVec 8)).length = 104 * oldChs.length by simp [hold_nil],
                                      show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega]
                                  ir_steps
                                  simp only [zext64_trunc32, BitVec.add_assoc, h36_n, ↓reduceIte, emp_sepConj]
                                  refine IRReaches.conseq (Entails.trans ?_ (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                    (hcont46 newCap newBuf' pa4 sa4 (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hpa4 hsa4)
                                  dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub, List.Vector.toList]; sep_perm
                                · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                                    by decide, by decide, by decide, by omega, by omega⟩
                              · simp only [hcz, ↓reduceIte]
                                ir_open_inv (ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf) as ⟨usedBs, B_used, husedLen, hpack_used⟩
                                have hrem_eq : 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length := by omega
                                rw [← husedLen, hrem_eq, h36_eq']
                                ir_call (b08_hc_grow_chain m F K pops abortPre (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 hrcCap_le)
                                · ir_exists newCap; ir_exists newBuf'; ir_exists pa4; ir_exists sa4
                                  ir_pure_left ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                                  ir_sep_rw [hpack_used newBuf' (by omega)]
                                  rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega]
                                  ir_steps
                                  simp only [zext64_trunc32, BitVec.add_assoc, h36_n]
                                  refine IRReaches.conseq (Entails.trans ?_ (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                    (hcont46 newCap newBuf' pa4 sa4 (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hpa4 hsa4)
                                  dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub, List.Vector.toList]; sep_perm
                                · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                                    by decide, by omega, by omega, by omega, by omega⟩
                          · exact ⟨rfl, rfl, ab0_off_bound hab (off := 740) (len := 32) (by omega),
                              by omega, by omega⟩
                    · exact ⟨rfl, rfl, by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, by omega, by omega⟩
              · exfalso; revert hbit; decide
            · exact ⟨rfl, by omega, by omega⟩
          · exfalso; revert hne; decide
        · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (by omega) (by omega), hrk1,
            ab0_off_bound hab (off := 1172) (len := 32) (by omega),
            by have h8 := ab0_align8 hab (off := 740) (by decide) (by omega); omega,
            ab0_off_bound hab (off := 740) (len := 72) (by omega), by omega, by omega⟩
      · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1268) (len := 32) (by omega)⟩
    · exact ⟨rfl, rfl, hcl32,
        ab0_off_bound hab (off := 1092) (len := 32) (by omega),
        ab0_off_bound hab (off := 1268) (len := 32) (by omega)⟩
  · exact ⟨rfl, rfl, ab0_off_bound hab (off := 740) (len := 32) (by omega)⟩

/-! ## 6. Stage 4: `fmt` + Clean `consume_message_key` + `spqr::recv` (Blocks 12, 13, 20, 21, 22 → 23) -/

set_option maxHeartbeats 600000 in
private theorem b08_blk12_to_23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (recvCk : ChainKey) (rs2 : RatchetState) (mkg : MessageKeyGenerator)
    (spqrOut : Recv) (sd1 : ProtoSessionData)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hchains : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hallow_cmk : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet)
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hpa : pops.callPhys + pops.consumeMkPhys + pops.spqrRecvPhys ≤ pa)
    (hsa : pops.callSlots + pops.consumeMkSlots + pops.spqrRecvSlots ≤ sa)
    (hk23 : ∀ (mkgCap spqrCap pa3 sa3 : Nat) (mkgPtr spqrPtr : BitVec 64)
        (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8)),
      pad4.length = 4 → tail52.length = 52 →
      mkg.seed.length ≤ mkgCap → mkgCap < 2 ^ 63 → mkgPtr ≠ 0#64 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64 →
      q0.length = 16 → q1.length = 16 → q2.length = 16 → q3.length = 16 →
      ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) →
      (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) →
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64 →
      pa - (pops.callPhys + pops.consumeMkPhys + pops.spqrRecvPhys) ≤ pa3 →
      sa - (pops.callSlots + pops.consumeMkSlots + pops.spqrRecvSlots) ≤ sa3 →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 23
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 mkgPtr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
          ptsToUninit (ab 0 + 460#64) 280 ∗
          ptsToU64 (ab 0 + 740#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 748#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 756#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 764#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 788#64) 304 ∗
          ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
          ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
          ptsToUninit (ab 0 + 1156#64) 176 ∗
          (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
            ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
            m.Block mkgPtr mkgCap) ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          SessionStructureOwn m.Block statePtr .full sd1 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CliHwStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 640 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym32 : (b08Callees m F K pops abortPre).symAddr 32 = pl.atomAddr bug08FmtVtableAtomId := BitVec.add_zero _
  let ckb := keyToBytes32 recvCk.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hckb32, leBytes32]
  -- Block 12: assemble ChainKeyAt at ab 0 + 692, call ProtocolAddress::fmt
  ir_enter
  ir_alloca_split (ab 0 + 692#64), [16, 4, 16, 204, 8, 8, 8, 312, 8, 8, 8, 40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, _hsym32, zext64_trunc32]
  rw [leBytes128_word128_exact hck_t16, leBytes128_word128_exact hck_d20,
      show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  have hck_pack : (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
      ptsToU32 (ab 0 + 708#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 712#64) .full (ckb.drop 20 ++ leBytes32 recvCk.index)) ⊢
      ChainKeyAt (ab 0 + 692#64) .full recvCk := by
    dsimp only [ChainKeyAt, ptsToU32]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 692) (len := 36) (by omega)) ?_
    rw [leBytes32_word32_exact hck_m4,
        ptsTo_append (addr := ab 0 + 712#64) (by simp [hckb32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hckb32],
        show (ab 0 + 712#64) + 12#64 = ab 0 + 724#64 by bv_omega,
        ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_join_step (by simp [hckb32]) (by simp [hckb32]),
        ptsTo_join_step (by simp [hckb32]) (by simp [hckb32])]
    have hcat : ckb.take 16 ++ (ckb.drop 16).take 4 ++ ckb.drop 20 = ckb := by
      rw [List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    rw [hcat, show ab 0 + 692#64 + 32#64 = ab 0 + 724#64 by bv_omega]; exact Entails.rfl
  ir_sep_rw [hck_pack]
  ir_call (b08_hc_addr_fmt m F K pops abortPre senderPtr (ab 0 + 932#64) (ab 0 + 1268#64)
      (pl.atomAddr bug08FmtVtableAtomId) dqS senderName senderDev32 pa sa) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · -- Block 13: clean RatchetState::consume_message_key
      ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 1268#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 660#64) hck_d20]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 676#64) hck_t16]
      ir_alloca_reclaim (ab 0 + 292#64), 400, [368, 16, 16]
      ir_alloca_split (ab 0 + 292#64), [80, 88, 232]
      ir_alloca_reclaim (ab 0 + 728#64), 540, [204, 24, 312]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      have habort_eq : RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet =
          (RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
           (if (pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet).1 = .error .panic
            then abortPre else emp)) := by
        rw [hcmk]; simp [sepConj_emp]
      ir_sep_rw [habort_eq]
      ir_call (b08_hc_consume_mk m F K pops abortPre (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64)
          (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey recvCk sm.counter
          msgType fmtBytes pa1 sa1 hallow_cmk)
      · simp only [hcmk, reduceCtorEq, ↓reduceIte, Except.map]
        ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        ir_steps; ir_branch_bv hne2
        · -- Block 20 -> (Block 21 if fmtCap != 0) -> Block 22 (`spqr::recv`)
          ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
              RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ⊢ _)
            as ⟨mkgCap, mkgPtr, _, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
          let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
          let q1 := (tail52.drop 4).take 16
          let q2 := (tail52.drop 20).take 16
          let q3 := tail52.drop 36
          have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
          have hq1 : q1.length = 16 := by simp [q1, ht52]
          have hq2 : q2.length = 16 := by simp [q2, ht52]
          have hq3 : q3.length = 16 := by simp [q3, ht52]
          have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
              ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
              (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
               ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
            dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
            rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
                ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
                ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
            rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
                ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
          ir_sep_rw [hsp_mkg64]
          have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
            dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
          ir_sep_rw [hp4_eq]
          ir_alloca_reclaim (ab 0 + 12#64), 8, [4, 4]
          ir_alloca_reclaim (ab 0 + 460#64), 808, [232, 36, 540]
          ir_alloca_split (ab 0 + 460#64), [280, 32, 16, 304, 32, 16, 16, 112]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          simp only [BitVec.add_assoc]
          rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
              leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
          -- Shared Block 22 (`spqr::recv`) continuation
          have hblk22 : IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 22
              [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 mkgPtr,
               .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 sretPtr, .i64 statePtr]
              (ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
                ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
                ptsToUninit (ab 0 + 460#64) 280 ∗ ptsToUninit (ab 0 + 740#64) 48 ∗
                ptsToUninit (ab 0 + 788#64) 304 ∗
                ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
                ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
                ptsToUninit (ab 0 + 1156#64) 176 ∗
                (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
                  ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
                  m.Block mkgPtr mkgCap) ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
                CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
            ir_enter
            dsimp only [CliHwStorageInv, SmUnpacked]
            ir_call (b08_hc_spqr_recv m F K pops abortPre (ab 0 + 204#64) smPtr (ab 0 + 740#64)
                .full dqSm tr.pqrState sm.pqRatchet pa2 sa2)
            · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
              rw [hspqr_ok]; dsimp only [SpqrRecvResultOwn]
              ir_pure_left _
              ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
                  RustVecU8Own m.Block (ab 0 + 740#64) .full spqrOut.state ⊢ _)
                as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
              simp only [BitVec.add_assoc, ↓reduceIte]
              ir_steps; ir_branch_bv hneg1
              · exfalso
                have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
                  simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
                have hne0 := ofNat64_add_one_ne_zero hspqr_63
                simp [this] at hne0
              · exact IRReaches.conseq (by dsimp only [SmUnpacked, CliHwStorageInv]; sep_perm)
                  (hk23 mkgCap spqrCap pa3 sa3 mkgPtr spqrPtr pad4 tail52 q0 q1 q2 q3
                    hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
                    hspqr_le hspqr_63 hspqr_nz hspqr_bnd (by omega) (by omega))
            · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega) (by omega),
                ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
                hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 740) (by omega) (by omega),
                ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 740) (len := 48) (by omega),
                hpqr_len, hpqr_val, hsm_pqr, by rw [hspqr_ok]; rfl, hspqr_term, by omega, by omega⟩
          ir_branch_bv hfmtz
          · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 396#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 412#64) hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 428#64) hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 444#64) hq3]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 740#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 756#64) hq1]
            ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 740#64), 48, [16, 16, 16]
            ir_alloca_reclaim (ab 0 + 1156#64), 176, [112, 8, 8, 8, 40]
            have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
            subst hc0
            have hnil : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil, ptsTo_nil]
            simp only [↓reduceIte, emp_sepConj]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk22
          · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 396#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 412#64) hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 428#64) hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 444#64) hq3]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 740#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 756#64) hq1]
            ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 740#64), 48, [16, 16, 16]
            ir_alloca_reclaim (ab 0 + 1156#64), 176, [112, 8, 8, 8, 40]
            have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
            simp only [hcnz, ↓reduceIte]
            ir_enter
            ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
            ir_call (b08_hc_dealloc m F K pops abortPre fmtPtr fmtCap pa2 sa2)
            · ir_steps
              exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk22
        · exfalso; revert hne2; decide
      · refine ⟨rfl, rfl, rfl, rfl, by bv_omega, by rw [show (BitVec.zeroExtend 64 (msgType32.truncate 32)).truncate 8 = msgType32.truncate 8 by bv_omega]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 88) (by omega),
          by omega, by omega, rfl, hchains, hmfj, hcmk_dom, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 932) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1268) (len := 24) (by omega),
      hvt, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

/-! ## 7. Stage 5: `generate_keys` + `verify_mac` + `aes_decrypt` + Update `pqrState` + Epilogue (Blocks 23..28, 15, 9) -/

private theorem b08_blk15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hret : (∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1332 ∗ Keep) ⊢ post []) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 15
      [.i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ptsToUninit (ab 0) 28 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 40 ∗
        RustVecU8Own m.Block (ab 0 + 332#64) .full pt ∗
        ptsToUninit (ab 0 + 356#64) 976 ∗
        m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega))
    as [pt24, hpt24]
  let pt16 := pt24.take 16; let pt8 := pt24.drop 16
  have hpt16 : pt16.length = 16 := by simp [pt16, hpt24]
  have hpt8 : pt8.length = 8 := by simp [pt8, hpt24]
  have hpt_sp : ptsTo (ab 0 + 332#64) .full pt24 =
      (ptsTo (ab 0 + 332#64) .full pt16 ∗ ptsToU64 (ab 0 + 348#64) .full (word64OfBytesLE pt8 0)) := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24,
        ← ptsTo_join_step (q := ab 0 + 348#64) (by simp [hpt24]) (by simp [hpt24])]
  ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr
    (ab 0 + 28#64) (ab 0 + 372#64) (ab0_off_bound hab (off := 372) (len := 264) (by omega))) as [tr264, htr264]
  ir_sep_rw [hpt_sp]
  ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_alloca_split (ab 0 + 292#64), [16, 8, 16]
  ir_alloca_split (ab 0 + 356#64), [16, 264, 696]
  ir_steps
  rw [leBytes128_word128_exact hpt16, show ab 0 + 356#64 + 16#64 = ab 0 + 372#64 by bv_omega]
  ir_call (b08_hc_memcpy m F K pops abortPre .full tr264) with _mc
  · ir_pure_left _
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 372#64) .full tr264) (TripleRatchetOwn m.Block (ab 0 + 372#64) .full tr)]
    ir_steps
    ir_call (b08_hc_tr_apply m F K pops abortPre (ab 0 + 372#64) statePtr tr sd pa sa)
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_steps
      ir_call (b08_hc_clear_unack m F K pops abortPre statePtr (applyTrProto tr sd) pa1 sa1) with _cu
      ir_steps
      ir_materialize_uninit (sretPtr + 32#64), pad16, hpad16
      ir_alloca_reclaim (ab 0), 1332, [28, 264, 16, 8, 16, 16, 8, 16, 264, 696]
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
          ptsTo (sretPtr + 32#64) .full pad16) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hres_pack) (by sep_perm)
    · exact ⟨rfl, rfl, by omega, by omega⟩
  · exact ⟨htr264, ab0_off_bound hab (off := 372) (len := 264) (by omega),
      ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩

set_option maxHeartbeats 800000 in
private theorem b08_blk23_to_9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp) (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas bug08TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8))
    (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsend_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_ok : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true)
    (haes_ok : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1332 ∗ Keep) ⊢ post []) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 23
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 mkgPtr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
        ptsToUninit (ab 0 + 460#64) 280 ∗
        ptsToU64 (ab 0 + 740#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (ab 0 + 748#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 756#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        OptVecU8Own m.Block (ab 0 + 764#64) .full spqrOut.key ∗
        ptsToUninit (ab 0 + 788#64) 304 ∗
        ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
        ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
        ptsToUninit (ab 0 + 1156#64) 176 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
          m.Block spqrPtr spqrCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep) := by
  ir_enter
  -- Move spqrOut.key (24B at ab 0 + 764) -> ab 0 + 980, reassemble MessageKeyGenValOwn at ab 0 + 372
  ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 764#64) (ab 0 + 980#64)
      (ab0_off_bound hab (off := 980) (len := 24) (by omega))) as ⟨key24, hkey24⟩
  let key16 := key24.take 16; let key8 := key24.drop 16
  have hkey16 : key16.length = 16 := by simp [key16, hkey24]
  have hkey8 : key8.length = 8 := by simp [key8, hkey24]
  have hkey_sp : ptsTo (ab 0 + 764#64) .full key24 =
      (ptsTo (ab 0 + 764#64) .full key16 ∗ ptsToU64 (ab 0 + 780#64) .full (word64OfBytesLE key8 0)) := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact hkey8, ← List.take_append_drop 16 key24]
    exact (ptsTo_join_step (q := ab 0 + 780#64) (by simp [hkey24]) (by simp [hkey24])).symm
  ir_sep_rw [hkey_sp]
  ir_alloca_split (ab 0 + 372#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 788#64), [192, 16, 8, 88]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact hkey16, leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
      leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
  have hkey_join : (ptsTo (ab 0 + 980#64) .full key16 ∗
      ptsToU64 (ab 0 + 996#64) .full (word64OfBytesLE key8 0)) = ptsTo (ab 0 + 980#64) .full key24 := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact hkey8, ← List.take_append_drop 16 key24]
    exact ptsTo_join_step (by rw [hkey16]; bv_omega) (by omega)
  ir_sep_rw [hkey_join]
  ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 980#64) .full key24) (OptVecU8Own m.Block (ab 0 + 980#64) .full spqrOut.key)]
  have hmkg_pack : (ptsToU32 (ab 0 + 372#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) ∗
      ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
      ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
      ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
      ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
        m.Block mkgPtr mkgCap)) ⊢
      MessageKeyGenValOwn m.Block (ab 0 + 372#64) .full (.seed mkg) := by
    dsimp only [MessageKeyGenValOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    refine pure_sepConj_intro_left ⟨ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega), hp4, ht52⟩ ?_
    rw [show (ab 0 + 372#64) + 4#64 = ab 0 + 376#64 by bv_omega, hp4_eq,
        show (ab 0 + 372#64) + 8#64 = ab 0 + 380#64 by bv_omega,
        show (ab 0 + 372#64) + 0x20#64 = ab 0 + 404#64 by bv_omega,
        show (ab 0 + 372#64) + 0x24#64 = ab 0 + 408#64 by bv_omega]
    have hvec : (ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap)) ⊢
        RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ mkgCap)
      refine Entails.trans ?_ (sepExists_intro _ mkgPtr)
      rw [pure_eq_emp ⟨ab0_off_bound hab (off := 380) (len := 24) (by omega),
        hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
    have hq_group : (ptsToU32 (ab 0 + 372#64) .full 1#32 ∗
        ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) ∗
        ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
        ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap)) ⊢
        ptsToU32 (ab 0 + 372#64) .full 1#32 ∗ ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) ∗
        ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
         ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by sep_perm
    rw [← hsp_mkg64] at hq_group
    refine Entails.trans hq_group (Entails.trans (by sep_perm : _ ⊢
      ptsToU32 (ab 0 + 372#64) .full 1#32 ∗ ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) ∗
      (ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap)) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvec))
  ir_sep_rw [hmkg_pack]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 764#64) hkey16]
  ir_alloca_split (ab 0 + 788#64), [36, 156]
  ir_alloca_reclaim (ab 0 + 740#64), 84, [8, 8, 8, 16, 8, 36]
  ir_call (b08_hc_mkg_gen m F K pops abortPre (ab 0 + 372#64) (ab 0 + 980#64) (ab 0 + 740#64)
      (.seed mkg) spqrOut.key salt pa3 sa3 hvm)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    have hsm_pack : SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
      dsimp only [SignalMessageOwn, SmUnpacked]
      refine Entails.trans ?_ (sepExists_intro _ smPad)
      rw [pure_eq_emp ⟨hsm120, hsmPad⟩, emp_sepConj]; exact Entails.rfl
    ir_sep_rw [hsm_pack]
    ir_alloca_split (ab 0 + 372#64), [48, 40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    let serA := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    have hserA_ne : serA ≠ none := by
      have hsome := LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.serializeProtocolAddresses_isSome
        senderDev32 recipientDev32 hsnd_sid hrcp_sid
      cases h : serA with
      | none => exact absurd (by dsimp only [serA] at h; rw [h] at hsome; exact hsome) (by decide)
      | some _ => exact nofun
    let Frm23 : SepProp :=
      ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
      ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 420#64) 40 ∗
      ptsToUninit (ab 0 + 460#64) 280 ∗
      ptsTo (ab 0 + 740#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (ab 0 + 804#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (ab 0 + 820#64) .full mks.counter ∗
      ptsToUninit (ab 0 + 824#64) 156 ∗ ptsToUninit (ab 0 + 980#64) 24 ∗
      ptsToUninit (ab 0 + 1004#64) 88 ∗
      ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
      ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
      ptsToUninit (ab 0 + 1156#64) 176 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      CliHwStorageInv pl ∗ Keep
    refine VDec.IR.wpOps_call0 (R := Frm23)
      (b08_hc_verify_mac m F K pops abortPre (ab 0 + 372#64) smPtr senderPtr receiverPtr
        (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 772#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        serA tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 hvm
        (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩))
      (by
        dsimp only [abiCallSpecSret, signalMessageVerifyMacSpec, VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64]
        refine Entails.trans (by dsimp only [Frm23]; sep_perm)
          (sepConj_mono_left Frm23 (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 48) (by omega),
              ab0_off_bound hab (off := 772) (len := 32) (by omega),
              hsm_ser_lo, hsm_ser_hi, hsm_addrs, ⟨fun h => absurd h hsend_nz, fun h => absurd h hserA_ne⟩,
              by omega, by omega⟩ Entails.rfl))) ?_
    · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, signalMessageVerifyMacSpec,
          VDec.IR.envGetList, VDec.IR.envGet, Frm23]
      rw [AtomSep.sepExists_sepConj_left]; ir_exists pa5
      rw [AtomSep.sepExists_sepConj_left]; ir_exists sa5
      ir_pure_left ⟨hpa5, hsa5⟩
      rw [hmac_ok]; simp only [↓reduceIte, ResultNeg2AnyErrOwn]
      ir_exists macPad; ir_pure_left ⟨_, _, hmacPad⟩
      ir_steps; ir_branch_bv hne_mac
      · exfalso
        have : (resultOkNeg2Word + 2#64 : BitVec 64) = 0#64 := by decide
        exact absurd this (by simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hne_mac)
      · -- Block 24 -> Block 25 (`aes_256_cbc_decrypt`)
        ir_enter; ir_branch_bv hbit0
        · exfalso; revert hbit0; decide
        · ir_enter
          ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smP7, hsm120', hsmP7⟩
          ir_open_inv (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)
            as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
          ir_alloca_split (ab 0 + 1156#64), [112, 24, 40]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          dsimp only [CliHwStorageInv]
          let Frm25 : SepProp :=
            ptsToUninit sretPtr 48 ∗
            ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
            ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            ptsToU64 (ab 0 + 372#64) .full resultOkNeg2Word ∗
            ptsToU8 (ab 0 + 380#64) .full 1#8 ∗
            ptsTo (ab 0 + 381#64) .full macPad ∗
            ptsToUninit (ab 0 + 420#64) 40 ∗ ptsToUninit (ab 0 + 460#64) 280 ∗
            ptsTo (ab 0 + 772#64) .full (keyToBytes32 mks.macKey) ∗
            ptsToU32 (ab 0 + 820#64) .full mks.counter ∗
            ptsToUninit (ab 0 + 824#64) 156 ∗ ptsToUninit (ab 0 + 980#64) 24 ∗
            ptsToUninit (ab 0 + 1004#64) 88 ∗
            ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
            ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
            ptsToUninit (ab 0 + 1156#64) 112 ∗ ptsToUninit (ab 0 + 1292#64) 40 ∗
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
          refine VDec.IR.wpOps_call0 (R := Frm25)
            (b08_hc_aes_dec m F K pops abortPre (ab 0 + 1268#64) ctPtr (ab 0 + 740#64)
              (ab 0 + 804#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
              (blockToBytesLE mks.iv) pa5 sa5)
            (by
              dsimp only [abiCallSpecSret, aes256CbcDecryptSpec, VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64]
              refine Entails.trans (by dsimp only [Frm25]; simp only [show BitVec.ofNat 64 (8 + 1) = 9#64 from rfl]; sep_perm)
                (sepConj_mono_left Frm25 (pure_sepConj_intro_left
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    by simp [keyToBytes32], by simp [blockToBytesLE],
                    hct63, hsm_ct, hct_lt, by omega, by omega⟩ Entails.rfl))) ?_
          · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, aes256CbcDecryptSpec,
                VDec.IR.envGetList, VDec.IR.envGet, Frm25]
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
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1092#64) hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1108#64) hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1124#64) hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1140#64) hq3]
            ir_alloca_reclaim (ab 0 + 372#64), 452, [8, 1, 39, 40, 280, 84]
            ir_alloca_reclaim (ab 0 + 824#64), 444, [156, 24, 88, 16, 16, 16, 16, 112]
            ir_alloca_reclaim (ab 0 + 372#64), 896, [452, 444]
            dsimp only [AesCbcDecResultOwn]; rw [haes_ok]; dsimp only
            rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
            ir_steps; ir_branch_bv hneg1
            · exfalso
              have : BitVec.ofNat 64 sm.ciphertext.length + 1#64 = 0#64 := by
                simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
              have hne0 := ofNat64_add_one_ne_zero hct63
              simp [this] at hne0
            · -- Block 26 -> (Block 27 if oldPqrCap != 0) -> Block 28 -> Block 15 -> Block 9
              ir_enter
              ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
              ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
                  RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ⊢ _)
                as ⟨oldPqrCap, oldPqrPtr, _, holdPqr_le, holdPqr_63, holdPqr_nz, holdPqr_bnd⟩
              simp only [↓reduceIte]
              ir_sep_rw [ptsToU64_pair_eq (ab 0 + 1268#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              ir_alloca_split (ab 0 + 372#64), [464, 16, 8, 408]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              have h128_out := leBytes128_word128_exact
                (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16)
              rw [h128_out]
              -- Shared Block 28 continuation (update tr.pqrState, copy pt -> ab 0 + 332, jump to Block 15)
              have hblk28 : IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 28
                  [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrOut.state.length),
                   .i64 sretPtr, .i64 statePtr]
                  (ptsToUninit sretPtr 48 ∗
                    ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                    ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                    ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗
                    ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                    RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                    ptsToU64 (ab 0 + 204#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
                    ptsToU64 (ab 0 + 212#64) .full oldPqrPtr ∗
                    ptsToU64 (ab 0 + 220#64) .full (BitVec.ofNat 64 tr.pqrState.length) ∗
                    IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                    IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                    ptsToUninit (ab 0 + 292#64) 80 ∗
                    ptsToUninit (ab 0 + 372#64) 464 ∗
                    ptsTo (ab 0 + 836#64) .full (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr) ∗
                    ptsToU64 (ab 0 + 852#64) .full (BitVec.ofNat 64 pt.length) ∗
                    ptsToUninit (ab 0 + 860#64) 472 ∗
                    (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
                      ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
                      m.Block spqrPtr spqrCap) ∗
                    m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
                    ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length) ∗
                    SessionStructureOwn m.Block statePtr .full sd1 ∗
                    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                    AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
                    m.Heap pa6 sa6 ∗ Keep) := by
                ir_enter
                ir_alloca_split (ab 0 + 292#64), [40, 16, 8, 16]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_steps
                rw [h128_out, ← ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
                have hpqr_pack : (ptsToU64 (ab 0 + 204#64) .full (BitVec.ofNat 64 spqrCap) ∗
                    ptsToU64 (ab 0 + 212#64) .full spqrPtr ∗
                    ptsToU64 (ab 0 + 220#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
                    (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
                      ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
                      m.Block spqrPtr spqrCap)) ⊢
                    RustVecU8Own m.Block (ab 0 + 204#64) .full spqrOut.state := by
                  dsimp only [RustVecU8Own]
                  refine Entails.trans ?_ (sepExists_intro _ spqrCap)
                  refine Entails.trans ?_ (sepExists_intro _ spqrPtr)
                  rw [pure_eq_emp ⟨ab0_off_bound hab (off := 204) (len := 24) (by omega),
                    hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩, emp_sepConj]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
                have htr_pack : (RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                    RustVecU8Own m.Block (ab 0 + 204#64) .full spqrOut.state ∗
                    IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                    IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
                    TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs2, pqrState := spqrOut.state } := by
                  unfold TripleRatchetOwn
                  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
                have hpt_pack : (ptsToU64 (ab 0 + 332#64) .full (BitVec.ofNat 64 sm.ciphertext.length) ∗
                    ptsToU64 (ab 0 + 340#64) .full outPtr ∗
                    ptsToU64 (ab 0 + 348#64) .full (BitVec.ofNat 64 pt.length) ∗
                    m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
                    ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length)) ⊢
                    RustVecU8Own m.Block (ab 0 + 332#64) .full pt := by
                  dsimp only [RustVecU8Own]
                  refine Entails.trans ?_ (sepExists_intro _ sm.ciphertext.length)
                  refine Entails.trans ?_ (sepExists_intro _ outPtr)
                  rw [pure_eq_emp ⟨ab0_off_bound hab (off := 332) (len := 24) (by omega),
                    by omega, hct63, hout_nz, hout_bnd⟩, emp_sepConj]
                  have hct_nz : sm.ciphertext.length ≠ 0 := by omega
                  simp only [hct_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                ir_sep_rw [hpqr_pack]; ir_sep_rw [htr_pack]; ir_sep_rw [hpt_pack]
                ir_alloca_reclaim (ab 0), 28, [4, 8, 8, 8]
                ir_alloca_reclaim (ab 0 + 356#64), 976, [16, 464, 16, 8, 472]
                exact IRReaches.conseq (by sep_perm)
                  (b08_blk15_ok m F K pops abortPre ab post _ sretPtr statePtr
                    { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 pt pa6 sa6 hab hsret48
                    (by omega) (by omega)
                    (sepExists_elim fun pa7 => sepExists_elim fun sa7 => pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ =>
                      Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                        (hret_ok pa7 sa7 (by omega) (by omega))))
              ir_branch_bv holdz
              · ir_alloca_reclaim (ab 0 + 860#64), 472, [408, 16, 8, 40]
                have hc0 : oldPqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using holdz)
                subst hc0
                simp only [↓reduceIte, emp_sepConj]
                exact IRReaches.conseq (by sep_perm) hblk28
              · ir_alloca_reclaim (ab 0 + 860#64), 472, [408, 16, 8, 40]
                have hcnz : oldPqrCap ≠ 0 := by intro h0; subst h0; simp at holdz
                simp only [hcnz, ↓reduceIte]
                ir_enter
                ir_sep_rw [reclaim_vec_backing holdPqr_le holdPqr_bnd]
                ir_steps
                ir_call (b08_hc_dealloc m F K pops abortPre oldPqrPtr oldPqrCap pa6 sa6)
                · ir_steps
                  exact IRReaches.conseq (by sep_perm) hblk28
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 980) (len := 24) (by omega),
      ab0_off_bound hab (off := 740) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

/-! ## 8. Headline `AbiCallOk` Theorem (`bug08_try_decrypt_dh_ok`) -/

private theorem evalDhRatchetStep_eq_bug08 (pops : CliProtocolModelOps) (rs : RatchetState)
    (theirEk : PublicKey) (tape : List (BitVec 8)) (hevict : pops.dhRatchetEvict = false) :
    evalDhRatchetStep pops rs theirEk tape = bug08EvalDhRatchetStep pops rs theirEk tape := by
  unfold evalDhRatchetStep bug08EvalDhRatchetStep
  cases rs.senderChain with
  | none => rfl
  | some oldSc =>
    dsimp only
    cases pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => rfl
    | ok p1 =>
      rcases p1 with ⟨rk1, recvCk⟩; dsimp only
      by_cases h32 : (tape.take 32).length = 32
      · simp only [h32, ↓reduceDIte]
        cases pops.createChainEval rk1 theirEk ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => rfl
        | ok p2 =>
          rcases p2 with ⟨rk2, sendCk⟩; dsimp only
          simp only [hevict, Bool.false_eq_true, ↓reduceIte]
      · simp only [h32, ↓reduceDIte]

private theorem b08_eval_dh_eq (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8))
    {localIk remoteIk : IdentityKey} {tr : TripleRatchet (List (BitVec 8))}
    {recvCk : ChainKey} {rs1 rs2 : RatchetState} {mkg : MessageKeyGenerator}
    {spqrOut : Recv} {salt : CryptoGames.HKDF.Salt} {pt : List (BitVec 8)}
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (htr : pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hdh : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk))
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs1 = (.ok mkg, rs2))
    (hspqr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true)
    (haes : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (hcommit : pops.commitSpqrState = true) :
    evalTryDecryptWithStateGen F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape =
      .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
                   pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey) := by
  have hself : evalIsSelfSend sd recipientName senderName =
      isSameAccountBool localIk recipientName remoteIk senderName := by
    unfold evalIsSelfSend; rw [hlik, hrem_ne]; simp [hrik]
  unfold evalTryDecryptWithStateGen
  rw [hself]; dsimp only; rw [htr]; dsimp only; rw [hfind]; dsimp only
  rw [hdh]; dsimp only
  simp only [hcmk, hspqr, hsalt, hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes, hcommit]

set_option maxHeartbeats 800000 in
private theorem b08_td_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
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
    (hevict : pops.dhRatchetEvict = false)
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug08TryDecryptDhPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    VDec.IR.IRFnOkAllocaBoundsMod16 bug08TryDecryptHints.layout.allocaOffs
      bug08TryDecryptIR (b08Callees m F K pops abortPre)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [b08_allocas_eq]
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
    rcases hpred hpred_in with ⟨localIk, remoteIk, tr, oldSc, rk1, rk2, recvCk, sendCk, rs1, rs2, mkg,
      spqrOut, salt, pt, hlik_ok, hrem_ne, hrik_ok, htr_ok, hfind_ok, hsc_ok, hcc1_ok,
      htape32, hcc2_ok, hdh_eval, hchains1, hcmk_ok, hmkg_lt, hspqr_term, hspqr_ok, hsalt,
      hmac_8, haes_ok⟩
    have hdh_ok : bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk) := by
      rw [← evalDhRatchetStep_eq_bug08 pops tr.ratchet sm.senderRatchetKey tape hevict]; exact hdh_eval
    have hmac_ok : pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true := by
      rw [serAddrs_trunc8_eq]; exact hmac_8
    have heval := b08_eval_dh_eq F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
      hlik_ok hrem_ne hrik_ok htr_ok hfind_ok hdh_eval hcmk_ok hspqr_ok hsalt hmac_ok haes_ok hcommit
    have hpan : (evalTryDecryptWithStateGen F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [heval]; rfl
    rw [hpan]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    have hself_eq : isSameAccountBool localIk recipientName remoteIk senderName =
        evalIsSelfSend sd recipientName senderName := by
      unfold evalIsSelfSend; rw [hlik_ok, hrem_ne]; simp [hrik_ok]
    rcases htr_all _ tr htr_ok with
      ⟨hrc_map, _, hmfj_fn, _, hpqr_len, hpqr_val, hrcs_le, _, _, _, hvm, _, hallow_cmk, _, hcmk_dom_dh⟩
    have hmfj : tr.ratchet.maxForwardJumps ≤ 25000 := hmfj_fn hself_eq
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [show (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = v5.truncate 8 by bv_omega]; exact h5
    refine IRReaches.change_tailPost_of_noTailCall
      (tailPost1 := fun retVals =>
        VDec.Lift.abiCallPost
          (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
            smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
            senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
          [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr, .i64 v5, .i64 sessType] 0 retVals ∗
        ptsToUninit (ab 0) 1332)
      (by decide) ?_
    refine IRReaches.conseq (by sep_perm)
      (b08_blk0_to_5_ok m F K pops abortPre ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr v5 sessType
        dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
        hlik_len hrik_len hlik_ok hrem_ne hrik_ok fun selfW hself => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk5_to_30_ok m F K pops abortPre ab _ _ hab statePtr selfW smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (v5.truncate 32)) sretPtr senderPtr
        dqSm sd (isSameAccountBool localIk recipientName remoteIk senderName)
        tr oldSc rk1 recvCk sm smAddrs smPad physAvail slotsAvail
        hself htr_ok hfind_ok hsc_ok hcc1_ok (fun _ => hrc_map)
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun pa2 sa2 hpa2 hsa2 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk30_to_12_ok m F K pops abortPre ab _ _ hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr nextPtr
        dqSm dqTape tr oldSc rk1 rk2 recvCk sendCk sm smAddrs smPad tape pa2 sa2
        hsc_ok hcc1_ok htape32 hcc2_ok hrcs_le
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun rs1' pa3 sa3 hdh' hpa3 hsa3 => ?_)
    have hrs1_eq : rs1' = rs1 := by
      have : some (rs1', recvCk) = some (rs1, recvCk) := hdh'.symm.trans hdh_ok
      exact (Prod.mk.inj (Option.some.inj this)).1
    rcases hrs1_eq with rfl
    have hmfj1 : rs1'.maxForwardJumps ≤ 25000 := by
      unfold bug08EvalDhRatchetStep at hdh_ok
      rw [hsc_ok] at hdh_ok; dsimp only at hdh_ok; rw [hcc1_ok] at hdh_ok; dsimp only at hdh_ok
      have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
      simp only [hraw32, ↓reduceDIte] at hdh_ok
      rw [hcc2_ok hraw32] at hdh_ok
      have heq := (Prod.mk.inj (Option.some.inj hdh_ok)).1
      rw [← heq]; exact hmfj
    rw [zext64_trunc32]
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk12_to_23_ok m F K pops abortPre ab _ _ hab hvt
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm { tr with ratchet := rs1' } recvCk rs2 mkg spqrOut (pops.trSessionAfter sd)
        sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32 pa3 sa3
        hmt_zext hsm_nz hsm_al hsm120 hsnd_sid hsm_pqr hpqr_len hpqr_val hchains1 hmfj1
        hallow_cmk (hcmk_dom_dh hfind_ok rs1' recvCk msgType hdh_eval) hcmk_ok
        hspqr_term hspqr_ok
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun mkgCap spqrCap pa4 sa4 mkgPtr spqrPtr pad4 tail52 q0 q1 q2 q3
          hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa4 hsa4 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk23_to_9_ok m F K pops abortPre ab _
        (CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32)) hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr
        dqS dqR dqSm tr rs2 (pops.trSessionAfter sd) sm smAddrs smPad
        senderName senderDev32 recipientName recipientDev32
        mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut spqrCap salt pt pa4 sa4
        hsret48 hsend_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
        hvm hmkg_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
        hspqr_le hspqr_63 hspqr_nz hspqr_bnd hsalt hmac_ok haes_ok
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        fun pa' sa' hpa' hsa' => ?_)
    dsimp only [abiCallPost, tryDecryptWithStateSpec]
    rw [heval]; dsimp only
    rw [applyTrProto_trSessionAfter_eq { tr with ratchet := rs2, pqrState := spqrOut.state } sd hafter]
    refine Entails.trans (by sep_perm : _ ⊢
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ ptsToUninit (ab 0) 1332) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ (nextPtr + 32#64))
    refine Entails.trans ?_ (sepExists_intro _ (tape.drop 32))
    exact pure_sepConj_intro_left ⟨by dsimp [tryDecryptPhysCost] at hpa_tot ⊢; omega,
      by dsimp [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩ Entails.rfl

/-- End-to-end AAPCS64 contract for Bug08's mutated `try_decrypt_with_state<Coins>` on the
no-eviction DH-ratchet path (`Bug08TryDecryptDhPre`). -/
theorem bug08_try_decrypt_dh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_td : ctx ⊢ CodeAtomLoaded bug08TryDecryptAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hcode_coins : ctx ⊢ CoinsCodeCtx pl)
    (hrtPl : RuntimePlacement pl)
    (hcoinsPl : CoinsPlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug08TryDecryptAtom.id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hevict : pops.dhRatchetEvict = false)
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug08TryDecryptDhPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape)
    (hmlkem : pops.allowMlKem := by trivial)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    AbiCallOk onExit (pl.atomAddr bug08TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
        smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug08TryDecryptAtom bug08TryDecryptMachCFG bug08TryDecryptHints
    bug08TryDecryptIR (b08Callees m F K pops abortPre)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    7 0 (b08Mcs m pops)
    hcode_td bug08TryDecrypt_decompiled bug08TryDecrypt_all64
    rfl rfl rfl (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, bug08TryDecryptHints, b08Mcs]; omega)
    {}
    (b08_callees_ok m F K pops abortPre hcode_mc hcode_coins hrtPl hcoinsPl hsym_mc hno_ven_td
      hrt hm pext hfmt_ok hmlkem)
    (b08_td_ir_ok m F K pops abortPre hvt sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName
      recipientDev32 tape physAvail slotsAvail hafter hevict hpred hcommit)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [b08Mcs]; omega))

end BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt
