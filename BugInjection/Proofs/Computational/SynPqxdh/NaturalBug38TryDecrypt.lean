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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp

/-!
# `Natural/Bug38` Mutated `try_decrypt_with_state<Coins>` VDec Proof

Verifies the mutated `try_decrypt_with_state<Coins>` atom in `Natural/Bug38`
(`natural-38-triple-ratchet-decrypt-drops-spqr-state`), where `spqr::recv`'s updated SPQR
state is immediately deallocated (`blk 38..39`) instead of replacing `tr.pqrState`.
Under `natBug38TryDecryptPred` (happy-path `.preKey` decryption with `receiverChains.length ≤ 4`),
proves:
- `natBug38_try_decrypt_with_state_ok`: `tryDecryptWithStateNoCommitSpec` (3-atom loaded ctx),
- `natBug38_ratchet_try_decrypt_vacuous`: vacuous `.whisper` discharge for the mutated
  `libsignal_cli_ratchet::try_decrypt_with_state` clone.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  Reaches regsOwn StackBelow
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator
  SignalProtocolError aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte vecNoneNicheWord ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own
  RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  OptSenderChainAt ProtoMessageKeyData ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData
  SessionStructureOwn ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn CreateChainResultOwn
  MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec privateKeyDerivePubBytesSpec
  identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec trFromSessionStateSpec
  trApplyToSessionStateSpec rawVecGrowOneSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  TryDecryptWithStateBounded serializeProtocolAddresses_isSome
  dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPost calleeEnvOfList
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness (
  natBug38TryDecryptPred
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp (
  natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR
  natBug38TryDecrypt_decompiled natBug38TryDecrypt_all64
)

/-! ## 1. Mutated Atom, 3-Atom Loaded Context, & Callee Environment -/

/-- Mutated `try_decrypt_with_state<Coins>` code atom from `Natural/Bug38`. -/
abbrev natBug38TryDecryptAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom

/-- Minimal 3-atom loaded context for happy-path `Natural/Bug38` `try_decrypt_with_state<Coins>`. -/
@[expose] def NatBug38TryDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded natBug38TryDecryptAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CoinsCodeCtx pl

instance instSepPersistentNatBug38TryDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (NatBug38TryDecryptLoadedCtx pl) := by
  unfold NatBug38TryDecryptLoadedCtx; infer_instance

private theorem nb38_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded natBug38TryDecryptAtom pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private theorem nb38_ctx_memcpy {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private theorem nb38_ctx_coins {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private def nb38AllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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

@[simp] private theorem nb38AllocSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req align pa sa sn : Nat) :
    (nb38AllocSpec heap block req align pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] private theorem nb38AllocSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req align pa sa sn : Nat) :
    (nb38AllocSpec heap block req align pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem nb38_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (nb38AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [nb38AllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ mallocPhysCost rb.x0.toNat ≤ pa ∧
        mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ =>
      pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

private theorem nb38_dealloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (req pa sa : Nat) (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa
      m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private def nb38Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  32 + 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private def nb38Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl natBug38TryDecryptMachCFG.symSigs [
    -- [0] __rust_alloc
    fun s => ∃ req align pa sa,
      s = abiCallSpec 2 1 (nb38AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed),
    -- [1] __rust_dealloc
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    -- [2] __rust_no_alloc_shim_is_unstable_v2
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- [3] spqr::recv (normal return only)
    fun s => ∃ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
      s = abiCallSpecSret 2 0 (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack),
    -- [4] IdentityKey::is_same_account
    fun s => ∃ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
      s = abiCallSpec 4 1 (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr
        dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB),
    -- [5] PrivateKey::derive_public_key_bytes
    fun s => ∃ sretPtr skPtr dq skBs,
      s = abiCallSpecSret 1 0 (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack),
    -- [6] ChainKey::to_pb
    fun s => ∃ sretPtr ckPtr dq ck pa sa,
      s = abiCallSpecSret 1 0 (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa
        m.mallocStackNeed),
    -- [7] RatchetState::consume_message_key
    fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
      pops.allowConsumeMk ∧
      s = abiCallSpecSret 7 0 (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
        pops.consumeMkPhys pops.consumeMkSlots pops.callStack pops.consumeMkEval pops.consumeMkDom),
    -- [8] RatchetState::find_receiver_chain_key
    fun s => ∃ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
      s = abiCallSpecSret 2 0 (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr
        dqRs dqEk rs ek pops.callStack),
    -- [9] SessionState::local_identity_key
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [10] SessionState::remote_identity_key
    fun s => ∃ sretPtr selfPtr dq sd,
      s = abiCallSpecSret 1 0 (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack),
    -- [11] SessionState::clear_unacknowledged_pre_key_message
    fun s => ∃ selfPtr sd pa sa,
      s = abiCallSpec 1 1 (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed),
    -- [12] RootKey::create_chain
    fun s => ∃ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
      s = abiCallSpecSret 3 0 (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval
        sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [13] PublicKey::serialize
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    -- [14] RawVec<Chain>::grow_one
    fun s => ∃ hdrPtr oldBuf cap used pa sa, cap ≤ 1000 ∧
      s = abiCallSpec 1 0 (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [15] TripleRatchet::from_session_state
    fun s => ∃ sretPtr stPtr sd selfS pa sa,
      ((∃ tr, pops.trExtract sd selfS = .ok tr) →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
      s = abiCallSpecSret 2 0 (trFromSessionStateSpec m.Heap m.Block pops.trExtract
        pops.trSessionAfter sretPtr stPtr sd selfS pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [16] TripleRatchet::apply_to_session_state
    fun s => ∃ trPtr stPtr tr sd pa sa,
      s = abiCallSpec 2 0 (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack),
    -- [17] SignalMessage::verify_mac_with_addresses
    fun s => ∃ sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA
        sik rik mk pa sa,
      pops.allowSignalMsgVerifyMac ∧
      ((serA ≠ none ∨ sm.addresses ≠ none) →
        ∃ dqSa dqRa sName rName sDev rDev,
          serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                     ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) ∧
      s = abiCallSpecSret 7 0 (signalMessageVerifyMacSpec F m.Heap m.Block
        sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA
        sik rik mk pa sa pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval),
    -- [18] MessageKeyGenerator::generate_keys
    fun s => ∃ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      pops.allowSignalMsgVerifyMac ∧
      s = abiCallSpecSret 2 0 (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr
        v pqKey salt pa sa pops.callStack),
    -- [19] aes_256_cbc_decrypt
    fun s => ∃ sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa,
      s = abiCallSpecSret 6 0 (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
        dqCt dqK dqI ct ckey iv MAX_MALLOC_REQ pa sa
        m.mallocStackNeed m.freeStackNeed pops.callStack),
    -- [20] alloc::fmt::format::format_inner (dead on happy path)
    fun _ => False,
    -- [21] GlobalLogger::log (dead)
    fun _ => False,
    -- [22] StaticSecret::drop
    fun s => ∃ ptr bs, s = abiCallSpec 1 0 (x25519Drop32CallSpec pops.callStack ptr bs),
    -- [23] ProtocolAddress::fmt
    fun s => ∃ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      s = abiCallSpec 2 1 (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr
        dqAddr nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack),
    -- [24] memcpy
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- [25] memmove (dead on happy path)
    fun _ => False,
    -- [26] signal_session_coins_fill (2, 0)
    fun s => ∃ dqTape dstPtr nextPtr len tape,
      s = abiCallSpec 2 0 (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape),
    -- [27] drop_glue<Chain> (dead on happy path)
    fun _ => False,
    -- [28..51] dead log_impl + data/rodata entries (24 entries)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem nb38_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit natBug38TryDecryptAtom pl ctx (nb38Mcs m pops)
      natBug38TryDecryptMachCFG.symSigs (nb38Callees m F K pops abortPre)
      natBug38TryDecryptMachCFG.sretSyms := by
  refine callee_abi_env [
    -- [0] __rust_alloc
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨req, align, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [nb38AllocSpec, nb38Mcs]; omega,
          nb38_alloc_ok m req align pa sa hpl hrt hm⟩),
    -- [1] __rust_dealloc
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, nb38Mcs]; omega,
          nb38_dealloc_ok m ptr req pa sa hpl hrt hm⟩),
    -- [2] __rust_no_alloc_shim_is_unstable_v2
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset) (fun _ hs =>
      ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec, nb38Mcs]; omega,
        rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩),
    -- [3] spqr::recv (sret)
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [spqrRecvSpec, nb38Mcs]; omega,
          pext.spqr_recv_ok hmlkem stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa⟩),
    -- [4] IdentityKey::is_same_account
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, hs⟩ =>
        ⟨_, hs, {}, by dsimp [identityKeyIsSameAccountSpec, nb38Mcs]; omega,
          pext.identity_key_same_account_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
            ikA nmA devA ikB nmB devB⟩),
    -- [5] PrivateKey::derive_public_key_bytes
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, skPtr, dq, skBs, hs⟩ =>
        ⟨_, hs, {}, by dsimp [privateKeyDerivePubBytesSpec, nb38Mcs]; omega,
          pext.private_key_derive_pub_ok sretPtr skPtr dq skBs⟩),
    -- [6] ChainKey::to_pb
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, ckPtr, dq, ck, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [chainKeyToPbSpec, nb38Mcs]; omega,
          pext.chain_key_to_pb_ok sretPtr ckPtr dq ck pa sa⟩),
    -- [7] RatchetState::consume_message_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, pa, sa, hcmk, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetConsumeMessageKeySpec, nb38Mcs]; omega,
          pext.ratchet_consume_mk_ok hcmk sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA
            rs ek ck ctr mt addr pa sa⟩),
    -- [8] RatchetState::find_receiver_chain_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, hs⟩ =>
        ⟨_, hs, {}, by dsimp [ratchetFindRecvChainKeySpec, nb38Mcs]; omega,
          pext.ratchet_find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek⟩),
    -- [9] SessionState::local_identity_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateLocalIkSpec, nb38Mcs]; omega,
          pext.session_state_local_ik_ok sretPtr selfPtr dq sd⟩),
    -- [10] SessionState::remote_identity_key
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, selfPtr, dq, sd, hs⟩ =>
        ⟨_, hs, {}, by dsimp [sessionStateRemoteIkSpec, nb38Mcs]; omega,
          pext.session_state_remote_ik_ok sretPtr selfPtr dq sd⟩),
    -- [11] SessionState::clear_unacknowledged_pre_key_message
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨selfPtr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [clearUnackPreKeyMsgSpec, nb38Mcs]; omega,
          pext.session_state_clear_unack_ok selfPtr sd pa sa⟩),
    -- [12] RootKey::create_chain
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, rkPtr, tRkPtr, oPrivPtr, dqRk, dqT, dqP, rk, tRk, oPriv, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [rootKeyCreateChainSpec, nb38Mcs]; omega,
          pext.root_key_create_chain_ok sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP
            rk tRk oPriv pa sa⟩),
    -- [13] PublicKey::serialize
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [publicKeySerializeSpec, nb38Mcs]; omega,
          pext.public_key_serialize_ok pkPtr dq pk pa sa⟩),
    -- [14] RawVec<Chain>::grow_one
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨hdrPtr, oldBuf, cap, used, pa, sa, hcap, hs⟩ =>
        ⟨_, hs, {}, by dsimp [rawVecGrowOneSpec, nb38Mcs]; omega,
          pext.grow_one_chain_ok hdrPtr oldBuf cap used pa sa hcap⟩),
    -- [15] TripleRatchet::from_session_state
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trFromSessionStateSpec, nb38Mcs]; omega,
          pext.tr_from_session_ok sretPtr stPtr sd selfS pa sa hrc⟩),
    -- [16] TripleRatchet::apply_to_session_state
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨trPtr, stPtr, tr, sd, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [trApplyToSessionStateSpec, nb38Mcs]; omega,
          pext.tr_apply_to_session_ok trPtr stPtr tr sd pa sa⟩),
    -- [17] SignalMessage::verify_mac_with_addresses
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM, sm, smA,
          addrOwn, serA, sik, rik, mk, pa, sa, hvm, ha, hs⟩ =>
        ⟨_, hs, {}, by dsimp [signalMessageVerifyMacSpec, nb38Mcs]; omega,
          pext.signal_msg_verify_mac_ok hvm sretPtr smPtr sAddr rAddr sIk rIk mPtr
            dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa ha⟩),
    -- [18] MessageKeyGenerator::generate_keys
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, hs⟩ =>
        ⟨_, hs, {}, by dsimp [mkgGenerateKeysSpec, nb38Mcs]; omega,
          pext.mkg_generate_keys_ok hvm selfPtr pqOptPtr sretPtr v pqKey salt pa sa⟩),
    -- [19] aes_256_cbc_decrypt
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp [aes256CbcDecryptSpec, nb38Mcs]
            simp only [Nat.max_def]; split <;> split <;> split <;> omega,
          pext.aes256_cbc_decrypt_ok sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa⟩),
    -- [20..21] dead format_inner + GlobalLogger::log
    calleeEntryOk_data, calleeEntryOk_data,
    -- [22] StaticSecret::drop
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset) (fun _ ⟨ptr, bs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [x25519Drop32CallSpec, nb38Mcs]; omega,
        pext.x25519_static_drop_ok ptr bs⟩),
    -- [23] ProtocolAddress::fmt
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp [protocolAddressFmtSpec, nb38Mcs]; omega,
          hfmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa⟩),
    -- [24] memcpy
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset) (fun _ ⟨dq, srcBs, hs⟩ =>
      ⟨_, hs, {}, by dsimp [memcpyUninitSpec, nb38Mcs]; omega,
        AbiCallOk.mono_ctx (nb38_ctx_memcpy hctx)
          (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)⟩),
    -- [25] memmove (dead)
    calleeEntryOk_data,
    -- [26] signal_session_coins_fill
    calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      (fun _ ⟨dqTape, dstPtr, nextPtr, len, tape, hs⟩ =>
        ⟨_, hs, {}, by dsimp [coinsFillUninitSpec, nb38Mcs]; omega,
          AbiCallOk.mono_ctx (nb38_ctx_coins hctx)
            (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape
              hpl.coins Entails.rfl)⟩),
    -- [27..51] dead drop_glue + log_impl + data/rodata entries (25 entries)
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
    calleeEntryOk_data
  ]

/-! ## 2. Alloca Bounds (`1348` B), `hasCall` Shorthands, & Layout Helpers -/

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1348 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1348 rfl).2 (by decide)

private theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1348 rfl).1

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1348) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1348 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]
    exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1348) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1348 := ab0_bound hab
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
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1348) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1348 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 28 % 16 :=
    hab.toMod16Ok.mod16 (i := 0) (off := 28) rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]; omega

private theorem nb38_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab natBug38TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1348 := by
  simp [natBug38TryDecryptIR, allocasUninit, sepConj_emp]

private theorem nb38_hc_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (req align pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 0
      (abiCallSpec 2 1 (nb38AllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed)) :=
  ⟨req, align, pa, sa, rfl⟩

private theorem nb38_hc_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ptr : BitVec 64) (req pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 1
      (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  ⟨ptr, req, pa, sa, rfl⟩

private theorem nb38_hc_no_alloc_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) :
    (nb38Callees m F K pops abortPre).hasCall 2 (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

private theorem nb38_hc_spqr_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 3 (abiCallSpecSret 2 0
      (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
        stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)) :=
  ⟨stPtr, msgPtr, sretPtr, dqSt, dqMsg, stBs, msgBs, pa, sa, rfl⟩

private theorem nb38_hc_same_account {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ikAPtr aAPtr ikBPtr aBPtr : BitVec 64) (dqIa dqAa dqIb dqAb : Dfrac)
    (ikA : IdentityKey) (nmA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nmB : List (BitVec 8)) (devB : BitVec 32) :
    (nb38Callees m F K pops abortPre).hasCall 4 (abiCallSpec 4 1
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb
        ikA nmA devA ikB nmB devB)) :=
  ⟨ikAPtr, aAPtr, ikBPtr, aBPtr, dqIa, dqAa, dqIb, dqAb, ikA, nmA, devA, ikB, nmB, devB, rfl⟩

private theorem nb38_hc_derive_pub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr skPtr : BitVec 64) (dq : Dfrac) (skBs : List (BitVec 8)) :
    (nb38Callees m F K pops abortPre).hasCall 5 (abiCallSpecSret 1 0
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)) :=
  ⟨sretPtr, skPtr, dq, skBs, rfl⟩

private theorem nb38_hc_ck_to_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 6 (abiCallSpecSret 1 0
      (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)) :=
  ⟨sretPtr, ckPtr, dq, ck, pa, sa, rfl⟩

private theorem nb38_hc_consume_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32) (mt : MessageType)
    (addr : List (BitVec 8)) (pa sa : Nat) (hcmk : pops.allowConsumeMk) :
    (nb38Callees m F K pops abortPre).hasCall 7 (abiCallSpecSret 7 0
      (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
        dqEk dqCk dqA rs ek ck ctr mt addr pa sa pops.consumeMkPhys pops.consumeMkSlots
        pops.callStack pops.consumeMkEval pops.consumeMkDom)) :=
  ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA, rs, ek, ck, ctr, mt, addr, pa, sa,
    hcmk, rfl⟩

private theorem nb38_hc_find_recv_ck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (ek : PublicKey) :
    (nb38Callees m F K pops abortPre).hasCall 8 (abiCallSpecSret 2 0
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)) :=
  ⟨sretPtr, rsPtr, ekPtr, dqRs, dqEk, rs, ek, rfl⟩

private theorem nb38_hc_local_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (nb38Callees m F K pops abortPre).hasCall 9 (abiCallSpecSret 1 0
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem nb38_hc_remote_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (nb38Callees m F K pops abortPre).hasCall 10 (abiCallSpecSret 1 0
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  ⟨sretPtr, selfPtr, dq, sd, rfl⟩

private theorem nb38_hc_clear_unack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 11 (abiCallSpec 1 1
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  ⟨selfPtr, sd, pa, sa, rfl⟩

private theorem nb38_hc_create_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac)
    (rk : List (BitVec 8)) (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 12 (abiCallSpecSret 3 0
      (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval sretPtr rkPtr tRkPtr oPrivPtr
        dqRk dqT dqP rk tRk oPriv pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨sretPtr, rkPtr, tRkPtr, oPrivPtr, dqRk, dqT, dqP, rk, tRk, oPriv, pa, sa, rfl⟩

private theorem nb38_hc_pk_ser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 13 (abiCallSpec 1 2
      (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  ⟨pkPtr, dq, pk, pa, sa, rfl⟩

private theorem nb38_hc_grow_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8))
    (pa sa : Nat) (hcap : cap ≤ 1000) :
    (nb38Callees m F K pops abortPre).hasCall 14 (abiCallSpec 1 0
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨hdrPtr, oldBuf, cap, used, pa, sa, hcap, rfl⟩

private theorem nb38_hc_tr_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (selfS : Bool)
    (pa sa : Nat)
    (hrc : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
    (nb38Callees m F K pops abortPre).hasCall 15 (abiCallSpecSret 2 0
      (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
        sretPtr stPtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨sretPtr, stPtr, sd, selfS, pa, sa, hrc, rfl⟩

private theorem nb38_hc_tr_apply {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 16 (abiCallSpec 2 0
      (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨trPtr, stPtr, tr, sd, pa, sa, rfl⟩

private theorem nb38_hc_verify_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64)
    (dqSm dqS dqR dqM : Dfrac) (sm : SignalMessage) (smA : Option (List (BitVec 8)))
    (addrOwn : SepProp) (serA : Option (List (BitVec 8))) (sik rik : IdentityKey)
    (mk : BitVec 256) (pa sa : Nat) (hvm : pops.allowSignalMsgVerifyMac)
    (ha : (serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :
    (nb38Callees m F K pops abortPre).hasCall 17 (abiCallSpecSret 7 0
      (signalMessageVerifyMacSpec F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
        dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval)) :=
  ⟨sretPtr, smPtr, sAddr, rAddr, sIk, rIk, mPtr, dqSm, dqS, dqR, dqM, sm, smA, addrOwn, serA,
    sik, rik, mk, pa, sa, hvm, ha, rfl⟩

private theorem nb38_hc_mkg_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac) :
    (nb38Callees m F K pops abortPre).hasCall 18 (abiCallSpecSret 2 0
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa
        pops.callStack)) :=
  ⟨selfPtr, pqOptPtr, sretPtr, v, pqKey, salt, pa, sa, hvm, rfl⟩

private theorem nb38_hc_aes_dec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 19 (abiCallSpecSret 6 0
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI
        ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack)) :=
  ⟨sretPtr, ctPtr, keyPtr, ivPtr, dqCt, dqK, dqI, ct, ckey, iv, pa, sa, rfl⟩

private theorem nb38_hc_x25519_drop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (nb38Callees m F K pops abortPre).hasCall 22 (abiCallSpec 1 0
      (x25519Drop32CallSpec pops.callStack ptr bs)) :=
  ⟨ptr, bs, rfl⟩

private theorem nb38_hc_addr_fmt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat) :
    (nb38Callees m F K pops abortPre).hasCall 23 (abiCallSpec 2 1
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  ⟨addrPtr, fmtPtr, strPtr, vtPtr, dqAddr, nameBytes, dev32, pa, sa, rfl⟩

private theorem nb38_hc_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (nb38Callees m F K pops abortPre).hasCall 24 (abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) :=
  ⟨dq, srcBs, rfl⟩

private theorem nb38_hc_coins_fill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat)
    (tape : List (BitVec 8)) :
    (nb38Callees m F K pops abortPre).hasCall 26 (abiCallSpec 2 0
      (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) :=
  ⟨dqTape, dstPtr, nextPtr, len, tape, rfl⟩

/-! ### Pure Byte & Layout Helpers -/

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
    ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

private theorem reclaim_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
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

private theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by
  bv_omega

private theorem trunc16_zext32 (x : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by
  bv_omega

private theorem zext64_trunc32 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  bv_omega

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++
      word64OfBytesLE r3 0) >>> 8) = word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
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
    (hn : n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have ht : (bs.take n).length = n := by simp [hn]
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), ht]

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

private theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗
          TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  dsimp only [VecProtoChainOwn]
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cap => sepExists_elim fun bp => ?_
  refine pure_sepConj_elim_left fun ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ => ?_
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
    dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 := reloc_ptsTo .full hdr16
  rw [show hdr16.length = 16 from rfl] at hr16
  have hr_rk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hr_rk
  have hr_mfj := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] at hr_mfj
  have hr_pc := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] at hr_pc
  have hr_pad := reloc_ptsTo .full pad
  rw [hpad] at hr_pad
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
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full
              (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full
                (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block
                    (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64)
                    .full tr.pqrState ∗
                    (PublicKeyAt
                      ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64)
                      .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt
                        (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64)
                        .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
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
    ProtoChainSliceOwn block bp .full chs ∗
      (if True then
        ptsToUninit (bp + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block bp (104 * cap)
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
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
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
              ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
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
  refine sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  have hp_mp : ∀ (A B C D : SepProp), ((A ∗ B) ∗ C ∗ D) = (C ∗ A ∗ (B ∗ D)) :=
    fun _ _ _ _ => by sep_perm
  rw [hp_mp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨by omega, hpad⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bp)
  refine pure_sepConj_intro_left ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ ?_
  sep_perm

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

private theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8))
    (h32 : raw.length = 32) :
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
        ↓reduceDIte, List.getElem_take, List.getElem_drop, show 1 + (i - 1) = i by omega,
        List.Vector.set, List.Vector.toList, List.getElem_set]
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
  refine ⟨?_, hm⟩
  dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) :
    IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩,
    emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p)
    (h : IndepReloc P n) : IndepReloc Q n := by
  intro src; rw [← heq src]
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => heq dst ▸ hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only
  refine pure_sepConj_elim_left fun _ => Entails.trans (h src) (sepExists_mono fun bs =>
    sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp hd, emp_sepConj]; exact hr dst hd⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp)
    (h : IndepReloc P n) : IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left H (h src)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
  have hp0 : ∀ (φ : Prop) (A B' : SepProp),
      ((⌜φ⌝ ∗ A ∗ B') ∗ H) = (⌜φ⌝ ∗ A ∗ (B' ∗ H)) := by intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr dst hd)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, IndepReloc (F x) n) : IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only
  refine sepExists_elim fun x => Entails.trans (h x src) (sepExists_mono fun bs =>
    sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => Entails.trans (hr dst hd) (sepExists_intro (fun y => F y dst) x)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (hsum : n1 + n2 ≤ 2 ^ 64) (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ ptsTo src .full bs1 ∗ S1) ∗
        (⌜φ2⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2 ∗ S2)) =
      (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2) ∗
        (S1 ∗ S2)) := by intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo p .full (bs1 ++ bs2) := by
    intro p
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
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
        ((ptsTo dst .full bs1 ∗ B1) ∗
          (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ B2)) := by sep_perm
    rw [hp2]
    exact Entails.trans (sepConj_mono_left _ (hr1 dst (by omega)))
      (sepConj_mono_right _ (hr2 _ hdst2))
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src, pure_eq_emp ⟨by simp [hl1, hl2], hpost_d⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp)
    (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
    (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let H := if cap = 0 then emp else
    (ptsTo bp .full bs ∗ if Dfrac.full = Dfrac.full then
      ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length)) src
  dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ H) := by
    simp only [sepConj_assoc]
  rw [ha]
  refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by
    rw [pure_eq_emp ⟨hd, hle, hc63, hne, hbnd⟩, emp_sepConj]
    exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp else
    (ProtoMessageKeySliceOwn block bp .full mks ∗ if Dfrac.full = Dfrac.full then
      ptsToUninit (bp + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
        block bp (104 * cap) else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length)) src
  dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length)) ∗ H) := by
    simp only [sepConj_assoc]
  rw [ha]
  refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by
    rw [pure_eq_emp ⟨hd, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]
    exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩,
    emp_sepConj]
  exact Entails.rfl

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B =>
      pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hlen⟩, emp_sepConj]; exact hr dst hd⟩,
      emp_sepConj]
    exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
        (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
        ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
          ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]
    refine Entails.trans h32 (sepExists_mono fun raw => sepExists_mono fun B =>
      pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by
      rw [pure_eq_emp ⟨hd, hpad⟩, emp_sepConj, heq dst]; exact hr dst hd⟩, emp_sepConj]
    exact Entails.rfl

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide)
      (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey)
        (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys))
    (ireloc_optChainKey block ch.chainKey))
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
      emp_sepConj, ptsTo_nil, emp_sepConj]
    exact Entails.rfl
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
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]
    exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega),
        show (104#64 : BitVec 64).toNat = 104 from rfl,
        ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

private theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16)
      src dst (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun raw => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs =>
    exact reloc_vecU8 block .full bs

private theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          ptsTo ctPtr dq bs) -∗ RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 : (if bs.length = 0 then emp else
        ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗
        (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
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
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun hstrict => ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h63, hnz, hstrict⟩, emp_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
    ptsTo ctPtr dq bs ∗
    (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_perm

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine Entails.trans (sepConj_mono_right _ (extract_pers (ptsToUninit_va_bound (by omega)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)))
    (pure_sepConj_elim_left fun hu => ?_)
  cases pt with
  | nil =>
    refine pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜outPtr.toNat + (b :: bs).length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (ptsTo outPtr .full (b :: bs) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length)))
      (pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl)
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat =
        outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; omega

private theorem reclaim_messageKeys_84 (ab : AllocaId → BitVec 64) (mks : MessageKeys) :
    (ptsTo (ab 0 + 1220#64) .full (keyToBytes32 mks.cipherKey) ∗
     ptsTo (ab 0 + 1252#64) .full (keyToBytes32 mks.macKey) ∗
     ptsTo (ab 0 + 1284#64) .full (blockToBytesLE mks.iv) ∗
     ptsToU32 (ab 0 + 1300#64) .full mks.counter) ⊢ |==> ptsToUninit (ab 0 + 1220#64) 84 := by
  dsimp only [ptsToU32]
  rw [← sepConj_assoc, ← sepConj_assoc,
    ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32]),
    ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, blockToBytesLE]),
    ptsTo_join_step (by simp [keyToBytes32, blockToBytesLE])
      (by simp [keyToBytes32, blockToBytesLE, leBytes32])]
  exact reclaim_ptsTo (by simp [keyToBytes32, blockToBytesLE, leBytes32])

/-! ## 3. Epilogue (`blk 21`, `blk 29`) & Stage 1 (`blk 0 → 1 → 6 → 7 → 8`) -/

private theorem nb38_blk21_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (P : SepProp) (h : P ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 21 [] P := by
  ir_enter; ir_ret; exact h

private theorem nb38_blk29_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp) (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hret : (∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 29
      [.i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ptsToUninit (ab 0) 28 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 40 ∗
        RustVecU8Own m.Block (ab 0 + 332#64) .full pt ∗
        ptsToUninit (ab 0 + 356#64) 992 ∗
        m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega))
    as [pt24, hpt24]
  let pt16 := pt24.take 16
  let pt8 := pt24.drop 16
  have hpt16 : pt16.length = 16 := by simp [pt16, hpt24]
  have hpt8 : pt8.length = 8 := by simp [pt8, hpt24]
  have hpt_sp : ptsTo (ab 0 + 332#64) .full pt24 =
      (ptsTo (ab 0 + 332#64) .full pt16 ∗
        ptsToU64 (ab 0 + 348#64) .full (word64OfBytesLE pt8 0)) := by
    dsimp only [ptsToU64]
    rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24,
      ← ptsTo_join_step (q := ab 0 + 348#64) (by simp [hpt24]) (by simp [hpt24])]
  ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr (ab 0 + 28#64)
    (ab 0 + 372#64) (ab0_off_bound hab (off := 372) (len := 264) (by omega))) as [tr264, htr264]
  ir_sep_rw [hpt_sp]
  ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_alloca_split (ab 0 + 292#64), [16, 8, 16]
  ir_alloca_split (ab 0 + 356#64), [16, 264, 712]
  ir_steps
  rw [leBytes128_word128_exact hpt16, show ab 0 + 356#64 + 16#64 = ab 0 + 372#64 by bv_omega]
  ir_call (nb38_hc_memcpy m F K pops abortPre .full tr264) with _mc
  · ir_pure_left _
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 372#64) .full tr264)
      (TripleRatchetOwn m.Block (ab 0 + 372#64) .full tr)]
    ir_steps
    ir_call (nb38_hc_tr_apply m F K pops abortPre (ab 0 + 372#64) statePtr tr sd pa sa)
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_steps
      ir_call (nb38_hc_clear_unack m F K pops abortPre statePtr (applyTrProto tr sd) pa1 sa1)
        with _cu
      ir_steps
      ir_materialize_uninit (sretPtr + 32#64), pad16, hpad16
      ir_alloca_reclaim (ab 0), 1348, [28, 264, 16, 8, 16, 16, 8, 16, 264, 712]
      have hsret_pt : (ptsTo (sretPtr + 8#64) .full pt16 ∗
          ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0)) =
          ptsTo (sretPtr + 8#64) .full pt24 := by
        dsimp only [ptsToU64]
        rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24]
        exact ptsTo_join_step (by rw [hpt16]; bv_omega) (by omega)
      refine nb38_blk21_ok m F K pops abortPre ab post _ (Entails.trans ?_ hret)
      refine Entails.trans ?_ (sepExists_intro _ pa1)
      refine Entails.trans ?_ (sepExists_intro _ sa1)
      refine pure_sepConj_intro_left ⟨hpa1, hsa1⟩ ?_
      dsimp only [PollReadyVecResultOwn]
      have hres_pack : (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
          (ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 8#64) .full pt16 ∗
          ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ⊢
          (∃ₛ tail16 : List (BitVec 8),
            ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
            ptsToU64 sretPtr .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
            RustVecU8Own m.Block (sretPtr + 8#64) .full pt ∗
            ptsTo (sretPtr + 32#64) .full tail16) := by
        refine Entails.trans ?_ (sepExists_intro _ pad16)
        refine pure_sepConj_intro_left ⟨hsret48, hpad16⟩ ?_
        refine Entails.trans (by rw [← hsret_pt]; sep_perm : _ ⊢
          ptsToU64 sretPtr .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
          ((ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
            ptsTo (sretPtr + 8#64) .full pt24) ∗ ptsTo (sretPtr + 32#64) .full pad16) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
          (ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 8#64) .full pt16 ∗
          ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pt8 0) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ∗
        (SessionStructureOwn m.Block statePtr .full
            { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 1348 ∗ Keep)) ?_
      exact sepConj_mono_left _ hres_pack
    · exact ⟨rfl, rfl, hpa, hsa⟩
  · exact ⟨htr264, ab0_off_bound hab (off := 372) (len := 264) (by omega),
      ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩

private theorem nb38_blk6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hk8 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 8
        [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
         .i64 sessType32, .i64 receiverPtr, .i64 msgType32]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1320 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32]
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 344 ∗
        RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) ∗
        ptsToUninit (ab 0 + 428#64) 792 ∗
        IdentityKeyAt (ab 0 + 1220#64) .full localIk ∗
        ptsToUninit (ab 0 + 1252#64) 96 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  dsimp only [RemoteIkResultOwn]; ir_exists pad22; ir_pure_left ⟨_, h22⟩
  ir_sep_rw [show IdentityKeyAt (ab 0 + 372#64 + 2#64) .full remoteIk =
      (⌜(ab 0 + 374#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo (ab 0 + 374#64) .full remoteIk.publicKey.bytes.toList) by
    dsimp only [IdentityKeyAt, PublicKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_pure_left _
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8
  let r5 := (rb.drop 23).take 8; let r6 := rb.getD 31 0#8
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
      ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1)
        (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8)
        (by simp [hrb32]) (by simp [hrb32])]
    have hb22 : (rb.drop 22).take 1 = [r4] := list_take1_drop rb 22 0#8 (by omega)
    have hb31 : rb.drop 31 = [r6] := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact list_take1_drop rb 31 0#8 (by omega)
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31]; rfl
  ir_sep_rw [hsp32]
  ir_alloca_split (ab 0 + 28#64), [296, 8, 1, 39]
  ir_alloca_split (ab 0 + 428#64), [488, 4, 2, 298]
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
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc,
        BitVec.reduceAdd]
    ir_sep_rw [h372_resplit]
    ir_steps
    simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
    have hpack_rik :
        (ptsToU32 (ab 0 + 28#64) .full (word32OfBytesLE r0 0) ∗
          ptsToU16 (ab 0 + 32#64) .full (word16OfBytesLE r1 0) ∗
          ptsToU8 (ab 0 + 34#64) .full ((word64OfBytesLE r2 0).truncate 8) ∗
          ptsToU64 (ab 0 + 35#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0) ∗
          ptsToU64 (ab 0 + 43#64) .full
            (BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 r4) ++
              word64OfBytesLE r3 0) >>> 8)) ∗
          ptsToU64 (ab 0 + 51#64) .full (word64OfBytesLE r5 0) ∗
          ptsToU8 (ab 0 + 59#64) .full r6) ⊢
        IdentityKeyAt (ab 0 + 28#64) .full remoteIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU16, ptsToU8, ptsToU64]
      rw [word64_trunc8 hr2, extr64_8_bytes hr3, leBytes32_word32_exact hr0,
        leBytes16_word16_exact hr1, leBytes64_word64_exact (by simp [hr2]),
        leBytes64_word64_exact (by simp [hr3]), leBytes64_word64_exact hr5]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 32) (by omega)) ?_
      have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++
          (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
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
        have heq1 : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++
            (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] =
            r0 ++ (r1 ++ (r2 ++ (r3 ++ ([r4] ++ (r5 ++ [r6]))))) := by
          simp only [List.append_assoc]
          rw [← List.append_assoc [r2.getD 0 0#8], hr2c,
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
    ir_call (nb38_hc_same_account m F K pops abortPre (ab 0 + 1220#64) receiverPtr (ab 0 + 28#64)
        senderPtr .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName
        senderDev32) with resW
    · ir_pure_left hresW
      ir_steps
      dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
      have hlik32 : localIk.publicKey.bytes.toList.length = 32 :=
        localIk.publicKey.bytes.toList_length
      have hrik32 : remoteIk.publicKey.bytes.toList.length = 32 :=
        remoteIk.publicKey.bytes.toList_length
      ir_alloca_reclaim (ab 0 + 28#64), 1320,
        [32, 264, 8, 1, 39, 1, 8, 47, 488, 4, 2, 298, 32, 96]
      have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
          isSameAccountBool localIk recipientName remoteIk senderName := by
        rw [hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
      exact IRReaches.conseq (by sep_perm)
        (hk8 (BitVec.zeroExtend 64 (resW.truncate 32)) hres_bool)
    · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem nb38_blk0_to_8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hk8 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 8
        [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
         .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
         .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32))]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1320 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1348 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [20, 8, 344, 56, 920]
  ir_steps
  ir_call (nb38_hc_local_ik m F K pops abortPre (ab 0 + 372#64) statePtr .full sd)
  · rw [hlik]
    dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · ir_enter
      let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      let l0 := lb.take 4; let l1 := (lb.drop 4).take 3; let l2 := (lb.drop 7).take 8
      let l3 := (lb.drop 15).take 8; let l4 := (lb.drop 23).take 8; let l5 := lb.getD 31 0#8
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
          ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8)
            (by simp [hlb32]) (by simp [hlb32]),
          ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8)
            (by simp [hlb32]) (by simp [hlb32])]
        have hb31 : lb.drop 31 = [l5] := by
          rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
          exact list_take1_drop lb 31 0#8 (by omega)
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl
      ir_sep_rw [hsp_l]
      ir_alloca_split (ab 0 + 428#64), [616, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]
      ir_steps
      have h373_re : (ptsToU32 (ab 0 + 373#64) .full (word32OfBytesLE l0 0) ∗
          ptsTo (ab 0 + 377#64) .full l1) =
          (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0)) := by
        dsimp only [ptsToU32]
        rw [leBytes32_word32_exact hl0, leBytes32_word32_exact (by simp [hlb32]),
          ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
          show l0 ++ l1 = lb.take 3 ++ (lb.drop 3).take 4 by
            dsimp only [l0, l1]
            have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
              rw [← List.take_append_drop 4 (lb.take 7), List.take_take,
                Nat.min_eq_left (by omega), List.drop_take]
            have h7' : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
              rw [← List.take_append_drop 3 (lb.take 7), List.take_take,
                Nat.min_eq_left (by omega), List.drop_take]
            rw [← h7, h7'],
          ptsTo_append (by simp [hlb32])]
        simp [hlb32]
      ir_sep_rw [h373_re]
      ir_steps
      rw [leBytes32_word32_exact hl0, show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
      simp only [show BitVec.ofInt 64 1220 = 1220#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd,
        trunc8_zext32]
      ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      ir_alloca_reclaim (ab 0 + 428#64), 792, [616, 8, 1, 167]
      have hpack_lik :
          (ptsTo (ab 0 + 1220#64) .full (lb.take 3) ∗
            ptsToU32 (ab 0 + 1223#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0) ∗
            ptsToU64 (ab 0 + 1227#64) .full (word64OfBytesLE l2 0) ∗
            ptsToU64 (ab 0 + 1235#64) .full (word64OfBytesLE l3 0) ∗
            ptsToU64 (ab 0 + 1243#64) .full (word64OfBytesLE l4 0) ∗
            ptsToU8 (ab 0 + 1251#64) .full l5) ⊢
          IdentityKeyAt (ab 0 + 1220#64) .full localIk := by
        dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64, ptsToU8]
        rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
          leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
        refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1220) (len := 32) (by omega)) ?_
        have hb31 : [l5] = lb.drop 31 := by
          rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
          exact (list_take1_drop lb 31 0#8 (by omega)).symm
        have hcat : lb.take 3 ++ (lb.drop 3).take 4 ++ l2 ++ l3 ++ l4 ++ [l5] = lb := by
          rw [hb31]; dsimp only [l2, l3, l4]
          simp only [List.append_assoc]
          rw [show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
            List.take_append_drop]
        have hjoin_all :
            (ptsTo (ab 0 + 1220#64) .full (lb.take 3) ∗
              ptsTo (ab 0 + 1223#64) .full ((lb.drop 3).take 4) ∗
              ptsTo (ab 0 + 1227#64) .full l2 ∗
              ptsTo (ab 0 + 1235#64) .full l3 ∗
              ptsTo (ab 0 + 1243#64) .full l4 ∗
              ptsTo (ab 0 + 1251#64) .full [l5]) =
            ptsTo (ab 0 + 1220#64) .full lb := by
          conv_rhs => rw [← hcat]
          simp only [← sepConj_assoc]
          rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
            ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
            ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
            ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4])]
        rw [hjoin_all]; exact Entails.rfl
      ir_sep_rw [hpack_lik]
      ir_call (nb38_hc_remote_ik m F K pops abortPre (ab 0 + 372#64) statePtr .full sd)
      · rw [hrem_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hrik, Except.map]
        have heval_eq : evalIsSelfSend sd recipientName senderName =
            isSameAccountBool localIk recipientName remoteIk senderName := by
          unfold evalIsSelfSend; rw [hlik, hrem_ne, hrik]; rfl
        dsimp only [RemoteIkResultOwn]; ir_exists pad22; ir_pure_left ⟨hb56, h22⟩
        ir_steps; ir_branch_bv hne
        · have hrepack : (ptsToU8 (ab 0 + 372#64) .full 0#8 ∗
              ptsToU8 (ab 0 + 372#64 + 1#64) .full 1#8 ∗
              IdentityKeyAt (ab 0 + 372#64 + 2#64) .full remoteIk ∗
              ptsTo (ab 0 + 372#64 + 34#64) .full pad22) ⊢
              RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) := by
            unfold RemoteIkResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad22)
            exact pure_sepConj_intro_left ⟨hb56, h22⟩ Entails.rfl
          ir_sep_rw [hrepack]
          exact IRReaches.conseq (by sep_perm)
            (nb38_blk6_ok m F K pops abortPre ab post _ hab statePtr sretPtr smPtr
              (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
              (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr dqS dqR localIk remoteIk
              senderName senderDev32 recipientName recipientDev32
              (fun sw hsw => IRReaches.conseq (by sep_perm)
                (hk8 sw (by rw [heval_eq]; exact hsw))))
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩

/-! ## 4. Stage 2a (`blk 8 → 9 → 22 → 30 → 31 → 45`) -/

private theorem nb38_blk30_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hk45 : ∀ pa1 sa1,
      pa - pops.callPhys ≤ pa1 → sa - pops.callSlots ≤ sa1 →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 45
        [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit sretPtr 48 ∗
          ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full
            (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
          ptsToUninit (ab 0 + 200#64) 4 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 80 ∗
          CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
          ptsToUninit (ab 0 + 444#64) 904 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa1 sa1 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 30
      [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 1056 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_open_inv (by unfold TripleRatchetOwn RatchetStateOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ⊢ _) as ⟨_, pad, _, hpad⟩
  rw [hsc]
  dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt]
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps; ir_branch_bv hne
  · exfalso; revert hne; decide
  · ir_enter
    let skBs := oldSc.ratchetKey.privateKey.bytes.toList
    let rkBs := keyToBytes32 tr.ratchet.rootKey
    have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
    have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
    have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
    have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
    have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
    have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 88#64) (bs := skBs) (n := 16) (by omega) (by omega)]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 156#64) (bs := rkBs) (n := 16) (by omega) (by omega)]
    ir_alloca_split (ab 0 + 292#64), [80, 72, 408, 32, 32, 432]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    simp only [BitVec.add_assoc]
    have h852_priv : ptsTo (ab 0 + 852#64) .full skBs ⊢
        PrivateKeyAt (ab 0 + 852#64) .full oldSc.ratchetKey.privateKey := by
      dsimp only [PrivateKeyAt]
      exact pure_sepConj_intro_left (ab0_off_bound hab (off := 852) (len := 32) (by omega))
        Entails.rfl
    have h88_re : (ptsTo (ab 0 + 88#64) .full (skBs.take 16) ∗
        ptsTo (ab 0 + 104#64) .full (skBs.drop 16)) = ptsTo (ab 0 + 88#64) .full skBs := by
      rw [ptsTo_join_step (by rw [hsk_t]; bv_omega) (by omega), List.take_append_drop]
    ir_sep_rw [h852_priv]; ir_sep_rw [h88_re]
    dsimp only [SmUnpacked]
    let Frm31 : SepProp :=
      ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full
        (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
      PublicKeyAt (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey ∗
      ptsTo (ab 0 + 88#64) .full skBs ∗ ChainKeyAt (ab 0 + 120#64) .full oldSc.chainKey ∗
      ptsTo (ab 0 + 156#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 172#64) .full (leBytes128 0#128) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
      ptsTo (ab 0 + 200#64) .full pad ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 444#64) 408 ∗
      ptsToUninit (ab 0 + 916#64) 432 ∗
      RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
      OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad ∗ Keep
    refine VDec.IR.wpOps_call0 (R := Frm31)
      (nb38_hc_create_chain m F K pops abortPre (ab 0 + 372#64) (ab 0 + 884#64)
        (smPtr + 0x38#64) (ab 0 + 852#64) .full dqSm .full rkBs sm.senderRatchetKey
        oldSc.ratchetKey.privateKey pa sa)
      (by
        dsimp only [abiCallSpecSret, rootKeyCreateChainSpec, VDec.IR.envGetList, VDec.IR.envGet,
          VDec.IR.Val.as64]
        refine Entails.trans (by dsimp only [Frm31]; sep_perm)
          (sepConj_mono_left Frm31 (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 884) (by omega), hrk32,
              ab0_off_bound hab (off := 884) (len := 32) (by omega),
              by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
              ab0_off_bound hab (off := 372) (len := 72) (by omega), hpa, hsa⟩ Entails.rfl))) ?_
    · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, rootKeyCreateChainSpec,
        VDec.IR.envGetList, VDec.IR.envGet, Frm31]
      rw [AtomSep.sepExists_sepConj_left]; ir_exists pa1
      rw [AtomSep.sepExists_sepConj_left]; ir_exists sa1
      ir_pure_left ⟨hpa1, hsa1⟩
      dsimp only [PrivateKeyAt]; ir_pure_left _
      ir_alloca_reclaim (ab 0 + 444#64), 904, [408, 32, 32, 432]
      rw [hcc1]
      dsimp only [CreateChainResultOwn]; ir_pure_left ⟨hb72, hrk1⟩
      ir_steps; ir_branch_bv hbit
      · have hrepack_sc : (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
            PublicKeyAt (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey ∗
            ptsTo (ab 0 + 88#64) .full skBs ∗ ChainKeyAt (ab 0 + 120#64) .full oldSc.chainKey) ⊢
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) := by
          dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine pure_sepConj_intro_left (ab0_off_bound hab (off := 52) (len := 104) (by omega)) ?_
          refine sepConj_mono_right _ ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (PublicKeyAt (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey ∗
              ptsTo (ab 0 + 88#64) .full skBs) ∗ ChainKeyAt (ab 0 + 120#64) .full oldSc.chainKey) ?_
          refine sepConj_mono_left _ (pure_sepConj_intro_left
            (ab0_off_bound hab (off := 56) (len := 64) (by omega))
            (sepConj_mono_right _ (pure_sepConj_intro_left
              (ab0_off_bound hab (off := 88) (len := 32) (by omega)) Entails.rfl)))
        have hrepack_cc : (ptsToU32 (ab 0 + 372#64) .full 0#32 ∗
            ptsTo (ab 0 + 376#64) .full rk1 ∗ ChainKeyAt (ab 0 + 408#64) .full recvCk) ⊢
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) := by
          dsimp only [CreateChainResultOwn]; refine pure_sepConj_intro_left ⟨hb72, hrk1⟩ ?_
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
        have hz32 : (ptsTo (ab 0 + 156#64) .full (leBytes128 0#128) ∗
            ptsTo (ab 0 + 172#64) .full (leBytes128 0#128)) =
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) := by
          rw [ptsTo_join_step (by simp [leBytes128, leBytes64]) (by decide)]; rfl
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_sep_rw [hrepack_sc]; ir_sep_rw [hrepack_cc]; ir_sep_rw [hz32]
        ir_sep_rw [reclaim_ptsTo (p := ab 0 + 200#64) (n := 4) hpad]
        exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) (hk45 pa1 sa1 hpa1 hsa1)
      · exfalso; revert hbit; decide

private theorem nb38_blk8_to_45_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hk45 : ∀ pa2 sa2,
      pa - 2 * pops.callPhys ≤ pa2 → sa - 2 * pops.callSlots ≤ sa2 →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 45
        [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit sretPtr 48 ∗
          ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full
            (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
          ptsToUninit (ab 0 + 200#64) 4 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 80 ∗
          CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
          ptsToUninit (ab 0 + 444#64) 904 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa2 sa2 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 8
      [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32]
      (ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 1320 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 28#64), [344, 264, 584, 32, 16, 80]
  ir_call (nb38_hc_tr_from m F K pops abortPre (ab 0 + 372#64) statePtr sd selfS pa sa hrc_ex)
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]
    dsimp only [TripleRatchetResultOwn]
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
        ptsTo_split2 (bs := (tr256.drop 16).drop 16) (n := 16)
          (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((tr256.drop 16).drop 16).drop 16) (n := 16)
          (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((tr256.drop 16).drop 16).drop 16).drop 16) (n := 16)
          (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16)
          (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := ((((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (((((((((((((tr256.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
          (n := 16) (by simp [htr256]) (by simp [htr256])]
      simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp256 (ab 0 + 380#64)]
    ir_steps
    ir_branch_bv heq
    · exfalso; rw [beq_iff_eq] at heq; exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · ir_enter
      ir_alloca_split (ab 0), [12, 4, 4]
      ir_alloca_split (ab 0 + 28#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 636#64), [8, 8, 4, 1, 3, 560]
      dsimp only [SmUnpacked]
      ir_steps; ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp256 (ab 0 + 36#64)).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 372#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 412#64), 936,
        [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3, 560, 16, 16, 16, 80]
      dsimp only [TripleRatchetOwn]; ir_pure_left hb264
      ir_call (nb38_hc_find_recv_ck m F K pops abortPre (ab 0 + 372#64) (ab 0 + 28#64)
          (smPtr + 56#64) .full dqSm tr.ratchet sm.senderRatchetKey)
      · have hrepack_tr : (RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
            RustVecU8Own m.Block (ab 0 + 28#64 + 176#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 28#64 + 200#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 28#64 + 232#64) .full tr.remoteIdentityKey) ⊢
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr := by
          unfold TripleRatchetOwn; exact pure_sepConj_intro_left hb264 Entails.rfl
        ir_sep_rw [hrepack_tr]
        rw [hfind]
        dsimp only [FindRecvChainKeyResultOwn]; ir_exists tail36; ir_pure_left ⟨_, ht36⟩
        ir_steps; ir_branch_bv hne
        · ir_enter
          ir_alloca_split (ab 0), [4, 8]
          ir_alloca_split (ab 0 + 412#64), [424, 16, 496]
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
              ptsTo_split2 (bs := (tail36.drop 4).drop 8) (n := 4)
                (by simp [ht36]) (by simp [ht36]),
              ptsTo_split2 (bs := ((tail36.drop 4).drop 8).drop 4) (n := 4)
                (by simp [ht36]) (by simp [ht36])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_rw [hsp36]
          simp only [BitVec.add_assoc]
          ir_steps; ir_branch_bv hne1
          · ir_alloca_reclaim (ab 0 + 292#64), 1056, [80, 4, 4, 8, 4, 4, 16, 424, 16, 496]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
              (nb38_blk30_ok m F K pops abortPre ab post
                (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ Keep) hab
                sretPtr statePtr smPtr msgType32
                (BitVec.zeroExtend 64 (word32OfBytesLE ((tail36.drop 16).take 4) 0))
                receiverPtr senderPtr dqSm tr oldSc rk1 recvCk sm smAddrs smPad pa1 sa1
                hsc hcc1 (by omega) (by omega)
                (fun pa2 sa2 hp2 hs2 => IRReaches.conseq (by sep_perm)
                  (hk45 pa2 sa2 (by omega) (by omega))))
          · exfalso; revert hne1; decide
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩

/-! ## 5. Stage 2b: DH Ratchet Step (`blk 45 → 46 → 52 → 61..71 → 75 → 24`, no eviction) -/

private theorem nb38_blk75_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64) (msgType32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32)
    (hk24 :
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := newRcs
          previousCounter := prevCtr }
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 656 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 75
      [.i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 104 ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 672 ∗
        ptsTo (ab 0 + 964#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 996#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1028#64) 128 ∗
        ptsTo (ab 0 + 1156#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1172#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1220#64) 128 ∗ Keep) := by
  ir_enter
  let npb := newPub.bytes.toList; let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key; let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  ir_sep_rw [ptsTo_split2 (p := ab 0 + 964#64) (bs := npb) (n := 16) (by omega) (by omega)]
  ir_sep_rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := nsb) (n := 16) (by omega) (by omega)]
  ir_alloca_split (ab 0 + 52#64), [4, 16, 16, 16, 16, 16, 4, 16]
  ir_alloca_split (ab 0 + 292#64), [368, 16, 16, 272]
  ir_alloca_split (ab 0 + 1028#64), [16, 32, 32, 16, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  have h128_1 := leBytes128_word128_exact (by simp [hnp32] : (npb.take 16).length = 16)
  have h128_2 := leBytes128_word128_exact (by simp [hnp32] : (npb.drop 16).length = 16)
  have h128_3 := leBytes128_word128_exact (by simp [hns32] : (nsb.take 16).length = 16)
  have h128_4 := leBytes128_word128_exact (by simp [hns32] : (nsb.drop 16).length = 16)
  have h128_5 := leBytes128_word128_exact
    (by simp [hsck32, leBytes32] : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16)
  have h128_6 := leBytes128_word128_exact (by simp [hsck32] : (sckb.take 16).length = 16)
  have h128_7 := leBytes128_word128_exact
    (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
  have h128_8 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
  rw [h128_1, h128_2, h128_3, h128_4, h128_5, h128_6, h128_7, h128_8]
  ir_sep_rw [reclaim_ptsTo (p := ab 0) (n := 4) (by rfl : (leBytes32 msgType32).length = 4)]
  ir_alloca_reclaim (ab 0 + 692#64), 656,
    [272, 16, 16, 16, 16, 16, 32, 32, 16, 32, 16, 16, 16, 16, 128]
  ir_materialize_uninit (ab 0 + 200#64) pad4 hpad4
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
    have hpk : (ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗
        ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ⊢ PublicKeyAt (ab 0 + 56#64) .full newPub := by
      dsimp only [PublicKeyAt]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 32) (by omega)) ?_
      rw [ptsTo_join_step (by simp [hnp32]) (by simp [hnp32]), List.take_append_drop]
      exact Entails.rfl
    have hsk : (ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗
        ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ⊢ PrivateKeyAt (ab 0 + 88#64) .full newPriv := by
      dsimp only [PrivateKeyAt]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 88) (len := 32) (by omega)) ?_
      rw [ptsTo_join_step (by simp [hns32]) (by simp [hns32]), List.take_append_drop]
      exact Entails.rfl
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
        (ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ∗
        (ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ∗
        (ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
          ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
          ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index))) ⊢
        OptSenderChainAt (ab 0 + 52#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) := by
      dsimp only [OptSenderChainAt, KeyPairAt]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 52) (len := 104) (by omega)) ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine sepConj_mono_right _ ?_
      refine Entails.trans (by sep_perm : _ ⊢ ((_ ∗ _) ∗ (_ ∗ _)) ∗ _)
        (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left
          (ab0_off_bound hab (off := 56) (len := 64) (by omega))
          (Entails.trans (sepConj_mono_left _ hpk) (sepConj_mono_right _ hsk))))
          (sepConj_mono_right _ hck))
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
          (ptsTo (ab 0 + 56#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ∗
          (ptsTo (ab 0 + 88#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ∗
          (ptsTo (ab 0 + 120#64) .full (sckb.take 16) ∗
            ptsToU32 (ab 0 + 136#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
            ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index))) ∗ _)
      (Entails.trans (sepConj_mono_left _ hosc) (by sep_perm))
  ir_sep_rw [hpack_tr]
  exact IRReaches.conseq (by sep_perm) hk24

set_option maxHeartbeats 800000 in
private theorem nb38_blk45_to_24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (rs1 : RatchetState)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hdh_some : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk))
    (htape32 : 32 ≤ tape.length)
    (hrcs_le4 : tr.ratchet.receiverChains.length ≤ 4)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true)
    (hk24 : ∀ pa' sa',
      pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr,
         .i64 statePtr]
        (ptsToUninit sretPtr 48 ∗
          ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs1 } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 656 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          m.Heap pa' sa' ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 45
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full
          (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
        ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 80 ∗
        CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
        ptsToUninit (ab 0 + 444#64) 904 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk1⟩; ir_pure_left _
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hsp_rk1 : ptsTo (ab 0 + 376#64) .full rk1 =
      (ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE (rk1.take 4) 0) ∗
        ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE ((rk1.drop 4).take 8) 0) ∗
        ptsTo (ab 0 + 388#64) .full ((rk1.drop 12).take 16) ∗
        ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE (rk1.drop 28) 0)) := by
    dsimp only [ptsToU32, ptsToU64]
    rw [leBytes32_word32_exact (by simp [hrk1]), leBytes64_word64_exact (by simp [hrk1]),
      leBytes32_word32_exact (by simp [hrk1])]
    rw [ptsTo_split2 (bs := rk1) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := rk1.drop 4) (n := 8) (by simp [hrk1]) (by simp [hrk1]),
      ptsTo_split2 (bs := (rk1.drop 4).drop 8) (n := 16) (by simp [hrk1]) (by simp [hrk1])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hsp_rck : (ptsTo (ab 0 + 408#64) .full rckb ∗ ptsToU32 (ab 0 + 440#64) .full recvCk.index) =
      (ptsTo (ab 0 + 408#64) .full (rckb.take 16) ∗
        ptsToU32 (ab 0 + 424#64) .full (word32OfBytesLE ((rckb.drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 428#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index)) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact (by simp [hrck32])]
    rw [ptsTo_split2 (bs := rckb) (n := 16) (by omega) (by omega),
      ptsTo_split2 (bs := rckb.drop 16) (n := 4) (by simp [hrck32]) (by simp [hrck32]),
      ptsTo_append (addr := ab 0 + 428#64) (by simp [hrck32, leBytes32]),
      show (rckb.drop 20).length = 12 by simp [hrck32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsp_rk1]; ir_sep_rw [hsp_rck]
  ir_alloca_split (ab 0 + 444#64),
    [472, 16, 4, 16, 12, 16, 48, 16, 80, 4, 8, 16, 4, 32, 32, 16, 16, 96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr128_1 := leBytes128_word128_exact (by simp [hrk1] : ((rk1.drop 12).take 16).length = 16)
  have hr128_2 := leBytes128_word128_exact
    (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
  have hr128_3 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
  rw [hr128_1, hr128_2, hr128_3]
  ir_alloca_reclaim (ab 0 + 372#64), 32, [4, 4, 8, 16]
  ir_steps
  ir_alloca_reclaim (ab 0 + 372#64), 32, [16, 16]
  ir_call (nb38_hc_coins_fill m F K pops abortPre dqTape (ab 0 + 372#64) nextPtr 32 tape)
  · rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    rw [hdraw, hmin]
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    ir_sep_rw [ptsTo_split_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32]
    ir_steps
    simp only [BitVec.add_assoc, and32_0xf8_clamp, bfm32_0_5_clamp]
    ir_sep_rw [clampScalar_merge_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := cl) (n := 16) (by omega) (by omega)]
    ir_alloca_reclaim (ab 0 + 1220#64), 32, [16, 16]
    simp only [BitVec.add_assoc]
    ir_steps
    ir_enter
    ir_alloca_split (ab 0 + 980#64), [16, 32]
    ir_alloca_reclaim (ab 0 + 964#64), 32, [16, 16]
    ir_call (nb38_hc_derive_pub m F K pops abortPre (ab 0 + 964#64) (ab 0 + 1220#64) .full cl)
    · ir_sep_rw [ptsTo_split2 (p := ab 0 + 1220#64) (bs := cl) (n := 16) (by omega) (by omega)]
      simp only [BitVec.add_assoc]
      ir_steps
      have hjoin_cl : (ptsTo (ab 0 + 1220#64) .full (cl.take 16) ∗
          ptsTo (ab 0 + 1236#64) .full (cl.drop 16)) = ptsTo (ab 0 + 1220#64) .full cl := by
        rw [ptsTo_join_step (by simp [hcl32]) (by simp [hcl32]), List.take_append_drop]
      simp only [BitVec.add_assoc]
      ir_sep_rw [hjoin_cl]
      ir_call (nb38_hc_x25519_drop m F K pops abortPre (ab 0 + 1220#64) cl)
      · let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
        have h996_priv : ptsTo (ab 0 + 996#64) .full cl ⊢
            PrivateKeyAt (ab 0 + 996#64) .full newPriv := by
          dsimp only [PrivateKeyAt, newPriv]
          exact pure_sepConj_intro_left (ab0_off_bound hab (off := 996) (len := 32) (by omega))
            Entails.rfl
        have h1124_rk1 : (ptsToU32 (ab 0 + 1124#64) .full (word32OfBytesLE (rk1.take 4) 0) ∗
            ptsToU64 (ab 0 + 1128#64) .full (word64OfBytesLE ((rk1.drop 4).take 8) 0) ∗
            ptsTo (ab 0 + 1136#64) .full ((rk1.drop 12).take 16) ∗
            ptsToU32 (ab 0 + 1152#64) .full (word32OfBytesLE (rk1.drop 28) 0)) =
            ptsTo (ab 0 + 1124#64) .full rk1 := by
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
        ir_sep_rw [h996_priv]; ir_sep_rw [h1124_rk1]
        ir_alloca_reclaim (ab 0 + 372#64), 72, [16, 16, 4, 16, 4, 16]
        ir_steps
        have h128_r1 := leBytes128_word128_exact (by simp [hrck32] : (rckb.take 16).length = 16)
        have h128_r2 := leBytes128_word128_exact
          (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)
        rw [h128_r1, h128_r2]
        dsimp only [SmUnpacked]
        let Frm46 : SepProp :=
          ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
          ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full
            (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
          ptsToUninit (ab 0 + 200#64) 4 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 444#64) 472 ∗
          ptsTo (ab 0 + 916#64) .full (rckb.take 16) ∗
          ptsToU32 (ab 0 + 932#64) .full (word32OfBytesLE ((rckb.drop 16).take 4) 0) ∗
          ptsTo (ab 0 + 936#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
          ptsToUninit (ab 0 + 952#64) 12 ∗ ptsTo (ab 0 + 964#64) .full (x25519Pubkey cl) ∗
          ptsTo (ab 0 + 1028#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
          ptsToUninit (ab 0 + 1044#64) 80 ∗
          ptsTo (ab 0 + 1156#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 1172#64) .full (rckb.take 16) ∗
          ptsToUninit (ab 0 + 1188#64) 32 ∗ ptsToUninit (ab 0 + 1220#64) 32 ∗
          ptsToUninit (ab 0 + 1252#64) 96 ∗
          ptsTo nextPtr dqTape (tape.take 32) ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
          RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
          RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
          OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
          ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
          ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
          ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
          ptsTo (smPtr + 0x71#64) dqSm smPad ∗ Keep
        refine VDec.IR.wpOps_call0 (R := Frm46)
          (nb38_hc_create_chain m F K pops abortPre (ab 0 + 372#64) (ab 0 + 1124#64)
            (smPtr + 0x38#64) (ab 0 + 996#64) .full dqSm .full rk1 sm.senderRatchetKey
            newPriv pa sa)
          (by
            dsimp only [abiCallSpecSret, rootKeyCreateChainSpec, VDec.IR.envGetList, VDec.IR.envGet,
              VDec.IR.Val.as64]
            refine Entails.trans (by dsimp only [Frm46]; sep_perm)
              (sepConj_mono_left Frm46 (pure_sepConj_intro_left
                ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1124) (by omega), hrk1,
                  ab0_off_bound hab (off := 1124) (len := 32) (by omega),
                  by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
                  ab0_off_bound hab (off := 372) (len := 72) (by omega),
                  by omega, by omega⟩ Entails.rfl))) ?_
        · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, rootKeyCreateChainSpec,
            VDec.IR.envGetList, VDec.IR.envGet, Frm46]
          rw [AtomSep.sepExists_sepConj_left]; ir_exists pa1
          rw [AtomSep.sepExists_sepConj_left]; ir_exists sa1
          ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PrivateKeyAt]; ir_pure_left _
          cases hcc2 : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
          | error err =>
            exfalso
            unfold evalDhRatchetStep at hdh_some
            rw [hsc] at hdh_some; dsimp only at hdh_some
            rw [hcc1] at hdh_some; dsimp only at hdh_some
            rw [dite_eq_left hraw32] at hdh_some
            dsimp only [newPriv] at hcc2; rw [hcc2] at hdh_some; cases hdh_some
          | ok pair2 =>
            rcases pair2 with ⟨rk2, sendCk⟩
            dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk2⟩; ir_pure_left _
            ir_steps; ir_branch_bv hne
            · ir_enter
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
              have hsp_rk2 : ptsTo (ab 0 + 376#64) .full rk2 =
                  (ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE (rk2.take 4) 0) ∗
                    ptsToU64 (ab 0 + 380#64) .full (word64OfBytesLE ((rk2.drop 4).take 8) 0) ∗
                    ptsTo (ab 0 + 388#64) .full ((rk2.drop 12).take 16) ∗
                    ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE (rk2.drop 28) 0)) := by
                dsimp only [ptsToU32, ptsToU64]
                rw [leBytes32_word32_exact (by simp [hrk2]), leBytes64_word64_exact (by simp [hrk2]),
                  leBytes32_word32_exact (by simp [hrk2])]
                rw [ptsTo_split2 (bs := rk2) (n := 4) (by omega) (by omega),
                  ptsTo_split2 (bs := rk2.drop 4) (n := 8) (by simp [hrk2]) (by simp [hrk2]),
                  ptsTo_split2 (bs := (rk2.drop 4).drop 8) (n := 16)
                    (by simp [hrk2]) (by simp [hrk2])]
                simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
              have hsp_sck : (ptsTo (ab 0 + 408#64) .full sckb ∗
                  ptsToU32 (ab 0 + 440#64) .full sendCk.index) =
                  (ptsTo (ab 0 + 408#64) .full (sckb.take 16) ∗
                    ptsToU32 (ab 0 + 424#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
                    ptsTo (ab 0 + 428#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) := by
                dsimp only [ptsToU32]; rw [leBytes32_word32_exact (by simp [hsck32])]
                rw [ptsTo_split2 (bs := sckb) (n := 16) (by omega) (by omega),
                  ptsTo_split2 (bs := sckb.drop 16) (n := 4) (by simp [hsck32]) (by simp [hsck32]),
                  ptsTo_append (addr := ab 0 + 428#64) (by simp [hsck32, leBytes32]),
                  show (sckb.drop 20).length = 12 by simp [hsck32]]
                simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
              ir_sep_rw [hsp_rk2]; ir_sep_rw [hsp_sck]
              ir_sep_rw [reclaim_ptsTo (p := ab 0 + 156#64) (n := 32)
                (by decide : (List.replicate 32 0#8).length = 32)]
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
                  show rk2.drop 28 = (rk2.drop 12).drop 16 by rw [List.drop_drop],
                  List.take_append_drop,
                  show rk2.drop 12 = (rk2.drop 4).drop 8 by rw [List.drop_drop],
                  List.take_append_drop, List.take_append_drop]
              ir_sep_rw [h156_rk2]
              ir_call (nb38_hc_pk_ser m F K pops abortPre (smPtr + 0x38#64) dqSm
                  sm.senderRatchetKey pa1 sa1) with serPtr serLen
              · dsimp only [BoxSliceRegsOwn]; ir_pure_left ⟨_, hserNz, hserBnd, hserLen⟩
                have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
                  unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
                rw [hser33] at hserLen hserBnd
                have hserLen33 : serLen = 33#64 := hserLen
                subst hserLen33
                ir_steps; ir_branch_bv hbit
                · ir_enter; ir_steps; ir_branch_bv hz33
                  · exfalso; revert hz33; decide
                  · ir_enter; ir_steps
                    ir_call (nb38_hc_no_alloc_shim m F K pops abortPre)
                    · ir_steps
                      ir_call (nb38_hc_alloc m F K pops abortPre 33 1
                          (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)) with newBuf
                      · ir_pure_left ⟨hnb_nz, _, hnb_bnd⟩
                        ir_steps; ir_branch_bv hnz_b
                        · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
                        · ir_enter; ir_steps
                          rw [hser33]; simp only [Nat.reduceEqDiff, ↓reduceIte]
                          ir_call (nb38_hc_memcpy m F K pops abortPre .full
                              sm.senderRatchetKey.serialize) with _mc
                          · ir_steps; ir_enter
                            have h916_rck : (ptsTo (ab 0 + 916#64) .full (rckb.take 16) ∗
                                ptsToU32 (ab 0 + 932#64) .full
                                  (word32OfBytesLE ((rckb.drop 16).take 4) 0) ∗
                                ptsTo (ab 0 + 936#64) .full
                                  (rckb.drop 20 ++ leBytes32 recvCk.index)) ⊢
                                ChainKeyAt (ab 0 + 916#64) .full recvCk := by
                              dsimp only [ChainKeyAt, ptsToU32]
                              refine pure_sepConj_intro_left
                                (ab0_off_bound hab (off := 916) (len := 36) (by omega)) ?_
                              rw [leBytes32_word32_exact (by simp [hrck32]),
                                ptsTo_append (addr := ab 0 + 936#64) (by simp [hrck32, leBytes32]),
                                show (rckb.drop 20).length = 12 by simp [hrck32],
                                show (ab 0 + 936#64) + 12#64 = ab 0 + 948#64 by bv_omega,
                                ← sepConj_assoc, ← sepConj_assoc,
                                ptsTo_join_step (by simp [hrck32]) (by simp [hrck32]),
                                ptsTo_join_step (by simp [hrck32]) (by simp [hrck32])]
                              have hcat : rckb.take 16 ++ (rckb.drop 16).take 4 ++ rckb.drop 20 =
                                  rckb := by
                                rw [List.append_assoc,
                                  show rckb.drop 20 = (rckb.drop 16).drop 4 by rw [List.drop_drop],
                                  List.take_append_drop, List.take_append_drop]
                              rw [hcat, show ab 0 + 916#64 + 32#64 = ab 0 + 948#64 by bv_omega]
                              exact Entails.rfl
                            ir_sep_rw [h916_rck]
                            ir_alloca_reclaim (ab 0 + 372#64), 72, [4, 4, 8, 16, 4, 16, 4, 16]
                            ir_alloca_split (ab 0 + 372#64), [32, 40]
                            ir_call (nb38_hc_ck_to_pb m F K pops abortPre (ab 0 + 372#64)
                                (ab 0 + 916#64) .full recvCk
                                (pa1 - mallocPhysCost 33 - mallocPhysCost 33)
                                (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33))
                            · let oldChs :=
                                tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
                              let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
                              let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
                              let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 -
                                mallocPhysCost 32
                              let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 -
                                mallocSlotsCost 32
                              let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else
                                oldSc.chainKey.index - 1#32
                              have hcont69 : ∀ (rcCap' : Nat) (rcBuf' : BitVec 64) (pa4 sa4 : Nat),
                                  oldChs.length < rcCap' → rcCap' < 2 ^ 63 →
                                  104 * rcCap' < 2 ^ 63 → rcBuf' ≠ 0#64 →
                                  rcBuf'.toNat % 8 = 0 →
                                  rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64 →
                                  pa3 - pops.callPhys ≤ pa4 → sa3 - pops.callSlots ≤ sa4 →
                                  IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre)
                                    ab post 69
                                    [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf,
                                     .i64 33#64, .i64 serPtr,
                                     .i32 (word32OfBytesLE ((sckb.drop 16).take 4) 0),
                                     .i64 (BitVec.zeroExtend 64
                                       (word32OfBytesLE ((rckb.drop 16).take 4) 0)),
                                     .i64 smPtr, .i64 sretPtr, .i64 statePtr]
                                    (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap') ∗
                                      ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
                                      ptsToU64 (ab 0 + 44#64) .full
                                        (BitVec.ofNat 64 oldChs.length) ∗
                                      ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
                                      ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * oldChs.length))
                                        (104 * (rcCap' - oldChs.length)) ∗
                                      m.Block rcBuf' (104 * rcCap') ∗
                                      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full
                                        (some (.ofChainKey recvCk)) ∗
                                      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗
                                      m.Block newBuf 33 ∗
                                      ptsTo serPtr .full sm.senderRatchetKey.serialize ∗
                                      m.Block serPtr 33 ∗
                                      ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                                      ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                                      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
                                      ptsToUninit (ab 0 + 16#64) 4 ∗
                                      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                                      ptsToUninit (ab 0 + 52#64) 104 ∗
                                      ptsTo (ab 0 + 156#64) .full rk2 ∗
                                      ptsToU64 (ab 0 + 188#64) .full
                                        (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
                                      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗
                                      ptsToUninit (ab 0 + 200#64) 4 ∗
                                      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                                      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                                      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                                      ptsToUninit (ab 0 + 292#64) 80 ∗
                                      ptsToUninit (ab 0 + 404#64) 560 ∗
                                      ptsTo (ab 0 + 964#64) .full newPub.bytes.toList ∗
                                      ptsTo (ab 0 + 996#64) .full newPriv.bytes.toList ∗
                                      ptsToUninit (ab 0 + 1028#64) 128 ∗
                                      ptsTo (ab 0 + 1156#64) .full
                                        (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
                                      ptsTo (ab 0 + 1172#64) .full (rckb.take 16) ∗
                                      ptsTo (ab 0 + 1188#64) .full
                                        (sckb.drop 20 ++ leBytes32 sendCk.index) ∗
                                      ptsTo (ab 0 + 1204#64) .full (sckb.take 16) ∗
                                      ptsToUninit (ab 0 + 1220#64) 128 ∗
                                      ptsToUninit sretPtr 48 ∗
                                      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
                                      CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
                                      m.Heap pa4 sa4 ∗ Keep) := by
                                intro rcCap' rcBuf' pa4 sa4 hlt_cap hc63' h104' hbnz' hbal' hbbnd'
                                  hpa4 hsa4
                                ir_enter
                                let elemPtr := rcBuf' + BitVec.ofNat 64 (104 * oldChs.length)
                                have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
                                  have h1 : (104 * oldChs.length) < 2 ^ 64 := by simp [oldChs]; omega
                                  have h2 : elemPtr.toNat = rcBuf'.toNat + 104 * oldChs.length := by
                                    dsimp only [elemPtr]
                                    rw [BitVec.toNat_add, ofNat64_toNat h1,
                                      Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hsplit_un : ptsToUninit elemPtr
                                      (104 * (rcCap' - oldChs.length)) =
                                    (ptsToUninit elemPtr 16 ∗ ptsToUninit (elemPtr + 16#64) 16 ∗
                                      ptsToUninit (elemPtr + 32#64) 16 ∗
                                      ptsToUninit (elemPtr + 48#64) 16 ∗
                                      ptsToUninit (elemPtr + 64#64) 8 ∗
                                      ptsToUninit (elemPtr + 72#64) 16 ∗
                                      ptsToUninit (elemPtr + 88#64) 16 ∗
                                      ptsToUninit
                                        (rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1)))
                                        (104 * (rcCap' - (oldChs.length + 1)))) := by
                                  have hrem : 104 * (rcCap' - oldChs.length) =
                                      104 + 104 * (rcCap' - (oldChs.length + 1)) := by omega
                                  have ha104 : elemPtr + BitVec.ofNat 64 104 =
                                      rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1)) := by
                                    dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_add, ofNat64_toNat (by omega),
                                      ofNat64_toNat (by decide), ofNat64_toNat (by omega),
                                      Nat.mod_eq_of_lt (by omega)]
                                    omega
                                  rw [hrem, ptsToUninit_add (by omega), ha104]
                                  rw [show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16)))))
                                    by decide]
                                  repeat rw [ptsToUninit_add (by omega)]
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                                ir_sep_rw [hsplit_un]
                                ir_open_inv (reloc_optChainKey m.Block .full
                                  (some (.ofChainKey recvCk)) (ab 0 + 372#64) (elemPtr + 72#64)
                                  (by bv_omega)) as ⟨ckBs, hckBs⟩
                                ir_sep_rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := ckBs) (n := 16)
                                  (by omega) (by omega)]
                                have hmadd_eq : rcBuf' + BitVec.ofNat 64 oldChs.length *
                                    BitVec.zeroExtend 64 104#32 = elemPtr := by
                                  dsimp only [elemPtr]; congr 1
                                  exact mul_104_bv (n := oldChs.length) (by simp [oldChs]; omega)
                                simp only [BitVec.add_assoc]
                                ir_steps; rw [hmadd_eq]; ir_steps; ir_branch_bv hz33'
                                · exfalso; revert hz33'; decide
                                · rw [leBytes128_word128_exact (by simp [hckBs]),
                                    leBytes128_word128_exact (by simp [hckBs])]
                                  have hck_join : (ptsTo (elemPtr + 72#64) .full (ckBs.take 16) ∗
                                      ptsTo (elemPtr + 88#64) .full (ckBs.drop 16)) =
                                      ptsTo (elemPtr + 72#64) .full ckBs := by
                                    rw [ptsTo_join_step (by simp [hckBs]) (by simp [hckBs]),
                                      List.take_append_drop]
                                  ir_sep_rw [hck_join]
                                  ir_sep_rw [sepImp_mp (ptsTo (elemPtr + 72#64) .full ckBs)
                                    (OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full
                                      (some (.ofChainKey recvCk)))]
                                  have hpack_ch :
                                      (ptsToU64 elemPtr .full 33#64 ∗
                                        ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                        ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                        ptsTo newBuf .full sm.senderRatchetKey.serialize ∗
                                        m.Block newBuf 33 ∗
                                        ptsToU64 (elemPtr + 24#64) .full 0#64 ∗
                                        ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                        ptsToU64 (elemPtr + 40#64) .full 0#64 ∗
                                        ptsToU64 (elemPtr + 48#64) .full 0#64 ∗
                                        ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                        ptsToU64 (elemPtr + 64#64) .full 0#64 ∗
                                        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full
                                          (some (.ofChainKey recvCk))) ⊢
                                      ProtoChainOwn m.Block elemPtr .full newCh := by
                                    dsimp only [ProtoChainOwn, newCh,
                                      ProtoChainData.ofReceiverChain, newRc]
                                    refine pure_sepConj_intro_left helem_bnd ?_
                                    have hsrk : (ptsToU64 elemPtr .full 33#64 ∗
                                        ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                        ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                        ptsTo newBuf .full sm.senderRatchetKey.serialize ∗
                                        m.Block newBuf 33) ⊢
                                        RustVecU8Own m.Block elemPtr .full
                                          sm.senderRatchetKey.serialize := by
                                      dsimp only [RustVecU8Own]
                                      refine Entails.trans ?_ (sepExists_intro _ 33)
                                      refine Entails.trans ?_ (sepExists_intro _ newBuf)
                                      refine pure_sepConj_intro_left
                                        ⟨by omega, by omega, by decide, hnb_nz, by omega⟩ ?_
                                      rw [hser33]
                                      simp only [Nat.sub_self, AtomSep.ptsToUninit_zero,
                                        emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]
                                      sep_perm
                                    have hpriv : (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗
                                        ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                        ptsToU64 (elemPtr + 40#64) .full 0#64) ⊢
                                        RustVecU8Own m.Block (elemPtr + 24#64) .full [] := by
                                      dsimp only [RustVecU8Own]
                                      refine Entails.trans ?_ (sepExists_intro _ 0)
                                      refine Entails.trans ?_ (sepExists_intro _ 1#64)
                                      refine pure_sepConj_intro_left
                                        ⟨by bv_omega, by decide, by decide, by decide, by decide⟩ ?_
                                      simp only [List.length_nil, ↓reduceIte, sepConj_emp,
                                        BitVec.add_assoc, BitVec.reduceAdd]
                                      exact Entails.rfl
                                    have hmks : (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗
                                        ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                        ptsToU64 (elemPtr + 64#64) .full 0#64) ⊢
                                        VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full [] := by
                                      dsimp only [VecProtoMessageKeyOwn]
                                      refine Entails.trans ?_ (sepExists_intro _ 0)
                                      refine Entails.trans ?_ (sepExists_intro _ 8#64)
                                      refine pure_sepConj_intro_left
                                        ⟨by bv_omega, by decide, by decide, by decide,
                                          by decide, by decide, by decide⟩ ?_
                                      simp only [List.length_nil, ↓reduceIte, sepConj_emp,
                                        BitVec.add_assoc, BitVec.reduceAdd]
                                      exact Entails.rfl
                                    refine Entails.trans (by sep_perm : _ ⊢
                                        (ptsToU64 elemPtr .full 33#64 ∗
                                          ptsToU64 (elemPtr + 8#64) .full newBuf ∗
                                          ptsToU64 (elemPtr + 16#64) .full 33#64 ∗
                                          ptsTo newBuf .full sm.senderRatchetKey.serialize ∗
                                          m.Block newBuf 33) ∗
                                        (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗
                                          ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
                                          ptsToU64 (elemPtr + 40#64) .full 0#64) ∗
                                        (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗
                                          ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
                                          ptsToU64 (elemPtr + 64#64) .full 0#64) ∗
                                        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full
                                          (some (.ofChainKey recvCk))) ?_
                                    exact Entails.trans (sepConj_mono_left _ hsrk)
                                      (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hpriv)
                                        (sepConj_mono_right _ (sepConj_mono_left _ hmks))))
                                  ir_sep_rw [hpack_ch]
                                  ir_sep_rw [protoChainSlice_append_singleton m.Block oldChs rcBuf'
                                    newCh (by omega)]
                                  ir_alloca_reclaim (ab 0 + 372#64), 32, [16, 16]
                                  ir_enter
                                  ir_sep_rw [reclaim_ptsTo (p := serPtr) (n := 33) hser33]
                                  ir_call (nb38_hc_dealloc m F K pops abortPre serPtr 33 pa4 sa4)
                                  · ir_steps
                                    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
                                    let appendedChs := oldChs ++ [newCh]
                                    have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain =
                                        appendedChs := by
                                      simp [appendedRcs, appendedChs, oldChs, newCh]
                                    have happ_len : appendedChs.length = oldChs.length + 1 := by
                                      simp [appendedChs]
                                    have hle5 : appendedChs.length ≤ 5 := by
                                      simp [appendedChs, oldChs]; omega
                                    have hlen1 : BitVec.ofNat 64 oldChs.length + OfNat.ofNat 1 =
                                        BitVec.ofNat 64 appendedChs.length := by
                                      rw [happ_len]; bv_omega
                                    rw [hlen1]
                                    have hrs1_eq : { tr.ratchet with
                                        rootKey := bytesToKey32 rk2
                                        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                                        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
                                        previousCounter := prevCtr } = rs1 := by
                                      unfold evalDhRatchetStep at hdh_some
                                      rw [hsc] at hdh_some; dsimp only at hdh_some
                                      rw [hcc1] at hdh_some; dsimp only at hdh_some
                                      rw [dite_eq_left hraw32] at hdh_some
                                      dsimp only [newPriv] at hcc2; rw [hcc2] at hdh_some
                                      dsimp only at hdh_some; rw [hevict] at hdh_some
                                      simp only [↓reduceIte, Option.some.injEq,
                                        Prod.mk.injEq] at hdh_some
                                      exact hdh_some.1
                                    have hdrop_map :
                                        (appendedRcs.drop (appendedRcs.length - 5)).map
                                          ProtoChainData.ofReceiverChain =
                                        appendedChs.drop (appendedChs.length - 5) := by
                                      rw [List.map_drop, happ_map,
                                        show appendedChs.length = appendedRcs.length by
                                          simp [appendedChs, appendedRcs, oldChs]]
                                    ir_enter; ir_steps; ir_branch_bv hlt6
                                    · have hdrop0 : appendedChs.drop (appendedChs.length - 5) =
                                          appendedChs := by
                                        rw [Nat.sub_eq_zero_of_le hle5, List.drop_zero]
                                      have hpack_v : (ptsToU64 (ab 0 + 28#64) .full
                                          (BitVec.ofNat 64 rcCap') ∗
                                          ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
                                          ptsToU64 (ab 0 + 44#64) .full
                                            (BitVec.ofNat 64 appendedChs.length) ∗
                                          ProtoChainSliceOwn m.Block rcBuf' .full appendedChs ∗
                                          ptsToUninit
                                            (rcBuf' + BitVec.ofNat 64 (104 * (oldChs.length + 1)))
                                            (104 * (rcCap' - (oldChs.length + 1))) ∗
                                          m.Block rcBuf' (104 * rcCap')) ⊢
                                          VecProtoChainOwn m.Block (ab 0 + 28#64) .full
                                            ((appendedRcs.drop (appendedRcs.length - 5)).map
                                              .ofReceiverChain) := by
                                        rw [hdrop_map, hdrop0, ← happ_len]
                                        dsimp only [VecProtoChainOwn]
                                        refine Entails.trans ?_ (sepExists_intro _ rcCap')
                                        refine Entails.trans ?_ (sepExists_intro _ rcBuf')
                                        refine pure_sepConj_intro_left
                                          ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega),
                                            by omega, hc63', h104', hbnz', hbal', hbbnd'⟩ ?_
                                        have hcne : rcCap' ≠ 0 := by omega
                                        simp only [hcne, ↓reduceIte, happ_len]; sep_perm
                                      ir_sep_rw [hpack_v]
                                      ir_alloca_reclaim (ab 0 + 292#64), 672, [80, 32, 560]
                                      exact IRReaches.conseq (by sep_perm)
                                        (nb38_blk75_ok m F K pops abortPre ab post _ hab smPtr
                                          sretPtr statePtr receiverPtr senderPtr
                                          (msgType32.truncate 32)
                                          { tr with ratchet :=
                                            { tr.ratchet with previousCounter := sm.counter } }
                                          newPub newPriv rk2 sendCk recvCk
                                          (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2
                                          (by
                                            dsimp only
                                            have htr_eq :
                                                ({ tr with ratchet :=
                                                  { { tr.ratchet with
                                                      previousCounter := sm.counter } with
                                                    rootKey := bytesToKey32 rk2
                                                    senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                                                    receiverChains :=
                                                      appendedRcs.drop (appendedRcs.length - 5)
                                                    previousCounter := prevCtr } } :
                                                  TripleRatchet (List (BitVec 8))) =
                                                { tr with ratchet := rs1 } := by
                                              rw [← hrs1_eq]
                                            rw [htr_eq]
                                            exact IRReaches.conseq (by sep_perm)
                                              (hk24 pa4 sa4 (by omega) (by omega))))
                                    · exfalso
                                      have hnot : ¬((BitVec.ofNat 64 appendedChs.length).toNat < 6) := by
                                        intro h
                                        exact absurd (by simpa [BitVec.lt_def] using h)
                                          (by simpa using hlt6)
                                      rw [ofNat64_toNat (by omega)] at hnot; omega
                              dsimp only [VecProtoChainOwn]
                              ir_exists rcCap; ir_exists rcBuf
                              ir_pure_left ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
                              ir_pure_left _
                              ir_steps
                              have hrecl_old : (ptsToU32 (ab 0 + 52#64) .full 1#32 ∗
                                  ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
                                  ptsTo (ab 0 + 88#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
                                  ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
                                  ptsToU32 (ab 0 + 152#64) .full oldSc.chainKey.index) ⊢
                                  |==> ptsToUninit (ab 0 + 52#64) 104 := by
                                dsimp only [ptsToU32]
                                have h1 := oldSc.ratchetKey.publicKey.bytes.toList_length
                                have h2 := oldSc.ratchetKey.privateKey.bytes.toList_length
                                have h3 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by
                                  simp [keyToBytes32]
                                rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
                                  ptsTo_join_step (by simp [leBytes32]) (by simp [leBytes32, h1]),
                                  ptsTo_join_step (by simp [leBytes32, h1])
                                    (by simp [leBytes32, h1, h2]),
                                  ptsTo_join_step (by simp [leBytes32, h1, h2])
                                    (by simp [leBytes32, h1, h2, h3]),
                                  ptsTo_join_step (by simp [leBytes32, h1, h2, h3])
                                    (by simp [leBytes32, h1, h2, h3, leBytes32])]
                                exact reclaim_ptsTo (by simp [leBytes32, h1, h2, h3])
                              have hrecl_916 : ChainKeyAt (ab 0 + 916#64) .full recvCk ⊢
                                  |==> ptsToUninit (ab 0 + 916#64) 36 := by
                                dsimp only [ChainKeyAt, ptsToU32]
                                refine pure_sepConj_elim_left fun _ => ?_
                                rw [ptsTo_join_step (by simp) (by simp [leBytes32])]
                                exact reclaim_ptsTo (by simp [leBytes32])
                              ir_branch_bv hne_cap
                              · ir_sep_rw [hrecl_old]; ir_sep_rw [hrecl_916]
                                ir_alloca_reclaim (ab 0 + 404#64), 560, [40, 472, 36, 12]
                                ir_alloca_reclaim (ab 0 + 1028#64), 128, [16, 80, 32]
                                ir_alloca_reclaim (ab 0 + 1220#64), 128, [32, 96]
                                have hold_len : oldChs.length = tr.ratchet.receiverChains.length :=
                                  List.length_map ..
                                have hlt_c : oldChs.length < rcCap := by
                                  have hne' : oldChs.length ≠ rcCap := fun heq => by
                                    simp [oldChs] at heq; simp [heq] at hne_cap
                                  dsimp only [oldChs] at hne' ⊢; omega
                                have hcnz : rcCap ≠ 0 := by omega
                                have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) =
                                    ab 0 + 36#64 := by bv_omega
                                have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) =
                                    ab 0 + 44#64 := by bv_omega
                                have h1204_n : ab 0 + (OfNat.ofNat 1188 + OfNat.ofNat 16) =
                                    ab 0 + 1204#64 := by bv_omega
                                simp only [hcnz, ↓reduceIte, zext64_trunc32, BitVec.add_assoc,
                                  h36_n, h44_n, h1204_n]
                                refine IRReaches.conseq (Entails.trans ?_
                                    (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                  (hcont69 rcCap rcBuf pa3 sa3 hlt_c hcap63 h104 hbnz hbal hbbnd
                                    (by omega) (by omega))
                                dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub,
                                  List.Vector.toList]; sep_perm
                              · have hold_len : oldChs.length = tr.ratchet.receiverChains.length :=
                                  List.length_map ..
                                have heq_c : oldChs.length = rcCap := by
                                  have hbv : BitVec.ofNat 64 tr.ratchet.receiverChains.length =
                                      BitVec.ofNat 64 rcCap := by simpa [List.length_map] using hne_cap
                                  have ht := congrArg BitVec.toNat hbv
                                  rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
                                  omega
                                ir_enter
                                ir_sep_rw [hrecl_old]; ir_sep_rw [hrecl_916]
                                ir_alloca_reclaim (ab 0 + 404#64), 560, [40, 472, 36, 12]
                                ir_alloca_reclaim (ab 0 + 1028#64), 128, [16, 80, 32]
                                ir_alloca_reclaim (ab 0 + 1220#64), 128, [32, 96]
                                have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) =
                                    ab 0 + 36#64 := by bv_omega
                                have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) =
                                    ab 0 + 44#64 := by bv_omega
                                have h1204_n : ab 0 + (OfNat.ofNat 1188 + OfNat.ofNat 16) =
                                    ab 0 + 1204#64 := by bv_omega
                                simp only [BitVec.add_assoc, h36_n, h44_n, h1204_n]
                                have hrcCap_le : rcCap ≤ 1000 := by omega
                                have h36_eq : ab 0 + 36#64 = (ab 0 + 28#64) + 8#64 := by bv_omega
                                have h36_eq' : ab 0 + OfNat.ofNat 36 = (ab 0 + 28#64) + 8#64 := by
                                  bv_omega
                                by_cases hcz : rcCap = 0
                                · have hold_nil : oldChs = [] :=
                                    List.eq_nil_of_length_eq_zero (by omega)
                                  subst hcz; rw [h36_eq]
                                  have hwrap0 : (if (0 : Nat) = 0 then emp else
                                      ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
                                      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length))
                                        (104 * (0 - oldChs.length)) ∗ m.Block rcBuf (104 * 0)) ⊢
                                      (if (0 : Nat) = 0 then emp else ptsTo rcBuf .full [] ∗
                                        ptsToUninit (rcBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                                          (104 * 0 - ([] : List (BitVec 8)).length) ∗
                                        m.Block rcBuf (104 * 0)) := Entails.rfl
                                  ir_sep_rw [hwrap0]
                                  ir_call (nb38_hc_grow_chain m F K pops abortPre (ab 0 + 28#64)
                                      rcBuf 0 [] pa3 sa3 (by omega))
                                  · ir_exists newCap; ir_exists newBuf; ir_exists pa4; ir_exists sa4
                                    ir_pure_left ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd',
                                      hpa4, hsa4⟩
                                    have hnil_sl : ptsTo newBuf .full [] ⊢
                                        ProtoChainSliceOwn m.Block newBuf .full oldChs := by
                                      rw [hold_nil]; dsimp only [ProtoChainSliceOwn]
                                      rw [ptsTo_nil]; exact Entails.rfl
                                    ir_sep_rw [hnil_sl]
                                    rw [show ([] : List (BitVec 8)).length = 104 * oldChs.length by
                                        simp [hold_nil],
                                      show 104 * newCap - 104 * oldChs.length =
                                        104 * (newCap - oldChs.length) by omega]
                                    ir_steps
                                    simp only [zext64_trunc32, BitVec.add_assoc, h36_n,
                                      ↓reduceIte, emp_sepConj]
                                    refine IRReaches.conseq (Entails.trans ?_
                                        (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                      (hcont69 newCap newBuf pa4 sa4 (by omega) hnc63 hnc104 hnb_nz'
                                        hnb_al' hnb_bnd' hpa4 hsa4)
                                    dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub,
                                      List.Vector.toList]; sep_perm
                                  · exact ⟨rfl, ab0_align8 hab (by decide) (by omega),
                                      ab0_off_bound hab (off := 28) (len := 16) (by omega),
                                      by decide, by decide, by decide, by omega, by omega⟩
                                · simp only [hcz, ↓reduceIte]
                                  ir_open_inv (ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf)
                                    as ⟨usedBs, B_used, husedLen, hpack_used⟩
                                  have hrem_eq : 104 * (rcCap - oldChs.length) =
                                      104 * rcCap - usedBs.length := by omega
                                  rw [← husedLen, hrem_eq, h36_eq']
                                  ir_call (nb38_hc_grow_chain m F K pops abortPre (ab 0 + 28#64)
                                      rcBuf rcCap usedBs pa3 sa3 hrcCap_le)
                                  · ir_exists newCap; ir_exists newBuf; ir_exists pa4; ir_exists sa4
                                    ir_pure_left ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd',
                                      hpa4, hsa4⟩
                                    ir_sep_rw [hpack_used newBuf (by omega)]
                                    rw [husedLen,
                                      show 104 * newCap - 104 * oldChs.length =
                                        104 * (newCap - oldChs.length) by omega]
                                    ir_steps
                                    simp only [zext64_trunc32, BitVec.add_assoc, h36_n]
                                    refine IRReaches.conseq (Entails.trans ?_
                                        (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                                      (hcont69 newCap newBuf pa4 sa4 (by omega) hnc63 hnc104 hnb_nz'
                                        hnb_al' hnb_bnd' hpa4 hsa4)
                                    dsimp only [SmUnpacked, oldChs, prevCtr, pa3, sa3, newPub,
                                      List.Vector.toList]; sep_perm
                                  · exact ⟨rfl, ab0_align8 hab (by decide) (by omega),
                                      ab0_off_bound hab (off := 28) (len := 16) (by omega),
                                      by decide, by omega, by omega, by omega, by omega⟩
                            · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega),
                                by omega, by omega⟩
                      · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide,
                          by omega, by omega⟩
                · exfalso; revert hbit; decide
              · exact ⟨rfl, by omega, by omega⟩
            · exfalso; revert hne; decide
      · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1220) (len := 32) (by omega)⟩
    · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 964) (len := 32) (by omega),
        ab0_off_bound hab (off := 1220) (len := 32) (by omega)⟩
  · exact ⟨rfl, by decide, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩

/-! ## 6. Stage 3 & 4 (`Natural/Bug38` Site: `blk 24 → 25 → 35..38 → (39) → 40..43 → 29`) -/

set_option maxRecDepth 65536 in
private theorem nb38_blk40_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt)
    (pt : List (BitVec 8)) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hsalt : recvKeyToSalt? spqrKey = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
        recipientName recipientDev32
      pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 40
      [.i64 mkgPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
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
        ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
        ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
        ptsTo (ab 0 + 1044#64) .full q0 ∗ ptsTo (ab 0 + 1060#64) .full q1 ∗
        ptsTo (ab 0 + 1076#64) .full q2 ∗ ptsTo (ab 0 + 1092#64) .full q3 ∗
        ptsToUninit (ab 0 + 1108#64) 16 ∗
        OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrKey ∗
        ptsToUninit (ab 0 + 1148#64) 72 ∗ ptsToUninit (ab 0 + 1220#64) 128 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep) := by
  have hsm_pack : SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ smPad)
    rw [pure_eq_emp ⟨hsm120, hsmPad⟩, emp_sepConj]; exact Entails.rfl
  ir_enter
  ir_alloca_split (ab 0 + 372#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 1220#64), [84, 44]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
    leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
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
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) ∗ _) ?_
    rw [← hsp_mkg64, ← hp4_eq]
    dsimp only [MessageKeyGenValOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega), hp4, ht52⟩, emp_sepConj]
    have hv : (ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap)) ⊢ RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ mkgCap)
      refine Entails.trans ?_ (sepExists_intro _ mkgPtr)
      rw [pure_eq_emp ⟨ab0_off_bound hab (off := 380) (len := 24) (by omega), hmkg_le, hmkg_63,
          hmkg_nz, if hc : mkgCap = 0 then hc ▸ Nat.le_of_lt mkgPtr.isLt else hmkg_bnd hc⟩,
        emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
       ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
       ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
       (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
         ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
         m.Block mkgPtr mkgCap)) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hv)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  ir_sep_rw [hmkg_pack]
  ir_alloca_reclaim (ab 0 + 1044#64), 80, [16, 16, 16, 16, 16]
  ir_call (nb38_hc_mkg_gen m F K pops abortPre (ab 0 + 372#64) (ab 0 + 1124#64)
    (ab 0 + 1220#64) (.seed mkg) spqrKey salt pa3 sa3 hvm)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_alloca_split (ab 0 + 372#64), [48, 40]
    ir_steps
    ir_sep_rw [hsm_pack]
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
      recipientName recipientDev32
    have hser_some : serAddrs ≠ none := by
      have hs := serializeProtocolAddresses_isSome senderDev32 recipientDev32 hsnd_sid hrcp_sid
      intro hn; simp [serAddrs, hn] at hs
    let Frm40 : SepProp :=
      ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 420#64) 40 ∗
      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
      ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
      ptsToUninit (ab 0 + 1044#64) 80 ∗ ptsToUninit (ab 0 + 1124#64) 24 ∗
      ptsToUninit (ab 0 + 1148#64) 72 ∗
      ptsTo (ab 0 + 1220#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (ab 0 + 1284#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (ab 0 + 1300#64) .full mks.counter ∗ ptsToUninit (ab 0 + 1304#64) 44 ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ Keep
    refine VDec.IR.wpOps_call0 (R := Frm40)
      (nb38_hc_verify_mac m F K pops abortPre (ab 0 + 372#64) smPtr senderPtr receiverPtr
        (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1252#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 hvm
        (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩))
      (by
        dsimp only [abiCallSpecSret, signalMessageVerifyMacSpec, VDec.IR.envGetList,
          VDec.IR.envGet, VDec.IR.Val.as64]
        refine Entails.trans (by dsimp only [Frm40]; sep_perm)
          (sepConj_mono_left Frm40 (pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ab0_align8 hab (by decide) (by omega),
              ab0_off_bound hab (off := 372) (len := 48) (by omega),
              ab0_off_bound hab (off := 1252) (len := 32) (by omega),
              hsm_ser_lo, hsm_ser_hi, hsm_addrs,
              ⟨fun h0 => absurd h0 hsender_nz, fun hn => absurd hn hser_some⟩,
              by omega, by omega⟩ Entails.rfl))) ?_
    · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, signalMessageVerifyMacSpec,
        VDec.IR.envGetList, VDec.IR.envGet, Frm40]
      rw [AtomSep.sepExists_sepConj_left]; ir_exists pa5
      rw [AtomSep.sepExists_sepConj_left]; ir_exists sa5
      ir_pure_left ⟨hpa5, hsa5⟩
      rw [hmac]
      simp only [↓reduceIte, ResultNeg2AnyErrOwn]
      ir_exists macPad; ir_pure_left ⟨_, _, hmacPad⟩
      ir_steps; ir_branch_bv hne_mac
      · exfalso
        have : (LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word + 2#64 : BitVec 64) = 0#64 := by decide
        exact absurd this
          (by simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hne_mac)
      · ir_enter; ir_steps; ir_branch_bv hbit0
        · exfalso; revert hbit0; decide
        · -- blk 42: aes_256_cbc_decrypt
          ir_enter
          ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smP7, hsm120', hsmP7⟩
          ir_open_inv (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)
            as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
          ir_alloca_split (ab 0 + 916#64), [24, 104]
          simp only [BitVec.add_assoc, BitVec.reduceAdd,
            show BitVec.ofNat 64 (8 + 1) = 9#64 from rfl]
          ir_steps
          let Frm42 : SepProp :=
            ptsToUninit sretPtr 48 ∗
            ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
            ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            ptsToU64 (ab 0 + 372#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
            ptsToU8 (ab 0 + 380#64) .full 1#8 ∗ ptsTo (ab 0 + 381#64) .full macPad ∗
            ptsToUninit (ab 0 + 420#64) 40 ∗ ptsToUninit (ab 0 + 460#64) 232 ∗
            ptsToUninit (ab 0 + 692#64) 36 ∗ ptsToUninit (ab 0 + 728#64) 188 ∗
            ptsToUninit (ab 0 + 940#64) 104 ∗ ptsToUninit (ab 0 + 1044#64) 80 ∗
            ptsToUninit (ab 0 + 1124#64) 24 ∗ ptsToUninit (ab 0 + 1148#64) 72 ∗
            ptsTo (ab 0 + 1252#64) .full (keyToBytes32 mks.macKey) ∗
            ptsToU32 (ab 0 + 1300#64) .full mks.counter ∗
            ptsToUninit (ab 0 + 1304#64) 44 ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
            ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
            ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
            ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
              ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
              ptsTo ctPtr dqSm sm.ciphertext) -∗
              RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
            RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
            ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
            ptsTo (smPtr + 0x71#64) dqSm smP7 ∗ SpqrOnceStorageInv pl ∗ Keep
          refine VDec.IR.wpOps_call0 (R := Frm42)
            (nb38_hc_aes_dec m F K pops abortPre (ab 0 + 916#64) ctPtr (ab 0 + 1220#64)
              (ab 0 + 1284#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
              (blockToBytesLE mks.iv) pa5 sa5)
            (by
              dsimp only [abiCallSpecSret, aes256CbcDecryptSpec, VDec.IR.envGetList,
                VDec.IR.envGet, VDec.IR.Val.as64]
              refine Entails.trans (by dsimp only [Frm42]; sep_perm)
                (sepConj_mono_left Frm42 (pure_sepConj_intro_left
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    by simp [keyToBytes32], by simp [blockToBytesLE],
                    hct63, hsm_ct, hct_lt, by omega, by omega⟩ Entails.rfl))) ?_
          · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, aes256CbcDecryptSpec,
              VDec.IR.envGetList, VDec.IR.envGet, Frm42]
            rw [AtomSep.sepExists_sepConj_left]; ir_exists pa6
            rw [AtomSep.sepExists_sepConj_left]; ir_exists sa6
            ir_pure_left ⟨hpa6, hsa6⟩
            have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
                ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                ptsTo ctPtr dqSm sm.ciphertext ∗
                ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                  ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                  ptsTo ctPtr dqSm sm.ciphertext) -∗
                  RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
                RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
                PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
                OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
                ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
                ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
                ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
                ptsTo (smPtr + 0x71#64) dqSm smP7) ⊢
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
              dsimp only [SignalMessageOwn]
              refine Entails.trans ?_ (sepExists_intro _ smP7)
              rw [pure_eq_emp ⟨hsm120', hsmP7⟩, emp_sepConj]
              refine Entails.trans (by sep_perm : _ ⊢
                (((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                   ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                   ptsTo ctPtr dqSm sm.ciphertext) -∗
                   RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
                 (ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
                  ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
                  ptsTo ctPtr dqSm sm.ciphertext)) ∗ _) ?_
              exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (by sep_perm)
            ir_sep_rw [hsm_repack]
            ir_sep_rw [reclaim_messageKeys_84 ab mks]
            ir_alloca_reclaim (ab 0 + 372#64), 544, [8, 1, 39, 40, 232, 36, 188]
            ir_alloca_reclaim (ab 0 + 940#64), 408, [104, 80, 24, 72, 84, 44]
            dsimp only [AesCbcDecResultOwn]
            rw [haes]; dsimp only
            rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
            ir_steps; ir_branch_bv hneg1
            · exfalso
              have : BitVec.ofNat 64 sm.ciphertext.length + 1#64 = 0#64 := by
                simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
              have hne0 := ofNat64_add_one_ne_zero hct63
              simp [this] at hne0
            · -- blk 43 -> nb38_blk29_ok (tr.pqrState UNCHANGED!)
              ir_enter
              ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
              ir_sep_rw [ptsToU64_pair_eq (ab 0 + 916#64)
                (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              ir_alloca_split (ab 0 + 292#64), [40, 16, 8, 16]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              have h128_out := leBytes128_word128_exact
                (by simp [leBytes64] :
                  (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16)
              rw [h128_out,
                ← ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              have htr'_pack : (RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                  RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                  IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                  IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
                  TripleRatchetOwn m.Block (ab 0 + 28#64) .full
                    { tr with ratchet := rs2, pqrState := tr.pqrState } := by
                dsimp only [TripleRatchetOwn]
                refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264)
                  (by omega)) ?_
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
              have hpt_pack : (ptsToU64 (ab 0 + 332#64) .full
                    (BitVec.ofNat 64 sm.ciphertext.length) ∗
                  ptsToU64 (ab 0 + 340#64) .full outPtr ∗
                  ptsToU64 (ab 0 + 348#64) .full (BitVec.ofNat 64 pt.length) ∗
                  m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
                  ptsToUninit (outPtr + BitVec.ofNat 64 pt.length)
                    (sm.ciphertext.length - pt.length)) ⊢
                  RustVecU8Own m.Block (ab 0 + 332#64) .full pt := by
                dsimp only [RustVecU8Own]
                refine Entails.trans ?_ (sepExists_intro _ sm.ciphertext.length)
                refine Entails.trans ?_ (sepExists_intro _ outPtr)
                rw [pure_eq_emp ⟨ab0_off_bound hab (off := 332) (len := 24) (by omega),
                  by omega, hct63, hout_nz, hout_bnd⟩, emp_sepConj]
                have hct_nz : sm.ciphertext.length ≠ 0 := by omega
                simp only [hct_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
              ir_sep_rw [htr'_pack]; ir_sep_rw [hpt_pack]
              ir_alloca_reclaim (ab 0), 28, [4, 8, 8, 8]
              ir_alloca_reclaim (ab 0 + 356#64), 992, [16, 544, 16, 8, 408]
              exact IRReaches.conseq (by sep_perm)
                (nb38_blk29_ok m F K pops abortPre ab post _ sretPtr statePtr
                  { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 pt pa6 sa6 hab hsret48
                  (by omega) (by omega)
                  (sepExists_elim fun pa7 => sepExists_elim fun sa7 =>
                    pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ =>
                      Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                        (hret_ok pa7 sa7 (by omega) (by omega))))
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 1124) (len := 24) (by omega),
      ab0_off_bound hab (off := 1220) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h),
      (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

set_option maxRecDepth 65536 in
private theorem nb38_blk38_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt)
    (pt : List (BitVec 8)) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
        recipientName recipientDev32
      pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 38
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 mkgPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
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
        ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
        ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
        ptsTo (ab 0 + 1044#64) .full q0 ∗ ptsTo (ab 0 + 1060#64) .full q1 ∗
        ptsTo (ab 0 + 1076#64) .full q2 ∗ ptsTo (ab 0 + 1092#64) .full q3 ∗
        ptsToUninit (ab 0 + 1108#64) 112 ∗
        ptsToU64 (ab 0 + 1220#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (ab 0 + 1228#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 1236#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        OptVecU8Own m.Block (ab 0 + 1244#64) .full spqrOut.key ∗
        ptsToUninit (ab 0 + 1268#64) 80 ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
            (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap) ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1244#64) (ab 0 + 1124#64)
    (ab0_off_bound hab (off := 1124) (len := 24) (by omega))) as ⟨pq24, hpq24⟩
  let lenBs := leBytes64 (BitVec.ofNat 64 spqrOut.state.length)
  let sp0 := lenBs ++ pq24.take 8
  let sp1 := pq24.drop 8
  have hsp0 : sp0.length = 16 := by simp [sp0, lenBs, leBytes64, hpq24]
  have hsp1 : sp1.length = 16 := by simp [sp1, hpq24]
  have h1236_sp : (ptsToU64 (ab 0 + 1236#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      ptsTo (ab 0 + 1244#64) .full pq24) =
      (ptsTo (ab 0 + 1236#64) .full sp0 ∗ ptsTo (ab 0 + 1252#64) .full sp1) := by
    dsimp only [ptsToU64, sp0, sp1, lenBs]
    rw [ptsTo_split2 (p := ab 0 + 1244#64) (bs := pq24) (n := 8) (by omega) (by omega),
      ← sepConj_assoc,
      ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, hpq24])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [h1236_sp]
  ir_alloca_split (ab 0 + 728#64), [12, 32, 144]
  ir_alloca_split (ab 0 + 1108#64), [16, 16, 8, 72]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  rw [leBytes128_word128_exact hsp0, leBytes128_word128_exact hsp1]
  have h740_resplit : (ptsTo (ab 0 + 740#64) .full sp0 ∗ ptsTo (ab 0 + 756#64) .full sp1) =
      (ptsTo (ab 0 + 740#64) .full lenBs ∗
        ptsTo (ab 0 + 748#64) .full (pq24.take 16) ∗
        ptsToU64 (ab 0 + 764#64) .full (word64OfBytesLE (pq24.drop 16) 0)) := by
    dsimp only [ptsToU64]
    rw [leBytes64_word64_exact (by simp [hpq24]),
      ptsTo_join_step (by rw [hsp0]; bv_omega) (by simp [hsp0, hsp1]),
      show sp0 ++ sp1 = lenBs ++ pq24 by
        dsimp only [sp0, sp1]; rw [List.append_assoc, List.take_append_drop],
      ptsTo_append (by simp [lenBs, leBytes64, hpq24]),
      show lenBs.length = 8 by simp [lenBs, leBytes64],
      ptsTo_split2 (p := ab 0 + 740#64 + 8#64) (bs := pq24) (n := 16) (by omega) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [h740_resplit]
  ir_steps
  rw [leBytes128_word128_exact (by simp [hpq24] : (pq24.take 16).length = 16)]
  have hpq_pack : (ptsTo (ab 0 + 1124#64) .full (pq24.take 16) ∗
      ptsToU64 (ab 0 + 1140#64) .full (word64OfBytesLE (pq24.drop 16) 0)) =
      ptsTo (ab 0 + 1124#64) .full pq24 := by
    dsimp only [ptsToU64]
    rw [leBytes64_word64_exact (by simp [hpq24]),
      ptsTo_join_step (by simp [hpq24]) (by simp [hpq24]), List.take_append_drop]
  ir_branch_bv hspz
  · ir_sep_rw [hpq_pack]
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 1124#64) .full pq24)
      (OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrOut.key)]
    ir_alloca_reclaim (ab 0 + 728#64), 188, [12, 8, 16, 8, 144]
    ir_alloca_reclaim (ab 0 + 1220#64), 128, [8, 8, 16, 16, 80]
    have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
    simp only [hc0, ↓reduceIte, emp_sepConj]
    exact IRReaches.conseq (by sep_perm)
      (nb38_blk40_ok m F K pops abortPre ab post Keep hab
        msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr
        dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32 recipientName recipientDev32
        mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut.key salt pt pa3 sa3
        hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
        hvm hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
        hsalt hmac haes hpa3 hsa3 hret_ok)
  · ir_sep_rw [hpq_pack]
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 1124#64) .full pq24)
      (OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrOut.key)]
    ir_alloca_reclaim (ab 0 + 728#64), 188, [12, 8, 16, 8, 144]
    ir_alloca_reclaim (ab 0 + 1220#64), 128, [8, 8, 16, 16, 80]
    have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
    simp only [hcnz, ↓reduceIte]
    ir_enter
    ir_sep_rw [reclaim_vec_backing hspqr_le (hspqr_bnd hcnz)]
    ir_steps
    ir_call (nb38_hc_dealloc m F K pops abortPre spqrPtr spqrCap pa3 sa3)
    · ir_steps
      exact IRReaches.conseq (by sep_perm)
        (nb38_blk40_ok m F K pops abortPre ab post Keep hab
          msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr
          dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32 recipientName
          recipientDev32 mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut.key salt pt pa3 sa3
          hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
          hvm hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq
          hsp_mkg64 hsalt hmac haes hpa3 hsa3 hret_ok)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
private theorem nb38_blk24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)
    (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8)) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState) (spqrOut : Recv)
    (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hcmk_allow : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hcmk_ok : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet =
      (.ok mkg, rs2))
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
        recipientName recipientDev32
      pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys +
      mallocPhysCost sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots +
      mallocSlotsCost sm.ciphertext.length ≤ sa)
    (hret_ok : ∀ pa' sa',
      pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys +
        mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots +
        mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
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
        ptsToUninit (ab 0 + 692#64) 656 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym37 : (nb38Callees m F K pops abortPre).symAddr 37 =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
    rw [← hvt115]; exact BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  ir_enter
  ir_alloca_split (ab 0 + 692#64), [16, 4, 16, 188, 8, 8, 8, 24, 8, 8, 8, 360]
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
    rw [leBytes32_word32_exact hck_m4,
      ptsTo_append (addr := ab 0 + 712#64) (by simp [hckb32, leBytes32]),
      show (ckb.drop 20).length = 12 by simp [hckb32],
      show ab 0 + 712#64 + 12#64 = ab 0 + 724#64 by bv_omega,
      show ab 0 + 692#64 + 32#64 = ab 0 + 724#64 by bv_omega]
    have hjoin32 : (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
        ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) = ptsTo (ab 0 + 692#64) .full ckb := by
      rw [← sepConj_assoc,
        ptsTo_join_step (by rw [hck_t16]; bv_omega) (by omega),
        ptsTo_join_step (by simp [hck_t16, hck_m4]) (by simp [hck_t16, hck_m4, hckb32])]
      rw [List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
        ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) ∗
      ptsTo (ab 0 + 724#64) .full (leBytes32 ck.index)) ?_
    rw [hjoin32]; exact Entails.rfl
  ir_sep_rw [hck_pack]
  ir_call (nb38_hc_addr_fmt m F K pops abortPre senderPtr (ab 0 + 964#64) (ab 0 + 916#64)
    (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    dqS senderName senderDev32 pa sa) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 916#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_alloca_reclaim (ab 0 + 660#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 292#64), 400, [368, 32]
      ir_alloca_split (ab 0 + 292#64), [80, 88, 232]
      ir_alloca_reclaim (ab 0 + 940#64), 408, [24, 24, 360]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      simp only [BitVec.add_assoc]
      have hne_pan_mk : (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType
          tr.ratchet).1 ≠ .error .panic := by rw [hcmk_ok]; intro h; cases h
      have hemp_add : emp ⊢
          (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 =
              .error .panic then abortPre else emp) := by
        simp only [hne_pan_mk, ↓reduceIte]; exact Entails.rfl
      refine VDec.IR.wpOps_conseq (Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono_left _ hemp_add)) ?_
      ir_call (nb38_hc_consume_mk m F K pops abortPre (ab 0 + 372#64) (ab 0 + 28#64)
        (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey
        ck sm.counter msgType fmtBytes pa1 sa1 hcmk_allow)
      · simp only [hcmk_ok]
        have hne_pan : Except.ok mkg ≠
            (Except.error SignalProtocolError.panic :
              Except SignalProtocolError MessageKeyGenerator) := fun h => nomatch h
        simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
        rw [AtomSep.sepExists_sepConj_left]; ir_exists pa2
        rw [AtomSep.sepExists_sepConj_left]; ir_exists sa2
        ir_pure_left ⟨hpa2, hsa2⟩
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 :=
          pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk_ok
        ir_steps; ir_branch_bv hne2
        · ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
              RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ⊢ _)
            as ⟨mkgCap, mkgPtr, _, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
          let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++
            leBytes32 mkg.counter ++ tail52.take 4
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
              ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16)
                (by simp [ht52]) (by simp [ht52])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
            rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
              ptsTo_join_step (by simp [leBytes64, leBytes32])
                (by simp [leBytes64, leBytes32, ht52])]
          ir_sep_rw [hsp_mkg64]
          have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 =
              ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
            dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
          ir_sep_rw [hp4_eq]
          ir_alloca_reclaim (ab 0 + 12#64), 8, [4, 4]
          ir_alloca_split (ab 0 + 940#64), [104, 32, 32, 112, 32, 96]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
            leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
          have hblk37 : IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 37
              [.i64 smPtr, .i64 mkgPtr, .i64 (BitVec.zeroExtend 64 1#32),
               .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
               .i64 sretPtr, .i64 statePtr]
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
                ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
                ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
                ptsTo (ab 0 + 1044#64) .full q0 ∗ ptsTo (ab 0 + 1060#64) .full q1 ∗
                ptsTo (ab 0 + 1076#64) .full q2 ∗ ptsTo (ab 0 + 1092#64) .full q3 ∗
                ptsToUninit (ab 0 + 1108#64) 112 ∗
                ptsToUninit (ab 0 + 1220#64) 48 ∗ ptsToUninit (ab 0 + 1268#64) 80 ∗
                (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
                  ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length)
                    (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap) ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
                CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
            ir_enter; ir_steps
            dsimp only [CliHwStorageInv, SmUnpacked]
            have hsp_npan : !(recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState
                sm.pqRatchet).isPanic = true := by rw [hrecv_ok]; rfl
            ir_call (nb38_hc_spqr_recv m F K pops abortPre (ab 0 + 204#64) smPtr (ab 0 + 1220#64)
              .full dqSm tr.pqrState sm.pqRatchet pa2 sa2)
            · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
              rw [hrecv_ok]
              dsimp only [SpqrRecvResultOwn]; ir_pure_left _
              ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
                  RustVecU8Own m.Block (ab 0 + 1220#64) .full spqrOut.state ⊢ _)
                as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
              ir_steps; ir_branch_bv hneg1
              · exfalso
                have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
                  simpa [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] using hneg1
                have hne0 := ofNat64_add_one_ne_zero hspqr_63
                simp [this] at hne0
              · exact IRReaches.conseq (by dsimp only [SmUnpacked]; simp only [BitVec.add_assoc]; sep_perm)
                  (nb38_blk38_ok m F K pops abortPre ab post Keep hab
                    msgType32 smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr
                    dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32 recipientName
                    recipientDev32 mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut spqrCap salt pt pa3 sa3
                    hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct
                    hsnd_sid hrcp_sid hvm hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz
                    (fun _ => hmkg_bnd) hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
                    hspqr_le hspqr_63 hspqr_nz (fun _ => hspqr_bnd) hsalt hmac haes
                    (by omega) (by omega)
                    (fun pa' sa' hpa' hsa' => hret_ok pa' sa' (by omega) (by omega)))
            · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
                ab0_align8 hab (by decide) (by omega),
                ab0_off_bound hab (off := 204) (len := 24) (by omega),
                hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1220) (by omega),
                ab0_align8 hab (by decide) (by omega),
                ab0_off_bound hab (off := 1220) (len := 48) (by omega),
                hpqr_len, hpqr_val, hsm_pqr, hsp_npan, hspqr_term, by omega, by omega⟩
          ir_branch_bv hfmtz
          · ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 916#64), 128, [8, 8, 8, 104]
            ir_alloca_reclaim (ab 0 + 1220#64), 128, [16, 16, 96]
            ir_alloca_split (ab 0 + 1220#64), [48, 80]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
            subst hc0; have hnil : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil, ptsTo_nil]; simp only [↓reduceIte, emp_sepConj]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk37
          · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
            simp only [hcnz, ↓reduceIte]
            ir_enter
            ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
            ir_alloca_reclaim (ab 0 + 916#64), 128, [8, 8, 8, 104]
            ir_alloca_reclaim (ab 0 + 1220#64), 128, [16, 16, 96]
            ir_alloca_split (ab 0 + 1220#64), [48, 80]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
            ir_steps
            ir_call (nb38_hc_dealloc m F K pops abortPre fmtPtr fmtCap pa2 sa2)
            · ir_steps; exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hblk37
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, rfl, by simp,
          by rw [show (BitVec.zeroExtend 64 (msgType32.truncate 32)).truncate 8 =
            msgType32.truncate 8 by bv_omega]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 88) (by omega),
          by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 964) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 916) (len := 24) (by omega),
      Or.inr rfl, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

/-! ## 7. Full `IRFnOk` Assembly & Headline `AbiCallOk` Theorems -/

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
  simp only [VDec.Lift.packArgsAux, Option.some.injEq] at h
  subst h
  refine ⟨v0, v1, v2, v3, v4, v5, v6, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]

private theorem serializeProtocolAddresses_trunc8_zext32
    (sName : List (BitVec 8)) (sDev32 : BitVec 32)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32) :
    serializeProtocolAddresses uuidTryParse sName ((sDev32.truncate 8).zeroExtend 32)
      rName ((rDev32.truncate 8).zeroExtend 32) =
    serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32 := by
  unfold serializeProtocolAddresses
  have hs : ((sDev32.truncate 8).zeroExtend 32).truncate 8 = sDev32.truncate 8 := by bv_omega
  have hr : ((rDev32.truncate 8).zeroExtend 32).truncate 8 = rDev32.truncate 8 := by bv_omega
  simp only [hs, hr]

private theorem nb38_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (hno_exc : pops.allowSampleNttExcuse = false)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = false := by rfl) :
    VDec.IR.IRFnOkAllocaBoundsMod16 natBug38TryDecryptHints.layout.allocaOffs
      natBug38TryDecryptIR (nb38Callees m F K pops abortPre)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [nb38_allocas_eq]
  cases hpk : VDec.Lift.packArgsAux {} 0 7 args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb =>
    rcases packArgsAux_eq_some_7 args rb hpk with
      ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rx0, rx1, rx2, rx3, rx4, rx5, rx6⟩
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]
    dsimp only [Option.elim, tryDecryptWithStateSpec]
    ir_pure_left ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
      hsm_nz, hsm_al, hsm_addrs, hbd, htdp, hpa_tot, hsa_tot⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3
    rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hbd with
      ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
    rcases hpred _ _ _ _ _ _ _ _ htdp with
      ⟨hmt_pk, ⟨localIk, hlik⟩, hrem_ne, ⟨remoteIk, hrik⟩,
       tr, oldSc, rk1, recvCk, rs1, mkg, rs2, spqrOut, salt, pt,
       htr, hfind, hrcs_le4, hsc, hcc1, hdh_some, hcmk_ok, hrecv_ok, hsalt, hmac0, haes⟩
    rw [serializeProtocolAddresses_trunc8_zext32] at hmac0
    have hres_ok : evalTryDecryptWithState F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape =
        .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
          (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }) := by
      unfold evalTryDecryptWithState; dsimp only
      rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdh_some]; dsimp only
      simp only [hcmk_ok]; rw [hrecv_ok]; dsimp only; rw [hsalt]; dsimp only
      rw [hmac0, hcommit]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes]
    have hpan_f : (evalTryDecryptWithState F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [hres_ok]; rfl
    refine IRReaches.conseq
      (by rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]; exact Entails.rfl) ?_
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    refine IRReaches.change_tailPost_of_noTailCall
      (tailPost1 := fun retVals =>
        VDec.Lift.abiCallPost
          (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr
            receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
            senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
          [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr,
           .i64 v5, .i64 sessType] 0 retVals ∗
        ptsToUninit (ab 0) 1348)
      (by decide) ?_
    refine IRReaches.conseq (by sep_perm)
      (nb38_blk0_to_8_ok m F K pops abortPre ab _ _ hab sretPtr statePtr senderPtr receiverPtr
        smPtr v5 sessType dqS dqR sd localIk remoteIk senderName senderDev32 recipientName
        recipientDev32 hlik_len hrik_len hlik hrem_ne hrik fun selfW hself => ?_)
    have hrc_ex : (∃ tr', pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr') →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain :=
      fun ⟨tr', htr'⟩ => (htr_all _ tr' htr').1
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [show (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = v5.truncate 8 by bv_omega]
      exact h5
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (nb38_blk8_to_45_ok m F K pops abortPre ab _ _ hab statePtr selfW sretPtr smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (v5.truncate 32)) senderPtr dqSm sd
        (evalIsSelfSend sd recipientName senderName) tr oldSc rk1 recvCk sm smAddrs smPad
        physAvail slotsAvail hself htr hfind hsc hcc1
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex fun pa2 sa2 hpa2 hsa2 => ?_)
    rcases htr_all _ tr htr with
      ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, _, hseed_lt, htape32_fn, hspqr_term_ok,
       hvm, _, hcmk_allow, _, hcmk_dh⟩
    have htape32 : 32 ≤ tape.length := htape32_fn hfind
    have hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet := by
      rcases hspqr_term_ok with he | ht
      · rw [hno_exc] at he; cases he
      · exact ht
    refine IRReaches.conseq (by sep_perm)
      (nb38_blk45_to_24_ok m F K pops abortPre ab _ _ hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr nextPtr
        dqSm dqTape tr oldSc rk1 recvCk rs1 sm smAddrs smPad tape pa2 sa2 hsc hcc1 hdh_some
        htape32 hrcs_le4
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega) hevict fun pa3 sa3 hpa3 hsa3 => ?_)
    have hch_ok' : ChainsOk rs1 := hdh_ok rs1 recvCk hdh_some
    have hseed_lt' : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 :=
      dhRatchetStep_seed_len_lt hseed_lt hdh_some
    have hmfj' : rs1.maxForwardJumps ≤ 25000 := by
      have hmfj0 := hmfj rfl
      unfold evalDhRatchetStep at hdh_some
      rw [hsc] at hdh_some; dsimp only at hdh_some; rw [hcc1] at hdh_some; dsimp only at hdh_some
      have h32 : (tape.take 32).length = 32 := by simp [htape32]
      rw [dite_eq_left h32] at hdh_some
      cases hc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
      | error _ => rw [hc2] at hdh_some; cases hdh_some
      | ok p2 =>
        rcases p2 with ⟨rk2, sck⟩
        simp only [hc2, Option.some.injEq, Prod.mk.injEq] at hdh_some
        rw [← hdh_some.1]; exact hmfj0
    have hmt_zext2 : (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (v5.truncate 32)).truncate 32)).truncate 8 =
        messageTypeByte msgType := by rw [zext64_trunc32]; exact hmt_zext
    exact IRReaches.conseq (by sep_perm)
      (nb38_blk24_ok m F K pops abortPre ab _ (CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))
        hab hvt115 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (v5.truncate 32)).truncate 32))
        smPtr sretPtr statePtr receiverPtr senderPtr dqS dqR dqSm { tr with ratchet := rs1 } recvCk
        (pops.trSessionAfter sd) sm smAddrs smPad msgType senderName senderDev32 recipientName
        recipientDev32 mkg rs2 spqrOut salt pt pa3 sa3
        hmt_zext2 hsret48 hsend_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs
        hsm_pqr hsm_ct hsnd_sid hrcp_sid hch_ok' hmfj' hpqr_len hpqr_val hspqr_term hvm hcmk_allow
        (hcmk_dh hfind rs1 recvCk msgType hdh_some) hseed_lt' hcmk_ok hrecv_ok hsalt hmac0 haes
        (by dsimp [tryDecryptPhysCost] at hpa_tot; omega)
        (by dsimp [tryDecryptSlotsCost] at hsa_tot; omega)
        (fun pa' sa' hpa' hsa' => by
          dsimp only [VDec.Lift.abiCallPost, tryDecryptWithStateSpec]
          rw [hres_ok]; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
              SessionStructureOwn m.Block statePtr .full
                { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
                  (pops.trSessionAfter sd) with
                  pendingPreKey := none, pendingKyberPreKey := none } ∗
              ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
              ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
              CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ ptsToUninit (ab 0) 1348)
            (sepConj_mono_left _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa')
          refine Entails.trans ?_ (sepExists_intro _ (nextPtr + 32#64))
          refine Entails.trans ?_ (sepExists_intro _ (tape.drop 32))
          rw [pure_eq_emp ⟨by dsimp [tryDecryptPhysCost] at hpa_tot ⊢; omega,
            by dsimp [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩, emp_sepConj]
          exact Entails.rfl))

/-- Headline `AbiCallOk` contract for `Natural/Bug38`'s mutated
`libsignal_cli_handshake::try_decrypt_with_state<Coins>`, using only the 3-atom
`NatBug38TryDecryptLoadedCtx` under `natBug38TryDecryptPred`. -/
theorem natBug38_try_decrypt_with_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (hno_exc : pops.allowSampleNttExcuse = false)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = false := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr natBug38TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
        smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    natBug38TryDecryptAtom natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR
    (nb38Callees m F K pops abortPre)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    7 0 (nb38Mcs m pops)
    (nb38_ctx_code hctx) natBug38TryDecrypt_decompiled natBug38TryDecrypt_all64
    rfl rfl rfl
    (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, nb38Mcs,
          natBug38TryDecryptHints]; omega)
    {}
    (nb38_callees_ok m F K pops abortPre hpl hctx hrt hm pext hfmt_ok hmlkem)
    (nb38_ir_ok m F K pops abortPre hvt115 hpred hno_exc sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by dsimp [nb38Mcs]; omega))

/-- Vacuous `.whisper` discharge for the mutated `libsignal_cli_ratchet::try_decrypt_with_state`
monomorphization: `natBug38TryDecryptPred` restricts `msgType = .preKey`, so any `.whisper`
precondition is immediately contradictory. -/
theorem natBug38_ratchet_try_decrypt_vacuous {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (addr : BitVec 64)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit addr ctx
      (LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.tryDecryptWithStateSpec m F K pops abortPre
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs .whisper sessType senderName senderDev32 recipientName recipientDev32
        tape physAvail slotsAvail) := by
  intro rb cap _ _
  dsimp only [LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.tryDecryptWithStateSpec]
  have hpull : ∀ (A B C D : SepProp) (P : Prop),
      (A ∗ B ∗ C ∗ ⌜P⌝ ∗ D) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D) := fun _ _ _ _ _ => by sep_perm
  refine Reaches.mono_pre (hpull _ _ _ _ _) (Reaches.pure_left fun h => ?_)
  have hpk := (hpred _ _ _ _ _ _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  cases hpk

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt
