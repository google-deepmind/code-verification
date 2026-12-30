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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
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
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.VDec.CliV5TryDecryptHsDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# `try_decrypt_with_state<Coins>` ProofLib V5 End-to-End Proof (`Cli.HandshakeTryDecrypt`)

Verifies `libsignal_protocol::session_management::try_decrypt_with_state::<Coins>`
(`tryDecryptWithStateAtom`, 824 instructions) on its sharded ProofLib V5 L2 IR
(`GeneratedLean.VDec.CliV5TryDecryptHsDecomp`) via `ProofLib.Arm64.V5` + `ProofLib.IPM`,
exposing `try_decrypt_with_state_of_narrow_ctx`, `try_decrypt_with_state_hrm_ok`, and
`try_decrypt_with_state_of_sdeps` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  Reaches regsOwn StackBelow
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_mp ptsTo_append ptsTo_nil ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers pers_dup affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (ptsToUninit_merge ptsTo_reclaim ptsTo_reclaim_len)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5TryDecryptHsDecomp (
  cliTryDecryptHs_cc cliTryDecryptHs_ccTable cliTryDecryptHs_hints
  cliTryDecryptHs_l2 cliTryDecryptHs_lowerSoundWith
)
open VerifiedLibraries.MuslRust (
  memmoveAtom memcpyUninitSpec memmoveInBufSpec memmove_in_buf_sym_ok
)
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
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator SignalProtocolError
  aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv Error spqrDeps spqrHkdfWith recv recvKeyToSalt? recv_key_valid
)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_f338034f43cf1bed19add95adef97012_54Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  str1_1_off3d5Atom str1_1_off2faAtom str1_1_off89Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcDecResultOwn aes256CbcDecryptSpec aesDecFailedErrAtom aesDecBadLenErrAtom
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
  ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  ProtoMessageKeyData VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx SampleNttExcuseCtx reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses spqrRecvSym spqrErrorFmtSym BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn CreateChainResultOwn
  MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn SpqrErrorOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec privateKeyDerivePubBytesSpec identityKeyIsSameAccountSpec
  signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto
  rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec
  trFromSessionStateSpec trApplyToSessionStateSpec rawVecGrowOneSpec
  allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_vecMk reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed TryDecryptWithStateBounded
  tryDecryptWithStateSpec serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx hrm_ctx_try_decrypt_loaded
  td_ctx_code td_ctx_drop_chain td_ctx_memcpy td_ctx_memmove td_ctx_coins td_ctx_rodata5
  td_memcpy_uninit_ok speOwn_word0_ne_neg2 leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (
  ProtocolAddrFmtOk SpqrRecvPanicOk
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (
  spqrRecv_not_invalidParams serviceIdParse_length_le_1048576
)

/-! ## 1. ProofLib V5 Infrastructure: Universal `Arm64EnvCtx`, `MidProg`, & Dynamic Call Steppers -/

private def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private def tdEntrySym : SymId := 50

private def tdSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == tdEntrySym then pl.atomAddr tryDecryptWithStateAtom.id
  else match cliTryDecryptHs_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliTryDecryptHs_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => match cliTryDecryptHs_hints.dataRefs.find? (fun d => d.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64

private def tdStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (s : SymId) : Nat :=
  if s == tdEntrySym then cliTryDecryptHs_hints.frameSize + tdMcs m pops
  else tdMcs m pops

private abbrev TdHab (ab : AllocaId → BitVec 64) : Prop :=
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 1408 ≤ 2 ^ 64

private def tdAbLayout : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout cliTryDecryptHs_hints.frameSize cliTryDecryptHs_hints.chunks

private theorem tdAbLayout_mod16 {ab : AllocaId → BitVec 64} (h : tdAbLayout ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp16, rfl⟩
  have hoff : L1.intToBv64 (frameChunkAllocaOff cliTryDecryptHs_hints.frameSize cliTryDecryptHs_hints.chunks 0) =
      0xfffffffffffffa20#64 := by decide +kernel
  change (sp0 + L1.intToBv64 (frameChunkAllocaOff cliTryDecryptHs_hints.frameSize cliTryDecryptHs_hints.chunks 0)).toNat % 16 = 0
  rw [hoff]; bv_omega

private def tdEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Arm64EnvCtx where
  callConvs := cliTryDecryptHs_ccTable
  symAddr := tdSymAddr pl
  calls := fun sym ccId spec =>
    ∃ desc ∈ cliTryDecryptHs_hints.callees,
      desc.sym = sym ∧ desc.ccId = ccId ∧
      ∀ calleeCc sig,
        cliTryDecryptHs_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tdMcs m pops) desc.flavor = some sig →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)
  callsInd := fun _ _ _ => False

private def tdProg : MidProg :=
  MidProg.empty.add tdEntrySym { cc := 0, fn := cliTryDecryptHs_l2, abPred := tdAbLayout }

private def tdCalleeListOk : List Arm64AtomCalleeDesc → List SymId → Bool
  | [], _ => true
  | d :: rest, seen =>
      (d.sym != tdEntrySym) && !(seen.contains d.sym) &&
      (match d.target with | .sym _ true => false | _ => true) &&
      tdCalleeListOk rest (d.sym :: seen)

private theorem tdCalleeListOk_not_mem_find? :
    ∀ {l : List Arm64AtomCalleeDesc} {seen : List SymId} {s : SymId},
      tdCalleeListOk l seen = true → s ∈ seen →
      l.find? (fun d' => d'.sym == s) = none
  | [], _, _, _, _ => rfl
  | d :: rest, seen, s, hOk, hIn => by
      simp only [tdCalleeListOk, Bool.and_eq_true, Bool.not_eq_true'] at hOk
      have hNe : d.sym ≠ s := by
        intro h; subst h
        have hC : seen.contains d.sym = true := List.contains_iff_mem.mpr hIn
        rw [hOk.1.1.2] at hC; cases hC
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hNe]
      exact tdCalleeListOk_not_mem_find? hOk.2 (List.mem_cons_of_mem _ hIn)

private theorem tdCalleeListOk_sound :
    ∀ {l : List Arm64AtomCalleeDesc} {seen : List SymId} {desc : Arm64AtomCalleeDesc},
      tdCalleeListOk l seen = true → desc ∈ l →
      desc.sym ≠ tdEntrySym ∧
      l.find? (fun d' => d'.sym == desc.sym) = some desc ∧
      (match desc.target with | .sym _ true => false | _ => true) = true
  | [], _, _, _, hMem => nomatch hMem
  | d :: rest, seen, desc, hOk, hMem => by
      simp only [tdCalleeListOk, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOk
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact ⟨hOk.1.1.1, by simp, hOk.1.2⟩
      · have ih := tdCalleeListOk_sound hOk.2 hTail
        have hNe : d.sym ≠ desc.sym := by
          intro h
          have hNone := tdCalleeListOk_not_mem_find? hOk.2 (List.mem_cons_self ..)
          rw [h] at hNone; rw [hNone] at ih; cases ih.2.1
        refine ⟨ih.1, ?_, ih.2.2⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hNe]
        exact ih.2.1

private theorem td_callees_sym_unique :
    tdCalleeListOk cliTryDecryptHs_hints.callees [] = true := by
  decide +kernel

private theorem td_syms_resolve_ok :
    cliTryDecryptHs_hints.syms.all (fun d =>
      (d.sym != tdEntrySym) &&
      (cliTryDecryptHs_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (match cliTryDecryptHs_hints.syms.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false)) = true := by
  decide +kernel

private theorem td_dataRefs_resolve_ok :
    cliTryDecryptHs_hints.dataRefs.all (fun d =>
      (d.sym != tdEntrySym) &&
      (cliTryDecryptHs_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (cliTryDecryptHs_hints.syms.find? (fun s => s.sym == d.sym)).isNone &&
      (match cliTryDecryptHs_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.symAddend == 0)) = true := by
  decide +kernel

private theorem tdSymAddr_callee (pl : LinkPlacement) {desc : Arm64AtomCalleeDesc}
    (hd : desc ∈ cliTryDecryptHs_hints.callees) :
    tdSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend ∧
    desc.sym ≠ tdEntrySym ∧
    pl.isUndefWeakTarget desc.target = false := by
  obtain ⟨hne, hfind, hstrong⟩ := tdCalleeListOk_sound td_callees_sym_unique hd
  refine ⟨?_, hne, ?_⟩
  · unfold tdSymAddr
    rw [beq_eq_false_iff_ne.mpr hne]; simp only [Bool.false_eq_true, ↓reduceIte, hfind]
  · cases ht : desc.target with
    | atom _ _ => rfl
    | sym s w =>
      rw [ht] at hstrong
      cases w with
      | false => rfl
      | true => cases hstrong

private theorem td_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl) :
    Arm64ProgLinked onExit ctx tdProg (tdEnvCtx pl ctx m pops) (tdStackOf m pops) .sysv where
  extSound := fun sym ccId cc sig spec _ hExt hLk hSig => by
    rcases hExt with ⟨desc, hd, rfl, rfl, hFn⟩
    obtain ⟨hAddr, hNe, _⟩ := tdSymAddr_callee pl hd
    have hSt : tdStackOf m pops desc.sym = tdMcs m pops := by
      unfold tdStackOf; rw [beq_eq_false_iff_ne.mpr hNe]; rfl
    rw [hSt] at hSig
    have hFlav : desc.flavor = .sysv := by
      have hf : cliTryDecryptHs_hints.callees.all (fun d => d.flavor == .sysv) = true := by decide +kernel
      have h1 := List.all_eq_true.mp hf desc hd
      cases hfl : desc.flavor with
      | sysv => rfl
      | _ => rw [hfl] at h1; exact absurd h1 (by decide)
    rw [← hFlav] at hSig
    dsimp only [tdEnvCtx] at hLk ⊢
    rw [hAddr]
    exact (hFn cc sig hLk hSig).2
  fnLower := fun s mf cc envCtx hLookup hC hSym _ hConv hEnv => by
    by_cases hEq : s = tdEntrySym
    · subst hEq
      unfold tdProg at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      have hCc0 : cc = cliTryDecryptHs_cc := by
        dsimp only [tdEnvCtx] at hC
        exact Option.some.inj (hC.symm.trans (by decide +kernel))
      subst hCc0
      have hSa : (tdEnvCtx pl ctx m pops).symAddr tdEntrySym = pl.atomAddr tryDecryptWithStateAtom.id := by
        dsimp only [tdEnvCtx, tdSymAddr]; simp
      have hSt : tdStackOf m pops tdEntrySym = cliTryDecryptHs_hints.frameSize + tdMcs m pops := by
        dsimp only [tdStackOf]; simp
      rw [hSa, hSt]
      refine cliTryDecryptHs_lowerSoundWith onExit pl ctx envCtx (tdMcs m pops) (fun _ => tdMcs m pops)
        hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
      · intro desc calleeCc sig spec hd hLk hSig hCall
        obtain ⟨hAddr, hNe, hStrong⟩ := tdSymAddr_callee pl hd
        have hStD : tdStackOf m pops desc.sym = tdMcs m pops := by
          unfold tdStackOf; rw [beq_eq_false_iff_ne.mpr hNe]; rfl
        have hFlav : desc.flavor = .sysv := by
          have hf : cliTryDecryptHs_hints.callees.all (fun d => d.flavor == .sysv) = true := by decide +kernel
          have h1 := List.all_eq_true.mp hf desc hd
          cases hfl : desc.flavor with
          | sysv => rfl
          | _ => rw [hfl] at h1; exact absurd h1 (by decide)
        rw [hFlav] at hSig
        refine ⟨hStrong, ?_⟩
        rw [← hAddr]
        exact hEnv desc.sym desc.ccId calleeCc sig spec hLk (by rwa [hStD]) hCall
      · intro desc hd
        rw [hSym]; dsimp only [tdEnvCtx, tdSymAddr]
        have hall := List.all_eq_true.mp td_syms_resolve_ok desc hd
        simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hall
        rcases hall with ⟨⟨hne, hnotc⟩, hfind⟩
        rw [beq_eq_false_iff_ne.mpr hne, hnotc]; dsimp only
        cases hf : cliTryDecryptHs_hints.syms.find? (fun d' => d'.sym == desc.sym) with
        | none => rw [hf] at hfind; cases hfind
        | some d' =>
          rw [hf] at hfind; have heq : d' = desc := LawfulBEq.eq_of_beq hfind; subst heq; rfl
      · intro desc hd
        rw [hSym]; dsimp only [tdEnvCtx, tdSymAddr]
        have hall := List.all_eq_true.mp td_dataRefs_resolve_ok desc hd
        simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq] at hall
        rcases hall with ⟨⟨⟨⟨hne, hnotc⟩, hnots⟩, hfind⟩, hadd0⟩
        rw [beq_eq_false_iff_ne.mpr hne, hnotc, hnots, hadd0]; dsimp only
        cases hf : cliTryDecryptHs_hints.dataRefs.find? (fun d' => d'.sym == desc.sym) with
        | none => rw [hf] at hfind; cases hfind
        | some d' =>
          rw [hf] at hfind; have heq : d' = desc := LawfulBEq.eq_of_beq hfind; subst heq
          simp
    · unfold tdProg at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

private abbrev tdWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 }
    cliTryDecryptHs_l2 ab retPost tailPost (fun o _ => onExit o) blkId args

private abbrev tdWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 }
    ab (fun o _ => onExit o) ops env k

private def tdRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64,
    x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64 }

private def tdRegsOfSret (sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { tdRegsOfGprs xs with x8 := sret }

private def tdCheckCalleeGpr (sym : SymId) (ccId : CallConvId) (nA nR : Nat) : Bool :=
  (sym != tdEntrySym) && decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (match cliTryDecryptHs_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliTryDecryptHs_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

private def tdCheckCalleeSret (sym : SymId) (ccId : CallConvId) (nA : Nat) : Bool :=
  (sym != tdEntrySym) && decide (nA ≤ 8) &&
  (match cliTryDecryptHs_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliTryDecryptHs_ccTable.lookup ccId == some (aapcs64Sret nA))

private theorem td_ext_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit (tdSymAddr pl sym) ctx abi)
    (hChk : tdCheckCalleeGpr sym ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals nA rb)) (tdRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    tdProg.fns sym = none ∧
    (tdEnvCtx pl ctx m pops).calls sym ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (tdRegsOfGprs xs))
        (fun xs rs => abi.post (tdRegsOfGprs xs) (tdRegsOfGprs rs))) := by
  unfold tdCheckCalleeGpr at hChk
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨hne, hA⟩, hR⟩, hfind⟩, hcc⟩
  refine ⟨by unfold tdProg; rw [MidProg.lookup_add_ne _ _ hne, MidProg.lookup_empty], ?_⟩
  cases hf : cliTryDecryptHs_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliTryDecryptHs_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by
      have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor with
      | sysv => rfl
      | _ => rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := tdSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = CallSig.c nA nR (tdMcs m pops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (tdMcs m pops) .sysv hA (by omega)))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

private theorem td_ext_calls_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit (tdSymAddr pl sym) ctx abi)
    (hChk : tdCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    tdProg.fns sym = none ∧
    (tdEnvCtx pl ctx m pops).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (tdRegsOfSret sret xs))
        (fun sret xs => abi.post (tdRegsOfSret sret xs) default)) := by
  unfold tdCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨hne, hA⟩, hfind⟩, hcc⟩
  refine ⟨by unfold tdProg; rw [MidProg.lookup_add_ne _ _ hne, MidProg.lookup_empty], ?_⟩
  cases hf : cliTryDecryptHs_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliTryDecryptHs_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by
      have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor with
      | sysv => rfl
      | _ => rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := tdSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = aapcs64SretCallSig nA (tdMcs m pops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (tdMcs m pops) .sysv hA))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

private theorem td_wp_abi_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : tdSymAddr pl sym = addr)
    (hChk : tdCheckCalleeGpr sym ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals nA rb)) (tdRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (tdRegsOfGprs xs) ∗
      (abi.post (tdRegsOfGprs xs) (tdRegsOfGprs []) -∗ tdWpOps pl ctx m pops ab rest env k)) ⊢
    tdWpOps pl ctx m pops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := td_ext_calls_gpr sym ccId nA 0 hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

private theorem td_wp_abi_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : tdSymAddr pl sym = addr)
    (hChk : tdCheckCalleeGpr sym ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals nA rb)) (tdRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (tdRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (tdRegsOfGprs xs) (tdRegsOfGprs [r0]) -∗
        tdWpOps pl ctx m pops ab rest (.int .w64 r0 :: env) k)) ⊢
    tdWpOps pl ctx m pops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := td_ext_calls_gpr sym ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen Entails.rfl fun r0 => ?_
  exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

private theorem td_wp_abi_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : tdSymAddr pl sym = addr)
    (hChk : tdCheckCalleeGpr sym ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals nA rb)) (tdRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (tdRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (tdRegsOfGprs xs) (tdRegsOfGprs [r0, r1]) -∗
        tdWpOps pl ctx m pops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    tdWpOps pl ctx m pops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := td_ext_calls_gpr sym ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr2 hNone hExt hArgs hLen Entails.rfl fun r0 r1 => ?_
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (AtomSep.sepForall_elim _ r0) (AtomSep.sepForall_elim _ r1)))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

private theorem td_wp_abi_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : tdSymAddr pl sym = addr)
    (hChk : tdCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (tdRegsOfSret sretPtr xs) ∗
      (abi.post (tdRegsOfSret sretPtr xs) default -∗ tdWpOps pl ctx m pops ab rest env k)) ⊢
    tdWpOps pl ctx m pops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := td_ext_calls_sret sym ccId nA hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_sret hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

/-- Top-level ProofLib V5 lift for `tryDecryptWithStateAtom`. -/
private theorem td_lift_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (abi : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl)
    (hstack : abi.stackNeed = cliTryDecryptHs_hints.frameSize + tdMcs m pops)
    (hpre_eq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals 7 rb)) = abi.pre rb)
    (hpost_eq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals 7 rb)) default = abi.post rb rb')
    (hok : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdHab ab →
      (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ∗
        ptsToUninit (ab 0) 1408) ⊢
      tdWpBlock pl ctx m pops ab
        (fun rv => |==> (if rv = [] then ptsToUninit (ab 0) 1408 ∗ abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default else ⌜False⌝))
        (fun rv => |==> (if rv = [] then ptsToUninit (ab 0) 1408 ∗ abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default else ⌜False⌝))
        0 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6]) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx abi := by
  have hLinked := td_prog_linked m pops hcode hven
  let preFn : List (BitVec 64) → SepProp := fun xs => abi.pre (tdRegsOfGprs xs)
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ => abi.post (tdRegsOfGprs xs) default
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := tdEntrySym) (ccId := 0) (nArgs := 7) (nRets := 0)
    (tp := 0#64) (abiSpec := abi) hLinked
    (by dsimp only [tdEnvCtx]; decide +kernel)
    (by dsimp only [tdStackOf]; simp [hstack])
    preFn postFn
    (fun rb => by dsimp only [preFn]; rw [hpre_eq rb]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [postFn]; rw [hpost_eq rb rb']; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3, a4, a5, a6], _ =>
        dsimp only [preFn, postFn]
        prog_inline; intro ab hLay
        have hMod16 : (ab 0).toNat % 16 = 0 := tdAbLayout_mod16 hLay
        have hAllocaEq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliTryDecryptHs_l2.allocas ab =
            (⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408) := by
          have h1 : cliTryDecryptHs_l2.allocas = [{ size := 1408, align := 16 }] := by decide +kernel
          change allocaRes cliTryDecryptHs_l2.allocas ab = _
          rw [h1, allocaRes_singleton, sepConj_emp]
        change ((ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6])) ∗
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliTryDecryptHs_l2.allocas ab) ⊢
          wpFnTerm (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 }
            cliTryDecryptHs_l2 ab
            (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliTryDecryptHs_l2.allocas ab ∗
              matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
            (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliTryDecryptHs_l2.allocas ab ∗
              matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
            (fun o _ => onExit o) [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6]
        rw [hAllocaEq]
        dsimp only [wpFnTerm]
        change ((ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6])) ∗
            (⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408)) ⊢
          tdWpBlock pl ctx m pops ab
            (fun rets => |==> ((⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408) ∗
              matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
            (fun rets => |==> ((⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408) ∗
              matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
            0 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6]
        refine Entails.trans (by sep_perm : ((ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6])) ∗
            (⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1408)) ⊢
            ⌜(ab 0).toNat + 1408 ≤ 2 ^ 64⌝ ∗ (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ∗
              ptsToUninit (ab 0) 1408)) ?_
        refine pure_sepConj_elim_left fun hBnd => ?_
        have hMain := hok ab a0 a1 a2 a3 a4 a5 a6 ⟨hMod16, hBnd⟩
        refine Entails.trans hMain ?_
        refine wpBlockTerm_mono_sep (fun rv => ?_) (fun rv => ?_) rfl
        · refine AtomSep.bupd_mono ?_
          cases rv with
          | nil =>
            simp only [matchGprList, ↓reduceIte]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hBnd Entails.rfl))
          | cons _ _ =>
            simp only [matchGprList, List.cons_ne_nil, ↓reduceIte]
            exact AtomSep.pure_elim False.elim
        · refine AtomSep.bupd_mono ?_
          cases rv with
          | nil =>
            simp only [matchGprList, ↓reduceIte]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hBnd Entails.rfl))
          | cons _ _ =>
            simp only [matchGprList, List.cons_ne_nil, ↓reduceIte]
            exact AtomSep.pure_elim False.elim
  )
  have hSa : (tdEnvCtx pl ctx m pops).symAddr tdEntrySym = pl.atomAddr tryDecryptWithStateAtom.id := by
    dsimp only [tdEnvCtx, tdSymAddr]; simp
  rwa [hSa] at hRes

local instance instTdElimBupdWpOpsCall {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (tdWpOps pl ctx m pops ab (.call sym cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCall tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

local instance instTdElimUninitWpOpsCall {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (tdWpOps pl ctx m pops ab (.call sym cc argVars :: rest) env k) :=
  instElimUninitArm64WpOpsProgCall tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

local instance instTdElimBupdWpOpsLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (tdWpOps pl ctx m pops ab (.load w addrVar :: rest) env k) :=
  instElimBupdArm64ProgWpOpsLoad tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

local instance instTdElimUninitWpOpsLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (tdWpOps pl ctx m pops ab (.load w addrVar :: rest) env k) :=
  instElimUninitArm64ProgWpOpsLoad tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

local instance instTdElimBupdWpBlock {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val}
    [hPost : ∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
    [hAbs : BlockAbsorbsBupd cliTryDecryptHs_l2 blkId true] :
    AtomSep.IPM.ElimBupd (tdWpBlock pl ctx m pops ab retPost tailPost blkId args) :=
  instElimBupdArm64WpBlockTermProgPost tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 }
    cliTryDecryptHs_l2 ab retPost tailPost (fun o _ => onExit o) blkId args

local instance instBlockAbsorbsBupd8 : BlockAbsorbsBupd cliTryDecryptHs_l2 8 true := ⟨by decide +kernel⟩

private theorem td_envs_rhs {Δp Δs : AtomSep.IPM.Env SepProp} {P Q : SepProp}
    (hPQ : P ⊢ Q) (hP : AtomSep.IPM.EnvsEntails Δp Δs P) :
    AtomSep.IPM.EnvsEntails Δp Δs Q :=
  Entails.trans hP hPQ

set_option hygiene false in
local macro "td_exec" sym:num "," ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| td_wp_abi_0)
    | 1 => `(term| td_wp_abi_1)
    | 2 => `(term| td_wp_abi_2)
    | _ => Lean.Macro.throwUnsupported
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | 6 => `(term| [_, _, _, _, _, _])
    | 7 => `(term| [_, _, _, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    refine td_envs_rhs
      ($lem (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, tdMcs]; first | omega | (simp only [Nat.max_def]; split <;> split <;> split <;> omega))
        ($hok)
        (by
          dsimp only [tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, tdRegsOfGprs, aapcs64GprVals, List.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, tdRegsOfGprs, aapcs64GprVals, List.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, tdRegsOfGprs, List.getD]; focus $preTac
    dsimp only [$spec:ident, tdRegsOfGprs, List.getD, tdWpOps]))

set_option hygiene false in
local macro "td_sret" sym:num "," ccId:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | 6 => `(term| [_, _, _, _, _, _])
    | 7 => `(term| [_, _, _, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    refine td_envs_rhs
      (td_wp_abi_sret (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, tdMcs]; first | omega | (simp only [Nat.max_def]; split <;> split <;> split <;> omega))
        ($hok)
        (by
          dsimp only [tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, tdRegsOfSret, tdRegsOfGprs, aapcs64GprVals, List.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, tdRegsOfSret, tdRegsOfGprs, aapcs64GprVals, List.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, tdRegsOfSret, tdRegsOfGprs, List.getD]; focus $preTac
    dsimp only [$spec:ident, tdRegsOfSret, tdRegsOfGprs, List.getD, tdWpOps]))

set_option hygiene false in
local macro "td_sret_div" sym:num "," ccId:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic =>
  `(tactic| (
    td_sret $sym, $ccId, $nA, $hok, $spec, [$preHs,*] by
      $preTac
    ipm intro pure __hf; exact False.elim __hf))

set_option hygiene false in
local macro "td_free" ptr:term "," cap:term "," pa:term "," sa:term ","
    "[" preHs:ident,* "]" "," hnz:term : tactic =>
  `(tactic| (
    td_exec 7, 5, 3, 0, (E.deallocOk $ptr $cap $pa $sa), freeBlockNoRefundSpec, [$preHs,*] by
      (ipm goal split left []; · ipm goal pure; exact ⟨rfl, $hnz⟩); ipm frame
    ipm intro hheap))

set_option hygiene false in
local macro "td_noalloc" : tactic =>
  `(tactic| (
    td_exec 29, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm goal pure
    ipm intro _))

/-! ### Local Pure & IPM Helpers (Zero V2 Imports) -/

private theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hq; subst hk
  by_cases h0 : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    simp only [Nat.add_zero, AtomSep.ptsToUninit_zero, BitVec.add_zero, sepConj_emp]
    exact Entails.rfl
  · exact Entails.trans (AtomSep.extract_pers (AtomSep.ptsToUninit_va_bound (addr := p) (len := m + n) (hpos := by omega)))
      (pure_sepConj_elim_left fun hle => Entails.of_eq (AtomSep.ptsToUninit_add (by dsimp [Arm64.USER_VA_LIMIT] at hle; omega)))

private theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hq; subst hk; exact ptsToUninit_merge

private theorem u_split_0 (base : BitVec 64) (m n : Nat) :
    ptsToUninit base (m + n) ⊢
      ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n :=
  u_split rfl rfl

private theorem u_split_ab (base : BitVec 64) (a m n c : Nat)
    (hc : a + m = c := by rfl) :
    ptsToUninit (base + BitVec.ofNat 64 a) (m + n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n :=
  u_split rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

private theorem u_merge_ab (base : BitVec 64) (a m n c : Nat)
    (hc : a + m = c := by rfl) :
    (ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) (m + n) :=
  u_merge rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

private theorem emp_add {P Q : SepProp} (h : emp ⊢ Q) : P ⊢ P ∗ Q :=
  Entails.trans (Entails.of_eq (sepConj_emp P).symm) (sepConj_mono_right P h)

private meta def tdNatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def tdBlkEqName (ns : Lean.Name) (k : Nat) : Lean.CoreM Lean.Name := do
  return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"tdBlkEq_{k}")

local elab "declare_td_blk_cache " n:num : command => do
  let ns ← Lean.getCurrNamespace
  let fnE := Lean.mkConst ``GeneratedLean.VDec.CliV5TryDecryptHsDecomp.cliTryDecryptHs_l2
  for k in [0:n.getNat] do
    let thmName ← Lean.Elab.Command.liftCoreM (tdBlkEqName ns k)
    Lean.Elab.Command.liftTermElabM do
      if let some (_, hBlk) ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
          (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnE (Lean.mkNatLit k) false) then
        let ty ← Lean.Meta.inferType hBlk
        Lean.addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := hBlk })

declare_td_blk_cache 86

private meta partial def patchTdL2Gets (ns : Lean.Name)
    (seen : Std.HashMap Lean.Expr Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Std.HashMap Lean.Expr Lean.Expr × Lean.Expr) := do
  if let some cached := seen[e]? then
    return (seen, cached)
  if e.isAppOfArity ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock 9 then
    let args := e.getAppArgs
    if let some k := tdNatLit? args[3]! then
      let thmName ← tdBlkEqName ns k
      if (← Lean.getEnv).contains thmName then
        let e' := Lean.mkConst thmName
        return (seen.insert e e', e')
  match e with
  | .app f a =>
    let (s1, f') ← patchTdL2Gets ns seen f
    let (s2, a') ← patchTdL2Gets ns s1 a
    let e' := if f' == f && a' == a then e else .app f' a'
    return (s2.insert e e', e')
  | .lam n t b bi =>
    let (s1, b') ← patchTdL2Gets ns seen b
    let e' := if b' == b then e else .lam n t b' bi
    return (s1.insert e e', e')
  | .letE n t v b nd =>
    let (s1, v') ← patchTdL2Gets ns seen v
    let (s2, b') ← patchTdL2Gets ns s1 b
    let e' := if v' == v && b' == b then e else .letE n t v' b' nd
    return (s2.insert e e', e')
  | .mdata d b =>
    let (s1, b') ← patchTdL2Gets ns seen b
    let e' := if b' == b then e else .mdata d b'
    return (s1.insert e e', e')
  | _ => return (seen, e)

local macro "orig_v5_ipm_do " t:tacticSeq : tactic => `(tactic| v5_ipm_do $t)
local elab (priority := high) "v5_ipm_do " t:tacticSeq : tactic => do
    let g0 :: gs ← Lean.Elab.Tactic.getGoals | throwError "v5_ipm_do: no goals"
    let gTmp ← g0.withContext do Lean.Meta.mkFreshExprMVar (← g0.getType)
    Lean.Elab.Tactic.setGoals [gTmp.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| orig_v5_ipm_do $t))
    let remGs ← Lean.Elab.Tactic.getGoals
    let prf ← Lean.instantiateMVars gTmp
    let ns ← Lean.getCurrNamespace
    let (_, prf') ← g0.withContext do patchTdL2Gets ns {} prf
    g0.assign prf'
    Lean.Elab.Tactic.setGoals (remGs ++ gs)

set_option hygiene false in
local macro "td_step_ops" : tactic =>
  `(tactic| v5_ipm_do (repeat (first | prog_pure | prog_load | prog_load_uninit | prog_store | prog_isa_raw); try (dsimp only [wpOps]; prog_term)))

private theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim (addr := p) (bs := [b])

private theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 :=
  ptsTo_reclaim (addr := p) (bs := leBytes16 w)

private theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_reclaim (addr := p) (bs := leBytes32 w)

private theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim (addr := p) (bs := leBytes64 w)

private theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_reclaim (addr := p) (bs := leBytes128 w)

private theorem u_reclaim_enc (p : BitVec 64) (w : MemW) (v : Val) :
    ptsTo p .full (Val.encodeLE w v) ⊢ |==> ptsToUninit p w.bytes :=
  ptsTo_reclaim_len w.bytes (Val.encodeLE_length w v)

private theorem sepAnd_fst {A B : SepProp} : (A ∧ₛ B) ⊢ A := AtomSep.sepAnd_elim_left A B
private theorem sepAnd_snd {A B : SepProp} : (A ∧ₛ B) ⊢ B := AtomSep.sepAnd_elim_right A B
private theorem sepAnd3_mid {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ B :=
  Entails.trans sepAnd_snd sepAnd_fst
private theorem sepAnd3_thd {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ C :=
  Entails.trans sepAnd_snd sepAnd_snd

private theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have hlen : (bs.take n).length = n := List.length_take_of_le hn
  have ha := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n)
    (by simp [hlen]; omega)
  rwa [List.take_append_drop, hlen] at ha

private theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

private theorem ab0_bound {ab : AllocaId → BitVec 64} (hab : TdHab ab) :
    (ab 0).toNat + 1408 ≤ 2 ^ 64 := hab.2

private theorem ab0_off_bound {ab : AllocaId → BitVec 64} (hab : TdHab ab)
    {off len : Nat} (hle : off + len ≤ 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1408 := hab.2
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64} (hab : TdHab ab)
    {off : Nat} (hpos : 0 < off) (hle : off < 1408) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1408 := hab.2
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)] at hto; omega

private theorem ab0_align8 {ab : AllocaId → BitVec 64} (hab : TdHab ab)
    {off : Nat} (hmod : off % 8 = 0) (hle : off < 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1408 := hab.2
  have hm16 := hab.1
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]; omega

/-! ## 2. Diverging `spqr::recv` / Allocator Specs & `TdEnv` Callee Accessors -/

private def spqrRecvCommonPure (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : Prop :=
  stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
  msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
  sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
  stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
  pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa

private abbrev spqrRecvCommonSep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
  RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa

private def spqrRecvPanicSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
      pops.spqrRecvTerminates stBs msgBs⌝ ∗
    spqrRecvCommonSep m stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

private def spqrRecvStuckSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
      pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs⌝ ∗
    spqrRecvCommonSep m stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa
  post := fun _ _ => ⌜False⌝

private theorem spqr_recv_panic_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec m F K pops abortPre stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvPanicSpec, spqrRecvCommonSep]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
        (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
        pops.spqrRecvTerminates stBs msgBs⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hcom, hp, ht⟩ => ?_
  rcases hcom with ⟨hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hpa, hsa⟩
  exact Reaches.mono_post (fun _ => AtomSep.pure_elim False.elim)
    (hspqr_panic rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
      hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hp ht hpa hsa)

private theorem spqr_recv_stuck_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvStuckSpec m pops stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvStuckSpec, spqrRecvCommonSep]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
        pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hcom, hexc, hnt⟩ => ?_
  rcases hcom with ⟨hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hpa, hsa⟩
  have hdup : ctx ⊢ ctx ∗ SampleNttExcuseCtx onExit pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (pext.excuseCtx hexc))
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup) (by sep_perm))
    (Reaches.bind (Reaches.frame (R := SampleNttExcuseCtx onExit pl)
      (pext.spqr_recv_stuck hexc rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
        hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hnt hpa hsa))
      fun pc' => reaches_of_sampleNttStuck (pl := pl) (R := emp) (by sep_perm))

private def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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

private theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [tdAllocSpec]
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
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

private theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem td_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx (pers_pair (td_ctx_memmove hctx) (td_ctx_memcpy hctx))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hpl.sym_memmove hpl.sym_memcpy
      hndef_mc (hpl.no_veneers memmoveAtom.id 0x68))

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V5 helpers. -/
private structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl         : CliHrmPlacement pl
  hndef_mc    : pl.undefWeak "memcpy" = false
  hctx        : ctx ⊢ TryDecryptLoadedCtx pl
  hrt         : ctx ⊢ RuntimeLoadedCtx pl
  hm          : ctx ⊢ m.Ctx
  pext        : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok     : ProtocolAddrFmtOk onExit pl ctx m pops
  hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre
  hmlkem      : pops.allowMlKem

section TdEnvAccessors

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
include E

private theorem TdEnv.maxLogOff :
    ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := E.pext.maxLogOff

private theorem TdEnv.rodata5 :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

private theorem TdEnv.aesBadLen :
    ctx ⊢ ptsTo (pl.atomAddr aesDecBadLenErrAtom.id) .discarded aesDecBadLenErrAtom.bytes :=
  Entails.trans E.pext.aesDecBadLenErr
    (roDataAtomLoaded_noRelocs (atom := aesDecBadLenErrAtom) (pl := pl) (by decide))

private theorem TdEnv.aesFailed :
    ctx ⊢ ptsTo (pl.atomAddr aesDecFailedErrAtom.id) .discarded aesDecFailedErrAtom.bytes :=
  Entails.trans E.pext.aesDecFailedErr
    (roDataAtomLoaded_noRelocs (atom := aesDecFailedErrAtom) (pl := pl) (by decide))

private abbrev TdEnv.deallocOk (ptr : BitVec 64) (req pa sa : Nat) :=
  td_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm

private abbrev TdEnv.allocOk (req align pa sa : Nat) :=
  td_alloc_ok m req align pa sa E.hpl E.hrt E.hm

private abbrev TdEnv.noAllocShimOk :=
  rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) E.hpl.runtime E.hrt

private abbrev TdEnv.memcpyOk (dq : Dfrac) (srcBs : List (BitVec 8)) :=
  td_memcpy_uninit_ok (onExit := onExit) dq srcBs E.hpl E.hctx

private abbrev TdEnv.memmoveOk (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :=
  td_memmove_in_buf_ok (onExit := onExit) base bufBs dstOff srcOff E.hpl E.hndef_mc E.hctx

private theorem TdEnv.dropChainOk (ptr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block ptr ch pa sa m.freeStackNeed) :=
  handshake_drop_glue_chain_of_code m ptr ch pa sa E.hpl (td_ctx_drop_chain E.hctx) E.hrt E.hm

private abbrev TdEnv.coinsFillOk (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :=
  AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape E.hpl.coins Entails.rfl)

private abbrev TdEnv.spqrPanicOk (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :=
  spqr_recv_panic_abi_ok m F K pops abortPre E.hspqr_panic stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

private abbrev TdEnv.spqrStuckOk (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :=
  spqr_recv_stuck_abi_ok m F K pops abortPre E.pext stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end TdEnvAccessors

/-! ## 3. Pure, Relocation, & Reclaim Helpers -/

private theorem ptsTo_split3 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 : Nat)
    (h : n1 + n2 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full (bs.drop (n1 + n2))) := by
  rw [ptsTo_split2 (bs := bs) (n := n1) (by omega) hb,
      ptsTo_split2 (bs := bs.drop n1) (n := n2) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add]

private theorem ptsTo_join3 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 : Nat)
    (h : n1 + n2 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ((ptsTo p .full (bs.take n1) ∗
      ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full (bs.drop (n1 + n2))) =
    ptsTo p .full bs := by
  rw [sepConj_assoc, ← ptsTo_split3 n1 n2 h hb]

private theorem ptsTo_split4 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 : Nat)
    (h : n1 + n2 + n3 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full (bs.drop (n1 + n2 + n3))) := by
  rw [ptsTo_split3 n1 n2 (by omega) hb,
      ptsTo_split2 (bs := bs.drop (n1 + n2)) (n := n3) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join4 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 : Nat)
    (h : n1 + n2 + n3 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    (((ptsTo p .full (bs.take n1) ∗
      ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full (bs.drop (n1 + n2 + n3))) =
    ptsTo p .full bs := by
  simp only [sepConj_assoc]; exact (ptsTo_split4 n1 n2 n3 h hb).symm

private theorem ptsTo_split5 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 n4 : Nat)
    (h : n1 + n2 + n3 + n4 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full ((bs.drop (n1 + n2 + n3)).take n4) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3 + n4)) .full (bs.drop (n1 + n2 + n3 + n4))) := by
  rw [ptsTo_split4 n1 n2 n3 (by omega) hb,
      ptsTo_split2 (bs := bs.drop (n1 + n2 + n3)) (n := n4) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem reclaim_vec_backing
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  ipm enter as [hbs, hun]
  ipm update hu1 consuming [hbs] by ptsTo_reclaim (addr := buf) (bs := bs)
  ipm have hall consuming [hu1, hun] by ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)
  rw [Nat.add_sub_of_le hle]; ipm update intro; ipm goal exact hall

private theorem spe_copy_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (tail40 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true) (ht40 : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  ipm enter; ipm intro [hw, ht]
  dsimp only [SignalProtocolErrorAnyOwn]
  ipm goal exists (.copy tag tail40); dsimp only [SignalProtocolErrorValOwn]; ipm frame!

private theorem eval_encode_decode_slice (w : MemW) {bs : List (BitVec 8)} (h : bs.length = w.bytes) :
    Val.encodeLE w (Val.decodeLE w (List.take w.bytes (List.drop 0 bs))) = bs := by
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h), Val.encodeLE_decodeLE w h]

private theorem ptsTo_as_enc (p : BitVec 64) (w : MemW) {bs : List (BitVec 8)} (h : bs.length = w.bytes) :
    ptsTo p .full bs ⊢ ptsTo p .full (Val.encodeLE w (Val.decodeLE w bs)) :=
  Entails.of_eq (by rw [Val.encodeLE_decodeLE w h])

private theorem list_take1_drop {α : Type _} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  have h1 : (l.drop k).length > 0 := by simp; omega
  cases hd : l.drop k with
  | nil => simp [hd] at h1
  | cons a rest =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    have hget : l[k]? = some a := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    simp [List.getD, hget]

private theorem ptsTo_split_4_2_8_8_1_8_1 (p : BitVec 64) (bs : List (BitVec 8))
    (h32 : 32 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 4) ∗ ptsTo (p + 4#64) .full ((bs.drop 4).take 2) ∗
        ptsTo (p + 6#64) .full ((bs.drop 6).take 8) ∗ ptsTo (p + 14#64) .full ((bs.drop 14).take 8) ∗
        ptsTo (p + 22#64) .full [bs.getD 22 0#8] ∗ ptsTo (p + 23#64) .full ((bs.drop 23).take 8) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8] ∗ ptsTo (p + 32#64) .full (bs.drop 32)) := by
  rw [ptsTo_split5 4 2 8 8 (by omega) hb,
      ptsTo_split4 1 8 1 (p := p + 22#64) (bs := bs.drop 22) (by simp; omega) (by simp; omega),
      show (bs.drop 22).take 1 = [bs.getD 22 0#8] from list_take1_drop bs 22 0#8 (by omega),
      show (bs.drop 22).drop (1 + 8) = bs.drop 31 by simp [List.drop_drop],
      show (bs.drop 31).take 1 = [bs.getD 31 0#8] from list_take1_drop bs 31 0#8 (by omega)]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem pack_ik_ab0 {ab : AllocaId → BitVec 64} (hab : TdHab ab) {off : Nat} (hle : off + 32 ≤ 1408)
    (ik : IdentityKey) :
    ptsTo (ab 0 + BitVec.ofNat 64 off) .full ik.publicKey.bytes.toList ⊢ IdentityKeyAt (ab 0 + BitVec.ofNat 64 off) .full ik :=
  pure_sepConj_intro_left (ab0_off_bound hab (off := off) (len := 32) hle) Entails.rfl

private theorem pack_priv_ab0 {ab : AllocaId → BitVec 64} (hab : TdHab ab) {off : Nat} (hle : off + 32 ≤ 1408)
    (sk : PrivateKey) :
    ptsTo (ab 0 + BitVec.ofNat 64 off) .full sk.bytes.toList ⊢ PrivateKeyAt (ab 0 + BitVec.ofNat 64 off) .full sk :=
  pure_sepConj_intro_left (ab0_off_bound hab (off := off) (len := 32) hle) Entails.rfl

private theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

private theorem val_decode_w8_as64 {b : BitVec 8} :
    Val.decodeLE .w8 [b] = .int .w8 b := rfl

private theorem le16_word16 {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  simpa [Val.encodeLE, Val.decodeLE] using Val.encodeLE_decodeLE .w16 h

private theorem le32_word32 {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  simpa [Val.encodeLE, Val.decodeLE] using Val.encodeLE_decodeLE .w32 h

private theorem le64_word64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  simpa [Val.encodeLE, Val.decodeLE] using Val.encodeLE_decodeLE .w64 h

private theorem ptsTo_as_le16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 2) :
    ptsTo p .full bs ⊢ ptsTo p .full (leBytes16 (word16OfBytesLE bs 0)) :=
  Entails.of_eq (congrArg (ptsTo p .full) (le16_word16 h).symm)

private theorem ptsTo_as_le32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo p .full bs ⊢ ptsTo p .full (leBytes32 (word32OfBytesLE bs 0)) :=
  Entails.of_eq (congrArg (ptsTo p .full) (le32_word32 h).symm)

private theorem ptsTo_as_le64 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p .full bs ⊢ ptsTo p .full (leBytes64 (word64OfBytesLE bs 0)) :=
  Entails.of_eq (congrArg (ptsTo p .full) (le64_word64 h).symm)

private theorem val_decode_w64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    Option.getD_some, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show i < 32 by omega, ↓reduceIte]

private theorem val_encode_extr64_8 {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    leBytes64 (((word64OfBytesLE r3 0) >>> 8#64) ||| (BitVec.zeroExtend 64 b22 <<< 56#64)) =
      r3.drop 1 ++ [b22] := by
  change leBytes64 (((word64OfBytesLE r3 0) >>> 8) ||| (BitVec.zeroExtend 64 b22 <<< 56)) = _
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append] <;> simp

private theorem val_decode_w64_join_shift1 {p : BitVec 64} {r2 : List (BitVec 8)} {b : BitVec 8} (h8 : r2.length = 8) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE r2 0)) ∗ ptsTo (p + 8#64) .full [b]) =
      (ptsTo p .full [r2.getD 0 0#8] ∗ ptsTo (p + 1#64) .full (r2.drop 1 ++ [b])) := by
  rw [le64_word64 h8,
      ptsTo_join_step (by rw [h8]) (by simp [h8]),
      show r2 ++ [b] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [b]) by
        conv_lhs => rw [← List.take_append_drop 1 r2]
        rw [show r2.take 1 = [r2.getD 0 0#8] from by simpa using list_take1_drop r2 0 0#8 (by omega), List.append_assoc],
      ptsTo_append (by simp [h8])]
  simp

private theorem rik_parts_join (base : BitVec 64) (rb : List (BitVec 8)) (hrb32 : rb.length = 32) :
    let r0 := rb.take 4
    let r1 := (rb.drop 4).take 2
    let r2 := (rb.drop 6).take 8
    let r3 := (rb.drop 14).take 8
    let r4 := rb.getD 22 0#8
    let r5 := (rb.drop 23).take 8
    let r6 := rb.getD 31 0#8
    (ptsTo (base + 56#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
      ptsTo (base + 60#64) .full (leBytes16 (word16OfBytesLE r1 0)) ∗
      ptsTo (base + 62#64) .full [(word64OfBytesLE r2 0).truncate 8] ∗
      ptsTo (base + 63#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) ∗
      ptsTo (base + 71#64) .full (leBytes64 (((word64OfBytesLE r3 0) >>> 8#64) ||| (BitVec.zeroExtend 64 r4 <<< 56#64))) ∗
      ptsTo (base + 79#64) .full (leBytes64 (word64OfBytesLE r5 0)) ∗
      ptsTo (base + 87#64) .full [r6]) ⊢
      ptsTo (base + 56#64) .full rb := by
  intro r0 r1 r2 r3 r4 r5 r6
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  have hr2d : (r2.drop 1 ++ [r3.getD 0 0#8]).length = 8 := by simp [hr2]
  rw [le32_word32 hr0, le16_word16 hr1, val_decode_w64_trunc8 hr2,
      le64_word64 hr2d, val_encode_extr64_8 hr3, le64_word64 hr5]
  have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
    have h1 : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
      conv_rhs => rw [← List.take_append_drop 1 r2]
      congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
    have h2 : [r3.getD 0 0#8] ++ r3.drop 1 = r3 := by
      conv_rhs => rw [← List.take_append_drop 1 r3]
      congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
    have h3 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
    have h4 : [r6] = rb.drop 31 := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact (list_take1_drop rb 31 0#8 (by omega)).symm
    simp only [List.append_assoc]; rw [← List.append_assoc [r2.getD 0 0#8], h1, ← List.append_assoc [r3.getD 0 0#8], h2, h3, h4]
    dsimp only [r0, r1, r2, r3, r5]
    rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
  refine Entails.of_eq ?_
  simp only [← sepConj_assoc]
  rw [ptsTo_join_step (p := base + 56#64) (q := base + 60#64) (by rw [hr0]; exact (ab_add base (a := 56) (b := 4) (c := 60) rfl).symm) (by simp [hr0, hr1]),
      ptsTo_join_step (p := base + 56#64) (q := base + 62#64) (by simp [hr0, hr1]) (by simp [hr0, hr1]),
      ptsTo_join_step (p := base + 56#64) (q := base + 63#64) (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
      ptsTo_join_step (p := base + 56#64) (q := base + 71#64) (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
      ptsTo_join_step (p := base + 56#64) (q := base + 79#64) (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
      ptsTo_join_step (p := base + 56#64) (q := base + 87#64) (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5])]
  exact congrArg (ptsTo (base + 56#64) .full) hcat

private theorem td_symAddr2_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 2 = pl.symAddr maxLogLevelFilterSym := by
  change (tdEnvCtx pl ctx m pops).symAddr 2 = pl.symAddr maxLogLevelFilterSym
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_sym_zero _ _ _

private theorem ptsTo_split_16_16 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 (p := p) (bs := bs) (n := 16) (by omega) (by omega)

private theorem ptsTo_join_16_16 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs :=
  (ptsTo_split_16_16 h32).symm

private theorem ptsTo_split16_step {p : BitVec 64} {bs : List (BitVec 8)} {k : Nat}
    (hk : k + 16 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full (bs.drop k) =
      (ptsTo p .full ((bs.drop k).take 16) ∗ ptsTo (p + 16#64) .full (bs.drop (k + 16))) := by
  rw [ptsTo_split2 (bs := bs.drop k) (n := 16) (by simp; omega) (by simp; omega), List.drop_drop]

private theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 456#64) .full (bs.drop 48) ⊢
      ptsTo (b + 456#64) .full ((bs.drop 48).take 16) ∗ ptsTo (b + 472#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (b + 488#64) .full ((bs.drop 80).take 16) ∗ ptsTo (b + 504#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (b + 520#64) .full ((bs.drop 112).take 16) ∗ ptsTo (b + 536#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (b + 552#64) .full ((bs.drop 144).take 16) ∗ ptsTo (b + 568#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (b + 584#64) .full ((bs.drop 176).take 16) ∗ ptsTo (b + 600#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (b + 616#64) .full ((bs.drop 208).take 16) ∗ ptsTo (b + 632#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (b + 648#64) .full (bs.drop 240) :=
  Entails.of_eq (by iterate 12 (rw [ptsTo_split16_step (by omega) (by omega)]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]))

private theorem ptsTo_join_256_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (ptsTo (b + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (bs.take 16))) ∗
      ptsTo (b + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 16).take 16))) ∗
      ptsTo (b + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 32).take 16))) ∗
      ptsTo (b + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 48).take 16))) ∗
      ptsTo (b + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 64).take 16))) ∗
      ptsTo (b + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 80).take 16))) ∗
      ptsTo (b + 160#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 96).take 16))) ∗
      ptsTo (b + 176#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 112).take 16))) ∗
      ptsTo (b + 192#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 128).take 16))) ∗
      ptsTo (b + 208#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 144).take 16))) ∗
      ptsTo (b + 224#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 160).take 16))) ∗
      ptsTo (b + 240#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 176).take 16))) ∗
      ptsTo (b + 256#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 192).take 16))) ∗
      ptsTo (b + 272#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 208).take 16))) ∗
      ptsTo (b + 288#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs.drop 224).take 16))) ∗
      ptsTo (b + 304#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (bs.drop 240)))) ⊢
      ptsTo (b + 64#64) .full bs :=
  Entails.of_eq (by
    have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
    repeat rw [Val.encodeLE_decodeLE .w128 (by first | exact hcl _ (by decide) | simp [h256])]
    symm
    rw [show bs = bs.drop 0 from rfl]
    iterate 15 (rw [ptsTo_split16_step (by omega) (by omega)]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
    simp only [List.drop_zero])

private theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
    OptSenderChainAt p .full sc ⊢ |==> ptsToUninit p 104 := by
  cases sc with
  | none =>
    dsimp only [OptSenderChainAt, ptsToU32]
    ipm enter as ⟨pure pad100, pure hp, htag, hpad⟩
    rcases hp with ⟨_, h100⟩
    ipm update hr0 consuming [htag] by u_reclaim4 p 0#32
    ipm update hr4 consuming [hpad] by ptsTo_reclaim_len 100 h100
    ipm have hall consuming [hr0, hr4] by u_merge (p := p) (q := p + 4#64) (m := 4) (n := 100) (k := 104) rfl rfl
    ipm update intro; ipm goal exact hall
  | some s =>
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
    ipm enter as [pure _h0, htag, [pure _h1, [pure _h2, hpk], [pure _h3, hsk]], [pure _h4, hck, hidx]]
    ipm update hr0 consuming [htag] by u_reclaim4 p 1#32
    ipm update hr4 consuming [hpk] by ptsTo_reclaim_len 32 s.ratchetKey.publicKey.bytes.toList_length
    ipm update hr36 consuming [hsk] by ptsTo_reclaim_len 32 s.ratchetKey.privateKey.bytes.toList_length
    ipm update hr68 consuming [hck] by ptsTo_reclaim_len (bs := keyToBytes32 s.chainKey.key) 32 (by simp [keyToBytes32])
    ipm update hr100 consuming [hidx] by u_reclaim4 _ s.chainKey.index
    ipm have ha consuming [hr0, hr4] by u_merge (p := p) (q := p + 4#64) (m := 4) (n := 32) (k := 36) rfl rfl
    ipm have ha consuming [ha, hr36] by u_merge (p := p) (q := (p + 4#64) + 32#64) (m := 36) (n := 32) (k := 68) rfl (by bv_omega)
    ipm have ha consuming [ha, hr68] by u_merge (p := p) (q := p + 68#64) (m := 68) (n := 32) (k := 100) rfl rfl
    ipm have ha consuming [ha, hr100] by u_merge (p := p) (q := (p + 68#64) + 32#64) (m := 100) (n := 4) (k := 104) rfl (by bv_omega)
    ipm update intro; ipm goal exact ha

private theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block (ab 0 + 56#64) .full tr ⊢
      |==> (VecProtoChainOwn block (ab 0 + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 80#64) 152 ∗
        RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 256#64) 64) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, IdentityKeyAt, PublicKeyAt, ptsToU64, ptsToU32]
  ipm enter as [pure _h0, ⟨pure pad, pure hp, hrcs, hosc, hrk, hmfj, hpc, hpadP⟩, hpqr, [pure _h2, hlik], [pure _h3, hrik]]
  rcases hp with ⟨_, hpad⟩
  ipm update huSc consuming [hosc] by reclaim_optSenderChain (ab 0 + 56#64 + 24#64) tr.ratchet.senderChain
  ipm update hrkU consuming [hrk] by ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])
  ipm update hmfjU consuming [hmfj] by u_reclaim8 _ _
  ipm update hpcU consuming [hpc] by u_reclaim4 _ _
  ipm update hpadU consuming [hpadP] by ptsTo_reclaim_len 4 hpad
  ipm update hlikU consuming [hlik] by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
  ipm update hrikU consuming [hrik] by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
  ipm have huSc consuming [huSc] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl] : ptsToUninit (ab 0 + 56#64 + 24#64) 104 = ptsToUninit (ab 0 + 80#64) 104)
  ipm have hrkU consuming [hrkU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 128) (c := 184) rfl] : ptsToUninit (ab 0 + 56#64 + 128#64) 32 = ptsToUninit (ab 0 + 184#64) 32)
  ipm have hmfjU consuming [hmfjU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 160) (c := 216) rfl] : ptsToUninit (ab 0 + 56#64 + 160#64) 8 = ptsToUninit (ab 0 + 216#64) 8)
  ipm have hpcU consuming [hpcU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 168) (c := 224) rfl] : ptsToUninit (ab 0 + 56#64 + 168#64) 4 = ptsToUninit (ab 0 + 224#64) 4)
  ipm have hpadU consuming [hpadU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 172) (c := 228) rfl] : ptsToUninit (ab 0 + 56#64 + 172#64) 4 = ptsToUninit (ab 0 + 228#64) 4)
  ipm have hlikU consuming [hlikU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl] : ptsToUninit (ab 0 + 56#64 + 200#64) 32 = ptsToUninit (ab 0 + 256#64) 32)
  ipm have hrikU consuming [hrikU] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl] : ptsToUninit (ab 0 + 56#64 + 232#64) 32 = ptsToUninit (ab 0 + 288#64) 32)
  ipm have hpqr consuming [hpqr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl] : RustVecU8Own block (ab 0 + 56#64 + 176#64) .full tr.pqrState = RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState)
  ipm have hu80 consuming [huSc, hrkU] by u_merge_ab (ab 0) 80 104 32 184
  ipm have hu80 consuming [hu80, hmfjU] by u_merge_ab (ab 0) 80 136 8 216
  ipm have hu80 consuming [hu80, hpcU] by u_merge_ab (ab 0) 80 144 4 224
  ipm have hu80 consuming [hu80, hpadU] by u_merge_ab (ab 0) 80 148 4 228
  ipm have hu256 consuming [hlikU, hrikU] by u_merge_ab (ab 0) 256 32 32 288
  ipm update intro; ipm frame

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
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, VecProtoChainOwn]
  ipm enter as [pure _hsrc, ⟨pure pad, pure hpadP, ⟨pure cap, pure bp, pure hvecP, hcap, hbp, hlen, hback⟩, hsc, hrk, hmfj, hpc, hpad⟩, hpqr, hlik, hrik]
  rcases hpadP with ⟨_, hpad⟩
  rcases hvecP with ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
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
    (reloc_pair (HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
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
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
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
  ipm have ⟨pure raw, pure hraw, hsrc256, hwand256⟩ consuming [hbp, hlen, hsc, hrk, hmfj, hpc, hpad, hpqr, hlik, hrik] by hr256
  ipm goal exists (BitVec.ofNat 64 cap), raw
  ipm goal split left []; · ipm goal pure; exact ⟨hw0_ne, hraw⟩
  ipm goal split left [hcap]; · ipm goal exact hcap
  ipm goal split left [hsrc256]; · ipm goal exact hsrc256
  ipm intro [hdst0, hdst256]
  ipm have [hdbp, hdlen, hdsc, hdrk, hdmfj, hdpc, hdpad, hdpqr, hdlik, hdrik] consuming [hwand256, hdst256] by sepImp_mp _ _
  ipm goal split left []; · ipm goal pure; exact hdst
  ipm goal split right [hdpqr, hdlik, hdrik]
  · ipm goal exists pad
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, hpad⟩
    ipm goal split left [hdst0, hdbp, hdlen, hback]
    · ipm goal exists cap, bp
      ipm goal split left []; · ipm goal pure; exact ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
      ipm frame
    · ipm frame
  · ipm frame

private theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (hsc : tr.ratchet.senderChain = some oldSc) :
    TripleRatchetOwn block (b + 56#64) .full tr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗
        VecProtoChainOwn block (b + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (b + 80#64) .full (leBytes32 1#32) ∗
        PublicKeyAt (b + 84#64) .full oldSc.ratchetKey.publicKey ∗
        ptsTo (b + 116#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (b + 132#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ChainKeyAt (b + 148#64) .full oldSc.chainKey ∗
        ptsTo (b + 184#64) .full ((keyToBytes32 tr.ratchet.rootKey).take 16) ∗
        ptsTo (b + 200#64) .full ((keyToBytes32 tr.ratchet.rootKey).drop 16) ∗
        ptsToU64 (b + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (b + 224#64) .full tr.ratchet.previousCounter ∗
        ptsTo (b + 228#64) .full pad ∗
        RustVecU8Own block (b + 232#64) .full tr.pqrState ∗
        IdentityKeyAt (b + 256#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (b + 288#64) .full tr.remoteIdentityKey := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  ipm enter as [pure _hb264, ⟨pure pad, pure hpadP, hrcs, hosc, hrk, hmfj, hpc, hpad⟩, hpqr, hlik, hrik]
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  ipm have [pure _hb104, htag, [pure _hb64, hpk, [pure _hb32, hsk]], hck] from hyp hosc
  rw [ab_add b (a := 56) (b := 24) (c := 80) rfl, ab_add b (a := 80) (b := 4) (c := 84) rfl,
      ab_add b (a := 84) (b := 32) (c := 116) rfl, ab_add b (a := 80) (b := 68) (c := 148) rfl,
      ab_add b (a := 56) (b := 128) (c := 184) rfl, ab_add b (a := 56) (b := 160) (c := 216) rfl,
      ab_add b (a := 56) (b := 168) (c := 224) rfl, ab_add b (a := 56) (b := 172) (c := 228) rfl,
      ab_add b (a := 56) (b := 176) (c := 232) rfl, ab_add b (a := 56) (b := 200) (c := 256) rfl,
      ab_add b (a := 56) (b := 232) (c := 288) rfl]
  have hsk32 : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [ptsTo_split2 (p := b + 116#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega),
      ptsTo_split2 (p := b + 184#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16) (by omega) (by omega),
      ab_add b (a := 116) (b := 16) (c := 132) rfl, ab_add b (a := 184) (b := 16) (c := 200) rfl]
  ipm goal exists pad
  ipm goal split left []; · ipm goal pure; exact hpad
  ipm frame

private theorem pack_tripleRatchet_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (tr : TripleRatchet (List (BitVec 8))) :
    (RatchetStateOwn block (ab 0 + 56#64) .full tr.ratchet ∗
      RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn block (ab 0 + 56#64) .full tr := by
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_createChainOk_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (rk : List (BitVec 8)) (ck : ChainKey) (hrk : rk.length = 32) :
    (ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 400#64 + 4#64) .full rk ∗
      ChainKeyAt (ab 0 + 400#64 + 36#64) .full ck) ⊢
      CreateChainResultOwn block (ab 0 + 400#64) .full (.ok (rk, ck)) := by
  dsimp only [CreateChainResultOwn, ptsToU32]
  ipm enter as [ht, hrkP, hck]
  ipm goal split left []; · ipm goal pure; exact ⟨ab0_off_bound hab (off := 400) (len := 72) (by omega), hrk⟩
  ipm frame

private theorem bupd_pair {P Q : SepProp} : (|==> P ∗ |==> Q) ⊢ |==> (P ∗ Q) := by
  ipm enter as [hp, hq]
  ipm update hp from hyp hp
  ipm update hq from hyp hq
  ipm update intro; ipm frame

/-! ## 4. Region B: Epilogue, Drop Loops, & Commit Tail (B20, B18–19, B16–17, B15, B13–14, B12, B11, B62, B29) -/

private theorem td_blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (sretPtr : BitVec 64) (bs48 : List (BitVec 8)) (hbs48 : bs48.length = 48)
    [AtomSep.IPM.ElimBupd (retPost [])] :
    (ptsToUninit sretPtr 48 ∗ ptsTo (ab 0 + 1280#64) .full bs48 ∗
      ((ptsTo sretPtr .full bs48 ∗ ptsToUninit (ab 0 + 1280#64) 48) -∗ retPost [])) ⊢
    tdWpBlock pl ctx m pops ab retPost tailPost 20 [.int .w64 sretPtr, .int .w64 (ab 0 + 1280#64)] := by
  have hb0 : (bs48.take 16).length = 16 := by simp [hbs48]
  have hb1 : ((bs48.drop 16).take 16).length = 16 := by simp [hbs48]
  have hb2 : (bs48.drop 32).length = 16 := by simp [hbs48]
  ipm enter as [hsret, hsrc, hret]
  ipm have [h0, h12] consuming [hsrc] by Entails.of_eq (ptsTo_split2 (bs := bs48) (n := 16) (by omega) (by omega))
  ipm have [h1, h2] consuming [h12] by Entails.of_eq (ptsTo_split2 (bs := bs48.drop 16) (n := 16) (by simp [hbs48]) (by simp [hbs48]))
  ipm have h2 consuming [h2] by Entails.of_eq (by rw [List.drop_drop, ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl, ab_add (ab 0) (a := 1296) (b := 16) (c := 1312) rfl] : ptsTo ((ab 0 + 1280#64 + 16#64) + 16#64) .full ((bs48.drop 16).drop 16) = ptsTo (ab 0 + 1312#64) .full (bs48.drop 32))
  ipm have h1 consuming [h1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl] : ptsTo (ab 0 + 1280#64 + 16#64) .full ((bs48.drop 16).take 16) = ptsTo (ab 0 + 1296#64) .full ((bs48.drop 16).take 16))
  ipm have [hs0, hs12] consuming [hsret] by u_split (k := 48) (m := 16) (n := 32) rfl rfl
  ipm have [hs1, hs2] consuming [hs12] by u_split (k := 32) (m := 16) (n := 16) rfl rfl
  ipm have hs2 consuming [hs2] by Entails.of_eq (by rw [ab_add sretPtr (a := 16) (b := 16) (c := 32) rfl] : ptsToUninit (sretPtr + 16#64 + 16#64) 16 = ptsToUninit (sretPtr + 32#64) 16)
  v5_ipm_do prog_steps
  ipm update hr0 consuming [h0] by ptsTo_reclaim_len 16 hb0
  ipm update hr1 consuming [h1] by ptsTo_reclaim_len 16 hb1
  ipm update hr2 consuming [h2] by ptsTo_reclaim_len 16 hb2
  ipm have hu1280 consuming [hr0, hr1] by u_merge_ab (ab 0) 1280 16 16 1296
  ipm have hu1280 consuming [hu1280, hr2] by u_merge_ab (ab 0) 1280 32 16 1312
  ipm goal apply hyp hret
  ipm goal split right [hu1280]
  · ipm exit
    simp only [eval_encode_decode_slice .w128 hb0, eval_encode_decode_slice .w128 hb1, eval_encode_decode_slice .w128 hb2]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sretPtr .full (bs48.take 16) ∗
      (ptsTo (sretPtr + 16#64) .full ((bs48.drop 16).take 16) ∗
       ptsTo (sretPtr + 32#64) .full (bs48.drop 32))) (Entails.of_eq ?_)
    rw [ptsTo_join_step (p := sretPtr + 16#64) (q := sretPtr + 32#64) (by rw [hb1]; bv_omega) (by omega),
        ptsTo_join_step (p := sretPtr) (q := sretPtr + 16#64) (by rw [hb0]) (by simp [hb0, hb1, hb2]),
        show bs48.drop 32 = (bs48.drop 16).drop 16 by simp [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  · ipm frame

private theorem hide_hyp {P : SepProp} : P ⊢ ∃ₛ K : SepProp, ⌜K ⊢ P⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl) (sepExists_intro (fun K => ⌜K ⊢ P⌝ ∗ K) P)

section TdBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
  (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
include E

set_option hygiene false in
local macro "tdWP " bid:term:max args:term:max : term =>
  `(tdWpBlock pl ctx m pops ab retPost tailPost $bid $args)

set_option hygiene false in
local macro:60 "TdErrSret" sret:term:max w0:term:max t40:term:max "," rest:term:60 : term =>
  `(ptsToUninit $sret 48 ∗
    ((ptsToU64 $sret .full $w0 ∗ ptsTo ($sret + 8#64) .full $t40) -∗
      SignalProtocolErrorAnyOwn m.Block $sret .full) ∗ $rest)

set_option hygiene false in
local macro:60 "TdErrSlots" chs:term:max pqrBs:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 56#64) .full $chs ∗
    ptsToUninit (ab 0 + 80#64) 152 ∗
    RustVecU8Own m.Block (ab 0 + 232#64) .full $pqrBs ∗ $rest)

set_option hygiene false in
local macro "TdErrPost" sret:term:max pa:term:max sa:term:max : term =>
  `((PollReadyVecResultOwn m.Block $sret none ∗ m.Heap $pa $sa ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])

private theorem td_blk18_ok
    (pqrBs : List (BitVec 8)) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0 + 232#64) 24) -∗ retPost [])) ⊢
    tdWP 18 [] := by
  ipm enter as [hpqr, hheap, hret]
  dsimp only [RustVecU8Own]
  ipm have ⟨pure pqrCap, pure pqrBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hpqr
  rcases hp with ⟨_, hle, hc63, hbnz, _⟩
  ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 232) (b := 8) (c := 240) rfl] : ptsToU64 (ab 0 + 232#64 + 8#64) .full pqrBuf = ptsToU64 (ab 0 + 240#64) .full pqrBuf)
  ipm have hlen consuming [hlen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 232) (b := 16) (c := 248) rfl] : ptsToU64 (ab 0 + 232#64 + 16#64) .full (BitVec.ofNat 64 pqrBs.length) = ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 pqrBs.length))
  v5_ipm_do prog_steps_block
  by_cases hc0 : pqrCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm ctx clear [hback]
    v5_ipm_do prog_steps
    ipm update hrc consuming [hcap] by u_reclaim8 (ab 0 + 232#64) 0#64
    ipm update hrb consuming [hbuf] by u_reclaim8 (ab 0 + 240#64) pqrBuf
    ipm update hrl consuming [hlen] by u_reclaim8 (ab 0 + 248#64) (BitVec.ofNat 64 pqrBs.length)
    ipm have h16 consuming [hrc, hrb] by u_merge (p := ab 0 + 232#64) (q := ab 0 + 240#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
    ipm have h24 consuming [h16, hrl] by u_merge (p := ab 0 + 232#64) (q := ab 0 + 248#64) (m := 16) (n := 8) (k := 24) rfl (by bv_omega)
    ipm goal apply hyp hret; ipm frame
  · have hne : (BitVec.ofNat 64 pqrCap == 0#64) = false := by
      cases hq : (BitVec.ofNat 64 pqrCap == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hq) hc0
    simp only [hc0, hne, Bool.false_eq_true, ↓reduceIte]
    ipm have [hbp, hbu, hblk] from hyp hback
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    ipm update hbuAll consuming [hbp, hbu] by reclaim_vec_backing hle
    td_free pqrBuf, pqrCap, pa, sa, [hbuAll, hblk, hheap], hbnz
    v5_ipm_do prog_steps
    ipm update hrc consuming [hcap] by u_reclaim8 (ab 0 + 232#64) (BitVec.ofNat 64 pqrCap)
    ipm update hrb consuming [hbuf] by u_reclaim8 (ab 0 + 240#64) pqrBuf
    ipm update hrl consuming [hlen] by u_reclaim8 (ab 0 + 248#64) (BitVec.ofNat 64 pqrBs.length)
    ipm have h16 consuming [hrc, hrb] by u_merge (p := ab 0 + 232#64) (q := ab 0 + 240#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
    ipm have h24 consuming [h16, hrl] by u_merge (p := ab 0 + 232#64) (q := ab 0 + 248#64) (m := 16) (n := 8) (k := 24) rfl (by bv_omega)
    ipm goal apply hyp hret; ipm frame

private theorem td_blk16_ok
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      (if rcCap = 0 then emp else ptsToUninit rcBuf (104 * rcCap) ∗ m.Block rcBuf (104 * rcCap)) ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 24) -∗ retPost [])) ⊢
    tdWP 16 [.int .w64 rcBuf] := by
  ipm enter as [hcap, hback, hpqr, hheap, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : rcCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm ctx clear [hback]
    ipm goal apply by (td_blk18_ok E ab retPost tailPost pqrBs pa sa)
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hheap, h24]
    ipm update hrc consuming [hcap] by u_reclaim8 (ab 0 + 56#64) 0#64
    ipm goal apply hyp hret; ipm frame
  · have hne : (BitVec.ofNat 64 rcCap == 0#64) = false := by
      cases hq : (BitVec.ofNat 64 rcCap == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hq) hc0
    simp only [hc0, hne, Bool.false_eq_true, ↓reduceIte]
    ipm have [hbu, hblk] from hyp hback
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    have hmul : BitVec.ofNat 64 rcCap * 104#64 = BitVec.ofNat 64 (104 * rcCap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmul]
    td_free rcBuf, (104 * rcCap), pa, sa, [hbu, hblk, hheap], hbnz
    dsimp only [wpOps, wpTerm]
    ipm goal apply by (td_blk18_ok E ab retPost tailPost pqrBs pa sa)
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hheap, h24]
    ipm update hrc consuming [hcap] by u_reclaim8 (ab 0 + 56#64) (BitVec.ofNat 64 rcCap)
    ipm goal apply hyp hret; ipm frame

private theorem td_blk15_loop_ok
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64)
    (chs : List ProtoChainData) (doneN : Nat) (hsum : doneN + chs.length ≤ rcCap)
    (hcnz : chs ≠ []) (hcap_nz : rcCap ≠ 0)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit rcBuf (104 * doneN) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * doneN)) .full chs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (doneN + chs.length))) (104 * (rcCap - (doneN + chs.length))) ∗
      m.Block rcBuf (104 * rcCap) ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 24) -∗ retPost [])) ⊢
    tdWP 15
      [.int .w64 (rcBuf + BitVec.ofNat 64 (104 * doneN)), .int .w64 rcBuf, .int .w64 (BitVec.ofNat 64 chs.length)] := by
  induction chs generalizing doneN with
  | nil => exact absurd rfl hcnz
  | cons ch rest ih =>
    simp only [List.length_cons, ProtoChainSliceOwn] at hsum ⊢
    ipm enter as [hcap, hdone, [hch, hrest], hrem, hblk, hpqr, hheap, hret]
    v5_ipm_do prog_steps_block
    td_exec 6, 4, 1, 0, (E.dropChainOk (rcBuf + BitVec.ofNat 64 (104 * doneN)) ch pa sa), dropGlueChainSpec, [hch, hheap] by
      ipm goal split left []
      · ipm goal pure; rfl
      · ipm frame
    ipm intro [hchu, hheap]
    v5_ipm_do prog_steps
    ipm have hdone' consuming [hdone, hchu] by
      u_merge (p := rcBuf) (q := rcBuf + BitVec.ofNat 64 (104 * doneN)) (m := 104 * doneN) (n := 104) (k := 104 * (doneN + 1)) (by omega) rfl
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.zero_add, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, ProtoChainSliceOwn]
      ipm ctx clear [hrest]
      ipm have hfull consuming [hdone', hrem] by
        u_merge (p := rcBuf) (q := rcBuf + BitVec.ofNat 64 (104 * (doneN + 1)))
          (m := 104 * (doneN + 1)) (n := 104 * (rcCap - (doneN + 1))) (k := 104 * rcCap) (by omega) rfl
      ipm goal apply by (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
      simp only [hcap_nz, ↓reduceIte]; ipm frame!
    | cons ch2 rest2 =>
      have hne1 : (BitVec.ofNat 64 ((ch2 :: rest2).length + 1) != 1#64) = true := by
        rw [bne_iff_ne]; intro heq
        have ht := congrArg BitVec.toNat heq
        rw [ofNat64_toNat (by simp at hsum ⊢; omega)] at ht; simp at ht
      have hsub : BitVec.ofNat 64 ((ch2 :: rest2).length + 1) - 1#64 = BitVec.ofNat 64 (ch2 :: rest2).length := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp at hsum ⊢; omega
      have hadd : rcBuf + BitVec.ofNat 64 (104 * doneN) + 104#64 = rcBuf + BitVec.ofNat 64 (104 * (doneN + 1)) := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 (104 * doneN) + 104#64 = BitVec.ofNat 64 (104 * (doneN + 1)) by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
            ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
      rw [hne1, hsub, hadd]; simp only [↓reduceIte]
      have hsum' : doneN + 1 + (ch2 :: rest2).length = doneN + ((ch2 :: rest2).length + 1) := by simp; omega
      rw [← hsum']
      ipm goal apply by (ih (doneN + 1) (by simp at hsum ⊢; omega) (by simp))
      ipm frame!

private theorem td_blk13_ok
    (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 tail40,
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗
      ptsTo (ab 0 + 360#64) .full tail40 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗ ptsToUninit (ab 0 + 232#64) 24 ∗
        ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40) -∗ retPost [])) ⊢
    tdWP 13 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hb1 : ((tail40.drop 16).take 8).length = 8 := by simp [ht40]
  have hb2 : (tail40.drop 24).length = 16 := by simp [ht40]
  ipm enter as [hsret, hwand, hrcs, hpqr, hu320, ht40p, hheap, hret]
  dsimp only [VecProtoChainOwn]
  ipm have ⟨pure rcCap, pure rcBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hrcs
  rcases hp with ⟨_, hrc_le, hrc63, h104, hbnz, _, _⟩
  ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl] : ptsToU64 (ab 0 + 56#64 + 8#64) .full rcBuf = ptsToU64 (ab 0 + 64#64) .full rcBuf)
  ipm have hlen consuming [hlen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 16) (c := 72) rfl] : ptsToU64 (ab 0 + 56#64 + 16#64) .full (BitVec.ofNat 64 chs.length) = ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 chs.length))
  ipm have [hb0p, hb1p, hb2p] consuming [ht40p] by Entails.of_eq (ptsTo_split3 (bs := tail40) 16 8 (by simp [ht40]) (by simp [ht40]))
  ipm have hb1p consuming [hb1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 360) (b := 16) (c := 376) rfl] : ptsTo (ab 0 + 360#64 + 16#64) .full ((tail40.drop 16).take 8) = ptsTo (ab 0 + 376#64) .full ((tail40.drop 16).take 8))
  ipm have hb2p consuming [hb2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 360) (b := 24) (c := 384) rfl] : ptsTo (ab 0 + 360#64 + 24#64) .full (tail40.drop 24) = ptsTo (ab 0 + 384#64) .full (tail40.drop 24))
  ipm have [hs0, hs123] consuming [hsret] by u_split_0 sretPtr 8 40
  ipm have [hs1, hs23] consuming [hs123] by u_split_ab sretPtr 8 16 24 24
  ipm have [hs2, hs3] consuming [hs23] by u_split_ab sretPtr 24 8 16 32
  ipm have [hu320a, hu336] consuming [hu320] by u_split_ab (ab 0) 320 16 8 336
  v5_ipm_do prog_steps_block
  ipm ctx rename H11111 to hs0
  ipm ctx rename H1 to hs1
  ipm ctx rename H to hs2
  ipm ctx rename H11 to hs3
  ipm ctx rename H1111 to hu320a
  ipm ctx rename H111 to hu336
  ipm have hsErrIn consuming [hs0, hs1, hs2, hs3] by
    (show (ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 (tail40.take 16))))) ∗
        ptsTo (sretPtr + 24#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 (List.take MemW.w64.bytes (List.drop 0 ((tail40.drop 16).take 8))))) ∗
        ptsTo (sretPtr + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 (tail40.drop 24)))))) ⊢
        (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) by
      simp only [eval_encode_decode_slice .w128 hb0, eval_encode_decode_slice .w64 hb1, eval_encode_decode_slice .w128 hb2]
      refine Entails.of_eq ?_
      rw [show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega,
          show sretPtr + 32#64 = (sretPtr + 8#64) + 24#64 by bv_omega,
          ← ptsTo_split3 (p := sretPtr + 8#64) (bs := tail40) 16 8 (by simp [ht40]) (by simp [ht40])]
      rfl)
  ipm have herr consuming [hwand, hsErrIn] by sepImp_mp _ _
  by_cases hlen0 : chs.length = 0
  · have hnil : chs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, ProtoChainSliceOwn, Nat.mul_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    ipm goal apply by (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
    ipm goal split left [hcap]; · ipm frame
    ipm goal split left [hback]; · by_cases h0 : rcCap = 0 <;> simp [h0] <;> ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hheap, hrc56, hu232]
    ipm update hrbuf consuming [hbuf] by u_reclaim8 (ab 0 + 64#64) rcBuf
    ipm update hrlen consuming [hlen] by u_reclaim8 (ab 0 + 72#64) 0#64
    ipm update hr320 consuming [hu320a] by u_reclaim_enc (ab 0 + 320#64) .w128 _
    ipm update hr336 consuming [hu336] by u_reclaim_enc (ab 0 + 336#64) .w64 _
    ipm update hrb0 consuming [hb0p] by ptsTo_reclaim_len 16 hb0
    ipm update hrb1 consuming [hb1p] by ptsTo_reclaim_len 8 hb1
    ipm update hrb2 consuming [hb2p] by ptsTo_reclaim_len 16 hb2
    ipm have hu56 consuming [hrc56, hrbuf] by u_merge_ab (ab 0) 56 8 8 64
    ipm have hu56 consuming [hu56, hrlen] by u_merge_ab (ab 0) 56 16 8 72
    ipm have hu320all consuming [hr320, hr336] by u_merge_ab (ab 0) 320 16 8 336
    ipm have hu360 consuming [hrb0, hrb1] by u_merge_ab (ab 0) 360 16 8 376
    ipm have hu360 consuming [hu360, hrb2] by u_merge_ab (ab 0) 360 24 16 384
    ipm goal apply hyp hret; dsimp only [PollReadyVecResultOwn]; ipm frame
  · have hcnz : chs ≠ [] := fun h0 => hlen0 (by simp [h0])
    have hne : (BitVec.ofNat 64 chs.length == 0#64) = false := by
      cases hq : (BitVec.ofNat 64 chs.length == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hq) hlen0
    have hcap_nz : rcCap ≠ 0 := by cases chs with | nil => exact absurd rfl hcnz | cons _ _ => simp at hrc_le; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hcap_nz]
    ipm have [hsl, hrem, hblk] from hyp hback
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    have hloop := td_blk15_loop_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz
      chs 0 (by omega) hcnz hcap_nz
    rw [show rcBuf + BitVec.ofNat 64 (104 * 0) = rcBuf by simp,
        show ptsToUninit rcBuf (104 * 0) = emp by rw [Nat.mul_zero]; exact AtomSep.ptsToUninit_zero rcBuf,
        Nat.zero_add] at hloop
    ipm goal apply by hloop
    ipm goal split left [hcap]; · ipm frame
    ipm goal split left []; · ipm goal pure
    ipm goal split left [hsl]; · ipm frame
    ipm goal split left [hrem]; · ipm frame
    ipm goal split left [hblk]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hheap, hrc56, hu232]
    ipm update hrbuf consuming [hbuf] by u_reclaim8 (ab 0 + 64#64) rcBuf
    ipm update hrlen consuming [hlen] by u_reclaim8 (ab 0 + 72#64) (BitVec.ofNat 64 chs.length)
    ipm update hr320 consuming [hu320a] by u_reclaim_enc (ab 0 + 320#64) .w128 _
    ipm update hr336 consuming [hu336] by u_reclaim_enc (ab 0 + 336#64) .w64 _
    ipm update hrb0 consuming [hb0p] by ptsTo_reclaim_len 16 hb0
    ipm update hrb1 consuming [hb1p] by ptsTo_reclaim_len 8 hb1
    ipm update hrb2 consuming [hb2p] by ptsTo_reclaim_len 16 hb2
    ipm have hu56 consuming [hrc56, hrbuf] by u_merge_ab (ab 0) 56 8 8 64
    ipm have hu56 consuming [hu56, hrlen] by u_merge_ab (ab 0) 56 16 8 72
    ipm have hu320all consuming [hr320, hr336] by u_merge_ab (ab 0) 320 16 8 336
    ipm have hu360 consuming [hrb0, hrb1] by u_merge_ab (ab 0) 360 16 8 376
    ipm have hu360 consuming [hu360, hrb2] by u_merge_ab (ab 0) 360 24 16 384
    ipm goal apply hyp hret; dsimp only [PollReadyVecResultOwn]; ipm frame

private theorem td_blk13_full_ok
    (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 tail40,
      ptsToUninit (ab 0 + 28#64) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 256#64) 104 ∗ ptsTo (ab 0 + 360#64) .full tail40 ∗
      ptsToUninit (ab 0 + 400#64) 1008 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 13 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  ipm enter as [hsret, hwand, hu28, hrcs, hu80, hpqr, hu256, ht40p, hu400, hheap, hret]
  ipm have [hu256a, hu320_40] consuming [hu256] by u_split (k := 104) (m := 64) (n := 40) rfl rfl
  ipm have [hu320, hu344] consuming [hu320_40] by u_split (k := 40) (m := 24) (n := 16) rfl rfl
  ipm have hu320 consuming [hu320] by Entails.of_eq (by rw [ab_add (ab 0) (a := 256) (b := 64) (c := 320) rfl] : ptsToUninit (ab 0 + 256#64 + 64#64) 24 = ptsToUninit (ab 0 + 320#64) 24)
  ipm have hu344 consuming [hu344] by Entails.of_eq (by rw [ab_add (ab 0) (a := 256) (b := 64) (c := 320) rfl, ab_add (ab 0) (a := 320) (b := 24) (c := 344) rfl] : ptsToUninit (ab 0 + 256#64 + 64#64 + 24#64) 16 = ptsToUninit (ab 0 + 344#64) 16)
  ipm goal apply by (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [ht40p]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [herr, hheap, hu56, hu232, hu320, hu360]
  ipm have hu28 consuming [hu28, hu56] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 56#64) (m := 28) (n := 24) (k := 52) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu80] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 80#64) (m := 52) (n := 152) (k := 204) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu232] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 232#64) (m := 204) (n := 24) (k := 228) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu256a] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 256#64) (m := 228) (n := 64) (k := 292) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu320] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 320#64) (m := 292) (n := 24) (k := 316) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu344] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 344#64) (m := 316) (n := 16) (k := 332) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu360] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 360#64) (m := 332) (n := 40) (k := 372) rfl (by bv_omega)
  ipm have hall consuming [hu28, hu400] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 400#64) (m := 372) (n := 1008) (k := 1380) rfl (by bv_omega)
  ipm goal apply hyp hret; ipm frame

private theorem td_blk12_ok
    (sretPtr w0 w28 w8 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40)
    (hw28 : leBytes32 (w28.truncate 32) = (tail40.drop 16).take 4)
    (hw8 : leBytes32 (w8.truncate 32) = tail40.drop 36)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 tail40,
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
      ptsTo (ab 0 + 688#64) .full ((tail40.drop 20).take 16) ∗
      ptsTo (ab 0 + 704#64) .full (tail40.take 16) ∗
      ptsToUninit (ab 0 + 832#64) 32 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗ ptsToUninit (ab 0 + 232#64) 24 ∗
        ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
        ptsToUninit (ab 0 + 688#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 32) -∗ retPost [])) ⊢
    tdWP 12 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0, .int .w64 w28, .int .w64 w8,
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)] := by
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
  ipm enter as [hsret, hwand, hrcs, hpqr, hu320, hu360_40, hc16p, hb0p, hu832_32, hheap, hret]
  ipm have [hu360, hu376r] consuming [hu360_40] by u_split_ab (ab 0) 360 16 24 376
  ipm have [hu376, hu380r] consuming [hu376r] by u_split_ab (ab 0) 376 4 20 380
  ipm have [hu380, hu396] consuming [hu380r] by u_split_ab (ab 0) 380 16 4 396
  ipm have [hu832, hu848] consuming [hu832_32] by u_split_ab (ab 0) 832 16 16 848
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to hu360
  ipm ctx rename H11111 to hu376
  ipm ctx rename H to hu380
  ipm ctx rename H1111 to hu396
  ipm ctx rename H111 to hu832
  ipm ctx rename H11 to hu848
  ipm have ht40p consuming [hu360, hu376, hu380, hu396] by
    (show (ptsTo (ab 0 + 360#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail40.take 16))) ∗
        ptsTo (ab 0 + 376#64) .full (Val.encodeLE .w32 (.int .w32 (w28.truncate 32))) ∗
        ptsTo (ab 0 + 380#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail40.drop 20).take 16))) ∗
        ptsTo (ab 0 + 396#64) .full (Val.encodeLE .w32 (.int .w32 (w8.truncate 32)))) ⊢
        ptsTo (ab 0 + 360#64) .full tail40 by
      simp only [Val.encodeLE_decodeLE .w128 hb0, Val.encodeLE_decodeLE .w128 hc16]
      change (ptsTo (ab 0 + 360#64) .full (tail40.take 16) ∗
        ptsTo (ab 0 + 376#64) .full (leBytes32 (w28.truncate 32)) ∗
        ptsTo (ab 0 + 380#64) .full ((tail40.drop 20).take 16) ∗
        ptsTo (ab 0 + 396#64) .full (leBytes32 (w8.truncate 32))) ⊢ _
      rw [hw28, hw8, show ab 0 + 376#64 = (ab 0 + 360#64) + 16#64 by bv_omega,
          show ab 0 + 380#64 = (ab 0 + 360#64) + 20#64 by bv_omega,
          show ab 0 + 396#64 = (ab 0 + 360#64) + 36#64 by bv_omega]
      exact Entails.of_eq (ptsTo_split4 (p := ab 0 + 360#64) (bs := tail40) 16 4 16 (by simp [ht40]) (by simp [ht40])).symm)
  ipm goal apply by (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [ht40p]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [herr, hheap, hu56, hu232, hu320, hu360]
  ipm update hr688 consuming [hc16p] by ptsTo_reclaim_len 16 hc16
  ipm update hr704 consuming [hb0p] by ptsTo_reclaim_len 16 hb0
  ipm update hr832 consuming [hu832] by u_reclaim_enc (ab 0 + 832#64) .w128 _
  ipm update hr848 consuming [hu848] by u_reclaim_enc (ab 0 + 848#64) .w128 _
  ipm have hu688_32 consuming [hr688, hr704] by u_merge_ab (ab 0) 688 16 16 704
  ipm have hu832_32 consuming [hr832, hr848] by u_merge_ab (ab 0) 832 16 16 848
  ipm goal apply hyp hret; ipm frame

private theorem td_blk11_ok
    (x2 sretPtr : BitVec 64) (b704 : List (BitVec 8)) (hb704 : b704.length = 16)
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
      ptsToUninit (ab 0 + 688#64) 16 ∗ ptsTo (ab 0 + 704#64) .full b704 ∗
      ptsToUninit (ab 0 + 832#64) 32 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗ ptsToUninit (ab 0 + 232#64) 24 ∗
        ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
        ptsToUninit (ab 0 + 688#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 32) -∗ retPost [])) ⊢
    tdWP 11 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 x2,
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)] := by
  ipm enter as [hsret, hrcs, hpqr, hu320, hu360_40, hu688, hb0p, hu832_32, hheap, hret]
  ipm have [hu360, hu376r] consuming [hu360_40] by u_split_ab (ab 0) 360 16 24 376
  ipm have [hu376, hu380r] consuming [hu376r] by u_split_ab (ab 0) 376 4 20 380
  ipm have [hu380, hu396] consuming [hu380r] by u_split_ab (ab 0) 380 16 4 396
  ipm have [hu832, hu848] consuming [hu832_32] by u_split_ab (ab 0) 832 16 16 848
  v5_ipm_do prog_enter
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  rename_i c16 hc16
  ipm ctx rename H1 to hu360
  ipm ctx rename H11111 to hu376
  ipm ctx rename H to hu380
  ipm ctx rename H1111 to hu396
  ipm ctx rename H111 to hu832
  ipm ctx rename H11 to hu848
  ipm ctx rename H111111 to hc16p
  let w8 : BitVec 64 := 0x8000000000000018#64
  let w0 : BitVec 64 := w8 - 4#64
  let tail40 := b704 ++ leBytes32 (x2.truncate 32) ++ c16 ++ leBytes32 (w8.truncate 32)
  have ht40 : tail40.length = 40 := by simp [tail40, hb704, hc16, leBytes32]
  have hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 20 := by decide
  have hb0_eq : tail40.take 16 = b704 := by dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.take_left' hb704]
  have hm4_eq : (tail40.drop 16).take 4 = leBytes32 (x2.truncate 32) := by
    dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.drop_left' hb704, List.take_left' (by rfl)]
  have hc16_eq : (tail40.drop 20).take 16 = c16 := by
    dsimp only [tail40]; rw [List.append_assoc, List.drop_left' (by simp [hb704, leBytes32]), List.take_left' hc16]
  have he4_eq : tail40.drop 36 = leBytes32 (w8.truncate 32) := by
    dsimp only [tail40]; rw [List.drop_left' (by simp [hb704, hc16, leBytes32])]
  ipm have [hsret, hwand] consuming [hsret] by
    emp_add (by rw [hw0]; exact spe_copy_wand m.Block sretPtr 20 tail40 hsret48 (by decide) ht40 :
      emp ⊢ ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full))
  ipm have ht40p consuming [hu360, hu376, hu380, hu396] by
    (show (ptsTo (ab 0 + 360#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 b704)) ∗
        ptsTo (ab 0 + 376#64) .full (Val.encodeLE .w32 (.int .w32 (x2.truncate 32))) ∗
        ptsTo (ab 0 + 380#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 c16)) ∗
        ptsTo (ab 0 + 396#64) .full (Val.encodeLE .w32 (.int .w32 (w8.truncate 32)))) ⊢
        ptsTo (ab 0 + 360#64) .full tail40 by
      simp only [Val.encodeLE_decodeLE .w128 hb704, Val.encodeLE_decodeLE .w128 hc16]
      change (ptsTo (ab 0 + 360#64) .full b704 ∗
        ptsTo (ab 0 + 376#64) .full (leBytes32 (x2.truncate 32)) ∗
        ptsTo (ab 0 + 380#64) .full c16 ∗
        ptsTo (ab 0 + 396#64) .full (leBytes32 (w8.truncate 32))) ⊢ _
      rw [← hb0_eq, ← hm4_eq, ← hc16_eq, ← he4_eq,
          show ab 0 + 376#64 = (ab 0 + 360#64) + 16#64 by bv_omega,
          show ab 0 + 380#64 = (ab 0 + 360#64) + 20#64 by bv_omega,
          show ab 0 + 396#64 = (ab 0 + 360#64) + 36#64 by bv_omega]
      exact Entails.of_eq (ptsTo_split4 (p := ab 0 + 360#64) (bs := tail40) 16 4 16 (by simp [ht40]) (by simp [ht40])).symm)
  ipm goal apply by (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [ht40p]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [herr, hheap, hu56, hu232, hu320, hu360]
  ipm update hr688 consuming [hc16p] by ptsTo_reclaim_len 16 hc16
  ipm update hr704 consuming [hb0p] by ptsTo_reclaim_len 16 hb704
  ipm update hr832 consuming [hu832] by u_reclaim_enc (ab 0 + 832#64) .w128 _
  ipm update hr848 consuming [hu848] by u_reclaim_enc (ab 0 + 848#64) .w128 _
  ipm have hu688_32 consuming [hr688, hr704] by u_merge_ab (ab 0) 688 16 16 704
  ipm have hu832_32 consuming [hr832, hr848] by u_merge_ab (ab 0) 832 16 16 848
  ipm goal apply hyp hret; ipm frame

private theorem td_blk62_ok
    (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗
      TdErrSret sretPtr w0 tail40, ptsToUninit (ab 0 + 28#64) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 256#64) 104 ∗ ptsTo (ab 0 + 360#64) .full tail40 ∗
      ptsToUninit (ab 0 + 400#64) 1008 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 62 [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufCap), .int .w64 sretPtr,
      .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  ipm enter as [hbu, hblk, hsret, hwand, hu28, hrcs, hu80, hpqr, hu256, ht40p, hu400, hheap, hret]
  v5_ipm_do prog_steps_block
  td_free bufPtr, bufCap, pa, sa, [hbu, hblk, hheap], hbuf_nz
  dsimp only [wpOps, wpTerm]
  ipm goal apply by (td_blk13_full_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40)
  ipm frame!

private theorem td_blk29_ok
    (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : TdHab ab) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      ptsToUninit (ab 0 + 28#64) 28 ∗ TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
      ptsToUninit (ab 0 + 320#64) 40 ∗ RustVecU8Own m.Block (ab 0 + 360#64) .full pt ∗
      ptsToUninit (ab 0 + 384#64) 1024 ∗ m.Heap pa sa ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 29 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr] := by
  ipm enter as [hsret, hstate, hu28, htr, hu320, hpt, hu384, hheap, hret]
  ipm have ⟨pure pt24, pure hpt24, hpt24p, hptWand⟩ consuming [hpt] by
    reloc_vecU8 m.Block .full pt (ab 0 + 360#64) (sretPtr + 8#64) (by bv_omega)
  have hpt16 : (pt24.take 16).length = 16 := by simp [hpt24]
  have hpt8 : (pt24.drop 16).length = 8 := by simp [hpt24]
  ipm have [hpt16p, hpt8p] consuming [hpt24p] by Entails.of_eq (ptsTo_split2 (bs := pt24) (n := 16) (by omega) (by omega))
  ipm have [hs0, hs123] consuming [hsret] by u_split_0 sretPtr 8 40
  ipm have [hs1, hs23] consuming [hs123] by u_split_ab sretPtr 8 16 24 24
  ipm have [hs2, hs3] consuming [hs23] by u_split_ab sretPtr 24 8 16 32
  ipm have [hu320a, hu336r] consuming [hu320] by u_split_ab (ab 0) 320 16 24 336
  ipm have [hu336, hu344] consuming [hu336r] by u_split_ab (ab 0) 336 8 16 344
  ipm have [hu384a, hu400r] consuming [hu384] by u_split_ab (ab 0) 384 16 1008 400
  ipm have [hu400, hu664] consuming [hu400r] by u_split_ab (ab 0) 400 264 744 664
  ipm have hpt8p consuming [hpt8p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 360) (b := 16) (c := 376) rfl] : ptsTo (ab 0 + 360#64 + 16#64) .full (pt24.drop 16) = ptsTo (ab 0 + 376#64) .full (pt24.drop 16))
  ipm have ⟨pure tr264, pure htr264, htr264p, htrWand⟩ consuming [htr] by
    HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr (ab 0 + 56#64) (ab 0 + 400#64)
      (ab0_off_bound hab (off := 400) (len := 264) (by omega))
  v5_ipm_do prog_steps_block
  ipm ctx rename H111 to hu320a
  ipm ctx rename H11 to hu336
  ipm ctx rename H1 to hs1
  ipm ctx rename H to hs2
  td_exec 11, 8, 3, 1, (E.memcpyOk .full tr264), memcpyUninitSpec, [hu400, htr264p] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [htr264]; rfl, ab0_off_bound hab (off := 400) (len := 264) (by omega),
        ab0_off_bound hab (off := 56) (len := 264) (by omega)⟩
    · ipm frame
  ipm intro pure _mc
  ipm intro [htrDst, htrSrc, pure _hmc]
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  ipm have htrAt400 consuming [htrWand, htrDst] by sepImp_mp _ _
  v5_ipm_do prog_steps
  td_exec 12, 9, 2, 0, (E.pext.tr_apply_to_session_ok (ab 0 + 400#64) statePtr tr sd pa sa), trApplyToSessionStateSpec, [htrAt400, hstate, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, hpa, hsa⟩
    · ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hp1, htrU, hstate', hheap'⟩
  rcases hp1 with ⟨hpa1, hsa1⟩
  v5_ipm_do prog_steps
  ipm update exists pad16, [pure hpad16, hpad16p] from hyp hs3
  td_exec 13, 10, 1, 1, (E.pext.session_state_clear_unack_ok statePtr (applyTrProto tr sd) pa1 sa1), clearUnackPreKeyMsgSpec, [hstate', hheap'] by
    ipm goal split left []
    · ipm goal pure; rfl
    · ipm frame
  ipm intro pure _cu
  ipm intro [hstate'', hheap'']
  v5_ipm_do prog_steps
  ipm ctx rename H to hs0
  ipm update hr56 consuming [htrSrc] by ptsTo_reclaim_len 264 htr264
  ipm update hr320 consuming [hu320a] by u_reclaim_enc (ab 0 + 320#64) .w128 _
  ipm update hr336 consuming [hu336] by u_reclaim_enc (ab 0 + 336#64) .w64 _
  ipm update hr360 consuming [hpt16p] by ptsTo_reclaim_len 16 hpt16
  ipm update hr376 consuming [hpt8p] by ptsTo_reclaim_len 8 hpt8
  ipm have hu28 consuming [hu28, hr56] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 56#64) (m := 28) (n := 264) (k := 292) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hr320] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 320#64) (m := 292) (n := 16) (k := 308) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hr336] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 336#64) (m := 308) (n := 8) (k := 316) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu344] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 344#64) (m := 316) (n := 16) (k := 332) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hr360] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 360#64) (m := 332) (n := 16) (k := 348) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hr376] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 376#64) (m := 348) (n := 8) (k := 356) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, hu384a] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 384#64) (m := 356) (n := 16) (k := 372) rfl (by bv_omega)
  ipm have hu28 consuming [hu28, htrU] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 400#64) (m := 372) (n := 264) (k := 636) rfl (by bv_omega)
  ipm have hall consuming [hu28, hu664] by u_merge (p := ab 0 + 28#64) (q := ab 0 + 664#64) (m := 636) (n := 744) (k := 1380) rfl (by bv_omega)
  ipm have hsPt24 consuming [hs1, hs2] by
    (show (ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 (pt24.take 16))))) ∗
        ptsTo (sretPtr + 24#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 0 (pt24.drop 16)))))) ⊢
        ptsTo (sretPtr + 8#64) .full pt24 by
      simp only [eval_encode_decode_slice .w128 hpt16, eval_encode_decode_slice .w64 hpt8]
      rw [show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega]
      exact Entails.of_eq (ptsTo_split2 (p := sretPtr + 8#64) (bs := pt24) (n := 16) (by omega) (by omega)).symm)
  ipm have hptVec consuming [hptWand, hsPt24] by sepImp_mp _ _
  ipm goal apply hyp hret
  ipm goal exists pa1, sa1
  ipm goal split left []; · ipm goal pure; exact ⟨hpa1, hsa1⟩
  ipm goal split left [hs0, hptVec, hpad16p]
  · dsimp only [PollReadyVecResultOwn, ptsToU64, Protocol.DefsLayout.resultOkNeg2Word]
    ipm goal exists pad16
    ipm goal split left []; · ipm goal pure; exact ⟨hsret48, hpad16⟩
    ipm frame
  · ipm frame

/-! ## 5. Stage 1 (`is_self_send`: blks 0–7, 34) -/

set_option hygiene false in
local macro "TdB1Args" sret:term:max state:term:max sm:term:max mt:term:max st:term:max rcv:term:max : term =>
  `([.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $state, .int .w64 $sm,
     .int .w64 (ab 0 + 1280#64), .int .w64 $mt, .int .w64 $st, .int .w64 $rcv, .int .w64 (ab 0 + 1408#64)])

set_option hygiene false in
local macro:60 "TdAddrs" "," rest:term:60 : term =>
  `(ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ $rest)

private theorem td_blk3_ok
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 : BitVec 64)
    (b1280 : Option (List (BitVec 8)) := none)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit (ab 0 + 1024#64) 16 ∗
      (match b1280 with | none => ptsToUninit (ab 0 + 1280#64) 8 | some bs => ⌜bs.length = 8⌝ ∗ ptsTo (ab 0 + 1280#64) .full bs) ∗
      ((ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1280#64) 8) -∗
        tdWP 8 (.int .w64 0#64 :: TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr))) ⊢
    tdWP 3 (TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr ++ [.int .w64 w0, .int .w64 w1]) := by
  cases b1280 with
  | none =>
    dsimp only
    ipm enter as [hctx, hu1024_16, h1280in, hk8]
    ipm have [hu1024, hu1032] consuming [hu1024_16] by u_split_ab (ab 0) 1024 8 8 1032
    ipm have [hlog, hu1024] consuming [hctx, hu1024] by
      (show (ctx ∗ ptsToUninit (ab 0 + 1024#64) 8) ⊢
        (ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 1024#64) 8) from
        sepConj_mono_left _ E.maxLogOff)
    v5_ipm_do prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_store))
    rw [td_symAddr2_eq pl ctx m pops]
    td_step_ops
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H3 to h1024
    ipm ctx rename H4 to h1032
    ipm ctx rename H to h1280
    ipm update hr1024 consuming [h1024] by u_reclaim8 (ab 0 + 1024#64) _
    ipm update hr1032 consuming [h1032] by u_reclaim8 (ab 0 + 1032#64) _
    ipm update hr1280 consuming [h1280] by u_reclaim8 (ab 0 + 1280#64) _
    ipm have hu1024_16 consuming [hr1024, hr1032] by u_merge_ab (ab 0) 1024 8 8 1032
    ipm goal apply hyp hk8; ipm frame
  | some bs =>
    dsimp only
    ipm enter as [hctx, hu1024_16, [pure hbs, h1280p], hk8]
    ipm have [hu1024, hu1032] consuming [hu1024_16] by u_split_ab (ab 0) 1024 8 8 1032
    ipm have [hlog, hu1024] consuming [hctx, hu1024] by
      (show (ctx ∗ ptsToUninit (ab 0 + 1024#64) 8) ⊢
        (ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 1024#64) 8) from
        sepConj_mono_left _ E.maxLogOff)
    ipm have h1280p consuming [h1280p] by ptsTo_as_enc (ab 0 + 1280#64) .w64 hbs
    v5_ipm_do prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_store))
    rw [td_symAddr2_eq pl ctx m pops]
    td_step_ops
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H3 to h1024
    ipm ctx rename H4 to h1032
    ipm ctx rename H to h1280
    ipm update hr1024 consuming [h1024] by u_reclaim8 (ab 0 + 1024#64) _
    ipm update hr1032 consuming [h1032] by u_reclaim8 (ab 0 + 1032#64) _
    ipm update hr1280 consuming [h1280] by u_reclaim8 (ab 0 + 1280#64) _
    ipm have hu1024_16 consuming [hr1024, hr1032] by u_merge_ab (ab 0) 1024 8 8 1032
    ipm goal apply hyp hk8; ipm frame

private theorem td_blk2_ok
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 56#64) 352 ∗
      ptsToU64 (ab 0 + 408#64) .full w0 ∗ ptsToU64 (ab 0 + 416#64) .full w1 ∗
      ptsToUninit (ab 0 + 424#64) 984 ∗
      ((ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ ptsToUninit (ab 0 + 56#64) 1352) -∗
        tdWP 8 (.int .w64 0#64 :: TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr))) ⊢
    tdWP 2 (TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr) := by
  ipm enter as [hctx, hu28, hsender, hu56, hw0, hw1, hu424, hk8]
  ipm have [hu424a, hu1024r] consuming [hu424] by u_split_ab (ab 0) 424 600 384 1024
  ipm have [hu1024, hu1040r] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 368 1040
  ipm have [hu1040, hu1280r] consuming [hu1040r] by u_split_ab (ab 0) 1040 240 128 1280
  ipm have [hu1280, hu1288] consuming [hu1280r] by u_split_ab (ab 0) 1280 8 120 1288
  v5_ipm_do prog_enter
  td_step_ops
  ipm goal apply by (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 none)
  ipm goal split left [hctx]; · ipm frame
  ipm goal split left [hu1024]; · ipm frame
  ipm goal split left [hu1280]; · ipm frame
  ipm intro [hu1024, hu1280]
  ipm update hr408 consuming [hw0] by u_reclaim8 (ab 0 + 408#64) w0
  ipm update hr416 consuming [hw1] by u_reclaim8 (ab 0 + 416#64) w1
  ipm have hu56 consuming [hu56, hr408] by u_merge_ab (ab 0) 56 352 8 408
  ipm have hu56 consuming [hu56, hr416] by u_merge_ab (ab 0) 56 360 8 416
  ipm have hu56 consuming [hu56, hu424a] by u_merge_ab (ab 0) 56 368 600 424
  ipm have hu56 consuming [hu56, hu1024] by u_merge_ab (ab 0) 56 968 16 1024
  ipm have hu56 consuming [hu56, hu1040] by u_merge_ab (ab 0) 56 984 240 1040
  ipm have hu56 consuming [hu56, hu1280] by u_merge_ab (ab 0) 56 1224 8 1280
  ipm have hu56 consuming [hu56, hu1288] by u_merge_ab (ab 0) 56 1232 120 1288
  ipm goal apply hyp hk8; ipm frame

private theorem td_blk6_none_ok
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (localIk : IdentityKey) (pad54 : List (BitVec 8)) (h54 : pad54.length = 54)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 56#64) 344 ∗
      ptsToU8 (ab 0 + 400#64) .full 0#8 ∗ ptsToU8 (ab 0 + 401#64) .full 0#8 ∗
      ptsTo (ab 0 + 402#64) .full pad54 ∗ ptsToUninit (ab 0 + 456#64) 824 ∗
      IdentityKeyAt (ab 0 + 1280#64) .full localIk ∗ ptsToUninit (ab 0 + 1312#64) 96 ∗
      ((ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 56#64) 1352) -∗
        tdWP 8 (.int .w64 0#64 :: TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr))) ⊢
    tdWP 6 (TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr) := by
  ipm enter as [hctx, hu28, hsender, hu56, ht0, ht1, hpad54, hu456, hlik, hu1312, hk8]
  have hp0l : (pad54.take 4).length = 4 := by simp [h54]
  have hp1l : ((pad54.drop 4).take 2).length = 2 := by simp [h54]
  have hp2l : ((pad54.drop 6).take 8).length = 8 := by simp [h54]
  have hp3l : ((pad54.drop 14).take 8).length = 8 := by simp [h54]
  have hp5l : ((pad54.drop 23).take 8).length = 8 := by simp [h54]
  have hp7l : (pad54.drop 32).length = 22 := by simp [h54]
  ipm have [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7] consuming [hpad54] by
    Entails.of_eq (ptsTo_split_4_2_8_8_1_8_1 (ab 0 + 402#64) pad54 (by omega) (by omega))
  ipm have hp1 consuming [hp1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 4) (c := 406) rfl] : ptsTo (ab 0 + 402#64 + 4#64) .full ((pad54.drop 4).take 2) = ptsTo (ab 0 + 406#64) .full ((pad54.drop 4).take 2))
  ipm have hp2 consuming [hp2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 6) (c := 408) rfl] : ptsTo (ab 0 + 402#64 + 6#64) .full ((pad54.drop 6).take 8) = ptsTo (ab 0 + 408#64) .full ((pad54.drop 6).take 8))
  ipm have hp3 consuming [hp3] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 14) (c := 416) rfl] : ptsTo (ab 0 + 402#64 + 14#64) .full ((pad54.drop 14).take 8) = ptsTo (ab 0 + 416#64) .full ((pad54.drop 14).take 8))
  ipm have hp4 consuming [hp4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 22) (c := 424) rfl] : ptsTo (ab 0 + 402#64 + 22#64) .full [pad54.getD 22 0#8] = ptsTo (ab 0 + 424#64) .full [pad54.getD 22 0#8])
  ipm have hp5 consuming [hp5] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 23) (c := 425) rfl] : ptsTo (ab 0 + 402#64 + 23#64) .full ((pad54.drop 23).take 8) = ptsTo (ab 0 + 425#64) .full ((pad54.drop 23).take 8))
  ipm have hp6 consuming [hp6] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 31) (c := 433) rfl] : ptsTo (ab 0 + 402#64 + 31#64) .full [pad54.getD 31 0#8] = ptsTo (ab 0 + 433#64) .full [pad54.getD 31 0#8])
  ipm have hp7 consuming [hp7] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 32) (c := 434) rfl] : ptsTo (ab 0 + 402#64 + 32#64) .full (pad54.drop 32) = ptsTo (ab 0 + 434#64) .full (pad54.drop 32))
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  ipm have [pure _hlikB, hlikP] from hyp hlik
  have hlb32 : localIk.publicKey.bytes.toList.length = 32 := localIk.publicKey.bytes.toList_length
  ipm have [hlik8, hlik24] consuming [hlikP] by
    Entails.of_eq (ptsTo_split2 (p := ab 0 + 1280#64) (bs := localIk.publicKey.bytes.toList) (n := 8) (by omega) (by omega))
  ipm have hlik24 consuming [hlik24] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288) rfl] : ptsTo (ab 0 + 1280#64 + 8#64) .full (localIk.publicKey.bytes.toList.drop 8) = ptsTo (ab 0 + 1288#64) .full (localIk.publicKey.bytes.toList.drop 8))
  ipm have [hu56a, hu352r] consuming [hu56] by u_split_ab (ab 0) 56 296 48 352
  ipm have [hu352, hu360r] consuming [hu352r] by u_split_ab (ab 0) 352 8 40 360
  ipm have [hu360, hu361] consuming [hu360r] by u_split_ab (ab 0) 360 1 39 361
  ipm have [hu456a, hu976r] consuming [hu456] by u_split_ab (ab 0) 456 520 304 976
  ipm have [hu976, hu980r] consuming [hu976r] by u_split_ab (ab 0) 976 4 300 980
  ipm have [hu980, hu982r] consuming [hu980r] by u_split_ab (ab 0) 980 2 298 982
  ipm have [hu982, hu1024r] consuming [hu982r] by u_split_ab (ab 0) 982 42 256 1024
  ipm have [hu1024, hu1040] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 240 1040
  v5_ipm_do prog_enter
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111 to h976
  ipm ctx rename H11 to h980
  ipm ctx rename H1 to h352
  ipm ctx rename H to h360
  ipm goal apply by (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 (some (localIk.publicKey.bytes.toList.take 8)))
  ipm goal split left [hctx]; · ipm frame
  ipm goal split left [hu1024]; · ipm frame
  ipm goal split left [hlik8]
  · ipm goal split left []; · ipm goal pure; simp [hlb32]
    ipm frame
  ipm intro [hu1024, hr1280]
  ipm update hr352 consuming [h352] by u_reclaim_enc (ab 0 + 352#64) .w64 _
  ipm update hr360 consuming [h360] by u_reclaim_enc (ab 0 + 360#64) .w8 _
  ipm update hr400 consuming [ht0] by u_reclaim1 (ab 0 + 400#64) 0#8
  ipm update hr401 consuming [ht1] by u_reclaim1 (ab 0 + 401#64) 0#8
  ipm update hr402 consuming [hp0] by ptsTo_reclaim_len 4 hp0l
  ipm update hr406 consuming [hp1] by ptsTo_reclaim_len 2 hp1l
  ipm update hr408 consuming [hp2] by ptsTo_reclaim_len 8 hp2l
  ipm update hr416 consuming [hp3] by ptsTo_reclaim_len 8 hp3l
  ipm update hr424 consuming [hp4] by u_reclaim1 (ab 0 + 424#64) _
  ipm update hr425 consuming [hp5] by ptsTo_reclaim_len 8 hp5l
  ipm update hr433 consuming [hp6] by u_reclaim1 (ab 0 + 433#64) _
  ipm update hr434 consuming [hp7] by ptsTo_reclaim_len 22 hp7l
  ipm update hr976 consuming [h976] by u_reclaim_enc (ab 0 + 976#64) .w32 _
  ipm update hr980 consuming [h980] by u_reclaim_enc (ab 0 + 980#64) .w16 _
  ipm update hr1288 consuming [hlik24] by ptsTo_reclaim_len (bs := localIk.publicKey.bytes.toList.drop 8) 24 (by simp [hlb32])
  ipm have hu56 consuming [hu56a, hr352] by u_merge_ab (ab 0) 56 296 8 352
  ipm have hu56 consuming [hu56, hr360] by u_merge_ab (ab 0) 56 304 1 360
  ipm have hu56 consuming [hu56, hu361] by u_merge_ab (ab 0) 56 305 39 361
  ipm have hu56 consuming [hu56, hr400] by u_merge_ab (ab 0) 56 344 1 400
  ipm have hu56 consuming [hu56, hr401] by u_merge_ab (ab 0) 56 345 1 401
  ipm have hu56 consuming [hu56, hr402] by u_merge_ab (ab 0) 56 346 4 402
  ipm have hu56 consuming [hu56, hr406] by u_merge_ab (ab 0) 56 350 2 406
  ipm have hu56 consuming [hu56, hr408] by u_merge_ab (ab 0) 56 352 8 408
  ipm have hu56 consuming [hu56, hr416] by u_merge_ab (ab 0) 56 360 8 416
  ipm have hu56 consuming [hu56, hr424] by u_merge_ab (ab 0) 56 368 1 424
  ipm have hu56 consuming [hu56, hr425] by u_merge_ab (ab 0) 56 369 8 425
  ipm have hu56 consuming [hu56, hr433] by u_merge_ab (ab 0) 56 377 1 433
  ipm have hu56 consuming [hu56, hr434] by u_merge_ab (ab 0) 56 378 22 434
  ipm have hu56 consuming [hu56, hu456a] by u_merge_ab (ab 0) 56 400 520 456
  ipm have hu56 consuming [hu56, hr976] by u_merge_ab (ab 0) 56 920 4 976
  ipm have hu56 consuming [hu56, hr980] by u_merge_ab (ab 0) 56 924 2 980
  ipm have hu56 consuming [hu56, hu982] by u_merge_ab (ab 0) 56 926 42 982
  ipm have hu56 consuming [hu56, hu1024] by u_merge_ab (ab 0) 56 968 16 1024
  ipm have hu56 consuming [hu56, hu1040] by u_merge_ab (ab 0) 56 984 240 1040
  ipm have hu56 consuming [hu56, hr1280] by u_merge_ab (ab 0) 56 1224 8 1280
  ipm have hu56 consuming [hu56, hr1288] by u_merge_ab (ab 0) 56 1232 24 1288
  ipm have hu56 consuming [hu56, hu1312] by u_merge_ab (ab 0) 56 1256 96 1312
  ipm goal apply hyp hk8; ipm frame

private theorem td_blk6_some_ok
    (hab : TdHab ab)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey) (pad22 : List (BitVec 8)) (h22 : pad22.length = 22)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 56#64) 344 ∗
      ptsToU8 (ab 0 + 400#64) .full 0#8 ∗ ptsToU8 (ab 0 + 401#64) .full 1#8 ∗
      IdentityKeyAt (ab 0 + 402#64) .full remoteIk ∗ ptsTo (ab 0 + 434#64) .full pad22 ∗
      ptsToUninit (ab 0 + 456#64) 824 ∗
      IdentityKeyAt (ab 0 + 1280#64) .full localIk ∗ ptsToUninit (ab 0 + 1312#64) 96 ∗
      TdAddrs,
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName⌝ -∗
        (ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 56#64) 1352 ∗ TdAddrs, emp) -∗
        tdWP 8 (.int .w64 selfW :: TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr))) ⊢
    tdWP 6 (TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr) := by
  ipm enter as [hu28, hsender, hu56, ht0, ht1, hrik, hpad22, hu456, hlik, hu1312, hsAddr, hrAddr, hk8]
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  ipm have [pure _hrikB, hrikP] from hyp hrik
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  ipm have [hr0p, hr1p, hr2p, hr3p, hr4p, hr5p, hr6p, hr7p] consuming [hrikP] by
    Entails.of_eq (ptsTo_split_4_2_8_8_1_8_1 (ab 0 + 402#64) rb (by omega) (by omega))
  ipm have hr1p consuming [hr1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 4) (c := 406) rfl] : ptsTo (ab 0 + 402#64 + 4#64) .full r1 = ptsTo (ab 0 + 406#64) .full r1)
  ipm have hr2p consuming [hr2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 6) (c := 408) rfl] : ptsTo (ab 0 + 402#64 + 6#64) .full r2 = ptsTo (ab 0 + 408#64) .full r2)
  ipm have hr3p consuming [hr3p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 14) (c := 416) rfl] : ptsTo (ab 0 + 402#64 + 14#64) .full r3 = ptsTo (ab 0 + 416#64) .full r3)
  ipm have hr4p consuming [hr4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 22) (c := 424) rfl] : ptsTo (ab 0 + 402#64 + 22#64) .full [r4] = ptsTo (ab 0 + 424#64) .full [r4])
  ipm have hr5p consuming [hr5p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 23) (c := 425) rfl] : ptsTo (ab 0 + 402#64 + 23#64) .full r5 = ptsTo (ab 0 + 425#64) .full r5)
  ipm have hr6p consuming [hr6p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 402) (b := 31) (c := 433) rfl] : ptsTo (ab 0 + 402#64 + 31#64) .full [r6] = ptsTo (ab 0 + 433#64) .full [r6])
  ipm ctx clear [hr7p]
  ipm have [hu56a, hu352r] consuming [hu56] by u_split_ab (ab 0) 56 296 48 352
  ipm have [hu352, hu360r] consuming [hu352r] by u_split_ab (ab 0) 352 8 40 360
  ipm have [hu360, hu361] consuming [hu360r] by u_split_ab (ab 0) 360 1 39 361
  ipm have [hu456a, hu976r] consuming [hu456] by u_split_ab (ab 0) 456 520 304 976
  ipm have [hu976, hu980r] consuming [hu976r] by u_split_ab (ab 0) 976 4 300 980
  ipm have [hu980, hu982] consuming [hu980r] by u_split_ab (ab 0) 980 2 298 982
  ipm have hr0p consuming [hr0p] by ptsTo_as_le32 (ab 0 + 402#64) hr0
  ipm have hr1p consuming [hr1p] by ptsTo_as_le16 (ab 0 + 406#64) hr1
  ipm have hr2p consuming [hr2p] by ptsTo_as_le64 (ab 0 + 408#64) hr2
  ipm have hr3p consuming [hr3p] by ptsTo_as_le64 (ab 0 + 416#64) hr3
  ipm have hr5p consuming [hr5p] by ptsTo_as_le64 (ab 0 + 425#64) hr5
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111 to h976
  ipm ctx rename H11 to h980
  ipm ctx rename H1 to h352
  ipm ctx rename H to h360
  -- Reassemble ab 0 + 400..409 as [8, 1] directly on ptsTo (no bupd needed before store!)
  ipm have h400_8 consuming [ht0, ht1, hr0p, hr1p] by
    (show (ptsTo (ab 0 + 400#64) .full [0#8] ∗ ptsTo (ab 0 + 401#64) .full [1#8] ∗
        ptsTo (ab 0 + 402#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
        ptsTo (ab 0 + 406#64) .full (leBytes16 (word16OfBytesLE r1 0))) ⊢
        ptsTo (ab 0 + 400#64) .full ([0#8, 1#8] ++ r0 ++ r1) by
      refine Entails.of_eq ?_
      rw [le32_word32 hr0, le16_word16 hr1, ← sepConj_assoc, ← sepConj_assoc,
          ptsTo_join_step (p := ab 0 + 400#64) (q := ab 0 + 401#64) (by simp) (by simp),
          ptsTo_join_step (p := ab 0 + 400#64) (q := ab 0 + 402#64) (by simp) (by simp [hr0]),
          ptsTo_join_step (p := ab 0 + 400#64) (q := ab 0 + 406#64) (by simp [hr0]) (by simp [hr0, hr1])]
      simp)
  ipm have h400_8 consuming [h400_8] by ptsTo_as_enc (ab 0 + 400#64) .w64 (bs := [0#8, 1#8] ++ r0 ++ r1) (by simp [hr0, hr1])
  ipm have [h408_1, h409_7] consuming [hr2p] by
    Entails.of_eq (by
      rw [le64_word64 hr2, ptsTo_split2 (p := ab 0 + 408#64) (bs := r2) (n := 1) (by omega) (by omega),
          show r2.take 1 = [r2.getD 0 0#8] by simpa using list_take1_drop r2 0 0#8 (by omega),
          ab_add (ab 0) (a := 408) (b := 1) (c := 409) rfl] :
      ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE r2 0)) =
        (ptsTo (ab 0 + 408#64) .full [r2.getD 0 0#8] ∗ ptsTo (ab 0 + 409#64) .full (r2.drop 1)))
  ipm have [hu56_4, hu60r] consuming [hu56a] by u_split_ab (ab 0) 56 4 292 60
  ipm have [hu60_2, hu62r] consuming [hu60r] by u_split_ab (ab 0) 60 2 290 62
  ipm have [hu62_1, hu63r] consuming [hu62r] by u_split_ab (ab 0) 62 1 289 63
  ipm have [hu63_8, hu71r] consuming [hu63r] by u_split_ab (ab 0) 63 8 281 71
  ipm have [hu71_8, hu79r] consuming [hu71r] by u_split_ab (ab 0) 71 8 273 79
  ipm have [hu79_8, hu87r] consuming [hu79r] by u_split_ab (ab 0) 79 8 265 87
  ipm have [hu87_1, hu88] consuming [hu87r] by u_split_ab (ab 0) 87 1 264 88
  v5_ipm_do prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  ipm ctx rename H1 to h400w
  ipm ctx rename H11 to h408w
  ipm ctx rename H to h56w
  have hr2d : (r2.drop 1 ++ [r3.getD 0 0#8]).length = 8 := by simp [hr2]
  ipm have [h400_1, h401_8] consuming [h400w, h408w] by
    (show (ptsTo (ab 0 + 400#64) .full (leBytes64 (word64OfBytesLE r2 0)) ∗
        ptsTo (ab 0 + 408#64) .full [(word64OfBytesLE r3 0).truncate 8]) ⊢
        (ptsTo (ab 0 + 400#64) .full [r2.getD 0 0#8] ∗ ptsTo (ab 0 + 401#64) .full (r2.drop 1 ++ [r3.getD 0 0#8])) by
      rw [val_decode_w64_trunc8 hr3]
      exact Entails.of_eq (by
        have h := val_decode_w64_join_shift1 (p := ab 0 + 400#64) (b := r3.getD 0 0#8) hr2
        rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl,
            ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl] at h
        exact h))
  ipm have h401_8 consuming [h401_8] by ptsTo_as_le64 (ab 0 + 401#64) hr2d
  td_step_ops
  ipm ctx rename H11111 to h62w
  ipm ctx rename H1111 to h71w
  ipm ctx rename H111 to h60w
  ipm ctx rename H11 to h63w
  ipm ctx rename H1 to h79w
  ipm ctx rename H to h87w
  ipm ctx rename H11111113 to h56w
  ipm ctx rename H111110 to h352
  ipm ctx rename H11119 to h360
  ipm have hrikParts consuming [h56w, h60w, h62w, h63w, h71w, h79w, h87w] by rik_parts_join (ab 0) rb hrb32
  ipm have hrikAt56 consuming [hrikParts] by pack_ik_ab0 hab (off := 56) (by omega) remoteIk
  ipm have hlik consuming [H201] by pack_ik_ab0 hab (off := 1280) (by omega) localIk
  td_exec 3, 2, 4, 1, (E.pext.identity_key_same_account_ok (ab 0 + 1280#64) receiverPtr (ab 0 + 56#64) senderPtr .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32), identityKeyIsSameAccountSpec, [hlik, hrAddr, hrikAt56, hsAddr] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only [IdentityKeyAt, PublicKeyAt]; ipm frame
  ipm intro pure resW
  ipm intro [pure hresW, hlik, hrAddr, hrikAt56, hsAddr]
  td_step_ops
  dsimp only [IdentityKeyAt, PublicKeyAt]
  ipm have [pure _h1, hlikP] from hyp hlik
  ipm have [pure _h2, hrikP] from hyp hrikAt56
  ipm update hr56 consuming [hrikP] by ptsTo_reclaim_len 32 hrb32
  ipm update hr352 consuming [h352] by u_reclaim8 (ab 0 + 352#64) _
  ipm update hr360 consuming [h360] by u_reclaim1 (ab 0 + 360#64) _
  ipm update hr400 consuming [h400_1] by u_reclaim1 (ab 0 + 400#64) _
  ipm update hr401 consuming [h401_8] by u_reclaim8 (ab 0 + 401#64) _
  ipm update hr409 consuming [h409_7] by ptsTo_reclaim_len (bs := r2.drop 1) 7 (by simp [hr2])
  ipm update hr416 consuming [hr3p] by u_reclaim8 (ab 0 + 416#64) _
  ipm update hr424 consuming [hr4p] by u_reclaim1 (ab 0 + 424#64) _
  ipm update hr425 consuming [hr5p] by u_reclaim8 (ab 0 + 425#64) _
  ipm update hr433 consuming [hr6p] by u_reclaim1 (ab 0 + 433#64) _
  ipm update hr434 consuming [hpad22] by ptsTo_reclaim_len 22 h22
  ipm update hr976 consuming [h976] by u_reclaim4 (ab 0 + 976#64) _
  ipm update hr980 consuming [h980] by u_reclaim2 (ab 0 + 980#64) _
  ipm update hr1280 consuming [hlikP] by ptsTo_reclaim_len 32 localIk.publicKey.bytes.toList_length
  ipm have hu56 consuming [hr56, hu88] by u_merge_ab (ab 0) 56 32 264 88
  ipm have hu56 consuming [hu56, hr352] by u_merge_ab (ab 0) 56 296 8 352
  ipm have hu56 consuming [hu56, hr360] by u_merge_ab (ab 0) 56 304 1 360
  ipm have hu56 consuming [hu56, hu361] by u_merge_ab (ab 0) 56 305 39 361
  ipm have hu56 consuming [hu56, hr400] by u_merge_ab (ab 0) 56 344 1 400
  ipm have hu56 consuming [hu56, hr401] by u_merge_ab (ab 0) 56 345 8 401
  ipm have hu56 consuming [hu56, hr409] by u_merge_ab (ab 0) 56 353 7 409
  ipm have hu56 consuming [hu56, hr416] by u_merge_ab (ab 0) 56 360 8 416
  ipm have hu56 consuming [hu56, hr424] by u_merge_ab (ab 0) 56 368 1 424
  ipm have hu56 consuming [hu56, hr425] by u_merge_ab (ab 0) 56 369 8 425
  ipm have hu56 consuming [hu56, hr433] by u_merge_ab (ab 0) 56 377 1 433
  ipm have hu56 consuming [hu56, hr434] by u_merge_ab (ab 0) 56 378 22 434
  ipm have hu56 consuming [hu56, hu456a] by u_merge_ab (ab 0) 56 400 520 456
  ipm have hu56 consuming [hu56, hr976] by u_merge_ab (ab 0) 56 920 4 976
  ipm have hu56 consuming [hu56, hr980] by u_merge_ab (ab 0) 56 924 2 980
  ipm have hu56 consuming [hu56, hu982] by u_merge_ab (ab 0) 56 926 298 982
  ipm have hu56 consuming [hu56, hr1280] by u_merge_ab (ab 0) 56 1224 32 1280
  ipm have hu56 consuming [hu56, hu1312] by u_merge_ab (ab 0) 56 1256 96 1312
  have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
      isSameAccountBool localIk recipientName remoteIk senderName := by
    simp only [List.getElem?_cons_zero, Option.getD_some] at hresW
    rw [zext64_trunc32, hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
  ipm have hk8 consuming [hk8] by AtomSep.sepForall_elim _ (BitVec.zeroExtend 64 (resW.truncate 32))
  ipm goal apply hyp hk8
  ipm goal split left []; · ipm goal pure; exact hres_bool
  ipm frame

private theorem td_blk0_to_8_ok
    (hab : TdHab ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit (ab 0) 1408 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ TdAddrs,
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName⌝ -∗
        (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 56#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        tdWP 8 (.int .w64 selfW :: TdB1Args sretPtr statePtr smPtr
          (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr))) ⊢
    tdWP 0 [.int .w64 sretPtr, .int .w64 statePtr, .int .w64 senderPtr, .int .w64 receiverPtr,
      .int .w64 smPtr, .int .w64 msgTypeV, .int .w64 sessType] := by
  ipm enter as [hctx, huAll, hstate, hsAddr, hrAddr, hk8]
  ipm have [hu0_8, hu8r] consuming [huAll] by u_split_0 (ab 0) 8 1400
  ipm have [hu8_20, hu28r] consuming [hu8r] by u_split_ab (ab 0) 8 20 1380 28
  ipm have [hu28, hu48r] consuming [hu28r] by u_split_ab (ab 0) 28 20 1360 48
  ipm have [hu48, hu56r] consuming [hu48r] by u_split_ab (ab 0) 48 8 1352 56
  ipm have [hu56, hu400r] consuming [hu56r] by u_split_ab (ab 0) 56 344 1008 400
  ipm have [hu400, hu456] consuming [hu400r] by u_split_ab (ab 0) 400 56 952 456
  ipm have [hu456a, hu1104r] consuming [hu456] by u_split_ab (ab 0) 456 648 304 1104
  ipm have [hu1104, hu1112r] consuming [hu1104r] by u_split_ab (ab 0) 1104 8 296 1112
  ipm have [hu1112, hu1113r] consuming [hu1112r] by u_split_ab (ab 0) 1112 1 295 1113
  ipm have [hu1113, hu1280r] consuming [hu1113r] by u_split_ab (ab 0) 1113 167 128 1280
  ipm have [hu1280_15, hu1295r] consuming [hu1280r] by u_split_ab (ab 0) 1280 15 113 1295
  ipm have [hu1295, hu1303r] consuming [hu1295r] by u_split_ab (ab 0) 1295 8 105 1303
  ipm have [hu1303, hu1311r] consuming [hu1303r] by u_split_ab (ab 0) 1303 8 97 1311
  ipm have [hu1311, hu1312] consuming [hu1311r] by u_split_ab (ab 0) 1311 1 96 1312
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h0w
  ipm ctx rename H to hsender
  ipm have hsender consuming [hsender] by
    (show ptsTo (ab 0 + 48#64) .full (leBytes64 senderPtr) ⊢ ptsToU64 (ab 0 + 48#64) .full senderPtr from Entails.rfl)
  ipm update hr0 consuming [h0w] by u_reclaim8 (ab 0) _
  ipm have hu0_28 consuming [hr0, hu8_20] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 20) (k := 28) rfl rfl
  ipm update exists b15, [pure hb15, h1280_15p] from hyp hu1280_15
  td_sret 0, 1, 1, (E.pext.session_state_local_ik_ok (ab 0 + 400#64) statePtr .full sd), sessionStateLocalIkSpec, [hu400, hstate] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 56) (by omega), hlik_len⟩
    · ipm frame
  ipm intro [hlikRes, hstate]
  cases hlik : decodeIdentityKey sd.localIdentityPublic with
  | error err =>
    dsimp only [LocalIkResultOwn, ptsToU8]
    ipm have ⟨pure pad7, pure tail32, pure w0, pure w1, pure hp, htag, hpad7, hw0, hw1, htail32⟩ from hyp hlikRes
    rcases hp with ⟨_, h7, h32⟩
    td_step_ops
    have hf : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik]
    ipm have hw0 consuming [hw0] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : ptsToU64 (ab 0 + 400#64 + 8#64) .full w0 = ptsToU64 (ab 0 + 408#64) .full w0)
    ipm have hw1 consuming [hw1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 16) (c := 416) rfl] : ptsToU64 (ab 0 + 400#64 + 16#64) .full w1 = ptsToU64 (ab 0 + 416#64) .full w1)
    ipm have htail32 consuming [htail32] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 24) (c := 424) rfl] : ptsTo (ab 0 + 400#64 + 24#64) .full tail32 = ptsTo (ab 0 + 424#64) .full tail32)
    ipm have hpad7 consuming [hpad7] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl] : ptsTo (ab 0 + 400#64 + 1#64) .full pad7 = ptsTo (ab 0 + 401#64) .full pad7)
    ipm have [hu456b, hu1024r] consuming [hu456a] by u_split_ab (ab 0) 456 568 80 1024
    ipm have [hu1024, hu1040] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 64 1040
    ipm have [h1280_8, h1288_7] consuming [h1280_15p] by
      Entails.of_eq (ptsTo_split2 (p := ab 0 + 1280#64) (bs := b15) (n := 8) (by omega) (by omega))
    ipm have h1288_7 consuming [h1288_7] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288) rfl] : ptsTo (ab 0 + 1280#64 + 8#64) .full (b15.drop 8) = ptsTo (ab 0 + 1288#64) .full (b15.drop 8))
    v5_ipm_do prog_enter
    td_step_ops
    ipm goal apply by (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr
      (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
      (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) (some (b15.take 8)))
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hu1024]; · ipm frame
    ipm goal split left [h1280_8]
    · ipm goal split left []; · ipm goal pure; simp [hb15]
      ipm frame
    ipm intro [hu1024, hr1280]
    ipm update hr400 consuming [htag] by u_reclaim1 (ab 0 + 400#64) _
    ipm update hr401 consuming [hpad7] by ptsTo_reclaim_len 7 h7
    ipm update hr408 consuming [hw0] by u_reclaim8 (ab 0 + 408#64) w0
    ipm update hr416 consuming [hw1] by u_reclaim8 (ab 0 + 416#64) w1
    ipm update hr424 consuming [htail32] by ptsTo_reclaim_len 32 h32
    ipm update hr1288 consuming [h1288_7] by ptsTo_reclaim_len (bs := b15.drop 8) 7 (by simp [hb15])
    ipm have hu56 consuming [hu56, hr400] by u_merge_ab (ab 0) 56 344 1 400
    ipm have hu56 consuming [hu56, hr401] by u_merge_ab (ab 0) 56 345 7 401
    ipm have hu56 consuming [hu56, hr408] by u_merge_ab (ab 0) 56 352 8 408
    ipm have hu56 consuming [hu56, hr416] by u_merge_ab (ab 0) 56 360 8 416
    ipm have hu56 consuming [hu56, hr424] by u_merge_ab (ab 0) 56 368 32 424
    ipm have hu56 consuming [hu56, hu456b] by u_merge_ab (ab 0) 56 400 568 456
    ipm have hu56 consuming [hu56, hu1024] by u_merge_ab (ab 0) 56 968 16 1024
    ipm have hu56 consuming [hu56, hu1040] by u_merge_ab (ab 0) 56 984 64 1040
    ipm have hu56 consuming [hu56, hu1104] by u_merge_ab (ab 0) 56 1048 8 1104
    ipm have hu56 consuming [hu56, hu1112] by u_merge_ab (ab 0) 56 1056 1 1112
    ipm have hu56 consuming [hu56, hu1113] by u_merge_ab (ab 0) 56 1057 167 1113
    ipm have hu56 consuming [hu56, hr1280] by u_merge_ab (ab 0) 56 1224 8 1280
    ipm have hu56 consuming [hu56, hr1288] by u_merge_ab (ab 0) 56 1232 7 1288
    ipm have hu56 consuming [hu56, hu1295] by u_merge_ab (ab 0) 56 1239 8 1295
    ipm have hu56 consuming [hu56, hu1303] by u_merge_ab (ab 0) 56 1247 8 1303
    ipm have hu56 consuming [hu56, hu1311] by u_merge_ab (ab 0) 56 1255 1 1311
    ipm have hu56 consuming [hu56, hu1312] by u_merge_ab (ab 0) 56 1256 96 1312
    ipm have hk8 consuming [hk8] by AtomSep.sepForall_elim _ 0#64
    ipm goal apply hyp hk8
    ipm goal split left []; · ipm goal pure; rw [hf]; decide
    ipm frame
  | ok localIk =>
    dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
    ipm have ⟨pure pad23, pure hp23, htag, [pure _hlikB, hlikP], hpad23⟩ from hyp hlikRes
    rcases hp23 with ⟨_, h23⟩
    have hb1284 : ((b15.drop 4).take 3).length = 3 := by simp [hb15]
    ipm have [hu1280, h1284p, hu1287] consuming [h1280_15p] by
      Entails.of_eq (ptsTo_split3 (p := ab 0 + 1280#64) (bs := b15) 4 3 (by omega) (by omega))
    ipm have hu1280 consuming [hu1280] by ptsTo_as_enc (ab 0 + 1280#64) .w32 (bs := b15.take 4) (by simp [hb15])
    ipm have h1284p consuming [h1284p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 4) (c := 1284) rfl] : ptsTo (ab 0 + 1280#64 + 4#64) .full ((b15.drop 4).take 3) = ptsTo (ab 0 + 1284#64) .full ((b15.drop 4).take 3))
    ipm have hu1287 consuming [hu1287] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 7) (c := 1287) rfl] : ptsTo (ab 0 + 1280#64 + 7#64) .full (b15.drop 7) = ptsTo (ab 0 + 1287#64) .full (b15.drop 7))
    ipm have hu1287 consuming [hu1287] by ptsTo_as_enc (ab 0 + 1287#64) .w64 (bs := b15.drop 7) (by simp [hb15])
    td_step_ops
    let lb := localIk.publicKey.bytes.toList
    have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
    have hl0 : (lb.take 4).length = 4 := by simp [hlb32]
    have hl1 : ((lb.drop 4).take 3).length = 3 := by simp [hlb32]
    have hl2 : ((lb.drop 7).take 8).length = 8 := by simp [hlb32]
    have hl3 : ((lb.drop 15).take 8).length = 8 := by simp [hlb32]
    have hl4 : ((lb.drop 23).take 8).length = 8 := by simp [hlb32]
    ipm have hlikP consuming [hlikP] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl] : ptsTo (ab 0 + 400#64 + 1#64) .full lb = ptsTo (ab 0 + 401#64) .full lb)
    ipm have hpad23 consuming [hpad23] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 33) (c := 433) rfl] : ptsTo (ab 0 + 400#64 + 33#64) .full pad23 = ptsTo (ab 0 + 433#64) .full pad23)
    ipm have [hl0p, hl1p, hl2p, hl3p, hl4p, hl5p] consuming [hlikP] by
      Entails.of_eq (by
        rw [ptsTo_split5 4 3 8 8 (p := ab 0 + 401#64) (bs := lb) (by omega) (by omega),
            ptsTo_split2 (bs := lb.drop 23) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            show (lb.drop 23).drop 8 = [lb.getD 31 0#8] by
              rw [List.drop_drop, ← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
              exact list_take1_drop lb 31 0#8 (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] :
        ptsTo (ab 0 + 401#64) .full lb =
          (ptsTo (ab 0 + 401#64) .full (lb.take 4) ∗ ptsTo (ab 0 + 405#64) .full ((lb.drop 4).take 3) ∗
           ptsTo (ab 0 + 408#64) .full ((lb.drop 7).take 8) ∗ ptsTo (ab 0 + 416#64) .full ((lb.drop 15).take 8) ∗
           ptsTo (ab 0 + 424#64) .full ((lb.drop 23).take 8) ∗ ptsTo (ab 0 + 432#64) .full [lb.getD 31 0#8]))
    v5_ipm_do prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    ipm have [h401_3, h404_4] consuming [hl0p, hl1p] by
      Entails.of_eq (by
        rw [ptsTo_join_step (p := ab 0 + 401#64) (q := ab 0 + 405#64) (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
            show lb.take 4 ++ (lb.drop 4).take 3 = lb.take 3 ++ (lb.drop 3).take 4 by
              have h7a : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
                rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              have h7b : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
                rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              rw [← h7a, h7b],
            ptsTo_append (by simp [hlb32])]; simp [hlb32, ab_add (ab 0) (a := 401) (b := 3) (c := 404) rfl] :
        (ptsTo (ab 0 + 401#64) .full (lb.take 4) ∗ ptsTo (ab 0 + 405#64) .full ((lb.drop 4).take 3)) =
          (ptsTo (ab 0 + 401#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 404#64) .full ((lb.drop 3).take 4)))
    have hl404 : ((lb.drop 3).take 4).length = 4 := by simp [hlb32]
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    ipm ctx rename H to h1280w
    ipm have [h1280_3, h1283_1] consuming [h1280w] by
      Entails.of_eq (by
        rw [Val.encodeLE_decodeLE .w32 hl0, ptsTo_split2 (p := ab 0 + 1280#64) (bs := lb.take 4) (n := 3) (by omega) (by omega),
            List.take_take, Nat.min_eq_left (by decide), ab_add (ab 0) (a := 1280) (b := 3) (c := 1283) rfl] :
        ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w32 (Val.decodeLE .w32 (lb.take 4))) =
          (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 1283#64) .full ((lb.take 4).drop 3)))
    ipm have h1283_4 consuming [h1283_1, h1284p] by
      Entails.of_eq (by
        rw [ptsTo_join_step (p := ab 0 + 1283#64) (q := ab 0 + 1284#64) (by simp [hl0]) (by simp [hl0, hb1284])] :
        (ptsTo (ab 0 + 1283#64) .full ((lb.take 4).drop 3) ∗ ptsTo (ab 0 + 1284#64) .full ((b15.drop 4).take 3)) =
          ptsTo (ab 0 + 1283#64) .full (((lb.take 4).drop 3) ++ ((b15.drop 4).take 3)))
    ipm have h1283_4 consuming [h1283_4] by ptsTo_as_enc (ab 0 + 1283#64) .w32 (bs := ((lb.take 4).drop 3) ++ ((b15.drop 4).take 3)) (by simp [hl0, hb1284])
    td_step_ops
    ipm ctx rename H111111 to h1283w
    ipm ctx rename H11111 to h1112w
    ipm ctx rename H1111 to h1311w
    ipm ctx rename H111 to h1104w
    ipm ctx rename H11 to h1287w
    ipm ctx rename H1 to h1295w
    ipm ctx rename H to h1303w
    ipm update hr400 consuming [htag] by u_reclaim1 (ab 0 + 400#64) _
    ipm update hr401 consuming [h401_3] by ptsTo_reclaim_len (bs := lb.take 3) 3 (by simp [hlb32])
    ipm update hr404 consuming [h404_4] by ptsTo_reclaim_len (bs := (lb.drop 3).take 4) 4 hl404
    ipm update hr408 consuming [hl2p] by ptsTo_reclaim_len 8 hl2
    ipm update hr416 consuming [hl3p] by ptsTo_reclaim_len 8 hl3
    ipm update hr424 consuming [hl4p] by ptsTo_reclaim_len 8 hl4
    ipm update hr432 consuming [hl5p] by u_reclaim1 (ab 0 + 432#64) _
    ipm update hr433 consuming [hpad23] by ptsTo_reclaim_len 23 h23
    ipm have hu400 consuming [hr400, hr401] by u_merge_ab (ab 0) 400 1 3 401
    ipm have hu400 consuming [hu400, hr404] by u_merge_ab (ab 0) 400 4 4 404
    ipm have hu400 consuming [hu400, hr408] by u_merge_ab (ab 0) 400 8 8 408
    ipm have hu400 consuming [hu400, hr416] by u_merge_ab (ab 0) 400 16 8 416
    ipm have hu400 consuming [hu400, hr424] by u_merge_ab (ab 0) 400 24 8 424
    ipm have hu400 consuming [hu400, hr432] by u_merge_ab (ab 0) 400 32 1 432
    ipm have hu400 consuming [hu400, hr433] by u_merge_ab (ab 0) 400 33 23 433
    ipm update hr1104 consuming [h1104w] by u_reclaim_enc (ab 0 + 1104#64) .w64 _
    ipm update hr1112 consuming [h1112w] by u_reclaim_enc (ab 0 + 1112#64) .w8 _
    ipm have hu456_824 consuming [hu456a, hr1104] by u_merge_ab (ab 0) 456 648 8 1104
    ipm have hu456_824 consuming [hu456_824, hr1112] by u_merge_ab (ab 0) 456 656 1 1112
    ipm have hu456_824 consuming [hu456_824, hu1113] by u_merge_ab (ab 0) 456 657 167 1113
    have hlb_m4 : ((lb.drop 3).take 4).length = 4 := by simp [hlb32]
    ipm have hlikAll consuming [h1280_3, h1283w, h1287w, h1295w, h1303w, h1311w] by
      (show (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗
          ptsTo (ab 0 + 1283#64) .full (Val.encodeLE .w32 (Val.decodeLE .w32 ((lb.drop 3).take 4))) ∗
          ptsTo (ab 0 + 1287#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 ((lb.drop 7).take 8))) ∗
          ptsTo (ab 0 + 1295#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 ((lb.drop 15).take 8))) ∗
          ptsTo (ab 0 + 1303#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 ((lb.drop 23).take 8))) ∗
          ptsTo (ab 0 + 1311#64) .full (Val.encodeLE .w8 (Val.decodeLE .w8 [lb.getD 31 0#8]))) ⊢
          ptsTo (ab 0 + 1280#64) .full lb by
        simp only [Val.encodeLE_decodeLE .w32 hlb_m4, Val.encodeLE_decodeLE .w64 hl2,
          Val.encodeLE_decodeLE .w64 hl3, Val.encodeLE_decodeLE .w64 hl4,
          Val.encodeLE_decodeLE .w8 (show [lb.getD 31 0#8].length = 1 from rfl)]
        refine Entails.of_eq ?_
        simp only [← sepConj_assoc]
        rw [ptsTo_join_step (p := ab 0 + 1280#64) (q := ab 0 + 1283#64) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_join_step (p := ab 0 + 1280#64) (q := ab 0 + 1287#64) (by simp [hlb32]) (by simp [hlb32, hl2]),
            ptsTo_join_step (p := ab 0 + 1280#64) (q := ab 0 + 1295#64) (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
            ptsTo_join_step (p := ab 0 + 1280#64) (q := ab 0 + 1303#64) (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
            ptsTo_join_step (p := ab 0 + 1280#64) (q := ab 0 + 1311#64) (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4])]
        congr 1; simp only [List.append_assoc]
        rw [show [lb.getD 31 0#8] = lb.drop 31 by
              rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
              exact (list_take1_drop lb 31 0#8 (by omega)).symm,
            show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
            List.take_append_drop])
    ipm have hlikAt1280 consuming [hlikAll] by pack_ik_ab0 hab (off := 1280) (by omega) localIk
    td_sret 1, 1, 1, (E.pext.session_state_remote_ik_ok (ab 0 + 400#64) statePtr .full sd), sessionStateRemoteIkSpec, [hu400, hstate] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 400) (len := 56) (by omega), hrik_len⟩
      · ipm frame
    ipm intro [hremRes, hstate]
    cases hrem : (if sd.remoteIdentityPublic.isEmpty then Except.ok none
          else (decodeIdentityKey sd.remoteIdentityPublic).map some) with
    | error err =>
      dsimp only [RemoteIkResultOwn, ptsToU8]
      ipm have ⟨pure pad7, pure tail32, pure w0, pure w1, pure hp, htag, hpad7, hw0, hw1, htail32⟩ from hyp hremRes
      rcases hp with ⟨_, h7, h32⟩
      td_step_ops
      ipm have hw0 consuming [hw0] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : ptsToU64 (ab 0 + 400#64 + 8#64) .full w0 = ptsToU64 (ab 0 + 408#64) .full w0)
      ipm have hw1 consuming [hw1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 16) (c := 416) rfl] : ptsToU64 (ab 0 + 400#64 + 16#64) .full w1 = ptsToU64 (ab 0 + 416#64) .full w1)
      ipm have htail32 consuming [htail32] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 24) (c := 424) rfl] : ptsTo (ab 0 + 400#64 + 24#64) .full tail32 = ptsTo (ab 0 + 424#64) .full tail32)
      ipm have hpad7 consuming [hpad7] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl] : ptsTo (ab 0 + 400#64 + 1#64) .full pad7 = ptsTo (ab 0 + 401#64) .full pad7)
      dsimp only [IdentityKeyAt, PublicKeyAt]
      ipm have [pure _h1, hlikP] from hyp hlikAt1280
      ipm have [hlik8, hlik24] consuming [hlikP] by
        Entails.of_eq (ptsTo_split2 (p := ab 0 + 1280#64) (bs := lb) (n := 8) (by omega) (by omega))
      ipm have hlik24 consuming [hlik24] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288) rfl] : ptsTo (ab 0 + 1280#64 + 8#64) .full (lb.drop 8) = ptsTo (ab 0 + 1288#64) .full (lb.drop 8))
      ipm have [hu456b, hu1024r] consuming [hu456_824] by u_split_ab (ab 0) 456 568 256 1024
      ipm have [hu1024, hu1040] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 240 1040
      v5_ipm_do prog_enter
      td_step_ops
      have hf : evalIsSelfSend sd recipientName senderName = false := by
        unfold evalIsSelfSend; rw [hlik]; dsimp only
        split at hrem
        · simp at hrem
        · rename_i hne_emp; simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
          cases hd : decodeIdentityKey sd.remoteIdentityPublic with
          | error _ => rfl
          | ok _ => simp [hd, Except.map] at hrem
      ipm goal apply by (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) (some (lb.take 8)))
      ipm goal split left [hctx]; · ipm frame
      ipm goal split left [hu1024]; · ipm frame
      ipm goal split left [hlik8]
      · ipm goal split left []; · ipm goal pure; simp [hlb32]
        ipm frame
      ipm intro [hu1024, hr1280]
      ipm update hr400 consuming [htag] by u_reclaim1 (ab 0 + 400#64) _
      ipm update hr401 consuming [hpad7] by ptsTo_reclaim_len 7 h7
      ipm update hr408 consuming [hw0] by u_reclaim8 (ab 0 + 408#64) w0
      ipm update hr416 consuming [hw1] by u_reclaim8 (ab 0 + 416#64) w1
      ipm update hr424 consuming [htail32] by ptsTo_reclaim_len 32 h32
      ipm update hr1288 consuming [hlik24] by ptsTo_reclaim_len (bs := localIk.publicKey.bytes.toList.drop 8) 24 (by simp)
      ipm have hu56 consuming [hu56, hr400] by u_merge_ab (ab 0) 56 344 1 400
      ipm have hu56 consuming [hu56, hr401] by u_merge_ab (ab 0) 56 345 7 401
      ipm have hu56 consuming [hu56, hr408] by u_merge_ab (ab 0) 56 352 8 408
      ipm have hu56 consuming [hu56, hr416] by u_merge_ab (ab 0) 56 360 8 416
      ipm have hu56 consuming [hu56, hr424] by u_merge_ab (ab 0) 56 368 32 424
      ipm have hu56 consuming [hu56, hu456b] by u_merge_ab (ab 0) 56 400 568 456
      ipm have hu56 consuming [hu56, hu1024] by u_merge_ab (ab 0) 56 968 16 1024
      ipm have hu56 consuming [hu56, hu1040] by u_merge_ab (ab 0) 56 984 240 1040
      ipm have hu56 consuming [hu56, hr1280] by u_merge_ab (ab 0) 56 1224 8 1280
      ipm have hu56 consuming [hu56, hr1288] by u_merge_ab (ab 0) 56 1232 24 1288
      ipm have hu56 consuming [hu56, hu1312] by u_merge_ab (ab 0) 56 1256 96 1312
      ipm have hk8 consuming [hk8] by AtomSep.sepForall_elim _ 0#64
      ipm goal apply hyp hk8
      ipm goal split left []; · ipm goal pure; rw [hf]; decide
      ipm frame
    | ok optRemote =>
      cases optRemote with
      | none =>
        have heval_eq : evalIsSelfSend sd recipientName senderName = false := by
          unfold evalIsSelfSend; rw [hlik]; dsimp only
          by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
          · simp [hemp]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
            cases hd : decodeIdentityKey sd.remoteIdentityPublic <;> simp [hd, Except.map] at hrem
        dsimp only [RemoteIkResultOwn, ptsToU8]
        ipm have ⟨pure pad54, pure hp54, ht0, ht1, hpad54⟩ from hyp hremRes
        rcases hp54 with ⟨_, h54⟩
        ipm have ht1 consuming [ht1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl]; rfl : ptsTo (ab 0 + 400#64 + 1#64) .full [0#8] = ptsToU8 (ab 0 + 401#64) .full 0#8)
        ipm have hpad54 consuming [hpad54] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 2) (c := 402) rfl] : ptsTo (ab 0 + 400#64 + 2#64) .full pad54 = ptsTo (ab 0 + 402#64) .full pad54)
        td_step_ops
        ipm goal apply by (td_blk6_none_ok E ab retPost tailPost statePtr sretPtr smPtr
          (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
          (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr localIk pad54 h54)
        ipm goal split left [hctx]; · ipm frame
        ipm goal split left [hu28]; · ipm frame
        ipm goal split left [hsender]; · ipm frame
        ipm goal split left [hu56]; · ipm frame
        ipm goal split left [ht0]; · ipm frame
        ipm goal split left [ht1]; · ipm frame
        ipm goal split left [hpad54]; · ipm frame
        ipm goal split left [hu456_824]; · ipm frame
        ipm goal split left [hlikAt1280]; · ipm frame
        ipm goal split left [hu1312]; · ipm frame
        ipm intro [hu28, hsender, hu56All]
        ipm have hk8 consuming [hk8] by AtomSep.sepForall_elim _ 0#64
        ipm goal apply hyp hk8
        ipm goal split left []; · ipm goal pure; rw [heval_eq]; decide
        ipm frame
      | some rik =>
        have heval_eq : evalIsSelfSend sd recipientName senderName =
            isSameAccountBool localIk recipientName rik senderName := by
          unfold evalIsSelfSend; rw [hlik]; dsimp only
          by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
          · simp [hemp] at hrem
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
            cases hd : decodeIdentityKey sd.remoteIdentityPublic with
            | error _ => simp [hd, Except.map] at hrem
            | ok r => simp [hd, Except.map] at hrem; subst hrem; rfl
        dsimp only [RemoteIkResultOwn, ptsToU8]
        ipm have ⟨pure pad22, pure hp22, ht0, ht1, hrik, hpad22⟩ from hyp hremRes
        rcases hp22 with ⟨_, h22⟩
        ipm have ht1 consuming [ht1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl]; rfl : ptsTo (ab 0 + 400#64 + 1#64) .full [1#8] = ptsToU8 (ab 0 + 401#64) .full 1#8)
        ipm have hrik consuming [hrik] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 2) (c := 402) rfl] : IdentityKeyAt (ab 0 + 400#64 + 2#64) .full rik = IdentityKeyAt (ab 0 + 402#64) .full rik)
        ipm have hpad22 consuming [hpad22] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 34) (c := 434) rfl] : ptsTo (ab 0 + 400#64 + 34#64) .full pad22 = ptsTo (ab 0 + 434#64) .full pad22)
        td_step_ops
        ipm goal apply by (td_blk6_some_ok E ab retPost tailPost hab statePtr sretPtr smPtr
          (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
          (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr dqS dqR localIk rik pad22 h22
          senderName senderDev32 recipientName recipientDev32)
        ipm goal split left [hu28]; · ipm frame
        ipm goal split left [hsender]; · ipm frame
        ipm goal split left [hu56]; · ipm frame
        ipm goal split left [ht0]; · ipm frame
        ipm goal split left [ht1]; · ipm frame
        ipm goal split left [hrik]; · ipm frame
        ipm goal split left [hpad22]; · ipm frame
        ipm goal split left [hu456_824]; · ipm frame
        ipm goal split left [hlikAt1280]; · ipm frame
        ipm goal split left [hu1312]; · ipm frame
        ipm goal split left [hsAddr]; · ipm frame
        ipm goal split left [hrAddr]; · ipm frame
        ipm intro pure sw
        ipm intro pure hsw
        ipm intro [hu28, hsender, hu56All, hsAddr, hrAddr, _]
        ipm have hk8 consuming [hk8] by AtomSep.sepForall_elim _ sw
        ipm goal apply hyp hk8
        ipm goal split left []; · ipm goal pure; rw [heval_eq]; exact hsw
        ipm frame

/-! ## 6. Stage 2a: `from_session_state`, `find_receiver_chain_key`, `create_chain` (B8–10, B22–23, B30–33, B44) -/

private abbrev TdSlot24 (p : BitVec 64) : SepProp :=
  ptsToUninit p 24 ∨ₛ (∃ₛ bs : List (BitVec 8), ⌜bs.length = 24⌝ ∗ ptsTo p .full bs)

set_option hygiene false in
local macro:60 "TdHdr0" "," rest:term:60 : term =>
  `(ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
    ptsToU32 (ab 0 + 40#64) .full sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
    ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ $rest)

set_option hygiene false in
local macro:60 "TdSmHead" "," rest:term:60 : term =>
  `(PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
    ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ $rest)

set_option hygiene false in
local macro:60 "TdBlk24Core" tr:term:max ck:term:max "," rest:term:60 : term =>
  `(TripleRatchetOwn m.Block (ab 0 + 56#64) .full $tr ∗
    (|==> ptsToUninit (ab 0 + 320#64) 368) ∗
    ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ($ck).key).drop 20 ++ leBytes32 ($ck).index) ∗
    ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ($ck).key).take 16) ∗
    ptsToUninit (ab 0 + 720#64) 36 ∗
    (|==> ptsToUninit (ab 0 + 756#64) 220) ∗
    ptsToUninit (ab 0 + 976#64) 24 ∗
    (|==> ptsToUninit (ab 0 + 1000#64) 24) ∗
    TdSlot24 (ab 0 + 1024#64) ∗
    (|==> ptsToUninit (ab 0 + 1048#64) 360) ∗ $rest)

set_option hygiene false in
local macro:60 "TdBlk45Core" tr:term:max oldSc:term:max rk1:term:max recvCk:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 56#64) .full (($tr).ratchet.receiverChains.map .ofReceiverChain) ∗
    OptSenderChainAt (ab 0 + 80#64) .full (some $oldSc) ∗
    ptsTo (ab 0 + 184#64) .full (List.replicate 32 0#8) ∗
    ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 ($tr).ratchet.maxForwardJumps) ∗
    ptsToU32 (ab 0 + 224#64) .full ($tr).ratchet.previousCounter ∗
    ptsToUninit (ab 0 + 228#64) 4 ∗
    RustVecU8Own m.Block (ab 0 + 232#64) .full ($tr).pqrState ∗
    IdentityKeyAt (ab 0 + 256#64) .full ($tr).localIdentityKey ∗
    IdentityKeyAt (ab 0 + 288#64) .full ($tr).remoteIdentityKey ∗
    ptsToUninit (ab 0 + 320#64) 80 ∗
    CreateChainResultOwn m.Block (ab 0 + 400#64) .full (.ok ($rk1, $recvCk)) ∗
    (|==> ptsToUninit (ab 0 + 472#64) 504) ∗
    ptsToUninit (ab 0 + 976#64) 432 ∗ $rest)

set_option hygiene false in
local macro "TdBlk24WP" sm:term:max mt:term:max sret:term:max state:term:max ck:term:max : term =>
  `(tdWP 24 [.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $state, .int .w64 $sm,
      .int .w64 (ab 0 + 1280#64), .int .w64 $mt,
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ($ck).key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)])

set_option hygiene false in
local macro "TdBlk45WP" sm:term:max mt:term:max sret:term:max state:term:max : term =>
  `(tdWP 45 [.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $state, .int .w64 $sm,
      .int .w64 (ab 0 + 1280#64), .int .w64 $mt, .int .w64 (ab 0 + 1408#64),
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)])

set_option hygiene false in
local macro "TdBlk9Cont" : term =>
  `((∀ₛ (pa' sa' : Nat),
      ⌜((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
        ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
         (tr.ratchet.senderChain = none ∨
          ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
            (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none))) ∧
        pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
      (PollReadyVecResultOwn m.Block sretPtr none ∗ TdSmHead, m.Heap pa' sa' ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
    (∀ₛ (ck : ChainKey),
      ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck)⌝ -∗
      (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk24Core tr ck, TdSmHead, m.Heap pa sa) -∗
      TdBlk24WP smPtr msgType32 sretPtr statePtr ck) ∧ₛ
    (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
      ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
        tr.ratchet.senderChain = some oldSc ∧
        pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
        pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
      (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk, TdSmHead, m.Heap pa1 sa1) -∗
      TdBlk45WP smPtr msgType32 sretPtr statePtr))

private theorem td_blk32_ok
    (sretPtr smPtr msgType32 statePtr : BitVec 64)
    (err : SignalProtocolError) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
      SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full err ∗
      ptsToUninit (ab 0 + 688#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 32 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗ ptsToUninit (ab 0 + 232#64) 24 ∗
        ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
        ptsToUninit (ab 0 + 408#64) 48 ∗ ptsToUninit (ab 0 + 688#64) 32 ∗
        ptsToUninit (ab 0 + 832#64) 32) -∗ retPost [])) ⊢
    tdWP 32 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 msgType32, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hsret, hrcs, hpqr, hu320, hu360, herr, hu688_32, hu832_32, hheap, hret]
  ipm have ⟨pure w0, pure tail40, pure hp, hw0, ht40p, hwand⟩ consuming [herr] by
    speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 408#64) (dst := sretPtr) (err := err) hsret48
  rcases hp with ⟨ht40, hw0_ne⟩
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hm4 : ((tail40.drop 16).take 4).length = 4 := by simp [ht40]
  have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
  have he4 : (tail40.drop 36).length = 4 := by simp [ht40]
  ipm have ht40p consuming [ht40p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl] : ptsTo (ab 0 + 408#64 + 8#64) .full tail40 = ptsTo (ab 0 + 416#64) .full tail40)
  ipm have [hb0p, hm4p, hc16p, he4p] consuming [ht40p] by
    Entails.of_eq (ptsTo_split4 (p := ab 0 + 416#64) (bs := tail40) 16 4 16 (by omega) (by omega))
  ipm have hm4p consuming [hm4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 16) (c := 432) rfl] : ptsTo (ab 0 + 416#64 + 16#64) .full ((tail40.drop 16).take 4) = ptsTo (ab 0 + 432#64) .full ((tail40.drop 16).take 4))
  ipm have hc16p consuming [hc16p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 20) (c := 436) rfl] : ptsTo (ab 0 + 416#64 + 20#64) .full ((tail40.drop 20).take 16) = ptsTo (ab 0 + 436#64) .full ((tail40.drop 20).take 16))
  ipm have he4p consuming [he4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 36) (c := 452) rfl] : ptsTo (ab 0 + 416#64 + 36#64) .full (tail40.drop 36) = ptsTo (ab 0 + 452#64) .full (tail40.drop 36))
  ipm have hm4p consuming [hm4p] by ptsTo_as_le32 (ab 0 + 432#64) hm4
  ipm have he4p consuming [he4p] by ptsTo_as_le32 (ab 0 + 452#64) he4
  dsimp only [ptsToU64]
  ipm have [hu688, hu704] consuming [hu688_32] by u_split_ab (ab 0) 688 16 16 704
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h704w
  ipm ctx rename H to h688w
  ipm have h688w consuming [h688w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hc16] : ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail40.drop 20).take 16))) = ptsTo (ab 0 + 688#64) .full ((tail40.drop 20).take 16))
  ipm have h704w consuming [h704w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hb0] : ptsTo (ab 0 + 704#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail40.take 16))) = ptsTo (ab 0 + 704#64) .full (tail40.take 16))
  rw [show (w0 + 2#64 != 0#64) = true by simp only [bne_iff_ne, ne_eq]; intro h; exact hw0_ne (by bv_omega)]
  simp only [↓reduceIte]
  ipm goal apply by (td_blk12_ok E ab retPost tailPost sretPtr w0
    (BitVec.zeroExtend 64 (word32OfBytesLE ((tail40.drop 16).take 4) 0))
    (BitVec.zeroExtend 64 (word32OfBytesLE (tail40.drop 36) 0))
    tail40 chs pqrBs pa sa ht40
    (by rw [zext64_trunc32, le32_word32 hm4])
    (by rw [zext64_trunc32, le32_word32 he4]))
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [hu360]; · ipm frame
  ipm goal split left [h688w]; · ipm frame
  ipm goal split left [h704w]; · ipm frame
  ipm goal split left [hu832_32]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [hpoll, hheap, hu56, hu232, hu320, hu360, hu688_32, hu832_32]
  ipm update hr408 consuming [hw0] by u_reclaim8 (ab 0 + 408#64) w0
  ipm update hr416 consuming [hb0p] by ptsTo_reclaim_len 16 hb0
  ipm update hr432 consuming [hm4p] by u_reclaim4 (ab 0 + 432#64) _
  ipm update hr436 consuming [hc16p] by ptsTo_reclaim_len 16 hc16
  ipm update hr452 consuming [he4p] by u_reclaim4 (ab 0 + 452#64) _
  ipm have hu408 consuming [hr408, hr416] by u_merge_ab (ab 0) 408 8 16 416
  ipm have hu408 consuming [hu408, hr432] by u_merge_ab (ab 0) 408 24 4 432
  ipm have hu408 consuming [hu408, hr436] by u_merge_ab (ab 0) 408 28 16 436
  ipm have hu408 consuming [hu408, hr452] by u_merge_ab (ab 0) 408 44 4 452
  ipm goal apply hyp hret; ipm frame

private theorem td_blk30_none_ok
    (sretPtr statePtr smPtr msgType32 ckMid4 : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = none) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
      ptsToUninit (ab 0 + 688#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 32 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 56#64) 264 ∗ ptsToUninit (ab 0 + 320#64) 24 ∗
        ptsToUninit (ab 0 + 360#64) 40 ∗ ptsToUninit (ab 0 + 688#64) 32 ∗
        ptsToUninit (ab 0 + 832#64) 32) -∗ retPost [])) ⊢
    tdWP 30 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 (ab 0 + 1280#64),
      .int .w64 msgType32, .int .w64 smPtr, .int .w64 ckMid4, .int .w64 (ab 0 + 1408#64),
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64), .int .w64 (ab 0 + 704#64)] := by
  ipm enter as [hsret, htr, hu320, hu360, hu688_32, hu832_32, hheap, hret]
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  ipm have [pure _hb264, ⟨pure pad, pure hpadP, hrcs, hosc, hrk, hmfj, hpc, hpad⟩, hpqr, hlik, hrik] from hyp htr
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64]
  ipm have ⟨pure tail100, pure ht100P, htag, htail100⟩ from hyp hosc
  ipm have [pure _hlikB, hlikP] from hyp hlik
  ipm have [pure _hrikB, hrikP] from hyp hrik
  rcases ht100P with ⟨_, ht100⟩
  ipm have htag consuming [htag] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl] : ptsTo (ab 0 + 56#64 + 24#64) .full (leBytes32 0#32) = ptsTo (ab 0 + 80#64) .full (leBytes32 0#32))
  ipm have htail100 consuming [htail100] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl, ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl] : ptsTo (ab 0 + 56#64 + 24#64 + 4#64) .full tail100 = ptsTo (ab 0 + 84#64) .full tail100)
  ipm have hrk consuming [hrk] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 128) (c := 184) rfl] : ptsTo (ab 0 + 56#64 + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) = ptsTo (ab 0 + 184#64) .full (keyToBytes32 tr.ratchet.rootKey))
  ipm have hmfj consuming [hmfj] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 160) (c := 216) rfl] : ptsTo (ab 0 + 56#64 + 160#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) = ptsTo (ab 0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)))
  ipm have hpc consuming [hpc] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 168) (c := 224) rfl] : ptsTo (ab 0 + 56#64 + 168#64) .full (leBytes32 tr.ratchet.previousCounter) = ptsTo (ab 0 + 224#64) .full (leBytes32 tr.ratchet.previousCounter))
  ipm have hpad consuming [hpad] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 172) (c := 228) rfl] : ptsTo (ab 0 + 56#64 + 172#64) .full pad = ptsTo (ab 0 + 228#64) .full pad)
  ipm have hpqr consuming [hpqr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl] : RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState = RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState)
  ipm have hlikP consuming [hlikP] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl] : ptsTo (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey.publicKey.bytes.toList = ptsTo (ab 0 + 256#64) .full tr.localIdentityKey.publicKey.bytes.toList)
  ipm have hrikP consuming [hrikP] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl] : ptsTo (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey.publicKey.bytes.toList = ptsTo (ab 0 + 288#64) .full tr.remoteIdentityKey.publicKey.bytes.toList)
  ipm have [hu688, hu704r] consuming [hu688_32] by u_split_ab (ab 0) 688 16 16 704
  ipm have [hu704, hu712] consuming [hu704r] by u_split_ab (ab 0) 704 8 8 712
  v5_ipm_do prog_enter
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h704w
  ipm ctx rename H to h712w
  let s20 := (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (tdEnvCtx pl ctx m pops) 20
  ipm have h704_16 consuming [h704w, h712w] by
    Entails.of_eq (by
      rw [ptsTo_join_step (p := ab 0 + 704#64) (q := ab 0 + 712#64) (by simp [leBytes64]) (by simp [leBytes64])] :
      (ptsTo (ab 0 + 704#64) .full (leBytes64 s20) ∗ ptsTo (ab 0 + 712#64) .full (leBytes64 0x14#64)) =
        ptsTo (ab 0 + 704#64) .full (leBytes64 s20 ++ leBytes64 0x14#64))
  ipm goal apply by (td_blk11_ok E ab retPost tailPost ckMid4 sretPtr (leBytes64 s20 ++ leBytes64 0x14#64)
    (by simp [leBytes64]) (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa sa hsret48)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [hu360]; · ipm frame
  ipm goal split left [hu688]; · ipm frame
  ipm goal split left [h704_16]; · ipm frame
  ipm goal split left [hu832_32]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [hpoll, hheap, hu56, hu232, hu320, hu360, hu688_32, hu832_32]
  ipm update hr80 consuming [htag] by u_reclaim4 (ab 0 + 80#64) 0#32
  ipm update hr84 consuming [htail100] by ptsTo_reclaim_len 100 ht100
  ipm update hr184 consuming [hrk] by ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])
  ipm update hr216 consuming [hmfj] by u_reclaim8 (ab 0 + 216#64) _
  ipm update hr224 consuming [hpc] by u_reclaim4 (ab 0 + 224#64) _
  ipm update hr228 consuming [hpad] by ptsTo_reclaim_len 4 hpad
  ipm update hr256 consuming [hlikP] by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
  ipm update hr288 consuming [hrikP] by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
  ipm have hu56 consuming [hu56, hr80] by u_merge_ab (ab 0) 56 24 4 80
  ipm have hu56 consuming [hu56, hr84] by u_merge_ab (ab 0) 56 28 100 84
  ipm have hu56 consuming [hu56, hr184] by u_merge_ab (ab 0) 56 128 32 184
  ipm have hu56 consuming [hu56, hr216] by u_merge_ab (ab 0) 56 160 8 216
  ipm have hu56 consuming [hu56, hr224] by u_merge_ab (ab 0) 56 168 4 224
  ipm have hu56 consuming [hu56, hr228] by u_merge_ab (ab 0) 56 172 4 228
  ipm have hu56 consuming [hu56, hu232] by u_merge_ab (ab 0) 56 176 24 232
  ipm have hu56 consuming [hu56, hr256] by u_merge_ab (ab 0) 56 200 32 256
  ipm have hu56 consuming [hu56, hr288] by u_merge_ab (ab 0) 56 232 32 288
  ipm goal apply hyp hret; ipm frame

private theorem td_blk30_some_ok
    (hab : TdHab ab)
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (sm : SignalMessage) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗ TdHdr0,
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
      (|==> ptsToUninit (ab 0 + 320#64) 592) ∗ ptsToUninit (ab 0 + 912#64) 496 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
          TdBlk45WP smPtr msgType32 sretPtr statePtr))) ⊢
    tdWP 30 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 (ab 0 + 1280#64),
      .int .w64 msgType32, .int .w64 smPtr, .int .w64 ckMid4, .int .w64 (ab 0 + 1408#64),
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64), .int .w64 (ab 0 + 704#64)] := by
  ipm enter as [hsret, hu28, hrecv, hcnt, hu44, hsender, htr, hb320, hu912r, hsmPk, hheap, hk]
  ipm have ⟨pure pad, pure hpad, hrcs, htag, hpk, hsk0, hsk1, hck, hrk0, hrk1, hmfj, hpc, hpadP, hpqr, hlik, hrik⟩ consuming [htr] by
    unfold_tr_someSc_ab0 m.Block (ab 0) tr oldSc hsc
  let skBs := oldSc.ratchetKey.privateKey.bytes.toList
  let rkBs := keyToBytes32 tr.ratchet.rootKey
  have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
  have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
  have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
  have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
  have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
  ipm have [hu912, hu928r] consuming [hu912r] by u_split_ab (ab 0) 912 16 480 928
  ipm have [hu928, hu944r] consuming [hu928r] by u_split_ab (ab 0) 928 16 464 944
  ipm have [hu944, hu960r] consuming [hu944r] by u_split_ab (ab 0) 944 16 448 960
  ipm have [hu960, hu976] consuming [hu960r] by u_split_ab (ab 0) 960 16 432 976
  ipm have hrk0 consuming [hrk0] by ptsTo_as_enc (ab 0 + 184#64) .w128 (bs := rkBs.take 16) hrk_t
  ipm have hrk1 consuming [hrk1] by ptsTo_as_enc (ab 0 + 200#64) .w128 (bs := rkBs.drop 16) hrk_d
  v5_ipm_do prog_enter
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H11111 to h912w
  ipm ctx rename H1111 to h928w
  ipm ctx rename H111 to h944w
  ipm ctx rename H11 to h960w
  ipm ctx rename H1 to hz184
  ipm ctx rename H to hz200
  ipm have hz32p consuming [hz184, hz200] by
    Entails.of_eq (by
      change (ptsTo (ab 0 + 184#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 200#64) .full (leBytes128 0#128)) = _
      rw [ptsTo_join_step (p := ab 0 + 184#64) (q := ab 0 + 200#64) (by simp [leBytes128, leBytes64]) (by decide)]; rfl :
      (ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗ ptsTo (ab 0 + 200#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
        ptsTo (ab 0 + 184#64) .full (List.replicate 32 0#8))
  ipm update hu320_592 from hyp hb320
  ipm have [hu320a, hu400r] consuming [hu320_592] by u_split_ab (ab 0) 320 80 512 400
  ipm have [hu400_72, hu472_440] consuming [hu400r] by u_split_ab (ab 0) 400 72 440 472
  ipm have h912_32 consuming [h912w, h928w] by
    (show (ptsTo (ab 0 + 912#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (skBs.take 16))) ∗
        ptsTo (ab 0 + 928#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (skBs.drop 16)))) ⊢
        ptsTo (ab 0 + 912#64) .full skBs by
      simp only [Val.encodeLE_decodeLE .w128 hsk_t, Val.encodeLE_decodeLE .w128 hsk_d]
      exact Entails.of_eq (by rw [← ab_add (ab 0) (a := 912) (b := 16) (c := 928) rfl, ptsTo_join_16_16 hsk32]))
  ipm have h912_priv consuming [h912_32] by pack_priv_ab0 hab (off := 912) (by omega) oldSc.ratchetKey.privateKey
  ipm have h944_32 consuming [h944w, h960w] by
    (show (ptsTo (ab 0 + 944#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (Val.encodeLE .w128 (Val.decodeLE .w128 (rkBs.take 16))))) ∗
        ptsTo (ab 0 + 960#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (Val.encodeLE .w128 (Val.decodeLE .w128 (rkBs.drop 16)))))) ⊢
        ptsTo (ab 0 + 944#64) .full rkBs by
      simp only [Val.encodeLE_decodeLE .w128 hrk_t, Val.encodeLE_decodeLE .w128 hrk_d]
      exact Entails.of_eq (by rw [← ab_add (ab 0) (a := 944) (b := 16) (c := 960) rfl, ptsTo_join_16_16 hrk32]))
  ipm update hu228 consuming [hpadP] by ptsTo_reclaim_len 4 hpad
  td_sret 14, 11, 3, (E.pext.root_key_create_chain_ok (ab 0 + 400#64) (ab 0 + 944#64) (smPtr + 0x38#64) (ab 0 + 912#64) .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa sa), rootKeyCreateChainSpec, [hu400_72, h944_32, hsmPk, h912_priv, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 944) (by omega) (by omega), hrk32,
        ab0_off_bound hab (off := 944) (len := 32) (by omega),
        by have h8 := ab0_align8 hab (off := 400) (by decide) (by omega); omega,
        ab0_off_bound hab (off := 400) (len := 72) (by omega), hpa, hsa⟩
    · ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1s, hccRes, h944_32, hsmPk, h912_priv, hheap⟩
  rcases hpa1s with ⟨hpa1, hsa1⟩
  dsimp only [PrivateKeyAt]
  ipm have [pure _h912b, h912_32] from hyp h912_priv
  cases hcc : pops.createChainEval rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey with
  | ok pair =>
    rcases pair with ⟨rk1, recvCk⟩
    dsimp only [CreateChainResultOwn, ptsToU32]
    ipm have [pure hccP, hcct, hcrk, hcck] from hyp hccRes
    td_step_ops
    ipm have hskAll consuming [hsk0, hsk1] by
      Entails.of_eq (by rw [← ab_add (ab 0) (a := 116) (b := 16) (c := 132) rfl, ptsTo_join_16_16 hsk32] :
        (ptsTo (ab 0 + 116#64) .full (skBs.take 16) ∗ ptsTo (ab 0 + 132#64) .full (skBs.drop 16)) = ptsTo (ab 0 + 116#64) .full skBs)
    ipm have hccOut consuming [hcct, hcrk, hcck] by pack_createChainOk_ab0 m.Block ab hab rk1 recvCk hccP.2
    ipm have hoscOut consuming [htag, hpk, hskAll, hck] by
      (show (ptsTo (ab 0 + 80#64) .full (leBytes32 1#32) ∗ PublicKeyAt (ab 0 + 84#64) .full oldSc.ratchetKey.publicKey ∗
          ptsTo (ab 0 + 116#64) .full skBs ∗ ChainKeyAt (ab 0 + 148#64) .full oldSc.chainKey) ⊢
          OptSenderChainAt (ab 0 + 80#64) .full (some oldSc) by
        dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
        rw [ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl, ab_add (ab 0) (a := 84) (b := 32) (c := 116) rfl,
            ab_add (ab 0) (a := 80) (b := 68) (c := 148) rfl]
        ipm enter as [htag, hpk, hskAll, hck]
        ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 80) (len := 104) (by omega)
        ipm goal split left [htag]; · ipm goal exact htag
        ipm goal split right [hck]
        · ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 84) (len := 64) (by omega)
          ipm goal split left [hpk]; · ipm goal exact hpk
          ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 116) (len := 32) (by omega)
          ipm goal exact hskAll
        · ipm goal exact hck)
    ipm have hb472 consuming [hu472_440, h912_32, h944_32] by
      (show (ptsToUninit (ab 0 + 472#64) 440 ∗ ptsTo (ab 0 + 912#64) .full skBs ∗ ptsTo (ab 0 + 944#64) .full rkBs) ⊢
          |==> ptsToUninit (ab 0 + 472#64) 504 by
        ipm enter as [ha, hb, hc]
        ipm update hb consuming [hb] by ptsTo_reclaim_len 32 hsk32
        ipm update hc consuming [hc] by ptsTo_reclaim_len 32 hrk32
        ipm have ha consuming [ha, hb] by u_merge_ab (ab 0) 472 440 32 912
        ipm have ha consuming [ha, hc] by u_merge_ab (ab 0) 472 472 32 944
        ipm update intro; ipm goal exact ha)
    ipm have hk45 consuming [hk] by sepAnd_snd
    ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ rk1
    ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ recvCk
    ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ pa1
    ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ sa1
    ipm goal apply hyp hk45
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa1, hsa1⟩
    dsimp only [CreateChainResultOwn, ptsToU32]; ipm frame
  | error err =>
    dsimp only [CreateChainResultOwn, ptsToU32]
    ipm have ⟨pure pad4, pure tail16, pure herrP, hcct, hpad4, herr, htail16⟩ from hyp hccRes
    rcases herrP with ⟨_, hp4, ht16⟩
    td_step_ops
    ipm have herr consuming [herr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : SignalProtocolErrorOwn m.Block (ab 0 + 400#64 + 8#64) .full err = SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full err)
    ipm have hpad4 consuming [hpad4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full pad4 = ptsTo (ab 0 + 404#64) .full pad4)
    ipm have htail16 consuming [htail16] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 56) (c := 456) rfl] : ptsTo (ab 0 + 400#64 + 56#64) .full tail16 = ptsTo (ab 0 + 456#64) .full tail16)
    ipm have [hu320b, hu344r] consuming [hu320a] by u_split_ab (ab 0) 320 24 56 344
    ipm have [hu344, hu360] consuming [hu344r] by u_split_ab (ab 0) 344 16 40 360
    ipm have [hu472a, hu688r] consuming [hu472_440] by u_split_ab (ab 0) 472 216 224 688
    ipm have [hu688_32, hu720r] consuming [hu688r] by u_split_ab (ab 0) 688 32 192 720
    ipm have [hu720a, hu832r] consuming [hu720r] by u_split_ab (ab 0) 720 112 80 832
    ipm have [hu832_32, hu864] consuming [hu832r] by u_split_ab (ab 0) 832 32 48 864
    ipm have hkErr consuming [hk] by sepAnd_fst
    ipm goal apply by (td_blk32_ok E ab retPost tailPost sretPtr smPtr msgType32 statePtr err
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 hsret48)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu320b]; · ipm frame
    ipm goal split left [hu360]; · ipm frame
    ipm goal split left [herr]; · ipm frame
    ipm goal split left [hu688_32]; · ipm frame
    ipm goal split left [hu832_32]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu56, hu232, hu320b, hu360, hu408, hu688_32, hu832_32]
    dsimp only [PublicKeyAt, ChainKeyAt, IdentityKeyAt, ptsToU64, ptsToU32]
    ipm have [pure _hpkB, hpkP] from hyp hpk
    ipm have [pure _hckB, hckK, hckI] from hyp hck
    ipm have [pure _hlikB, hlikP] from hyp hlik
    ipm have [pure _hrikB, hrikP] from hyp hrik
    ipm update hr32 consuming [hrecv] by u_reclaim8 (ab 0 + 32#64) _
    ipm update hr40 consuming [hcnt] by u_reclaim4 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) _
    ipm update hr80 consuming [htag] by u_reclaim4 (ab 0 + 80#64) _
    ipm update hr84 consuming [hpkP] by ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length
    ipm update hr116 consuming [hsk0] by ptsTo_reclaim_len 16 hsk_t
    ipm update hr132 consuming [hsk1] by ptsTo_reclaim_len 16 hsk_d
    ipm update hr148 consuming [hckK] by ptsTo_reclaim_len (bs := keyToBytes32 oldSc.chainKey.key) 32 (by simp [keyToBytes32])
    ipm update hr180 consuming [hckI] by u_reclaim4 _ _
    ipm have hr180 consuming [hr180] by Entails.of_eq (by rw [ab_add (ab 0) (a := 148) (b := 32) (c := 180) rfl] : ptsToUninit (ab 0 + 148#64 + 32#64) 4 = ptsToUninit (ab 0 + 180#64) 4)
    ipm update hr184 consuming [hz32p] by ptsTo_reclaim_len (bs := List.replicate 32 0#8) 32 (by decide)
    ipm update hr216 consuming [hmfj] by u_reclaim8 (ab 0 + 216#64) _
    ipm update hr224 consuming [hpc] by u_reclaim4 (ab 0 + 224#64) _
    ipm update hr256 consuming [hlikP] by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
    ipm update hr288 consuming [hrikP] by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
    ipm update hr400 consuming [hcct] by u_reclaim4 (ab 0 + 400#64) _
    ipm update hr404 consuming [hpad4] by ptsTo_reclaim_len 4 hp4
    ipm update hr456 consuming [htail16] by ptsTo_reclaim_len 16 ht16
    ipm update hr912 consuming [h912_32] by ptsTo_reclaim_len 32 hsk32
    ipm update hr944 consuming [h944_32] by ptsTo_reclaim_len 32 hrk32
    ipm have hall consuming [hu28, hr32] by u_merge_ab (ab 0) 28 4 8 32
    ipm have hall consuming [hall, hr40] by u_merge_ab (ab 0) 28 12 4 40
    ipm have hall consuming [hall, hu44] by u_merge_ab (ab 0) 28 16 4 44
    ipm have hall consuming [hall, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hall consuming [hall, hu56] by u_merge_ab (ab 0) 28 28 24 56
    ipm have hall consuming [hall, hr80] by u_merge_ab (ab 0) 28 52 4 80
    ipm have hall consuming [hall, hr84] by u_merge_ab (ab 0) 28 56 32 84
    ipm have hall consuming [hall, hr116] by u_merge_ab (ab 0) 28 88 16 116
    ipm have hall consuming [hall, hr132] by u_merge_ab (ab 0) 28 104 16 132
    ipm have hall consuming [hall, hr148] by u_merge_ab (ab 0) 28 120 32 148
    ipm have hall consuming [hall, hr180] by u_merge_ab (ab 0) 28 152 4 180
    ipm have hall consuming [hall, hr184] by u_merge_ab (ab 0) 28 156 32 184
    ipm have hall consuming [hall, hr216] by u_merge_ab (ab 0) 28 188 8 216
    ipm have hall consuming [hall, hr224] by u_merge_ab (ab 0) 28 196 4 224
    ipm have hall consuming [hall, hu228] by u_merge_ab (ab 0) 28 200 4 228
    ipm have hall consuming [hall, hu232] by u_merge_ab (ab 0) 28 204 24 232
    ipm have hall consuming [hall, hr256] by u_merge_ab (ab 0) 28 228 32 256
    ipm have hall consuming [hall, hr288] by u_merge_ab (ab 0) 28 260 32 288
    ipm have hall consuming [hall, hu320b] by u_merge_ab (ab 0) 28 292 24 320
    ipm have hall consuming [hall, hu344] by u_merge_ab (ab 0) 28 316 16 344
    ipm have hall consuming [hall, hu360] by u_merge_ab (ab 0) 28 332 40 360
    ipm have hall consuming [hall, hr400] by u_merge_ab (ab 0) 28 372 4 400
    ipm have hall consuming [hall, hr404] by u_merge_ab (ab 0) 28 376 4 404
    ipm have hall consuming [hall, hu408] by u_merge_ab (ab 0) 28 380 48 408
    ipm have hall consuming [hall, hr456] by u_merge_ab (ab 0) 28 428 16 456
    ipm have hall consuming [hall, hu472a] by u_merge_ab (ab 0) 28 444 216 472
    ipm have hall consuming [hall, hu688_32] by u_merge_ab (ab 0) 28 660 32 688
    ipm have hall consuming [hall, hu720a] by u_merge_ab (ab 0) 28 692 112 720
    ipm have hall consuming [hall, hu832_32] by u_merge_ab (ab 0) 28 804 32 832
    ipm have hall consuming [hall, hu864] by u_merge_ab (ab 0) 28 836 48 864
    ipm have hall consuming [hall, hr912] by u_merge_ab (ab 0) 28 884 32 912
    ipm have hall consuming [hall, hr944] by u_merge_ab (ab 0) 28 916 32 944
    ipm have hall consuming [hall, hu976] by u_merge_ab (ab 0) 28 948 432 976
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa1
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa1
    ipm goal apply hyp hkErr
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa1, hsa1⟩
    ipm frame

omit [SepPersistent ctx] E in
private theorem td_blk22_some_ok
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (smCounter : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) :
    (ptsToUninit (ab 0 + 28#64) 12 ∗ ptsToU32 (ab 0 + 40#64) .full smCounter ∗
      ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗ ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsToU32 (ab 0 + 400#64) .full 1#32 ∗ ChainKeyAt (ab 0 + 404#64) .full ck ∗
      ptsToUninit (ab 0 + 440#64) 968 ∗
      ((ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 40#64) .full smCounter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ TdBlk24Core tr ck, emp) -∗
       TdBlk24WP smPtr msgType32 sretPtr statePtr ck)) ⊢
    tdWP 22 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 (ab 0 + 704#64),
      .int .w64 (ab 0 + 1280#64), .int .w64 msgType32, .int .w64 smPtr, .int .w64 receiverPtr,
      .int .w64 (ab 0 + 1408#64), .int .w64 (BitVec.zeroExtend 64 1#32), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  ipm enter as [hu28, hcnt, hu44, hsender, htr, hu320, htag, hck, hu440, hk24]
  dsimp only [ChainKeyAt, ptsToU32]
  ipm have [pure _hckB, hckK, hckI] from hyp hck
  let ckb := keyToBytes32 ck.key
  have hck32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hc0 : (ckb.take 4).length = 4 := by simp [hck32]
  have hc1 : ((ckb.drop 4).take 8).length = 8 := by simp [hck32]
  have hc2 : ((ckb.drop 12).take 4).length = 4 := by simp [hck32]
  have hc3 : ((ckb.drop 16).take 4).length = 4 := by simp [hck32]
  have hc4 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hck32, leBytes32]
  ipm have hckI consuming [hckI] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 32) (c := 436) rfl] : ptsTo (ab 0 + 404#64 + 32#64) .full (leBytes32 ck.index) = ptsTo (ab 0 + 436#64) .full (leBytes32 ck.index))
  ipm have [hc0p, hc1p, hc2p, hc3p, hc4p] consuming [hckK, hckI] by
    Entails.of_eq (by
      rw [ptsTo_split5 4 8 4 4 (p := ab 0 + 404#64) (bs := ckb) (by omega) (by omega),
          ptsTo_append (addr := ab 0 + 424#64) (by simp [hck32, leBytes32]),
          show (ckb.drop 20).length = 12 by simp [hck32]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, sepConj_assoc] :
      (ptsTo (ab 0 + 404#64) .full ckb ∗ ptsTo (ab 0 + 436#64) .full (leBytes32 ck.index)) =
        (ptsTo (ab 0 + 404#64) .full (ckb.take 4) ∗ ptsTo (ab 0 + 408#64) .full ((ckb.drop 4).take 8) ∗
         ptsTo (ab 0 + 416#64) .full ((ckb.drop 12).take 4) ∗ ptsTo (ab 0 + 420#64) .full ((ckb.drop 16).take 4) ∗
         ptsTo (ab 0 + 424#64) .full (ckb.drop 20 ++ leBytes32 ck.index)))
  ipm have hc0p consuming [hc0p] by ptsTo_as_le32 (ab 0 + 404#64) hc0
  ipm have hc1p consuming [hc1p] by ptsTo_as_le64 (ab 0 + 408#64) hc1
  ipm have hc2p consuming [hc2p] by ptsTo_as_le32 (ab 0 + 416#64) hc2
  ipm have hc3p consuming [hc3p] by ptsTo_as_le32 (ab 0 + 420#64) hc3
  ipm have [hu28_4, hu32_8] consuming [hu28] by u_split_ab (ab 0) 28 4 8 32
  ipm have [hu440a, hu688r] consuming [hu440] by u_split_ab (ab 0) 440 248 720 688
  ipm have [hu688, hu704r] consuming [hu688r] by u_split_ab (ab 0) 688 16 704 704
  ipm have [hu704, hu708r] consuming [hu704r] by u_split_ab (ab 0) 704 4 700 708
  ipm have [hu708, hu716r] consuming [hu708r] by u_split_ab (ab 0) 708 8 692 716
  ipm have [hu716, hu720r] consuming [hu716r] by u_split_ab (ab 0) 716 4 688 720
  ipm have [hu720_36, hu756r] consuming [hu720r] by u_split_ab (ab 0) 720 36 652 756
  ipm have [hu756a, hu896r] consuming [hu756r] by u_split_ab (ab 0) 756 140 512 896
  ipm have [hu896, hu912r] consuming [hu896r] by u_split_ab (ab 0) 896 16 496 912
  ipm have [hu912, hu976r] consuming [hu912r] by u_split_ab (ab 0) 912 64 432 976
  ipm have [hu976_24, hu1000r] consuming [hu976r] by u_split_ab (ab 0) 976 24 408 1000
  ipm have [hu1000_24, hu1024r] consuming [hu1000r] by u_split_ab (ab 0) 1000 24 384 1024
  ipm have [hu1024_24, hu1048_360] consuming [hu1024r] by u_split_ab (ab 0) 1024 24 360 1048
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h32w
  ipm ctx rename H to h896w
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111 to h708w
  ipm ctx rename H11 to h704w
  ipm ctx rename H1 to h688w
  ipm ctx rename H to h716w
  ipm have h688w consuming [h688w] by
    Entails.of_eq (by
      rw [Val.encodeLE_decodeLE .w128 (Val.encodeLE_length .w128 _), Val.encodeLE_decodeLE .w128 hc4] :
      ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (Val.encodeLE .w128 (Val.decodeLE .w128 (ckb.drop 20 ++ leBytes32 ck.index))))) =
        ptsTo (ab 0 + 688#64) .full (ckb.drop 20 ++ leBytes32 ck.index))
  ipm have h704_16 consuming [h704w, h708w, h716w] by
    (show (ptsTo (ab 0 + 704#64) .full (leBytes32 (word32OfBytesLE (ckb.take 4) 0)) ∗
        ptsTo (ab 0 + 708#64) .full (leBytes64 (word64OfBytesLE ((ckb.drop 4).take 8) 0)) ∗
        ptsTo (ab 0 + 716#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 12).take 4) 0))) ⊢
        ptsTo (ab 0 + 704#64) .full (ckb.take 16) by
      rw [le32_word32 hc0, le64_word64 hc1, le32_word32 hc2]
      refine Entails.of_eq ?_
      rw [← sepConj_assoc, ← ab_add (ab 0) (a := 704) (b := 4) (c := 708) rfl,
          ← ab_add (ab 0) (a := 704) (b := 12) (c := 716) rfl,
          show ckb.take 4 = (ckb.take 16).take 4 by simp [List.take_take],
          show (ckb.drop 4).take 8 = ((ckb.take 16).drop 4).take 8 by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)],
          show (ckb.drop 12).take 4 = (ckb.take 16).drop 12 by rw [List.drop_take]]
      exact ptsTo_join3 4 8 (by simp [hck32]) (by simp [hck32]))
  ipm have hb320 consuming [hu320, htag, hc0p, hc1p, hc2p, hc3p, hc4p, hu440a] by
    (show (ptsToUninit (ab 0 + 320#64) 80 ∗ ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗
        ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (ckb.take 4) 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((ckb.drop 4).take 8) 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 12).take 4) 0)) ∗
        ptsTo (ab 0 + 420#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)) ∗
        ptsTo (ab 0 + 424#64) .full (ckb.drop 20 ++ leBytes32 ck.index) ∗
        ptsToUninit (ab 0 + 440#64) 248) ⊢ |==> ptsToUninit (ab 0 + 320#64) 368 by
      ipm enter as [hu320, htag, hc0p, hc1p, hc2p, hc3p, hc4p, hu440a]
      ipm update hr400 consuming [htag] by u_reclaim4 (ab 0 + 400#64) _
      ipm update hr404 consuming [hc0p] by u_reclaim4 (ab 0 + 404#64) _
      ipm update hr408 consuming [hc1p] by u_reclaim8 (ab 0 + 408#64) _
      ipm update hr416 consuming [hc2p] by u_reclaim4 (ab 0 + 416#64) _
      ipm update hr420 consuming [hc3p] by u_reclaim4 (ab 0 + 420#64) _
      ipm update hr424 consuming [hc4p] by ptsTo_reclaim_len 16 hc4
      ipm have hu consuming [hu320, hr400] by u_merge_ab (ab 0) 320 80 4 400
      ipm have hu consuming [hu, hr404] by u_merge_ab (ab 0) 320 84 4 404
      ipm have hu consuming [hu, hr408] by u_merge_ab (ab 0) 320 88 8 408
      ipm have hu consuming [hu, hr416] by u_merge_ab (ab 0) 320 96 4 416
      ipm have hu consuming [hu, hr420] by u_merge_ab (ab 0) 320 100 4 420
      ipm have hu consuming [hu, hr424] by u_merge_ab (ab 0) 320 104 16 424
      ipm have hu consuming [hu, hu440a] by u_merge_ab (ab 0) 320 120 248 440
      ipm update intro; ipm goal exact hu)
  ipm have hb756 consuming [hu756a, h896w, hu912] by
    (show (ptsToUninit (ab 0 + 756#64) 140 ∗
        ptsTo (ab 0 + 896#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (ckb.drop 20 ++ leBytes32 ck.index))) ∗
        ptsToUninit (ab 0 + 912#64) 64) ⊢ |==> ptsToUninit (ab 0 + 756#64) 220 by
      ipm enter as [ha, hb, hc]
      ipm update hb consuming [hb] by u_reclaim_enc (ab 0 + 896#64) .w128 _
      ipm have ha consuming [ha, hb] by u_merge_ab (ab 0) 756 140 16 896
      ipm have ha consuming [ha, hc] by u_merge_ab (ab 0) 756 156 64 912
      ipm update intro; ipm goal exact ha)
  ipm have hb1000 consuming [hu1000_24] by AtomSep.bupd_intro (ptsToUninit (ab 0 + 1000#64) 24)
  ipm have hb1048 consuming [hu1048_360] by AtomSep.bupd_intro (ptsToUninit (ab 0 + 1048#64) 360)
  ipm have hs1024 consuming [hu1024_24] by (AtomSep.sepOr_intro_left _ _ : ptsToUninit (ab 0 + 1024#64) 24 ⊢ TdSlot24 (ab 0 + 1024#64))
  ipm have h32w consuming [h32w] by (show ptsTo (ab 0 + 32#64) .full (leBytes64 receiverPtr) ⊢ ptsToU64 (ab 0 + 32#64) .full receiverPtr from Entails.rfl)
  ipm goal apply hyp hk24
  ipm frame

private theorem td_blk22_none_ok
    (hab : TdHab ab)
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (tail36 : List (BitVec 8)) (pa sa : Nat)
    (ht36 : tail36.length = 36) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0 + 28#64) 12 ∗ ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
      ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗ ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsToU32 (ab 0 + 400#64) .full 0#32 ∗ ptsTo (ab 0 + 404#64) .full tail36 ∗
      ptsToUninit (ab 0 + 440#64) 968 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(tr.ratchet.senderChain = none ∨
            ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
              (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none) ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
          TdBlk45WP smPtr msgType32 sretPtr statePtr))) ⊢
    tdWP 22 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 (ab 0 + 704#64),
      .int .w64 (ab 0 + 1280#64), .int .w64 msgType32, .int .w64 smPtr, .int .w64 receiverPtr,
      .int .w64 (ab 0 + 1408#64), .int .w64 (BitVec.zeroExtend 64 0#32), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  ipm enter as [hsret, hu28_12, hcnt, hu44, hsender, htr, hu320, htag, htail36, hu440, hsmPk, hheap, hk]
  dsimp only [ptsToU32]
  ipm have [hu28_4, hu32_8] consuming [hu28_12] by u_split_ab (ab 0) 28 4 8 32
  ipm have [hu440a, hu896r] consuming [hu440] by u_split_ab (ab 0) 440 456 512 896
  ipm have [hu896, hu912] consuming [hu896r] by u_split_ab (ab 0) 896 16 496 912
  have ht0 : (tail36.take 4).length = 4 := by simp [ht36]
  have ht1 : ((tail36.drop 4).take 8).length = 8 := by simp [ht36]
  have ht2 : ((tail36.drop 12).take 4).length = 4 := by simp [ht36]
  have ht3 : ((tail36.drop 16).take 4).length = 4 := by simp [ht36]
  have ht4 : (tail36.drop 20).length = 16 := by simp [ht36]
  ipm have [ht0p, ht1p, ht2p, ht3p, ht4p] consuming [htail36] by
    Entails.of_eq (ptsTo_split5 (p := ab 0 + 404#64) (bs := tail36) 4 8 4 4 (by omega) (by omega))
  ipm have ht1p consuming [ht1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 4) (c := 408) rfl] : ptsTo (ab 0 + 404#64 + 4#64) .full ((tail36.drop 4).take 8) = ptsTo (ab 0 + 408#64) .full ((tail36.drop 4).take 8))
  ipm have ht2p consuming [ht2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 12) (c := 416) rfl] : ptsTo (ab 0 + 404#64 + 12#64) .full ((tail36.drop 12).take 4) = ptsTo (ab 0 + 416#64) .full ((tail36.drop 12).take 4))
  ipm have ht3p consuming [ht3p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 16) (c := 420) rfl] : ptsTo (ab 0 + 404#64 + 16#64) .full ((tail36.drop 16).take 4) = ptsTo (ab 0 + 420#64) .full ((tail36.drop 16).take 4))
  ipm have ht4p consuming [ht4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 20) (c := 424) rfl] : ptsTo (ab 0 + 404#64 + 20#64) .full (tail36.drop 20) = ptsTo (ab 0 + 424#64) .full (tail36.drop 20))
  ipm have ht0p consuming [ht0p] by ptsTo_as_le32 (ab 0 + 404#64) ht0
  ipm have ht1p consuming [ht1p] by ptsTo_as_le64 (ab 0 + 408#64) ht1
  ipm have ht2p consuming [ht2p] by ptsTo_as_le32 (ab 0 + 416#64) ht2
  ipm have ht3p consuming [ht3p] by ptsTo_as_le32 (ab 0 + 420#64) ht3
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h32w
  ipm ctx rename H to h896w
  cases hsc : tr.ratchet.senderChain with
  | none =>
    ipm have hkErr consuming [hk] by sepAnd_fst
    ipm have [hu320b, hu344r] consuming [hu320] by u_split_ab (ab 0) 320 24 56 344
    ipm have [hu344, hu360] consuming [hu344r] by u_split_ab (ab 0) 344 16 40 360
    ipm have [hu440b, hu688r] consuming [hu440a] by u_split_ab (ab 0) 440 248 208 688
    ipm have [hu688_32, hu720r] consuming [hu688r] by u_split_ab (ab 0) 688 32 176 720
    ipm have [hu720a, hu832r] consuming [hu720r] by u_split_ab (ab 0) 720 112 64 832
    ipm have [hu832_32, hu864] consuming [hu832r] by u_split_ab (ab 0) 832 32 32 864
    ipm goal apply by (td_blk30_none_ok E ab retPost tailPost sretPtr statePtr smPtr msgType32
      (BitVec.zeroExtend 64 (word32OfBytesLE ((tail36.drop 16).take 4) 0)) tr pa sa hsc hsret48)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [htr]; · ipm frame
    ipm goal split left [hu320b]; · ipm frame
    ipm goal split left [hu360]; · ipm frame
    ipm goal split left [hu688_32]; · ipm frame
    ipm goal split left [hu832_32]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu56, hu320b, hu360, hu688_32, hu832_32]
    ipm update hr32 consuming [h32w] by u_reclaim8 (ab 0 + 32#64) _
    ipm update hr40 consuming [hcnt] by u_reclaim4 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) _
    ipm update hr400 consuming [htag] by u_reclaim4 (ab 0 + 400#64) _
    ipm update hr404 consuming [ht0p] by u_reclaim4 (ab 0 + 404#64) _
    ipm update hr408 consuming [ht1p] by u_reclaim8 (ab 0 + 408#64) _
    ipm update hr416 consuming [ht2p] by u_reclaim4 (ab 0 + 416#64) _
    ipm update hr420 consuming [ht3p] by u_reclaim4 (ab 0 + 420#64) _
    ipm update hr424 consuming [ht4p] by ptsTo_reclaim_len 16 ht4
    ipm update hr896 consuming [h896w] by u_reclaim_enc (ab 0 + 896#64) .w128 _
    ipm have hall consuming [hu28_4, hr32] by u_merge_ab (ab 0) 28 4 8 32
    ipm have hall consuming [hall, hr40] by u_merge_ab (ab 0) 28 12 4 40
    ipm have hall consuming [hall, hu44] by u_merge_ab (ab 0) 28 16 4 44
    ipm have hall consuming [hall, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hall consuming [hall, hu56] by u_merge_ab (ab 0) 28 28 264 56
    ipm have hall consuming [hall, hu320b] by u_merge_ab (ab 0) 28 292 24 320
    ipm have hall consuming [hall, hu344] by u_merge_ab (ab 0) 28 316 16 344
    ipm have hall consuming [hall, hu360] by u_merge_ab (ab 0) 28 332 40 360
    ipm have hall consuming [hall, hr400] by u_merge_ab (ab 0) 28 372 4 400
    ipm have hall consuming [hall, hr404] by u_merge_ab (ab 0) 28 376 4 404
    ipm have hall consuming [hall, hr408] by u_merge_ab (ab 0) 28 380 8 408
    ipm have hall consuming [hall, hr416] by u_merge_ab (ab 0) 28 388 4 416
    ipm have hall consuming [hall, hr420] by u_merge_ab (ab 0) 28 392 4 420
    ipm have hall consuming [hall, hr424] by u_merge_ab (ab 0) 28 396 16 424
    ipm have hall consuming [hall, hu440b] by u_merge_ab (ab 0) 28 412 248 440
    ipm have hall consuming [hall, hu688_32] by u_merge_ab (ab 0) 28 660 32 688
    ipm have hall consuming [hall, hu720a] by u_merge_ab (ab 0) 28 692 112 720
    ipm have hall consuming [hall, hu832_32] by u_merge_ab (ab 0) 28 804 32 832
    ipm have hall consuming [hall, hu864] by u_merge_ab (ab 0) 28 836 32 864
    ipm have hall consuming [hall, hr896] by u_merge_ab (ab 0) 28 868 16 896
    ipm have hall consuming [hall, hu912] by u_merge_ab (ab 0) 28 884 496 912
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp hkErr
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
    ipm frame
  | some oldSc =>
    ipm have h32w consuming [h32w] by (show ptsTo (ab 0 + 32#64) .full (leBytes64 receiverPtr) ⊢ ptsToU64 (ab 0 + 32#64) .full receiverPtr from Entails.rfl)
    ipm have hb320 consuming [hu320, htag, ht0p, ht1p, ht2p, ht3p, ht4p, hu440a, h896w] by
      (show (ptsToUninit (ab 0 + 320#64) 80 ∗ ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
          ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (tail36.take 4) 0)) ∗
          ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((tail36.drop 4).take 8) 0)) ∗
          ptsTo (ab 0 + 416#64) .full (leBytes32 (word32OfBytesLE ((tail36.drop 12).take 4) 0)) ∗
          ptsTo (ab 0 + 420#64) .full (leBytes32 (word32OfBytesLE ((tail36.drop 16).take 4) 0)) ∗
          ptsTo (ab 0 + 424#64) .full (tail36.drop 20) ∗
          ptsToUninit (ab 0 + 440#64) 456 ∗
          ptsTo (ab 0 + 896#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail36.drop 20)))) ⊢
          |==> ptsToUninit (ab 0 + 320#64) 592 by
        ipm enter as [hu320, htag, ht0p, ht1p, ht2p, ht3p, ht4p, hu440a, h896w]
        ipm update hr400 consuming [htag] by u_reclaim4 (ab 0 + 400#64) _
        ipm update hr404 consuming [ht0p] by u_reclaim4 (ab 0 + 404#64) _
        ipm update hr408 consuming [ht1p] by u_reclaim8 (ab 0 + 408#64) _
        ipm update hr416 consuming [ht2p] by u_reclaim4 (ab 0 + 416#64) _
        ipm update hr420 consuming [ht3p] by u_reclaim4 (ab 0 + 420#64) _
        ipm update hr424 consuming [ht4p] by ptsTo_reclaim_len 16 ht4
        ipm update hr896 consuming [h896w] by u_reclaim_enc (ab 0 + 896#64) .w128 _
        ipm have hu consuming [hu320, hr400] by u_merge_ab (ab 0) 320 80 4 400
        ipm have hu consuming [hu, hr404] by u_merge_ab (ab 0) 320 84 4 404
        ipm have hu consuming [hu, hr408] by u_merge_ab (ab 0) 320 88 8 408
        ipm have hu consuming [hu, hr416] by u_merge_ab (ab 0) 320 96 4 416
        ipm have hu consuming [hu, hr420] by u_merge_ab (ab 0) 320 100 4 420
        ipm have hu consuming [hu, hr424] by u_merge_ab (ab 0) 320 104 16 424
        ipm have hu consuming [hu, hu440a] by u_merge_ab (ab 0) 320 120 456 440
        ipm have hu consuming [hu, hr896] by u_merge_ab (ab 0) 320 576 16 896
        ipm update intro; ipm goal exact hu)
    ipm goal apply by (td_blk30_some_ok E ab retPost tailPost hab sretPtr statePtr smPtr msgType32
      (BitVec.zeroExtend 64 (word32OfBytesLE ((tail36.drop 16).take 4) 0)) receiverPtr senderPtr
      dqSm tr oldSc sm pa sa hsc hsret48 hpa hsa)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu28_4]; · ipm frame
    ipm goal split left [h32w]; · ipm frame
    ipm goal split left [hcnt]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hu44]; · ipm frame
    ipm goal split left [hsender]; · ipm frame
    ipm goal split left [htr]; · ipm frame
    ipm goal split left [hb320]; · ipm frame
    ipm goal split left [hu912]; · ipm frame
    ipm goal split left [hsmPk]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split
    · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure h30
      ipm intro [hpoll, hsmPk, hheap, hall]
      ipm have hkErr consuming [hk] by sepAnd_fst
      ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa'
      ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hkErr
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inr ⟨oldSc, rfl, h30.1⟩, h30.2.1, h30.2.2⟩
      ipm frame
    · ipm intro pure rk1; ipm intro pure recvCk; ipm intro pure pa1; ipm intro pure sa1
      ipm intro pure hcc; ipm intro hpre45
      ipm have hk45 consuming [hk] by sepAnd_snd
      ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ oldSc
      ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ rk1
      ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ recvCk
      ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ pa1
      ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ sa1
      ipm goal apply hyp hk45
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hcc.1, hcc.2.1, hcc.2.2⟩
      ipm goal exact hpre45

private theorem td_blk9_ok
    (hab : TdHab ab)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (tr256 : List (BitVec 8))
    (sm : SignalMessage) (pa sa : Nat)
    (htr256 : tr256.length = 256) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 56#64) 344 ∗ (|==> ptsToUninit (ab 0 + 400#64) 56) ∗
      ptsTo (ab 0 + 456#64) .full (tr256.drop 48) ∗ ptsToUninit (ab 0 + 664#64) 616 ∗
      ptsTo (ab 0 + 1280#64) .full (tr256.take 16) ∗
      ptsTo (ab 0 + 1296#64) .full ((tr256.drop 16).take 16) ∗
      ptsTo (ab 0 + 1312#64) .full ((tr256.drop 32).take 16) ∗
      ptsToUninit (ab 0 + 1328#64) 80 ∗
      ((ptsToU64 (ab 0 + 56#64) .full w0 ∗ ptsTo (ab 0 + 64#64) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr) ∗
      TdSmHead, m.Heap pa sa ∗ TdBlk9Cont) ⊢
    tdWP 9 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 msgType32, .int .w64 sessType32, .int .w64 receiverPtr,
      .int .w64 (ab 0 + 1408#64), .int .w64 w0] := by
  ipm enter as [hsret, hu28, hsender, hu56, hb400, h456, hu664, hc0p, hc1p, hc2p, hu1328, hwandTr, hsmPk, hsmCnt, hheap, hk]
  ipm have ⟨pure K9, pure hK9, hk⟩ consuming [hk] by hide_hyp
  ipm have [hc3p, hc4p, hc5p, hc6p, hc7p, hc8p, hc9p, hc10p, hc11p, hc12p, hc13p, hc14p, hc15p] consuming [h456] by
    ptsTo_split_208_16_ab0 (ab 0) tr256 htr256
  dsimp only [ptsToU64, ptsToU32]
  ipm have [hu28_12, hu40r] consuming [hu28] by u_split_ab (ab 0) 28 12 8 40
  ipm have [hu40, hu44] consuming [hu40r] by u_split_ab (ab 0) 40 4 4 44
  ipm have [hd56, hu64r] consuming [hu56] by u_split_ab (ab 0) 56 8 336 64
  ipm have [hd64, hu80r] consuming [hu64r] by u_split_ab (ab 0) 64 16 320 80
  ipm have [hd80, hu96r] consuming [hu80r] by u_split_ab (ab 0) 80 16 304 96
  ipm have [hd96, hu112r] consuming [hu96r] by u_split_ab (ab 0) 96 16 288 112
  ipm have [hd112, hu128r] consuming [hu112r] by u_split_ab (ab 0) 112 16 272 128
  ipm have [hd128, hu144r] consuming [hu128r] by u_split_ab (ab 0) 128 16 256 144
  ipm have [hd144, hu160r] consuming [hu144r] by u_split_ab (ab 0) 144 16 240 160
  ipm have [hd160, hu176r] consuming [hu160r] by u_split_ab (ab 0) 160 16 224 176
  ipm have [hd176, hu192r] consuming [hu176r] by u_split_ab (ab 0) 176 16 208 192
  ipm have [hd192, hu208r] consuming [hu192r] by u_split_ab (ab 0) 192 16 192 208
  ipm have [hd208, hu224r] consuming [hu208r] by u_split_ab (ab 0) 208 16 176 224
  ipm have [hd224, hu240r] consuming [hu224r] by u_split_ab (ab 0) 224 16 160 240
  ipm have [hd240, hu256r] consuming [hu240r] by u_split_ab (ab 0) 240 16 144 256
  ipm have [hd256, hu272r] consuming [hu256r] by u_split_ab (ab 0) 256 16 128 272
  ipm have [hd272, hu288r] consuming [hu272r] by u_split_ab (ab 0) 272 16 112 288
  ipm have [hd288, hu304r] consuming [hu288r] by u_split_ab (ab 0) 288 16 96 304
  ipm have [hd304, hu320] consuming [hu304r] by u_split_ab (ab 0) 304 16 80 320
  ipm have [hu664a, hu672r] consuming [hu664] by u_split_ab (ab 0) 664 8 608 672
  ipm have [hu672, hu680r] consuming [hu672r] by u_split_ab (ab 0) 672 8 600 680
  ipm have [hu680, hu684r] consuming [hu680r] by u_split_ab (ab 0) 680 4 596 684
  ipm have [hu684, hu685] consuming [hu684r] by u_split_ab (ab 0) 684 1 595 685
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [htr256]; omega
  have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
  have hc1l := hcl 16 (by decide); have hc2l := hcl 32 (by decide); have hc3l := hcl 48 (by decide)
  have hc4l := hcl 64 (by decide); have hc5l := hcl 80 (by decide); have hc6l := hcl 96 (by decide)
  have hc7l := hcl 112 (by decide); have hc8l := hcl 128 (by decide); have hc9l := hcl 144 (by decide)
  have hc10l := hcl 160 (by decide); have hc11l := hcl 176 (by decide); have hc12l := hcl 192 (by decide)
  have hc13l := hcl 208 (by decide); have hc14l := hcl 224 (by decide)
  have hc15l : (tr256.drop 240).length = 16 := by simp [htr256]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to hd112w
  ipm ctx rename H1 to hd96w
  ipm ctx rename H11 to hd80w
  ipm ctx rename H111 to hd64w
  ipm ctx rename H1111 to h684w
  ipm ctx rename H11111 to hd176w
  ipm ctx rename H111111 to hd160w
  ipm ctx rename H1111111 to h40w
  ipm ctx rename H11111111 to hd144w
  ipm ctx rename H111111111 to hd128w
  ipm ctx rename H1111111111 to h672w
  ipm ctx rename H11111111111 to hd240w
  ipm ctx rename H111111111111 to hd224w
  ipm ctx rename H1111111111111 to hd208w
  ipm ctx rename H11111111111111 to hd192w
  ipm ctx rename H111111111111111 to hd304w
  ipm ctx rename H1111111111111111 to hd288w
  ipm ctx rename H11111111111111111 to hd272w
  ipm ctx rename H111111111111111111 to hd256w
  ipm ctx rename H1111111111111111111 to hd56w
  ipm have h256p consuming [hd64w, hd80w, hd96w, hd112w, hd128w, hd144w, hd160w, hd176w, hd192w, hd208w, hd224w, hd240w, hd256w, hd272w, hd288w, hd304w] by
    ptsTo_join_256_16_ab0 (ab 0) tr256 htr256
  ipm have hd56w consuming [hd56w] by (show ptsTo (ab 0 + 56#64) .full (leBytes64 w0) ⊢ ptsToU64 (ab 0 + 56#64) .full w0 from Entails.rfl)
  ipm have htr consuming [hwandTr, hd56w, h256p] by sepImp_mp _ _
  ipm update hu400_56 from hyp hb400
  ipm have [hu400_40, hu440_16] consuming [hu400_56] by u_split_ab (ab 0) 400 40 16 440
  ipm update hr456 consuming [hc3p] by ptsTo_reclaim_len 16 hc3l
  ipm update hr472 consuming [hc4p] by ptsTo_reclaim_len 16 hc4l
  ipm update hr488 consuming [hc5p] by ptsTo_reclaim_len 16 hc5l
  ipm update hr504 consuming [hc6p] by ptsTo_reclaim_len 16 hc6l
  ipm update hr520 consuming [hc7p] by ptsTo_reclaim_len 16 hc7l
  ipm update hr536 consuming [hc8p] by ptsTo_reclaim_len 16 hc8l
  ipm update hr552 consuming [hc9p] by ptsTo_reclaim_len 16 hc9l
  ipm update hr568 consuming [hc10p] by ptsTo_reclaim_len 16 hc10l
  ipm update hr584 consuming [hc11p] by ptsTo_reclaim_len 16 hc11l
  ipm update hr600 consuming [hc12p] by ptsTo_reclaim_len 16 hc12l
  ipm update hr616 consuming [hc13p] by ptsTo_reclaim_len 16 hc13l
  ipm update hr632 consuming [hc14p] by ptsTo_reclaim_len 16 hc14l
  ipm update hr648 consuming [hc15p] by ptsTo_reclaim_len 16 hc15l
  ipm update hr672 consuming [h672w] by u_reclaim8 (ab 0 + 672#64) _
  ipm update hr684 consuming [h684w] by u_reclaim1 (ab 0 + 684#64) _
  ipm update hr1280 consuming [hc0p] by ptsTo_reclaim_len 16 hc0l
  ipm update hr1296 consuming [hc1p] by ptsTo_reclaim_len 16 hc1l
  ipm update hr1312 consuming [hc2p] by ptsTo_reclaim_len 16 hc2l
  ipm have hu440 consuming [hu440_16, hr456] by u_merge_ab (ab 0) 440 16 16 456
  ipm have hu440 consuming [hu440, hr472] by u_merge_ab (ab 0) 440 32 16 472
  ipm have hu440 consuming [hu440, hr488] by u_merge_ab (ab 0) 440 48 16 488
  ipm have hu440 consuming [hu440, hr504] by u_merge_ab (ab 0) 440 64 16 504
  ipm have hu440 consuming [hu440, hr520] by u_merge_ab (ab 0) 440 80 16 520
  ipm have hu440 consuming [hu440, hr536] by u_merge_ab (ab 0) 440 96 16 536
  ipm have hu440 consuming [hu440, hr552] by u_merge_ab (ab 0) 440 112 16 552
  ipm have hu440 consuming [hu440, hr568] by u_merge_ab (ab 0) 440 128 16 568
  ipm have hu440 consuming [hu440, hr584] by u_merge_ab (ab 0) 440 144 16 584
  ipm have hu440 consuming [hu440, hr600] by u_merge_ab (ab 0) 440 160 16 600
  ipm have hu440 consuming [hu440, hr616] by u_merge_ab (ab 0) 440 176 16 616
  ipm have hu440 consuming [hu440, hr632] by u_merge_ab (ab 0) 440 192 16 632
  ipm have hu440 consuming [hu440, hr648] by u_merge_ab (ab 0) 440 208 16 648
  ipm have hu440 consuming [hu440, hu664a] by u_merge_ab (ab 0) 440 224 8 664
  ipm have hu440 consuming [hu440, hr672] by u_merge_ab (ab 0) 440 232 8 672
  ipm have hu440 consuming [hu440, hu680] by u_merge_ab (ab 0) 440 240 4 680
  ipm have hu440 consuming [hu440, hr684] by u_merge_ab (ab 0) 440 244 1 684
  ipm have hu440 consuming [hu440, hu685] by u_merge_ab (ab 0) 440 245 595 685
  ipm have hu440 consuming [hu440, hr1280] by u_merge_ab (ab 0) 440 840 16 1280
  ipm have hu440 consuming [hu440, hr1296] by u_merge_ab (ab 0) 440 856 16 1296
  ipm have hu440 consuming [hu440, hr1312] by u_merge_ab (ab 0) 440 872 16 1312
  ipm have hu440_968 consuming [hu440, hu1328] by u_merge_ab (ab 0) 440 888 80 1328
  dsimp only [TripleRatchetOwn]
  ipm have [pure _hb264, hrs, hpqr, hlik, hrik] from hyp htr
  ipm have hpqr consuming [hpqr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl] : RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState = RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState)
  ipm have hlik consuming [hlik] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl] : IdentityKeyAt (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey = IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey)
  ipm have hrik consuming [hrik] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl] : IdentityKeyAt (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey = IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey)
  td_sret 5, 3, 2, (E.pext.ratchet_find_recv_ck_ok (ab 0 + 400#64) (ab 0 + 56#64) (smPtr + 0x38#64) .full dqSm tr.ratchet sm.senderRatchetKey), ratchetFindRecvChainKeySpec, [hu400_40, hrs, hsmPk] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 40) (by omega)⟩
    · ipm frame
  ipm intro [hfindRes, hrs, hsmPk]
  ipm have htr consuming [hrs, hpqr, hlik, hrik] by pack_tripleRatchet_ab0 m.Block ab hab tr
  cases hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
  | none =>
    dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
    ipm have ⟨pure pad4, pure tail16, pure sPtr, pure sBs, pure hfP, htag, hpad4, hsPtr, hsLen, htail16, hsDisc⟩ from hyp hfindRes
    rcases hfP with ⟨_, hp4, ht16, _, _, _⟩
    ipm have hpad4 consuming [hpad4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full pad4 = ptsTo (ab 0 + 404#64) .full pad4)
    ipm have hsPtr consuming [hsPtr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : ptsToU64 (ab 0 + 400#64 + 8#64) .full sPtr = ptsToU64 (ab 0 + 408#64) .full sPtr)
    ipm have hsLen consuming [hsLen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 16) (c := 416) rfl] : ptsToU64 (ab 0 + 400#64 + 16#64) .full (BitVec.ofNat 64 sBs.length) = ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 sBs.length))
    ipm have htail16 consuming [htail16] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 24) (c := 424) rfl] : ptsTo (ab 0 + 400#64 + 24#64) .full tail16 = ptsTo (ab 0 + 424#64) .full tail16)
    ipm ctx clear [hsDisc]
    dsimp only [ptsToU64]
    ipm have [hu320b, hu344r] consuming [hu320] by u_split_ab (ab 0) 320 24 56 344
    ipm have [hu344, hu360] consuming [hu344r] by u_split_ab (ab 0) 344 16 40 360
    ipm have [hu440a, hu688r] consuming [hu440_968] by u_split_ab (ab 0) 440 248 720 688
    ipm have [hu688, hu704r] consuming [hu688r] by u_split_ab (ab 0) 688 16 704 704
    ipm have [hu704, hu712r] consuming [hu704r] by u_split_ab (ab 0) 704 8 696 712
    ipm have [hu712, hu720r] consuming [hu712r] by u_split_ab (ab 0) 712 8 688 720
    ipm have [hu720a, hu832r] consuming [hu720r] by u_split_ab (ab 0) 720 112 576 832
    ipm have [hu832_32, hu864] consuming [hu832r] by u_split_ab (ab 0) 832 32 544 864
    td_step_ops
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H1 to h704w
    ipm ctx rename H to h712w
    dsimp only [TripleRatchetOwn, RatchetStateOwn]
    ipm have [pure _hb264b, ⟨pure pad, pure hpadP, hrcs, hosc, hrk, hmfj, hpc, hpadP2⟩, hpqr, hlik, hrik] from hyp htr
    rcases hpadP with ⟨_, hpad⟩
    ipm have hpqr consuming [hpqr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl] : RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState = RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState)
    ipm have h704_16 consuming [h704w, h712w] by
      (show (ptsTo (ab 0 + 704#64) .full (leBytes64 sPtr) ∗
          ptsTo (ab 0 + 712#64) .full (leBytes64 (BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.ofNat 64 sBs.length))))) ⊢
          ptsTo (ab 0 + 704#64) .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length)) by
        rw [show BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.ofNat 64 sBs.length)) = BitVec.ofNat 64 sBs.length by bv_omega]
        exact Entails.of_eq (ptsTo_join_step (p := ab 0 + 704#64) (q := ab 0 + 712#64) (by simp [leBytes64]) (by simp [leBytes64])))
    ipm have hkErr consuming [hk] by Entails.trans hK9 sepAnd_fst
    ipm goal apply by (td_blk11_ok E ab retPost tailPost receiverPtr sretPtr
      (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length))
      (by simp [leBytes64])
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa sa hsret48)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu320b]; · ipm frame
    ipm goal split left [hu360]; · ipm frame
    ipm goal split left [hu688]; · ipm frame
    ipm goal split left [h704_16]; · ipm frame
    ipm goal split left [hu832_32]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu56, hu232, hu320b, hu360, hu688_32, hu832_32]
    dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU64, ptsToU32]
    ipm have [pure _hlikB, hlikP] from hyp hlik
    ipm have [pure _hrikB, hrikP] from hyp hrik
    ipm update hr40 consuming [h40w] by u_reclaim4 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) _
    ipm update hr80 consuming [hosc] by reclaim_optSenderChain (ab 0 + 56#64 + 24#64) tr.ratchet.senderChain
    ipm have hr80 consuming [hr80] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl] : ptsToUninit (ab 0 + 56#64 + 24#64) 104 = ptsToUninit (ab 0 + 80#64) 104)
    ipm update hr184 consuming [hrk] by ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])
    ipm have hr184 consuming [hr184] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 128) (c := 184) rfl] : ptsToUninit (ab 0 + 56#64 + 128#64) 32 = ptsToUninit (ab 0 + 184#64) 32)
    ipm update hr216 consuming [hmfj] by u_reclaim8 _ _
    ipm have hr216 consuming [hr216] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 160) (c := 216) rfl] : ptsToUninit (ab 0 + 56#64 + 160#64) 8 = ptsToUninit (ab 0 + 216#64) 8)
    ipm update hr224 consuming [hpc] by u_reclaim4 _ _
    ipm have hr224 consuming [hr224] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 168) (c := 224) rfl] : ptsToUninit (ab 0 + 56#64 + 168#64) 4 = ptsToUninit (ab 0 + 224#64) 4)
    ipm update hr228 consuming [hpadP2] by ptsTo_reclaim_len 4 hpad
    ipm have hr228 consuming [hr228] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 172) (c := 228) rfl] : ptsToUninit (ab 0 + 56#64 + 172#64) 4 = ptsToUninit (ab 0 + 228#64) 4)
    ipm update hr256 consuming [hlikP] by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
    ipm have hr256 consuming [hr256] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl] : ptsToUninit (ab 0 + 56#64 + 200#64) 32 = ptsToUninit (ab 0 + 256#64) 32)
    ipm update hr288 consuming [hrikP] by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
    ipm have hr288 consuming [hr288] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl] : ptsToUninit (ab 0 + 56#64 + 232#64) 32 = ptsToUninit (ab 0 + 288#64) 32)
    ipm update hr400 consuming [htag] by u_reclaim4 (ab 0 + 400#64) _
    ipm update hr404 consuming [hpad4] by ptsTo_reclaim_len 4 hp4
    ipm update hr408 consuming [hsPtr] by u_reclaim8 (ab 0 + 408#64) _
    ipm update hr416 consuming [hsLen] by u_reclaim8 (ab 0 + 416#64) _
    ipm update hr424 consuming [htail16] by ptsTo_reclaim_len 16 ht16
    ipm have hall consuming [hu28_12, hr40] by u_merge_ab (ab 0) 28 12 4 40
    ipm have hall consuming [hall, hu44] by u_merge_ab (ab 0) 28 16 4 44
    ipm have hall consuming [hall, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hall consuming [hall, hu56] by u_merge_ab (ab 0) 28 28 24 56
    ipm have hall consuming [hall, hr80] by u_merge_ab (ab 0) 28 52 104 80
    ipm have hall consuming [hall, hr184] by u_merge_ab (ab 0) 28 156 32 184
    ipm have hall consuming [hall, hr216] by u_merge_ab (ab 0) 28 188 8 216
    ipm have hall consuming [hall, hr224] by u_merge_ab (ab 0) 28 196 4 224
    ipm have hall consuming [hall, hr228] by u_merge_ab (ab 0) 28 200 4 228
    ipm have hall consuming [hall, hu232] by u_merge_ab (ab 0) 28 204 24 232
    ipm have hall consuming [hall, hr256] by u_merge_ab (ab 0) 28 228 32 256
    ipm have hall consuming [hall, hr288] by u_merge_ab (ab 0) 28 260 32 288
    ipm have hall consuming [hall, hu320b] by u_merge_ab (ab 0) 28 292 24 320
    ipm have hall consuming [hall, hu344] by u_merge_ab (ab 0) 28 316 16 344
    ipm have hall consuming [hall, hu360] by u_merge_ab (ab 0) 28 332 40 360
    ipm have hall consuming [hall, hr400] by u_merge_ab (ab 0) 28 372 4 400
    ipm have hall consuming [hall, hr404] by u_merge_ab (ab 0) 28 376 4 404
    ipm have hall consuming [hall, hr408] by u_merge_ab (ab 0) 28 380 8 408
    ipm have hall consuming [hall, hr416] by u_merge_ab (ab 0) 28 388 8 416
    ipm have hall consuming [hall, hr424] by u_merge_ab (ab 0) 28 396 16 424
    ipm have hall consuming [hall, hu440a] by u_merge_ab (ab 0) 28 412 248 440
    ipm have hall consuming [hall, hu688_32] by u_merge_ab (ab 0) 28 660 32 688
    ipm have hall consuming [hall, hu720a] by u_merge_ab (ab 0) 28 692 112 720
    ipm have hall consuming [hall, hu832_32] by u_merge_ab (ab 0) 28 804 32 832
    ipm have hall consuming [hall, hu864] by u_merge_ab (ab 0) 28 836 544 864
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp hkErr
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl hfind, Nat.sub_le _ _, Nat.sub_le _ _⟩
    ipm frame
  | some optCk =>
    cases optCk with
    | none =>
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
      ipm have ⟨pure tail36, pure ht36P, htag, htail36⟩ from hyp hfindRes
      rcases ht36P with ⟨_, ht36⟩
      ipm have htail36 consuming [htail36] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full tail36 = ptsTo (ab 0 + 404#64) .full tail36)
      td_step_ops
      ipm goal apply by (td_blk22_none_ok E ab retPost tailPost hab receiverPtr smPtr msgType32 sretPtr statePtr
        senderPtr dqSm tr sm tail36 pa sa ht36 hsret48 hpa hsa)
      ipm goal split left [hsret]; · ipm frame
      ipm goal split left [hu28_12]; · ipm frame
      ipm goal split left [h40w]; · dsimp only [ptsToU32]; ipm frame
      ipm goal split left [hu44]; · ipm frame
      ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [htr]; · ipm frame
      ipm goal split left [hu320]; · ipm frame
      ipm goal split left [htag]; · dsimp only [ptsToU32]; ipm frame
      ipm goal split left [htail36]; · ipm frame
      ipm goal split left [hu440_968]; · ipm frame
      ipm goal split left [hsmPk]; · ipm frame
      ipm goal split left [hheap]; · ipm frame
      ipm goal split
      · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure h22
        ipm intro [hpoll, hsmPk, hheap, hall]
        ipm have hkErr consuming [hk] by Entails.trans hK9 sepAnd_fst
        ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa'
        ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa'
        ipm goal apply hyp hkErr
        ipm goal split left []; · ipm goal pure; exact ⟨Or.inr ⟨hfind, h22.1⟩, h22.2.1, h22.2.2⟩
        dsimp only [ptsToU32]; ipm frame
      · ipm intro pure oldSc; ipm intro pure rk1; ipm intro pure recvCk; ipm intro pure pa1; ipm intro pure sa1
        ipm intro pure hcc
        ipm intro [hsret, hu28, hrecv, hcnt, hu44, hsender, hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hccRes, hb472, hu976, hsmPk, hheap]
        ipm have hk45 consuming [hk] by Entails.trans hK9 sepAnd3_thd
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ oldSc
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ rk1
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ recvCk
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ pa1
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ sa1
        ipm goal apply hyp hk45
        ipm goal split left []; · ipm goal pure; exact ⟨hfind, hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2⟩
        dsimp only [ptsToU32]; ipm frame
    | some ck =>
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
      ipm have [pure _hfB, htag, hck] from hyp hfindRes
      ipm have hck consuming [hck] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ChainKeyAt (ab 0 + 400#64 + 4#64) .full ck = ChainKeyAt (ab 0 + 404#64) .full ck)
      td_step_ops
      ipm have hk24 consuming [hk] by Entails.trans hK9 sepAnd3_mid
      ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ ck
      ipm goal apply by (td_blk22_some_ok (ctx := ctx) (m := m) (pops := pops) ab retPost tailPost receiverPtr smPtr msgType32 sretPtr statePtr
        senderPtr sm.counter tr ck)
      ipm goal split left [hu28_12]; · ipm frame
      ipm goal split left [h40w]; · dsimp only [ptsToU32]; ipm frame
      ipm goal split left [hu44]; · ipm frame
      ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [htr]; · ipm frame
      ipm goal split left [hu320]; · ipm frame
      ipm goal split left [htag]; · dsimp only [ptsToU32]; ipm frame
      ipm goal split left [hck]; · ipm frame
      ipm goal split left [hu440_968]; · ipm frame
      ipm intro [hu28_4, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, _]
      ipm goal apply hyp hk24
      ipm goal split left []; · ipm goal pure; exact hfind
      dsimp only [ptsToU32]; ipm frame

private theorem td_blk8_to_24_45_ok
    (hab : TdHab ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (sm : SignalMessage) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0 + 28#64) 20 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 56#64) 1352 ∗
      SessionStructureOwn m.Block statePtr .full sd ∗ TdSmHead, m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜((pops.trExtract sd selfS).toOption = none ∨
            ∃ tr, pops.trExtract sd selfS = .ok tr ∧
              ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
               ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
                (tr.ratchet.senderChain = none ∨
                 ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
                   (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none)))) ∧
            pa - 2 * pops.callPhys ≤ pa' ∧ sa - 2 * pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa' sa' ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk24Core tr ck,
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa1 sa1) -∗
          TdBlk24WP smPtr msgType32 sretPtr statePtr ck) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (rk1 : List (BitVec 8))
           (recvCk : ChainKey) (pa2 sa2 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
            tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa2 sa2) -∗
          TdBlk45WP smPtr msgType32 sretPtr statePtr))) ⊢
    tdWP 8 (.int .w64 selfW :: TdB1Args sretPtr statePtr smPtr msgType32 sessType32 receiverPtr) := by
  ipm enter as [hsret, hu28, hsender, hu56, hstate, hsmPk, hsmCnt, hheap, hk]
  ipm have [hu56_344, hu400r] consuming [hu56] by u_split_ab (ab 0) 56 344 1008 400
  ipm have [hu400_264, hu664r] consuming [hu400r] by u_split_ab (ab 0) 400 264 744 664
  ipm have [hu664, hu1280r] consuming [hu664r] by u_split_ab (ab 0) 664 616 128 1280
  ipm have [hu1280, hu1296r] consuming [hu1280r] by u_split_ab (ab 0) 1280 16 112 1296
  ipm have [hu1296, hu1312r] consuming [hu1296r] by u_split_ab (ab 0) 1296 16 96 1312
  ipm have [hu1312, hu1328] consuming [hu1312r] by u_split_ab (ab 0) 1312 16 80 1328
  v5_ipm_do prog_enter
  td_step_ops
  td_sret 4, 3, 2, (E.pext.tr_from_session_ok (ab 0 + 400#64) statePtr sd selfS pa sa hrc_ex), trFromSessionStateSpec, [hu400_264, hstate, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 264) (by omega), by omega, by omega⟩
    · ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1s, htrRes, hstate, hheap⟩
  rcases hpa1s with ⟨hpa1, hsa1⟩
  cases htr : pops.trExtract sd selfS with
  | error err =>
    dsimp only [TripleRatchetResultOwn]
    ipm have ⟨pure tail208, pure ht208P, htag, herr, htail208⟩ from hyp htrRes
    rcases ht208P with ⟨_, ht208⟩
    ipm have herr consuming [herr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : SignalProtocolErrorOwn m.Block (ab 0 + 400#64 + 8#64) .full err = SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full err)
    ipm have htail208 consuming [htail208] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 56) (c := 456) rfl] : ptsTo (ab 0 + 400#64 + 56#64) .full tail208 = ptsTo (ab 0 + 456#64) .full tail208)
    ipm have ⟨pure bs48, pure hbs48, hbs48p, hwandErr⟩ consuming [herr] by
      HandshakeTryDecrypt0.reloc_speOwn m.Block .full err (ab 0 + 408#64) sretPtr hsret48
    have he0 : (bs48.take 16).length = 16 := by simp [hbs48]
    have he1 : ((bs48.drop 16).take 16).length = 16 := by simp [hbs48]
    have he2 : (bs48.drop 32).length = 16 := by simp [hbs48]
    ipm have [he0p, he1p, he2p] consuming [hbs48p] by
      Entails.of_eq (ptsTo_split3 (p := ab 0 + 408#64) (bs := bs48) 16 16 (by omega) (by omega))
    ipm have he1p consuming [he1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl] : ptsTo (ab 0 + 408#64 + 16#64) .full ((bs48.drop 16).take 16) = ptsTo (ab 0 + 424#64) .full ((bs48.drop 16).take 16))
    ipm have he2p consuming [he2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl] : ptsTo (ab 0 + 408#64 + 32#64) .full (bs48.drop 32) = ptsTo (ab 0 + 440#64) .full (bs48.drop 32))
    dsimp only [ptsToU64]
    td_step_ops
    ipm ctx rename H11 to h1280w
    ipm ctx rename H1 to h1296w
    ipm ctx rename H to h1312w
    ipm have h1280_48 consuming [h1280w, h1296w, h1312w] by
      (show (ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (bs48.take 16))) ∗
          ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((bs48.drop 16).take 16))) ∗
          ptsTo (ab 0 + 1312#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (bs48.drop 32)))) ⊢
          ptsTo (ab 0 + 1280#64) .full bs48 by
        simp only [Val.encodeLE_decodeLE .w128 he0, Val.encodeLE_decodeLE .w128 he1, Val.encodeLE_decodeLE .w128 he2]
        refine Entails.of_eq ?_
        rw [← sepConj_assoc, ← ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl,
            ← ab_add (ab 0) (a := 1280) (b := 32) (c := 1312) rfl]
        exact ptsTo_join3 16 16 (by omega) (by omega))
    ipm have hkErr consuming [hk] by sepAnd_fst
    ipm goal apply by (td_blk20_ok (ctx := ctx) m pops ab retPost tailPost sretPtr bs48 hbs48)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [h1280_48]; · ipm frame
    ipm intro [hsretBs, hu1280_48]
    ipm have hsretErr consuming [hwandErr, hsretBs] by sepImp_mp _ _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) _
    ipm update hr400 consuming [htag] by u_reclaim8 (ab 0 + 400#64) _
    ipm update hr408 consuming [he0p] by ptsTo_reclaim_len 16 he0
    ipm update hr424 consuming [he1p] by ptsTo_reclaim_len 16 he1
    ipm update hr440 consuming [he2p] by ptsTo_reclaim_len 16 he2
    ipm update hr456 consuming [htail208] by ptsTo_reclaim_len 208 ht208
    ipm have hall consuming [hu28, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hall consuming [hall, hu56_344] by u_merge_ab (ab 0) 28 28 344 56
    ipm have hall consuming [hall, hr400] by u_merge_ab (ab 0) 28 372 8 400
    ipm have hall consuming [hall, hr408] by u_merge_ab (ab 0) 28 380 16 408
    ipm have hall consuming [hall, hr424] by u_merge_ab (ab 0) 28 396 16 424
    ipm have hall consuming [hall, hr440] by u_merge_ab (ab 0) 28 412 16 440
    ipm have hall consuming [hall, hr456] by u_merge_ab (ab 0) 28 428 208 456
    ipm have hall consuming [hall, hu664] by u_merge_ab (ab 0) 28 636 616 664
    ipm have hall consuming [hall, hu1280_48] by u_merge_ab (ab 0) 28 1252 48 1280
    ipm have hall consuming [hall, hu1328] by u_merge_ab (ab 0) 28 1300 80 1328
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa1
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa1
    ipm goal apply hyp hkErr
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl rfl, by omega, by omega⟩
    ipm goal split left [hsretErr]
    · dsimp only [PollReadyVecResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorAnyOwn]
      ipm have ⟨pure rv, pure _h2, hrv⟩ from hyp hsretErr
      ipm goal exists rv; ipm goal exact hrv
    · ipm frame
  | ok tr =>
    dsimp only [TripleRatchetResultOwn]
    ipm have ⟨pure w0, pure tr256, pure htrP, hw0, htr256p, hwandTr⟩ consuming [htrRes] by
      reloc_tripleRatchet_word0 m.Block tr (ab 0 + 400#64) (ab 0 + 56#64)
        (ab0_off_bound hab (off := 56) (len := 264) (by omega))
    rcases htrP with ⟨hw0_ne, htr256⟩
    have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
    have hc1l : ((tr256.drop 16).take 16).length = 16 := by simp [htr256]
    have hc2l : ((tr256.drop 32).take 16).length = 16 := by simp [htr256]
    ipm have htr256p consuming [htr256p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : ptsTo (ab 0 + 400#64 + 8#64) .full tr256 = ptsTo (ab 0 + 408#64) .full tr256)
    ipm have [hc0p, hc1p, hc2p, h456] consuming [htr256p] by
      Entails.of_eq (ptsTo_split4 (p := ab 0 + 408#64) (bs := tr256) 16 16 16 (by omega) (by omega))
    ipm have hc1p consuming [hc1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl] : ptsTo (ab 0 + 408#64 + 16#64) .full ((tr256.drop 16).take 16) = ptsTo (ab 0 + 424#64) .full ((tr256.drop 16).take 16))
    ipm have hc2p consuming [hc2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl] : ptsTo (ab 0 + 408#64 + 32#64) .full ((tr256.drop 32).take 16) = ptsTo (ab 0 + 440#64) .full ((tr256.drop 32).take 16))
    ipm have h456 consuming [h456] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 48) (c := 456) rfl] : ptsTo (ab 0 + 408#64 + 48#64) .full (tr256.drop 48) = ptsTo (ab 0 + 456#64) .full (tr256.drop 48))
    dsimp only [ptsToU64]
    td_step_ops
    rw [show (w0 + 1#64 == 0#64) = false by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm ctx rename H11 to h1280w
    ipm ctx rename H1 to h1296w
    ipm ctx rename H to h1312w
    ipm have h1280w consuming [h1280w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hc0l] : ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tr256.take 16))) = ptsTo (ab 0 + 1280#64) .full (tr256.take 16))
    ipm have h1296w consuming [h1296w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hc1l] : ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tr256.drop 16).take 16))) = ptsTo (ab 0 + 1296#64) .full ((tr256.drop 16).take 16))
    ipm have h1312w consuming [h1312w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hc2l] : ptsTo (ab 0 + 1312#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tr256.drop 32).take 16))) = ptsTo (ab 0 + 1312#64) .full ((tr256.drop 32).take 16))
    ipm have hb400 consuming [hw0, hc0p, hc1p, hc2p] by
      (show (ptsTo (ab 0 + 400#64) .full (leBytes64 w0) ∗
          ptsTo (ab 0 + 408#64) .full (tr256.take 16) ∗
          ptsTo (ab 0 + 424#64) .full ((tr256.drop 16).take 16) ∗
          ptsTo (ab 0 + 440#64) .full ((tr256.drop 32).take 16)) ⊢ |==> ptsToUninit (ab 0 + 400#64) 56 by
        ipm enter as [hw0, hc0p, hc1p, hc2p]
        ipm update hr400 consuming [hw0] by u_reclaim8 (ab 0 + 400#64) w0
        ipm update hr408 consuming [hc0p] by ptsTo_reclaim_len 16 hc0l
        ipm update hr424 consuming [hc1p] by ptsTo_reclaim_len 16 hc1l
        ipm update hr440 consuming [hc2p] by ptsTo_reclaim_len 16 hc2l
        ipm have hu consuming [hr400, hr408] by u_merge_ab (ab 0) 400 8 16 408
        ipm have hu consuming [hu, hr424] by u_merge_ab (ab 0) 400 24 16 424
        ipm have hu consuming [hu, hr440] by u_merge_ab (ab 0) 400 40 16 440
        ipm update intro; ipm goal exact hu)
    ipm have hwandTr consuming [hwandTr] by
      Entails.of_eq (by
        rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl]; rfl :
        ((ptsTo (ab 0 + 56#64) .full (leBytes64 w0) ∗ ptsTo (ab 0 + 56#64 + 8#64) .full tr256) -∗
          TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr) =
        ((ptsToU64 (ab 0 + 56#64) .full w0 ∗ ptsTo (ab 0 + 64#64) .full tr256) -∗
          TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr))
    ipm goal apply by (td_blk9_ok E ab retPost tailPost hab w0 smPtr sessType32 receiverPtr msgType32 sretPtr
      statePtr senderPtr dqSm tr tr256 sm pa1 sa1 htr256 hsret48 (by omega) (by omega))
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu28]; · ipm frame
    ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu56_344]; · ipm frame
    ipm goal split left [hb400]; · ipm frame
    ipm goal split left [h456]; · ipm frame
    ipm goal split left [hu664]; · ipm frame
    ipm goal split left [h1280w]; · ipm frame
    ipm goal split left [h1296w]; · ipm frame
    ipm goal split left [h1312w]; · ipm frame
    ipm goal split left [hu1328]; · ipm frame
    ipm goal split left [hwandTr]; · ipm frame
    ipm goal split left [hsmPk]; · ipm frame
    ipm goal split left [hsmCnt]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split
    · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure herr9
      ipm intro [hpoll, hsmPk, hsmCnt, hheap, hall]
      ipm have hkErr consuming [hk] by sepAnd_fst
      ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa'
      ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hkErr
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inr ⟨tr, rfl, herr9.1⟩, by omega, by omega⟩
      ipm frame
    · ipm goal split
      · ipm intro pure ck; ipm intro pure hfind
        ipm intro [hsret, hu28, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hsmPk, hsmCnt, hheap]
        ipm have hk24 consuming [hk] by sepAnd3_mid
        ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ tr
        ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ ck
        ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ pa1
        ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ sa1
        ipm goal apply hyp hk24
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfind, hpa1, hsa1⟩
        ipm frame
      · ipm intro pure oldSc; ipm intro pure rk1; ipm intro pure recvCk; ipm intro pure pa2; ipm intro pure sa2
        ipm intro pure h45
        ipm intro [hsret, hu28, hrecv, hcnt, hu44, hsender, hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hccRes, hb472, hu976, hsmPk, hsmCnt, hheap]
        ipm have hk45 consuming [hk] by sepAnd3_thd
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ tr
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ oldSc
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ rk1
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ recvCk
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ pa2
        ipm have hk45 consuming [hk45] by AtomSep.sepForall_elim _ sa2
        ipm goal apply hyp hk45
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, h45.1, h45.2.1, h45.2.2.1, by omega, by omega⟩
        ipm frame

end TdBlocks

/-! ## 7. Stage 2b Helpers & Proofs (DH Ratchet Step: B45–B47, B52–B54, B63–B65, B69–B78) -/

private theorem ptsTo_split_16_16_ab0 (b : BitVec 64) {a c : Nat} (bs : List (BitVec 8))
    (h32 : bs.length = 32) (hac : a + 16 = c) :
    ptsTo (b + BitVec.ofNat 64 a) .full bs =
      (ptsTo (b + BitVec.ofNat 64 a) .full (bs.take 16) ∗ ptsTo (b + BitVec.ofNat 64 c) .full (bs.drop 16)) := by
  rw [ptsTo_split_16_16 h32, ab_add b (a := a) (b := 16) (c := c) (congrArg (BitVec.ofNat 64) hac)]

private theorem ptsTo_split_6x16 (p : BitVec 64) (bs : List (BitVec 8)) (h96 : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full (bs.drop 80)) := by
  rw [ptsTo_split4 16 16 16 (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 48) (n := 16) (by simp [h96]) (by simp [h96]),
      ptsTo_split2 (bs := (bs.drop 48).drop 16) (n := 16) (by simp [h96]) (by simp [h96])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 0x68#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (0x68#64 : BitVec 64).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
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

private theorem insertBits_0_6_clamp (b : BitVec 8) :
    (ProofLib.V4.bvInsertBits 0 6 0x40#32 (BitVec.zeroExtend 32 b)).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ProofLib.V4.bvInsertBits]

private theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    ((ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30)) ∗
      ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  rw [ptsTo_join_step (by simp) (by simp [h32]),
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

private theorem prevCtr_select_eq (idx : BitVec 32) :
    idx - (if idx == 0#32 then 0#32 else 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32 <;> simp [hz]

private theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

private theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    AtomSep.Pure.writeSlice (headBs ++ tailBs) 0
      (AtomSep.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

private theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    ptsTo p .full rk ⊢
      ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) :=
  Entails.of_eq (by
    rw [le32_word32 (by simp [hrk]), le64_word64 (by simp [hrk]),
        le32_word32 (by simp [hrk])]
    exact ptsTo_split4 4 8 16 (by omega) (by omega))

private theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    (ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0))) ⊢
    ptsTo p .full rk :=
  Entails.of_eq (by
    rw [le32_word32 (by simp [hrk]), le64_word64 (by simp [hrk]),
        le32_word32 (by simp [hrk])]
    exact (ptsTo_split4 4 8 16 (by omega) (by omega)).symm)

private theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsTo (p + 32#64) .full (leBytes32 ck.index)) ⊢
      ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) :=
  Entails.of_eq (by
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    rw [le32_word32 (by simp [hk32]), ptsTo_split3 16 4 (by omega) (by omega),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])

private theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    (ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ChainKeyAt, ptsToU32]
  refine pure_sepConj_intro_left hb (Entails.of_eq (by
    rw [le32_word32 (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
        show (p + 20#64) + 12#64 = p + 32#64 by bv_omega,
        ← sepConj_assoc, ← sepConj_assoc, ptsTo_join3 16 4 (by omega) (by omega)]))

private theorem unfold_cc_ok_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (rk : List (BitVec 8)) (ck : ChainKey) :
    CreateChainResultOwn block (ab 0 + 400#64) .full (.ok (rk, ck)) ⊢
      ⌜rk.length = 32⌝ ∗
      ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (ab 0 + 416#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (ab 0 + 432#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) ∗
      ptsTo (ab 0 + 436#64) .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (ab 0 + 452#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (ab 0 + 456#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) := by
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  ipm enter as [pure hccP, hcct, hrkP, pure _hckB, hckK, hckI]
  rcases hccP with ⟨_, hrk⟩
  ipm have hrkP consuming [hrkP] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full rk = ptsTo (ab 0 + 404#64) .full rk)
  ipm have hckK consuming [hckK] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 36) (c := 436) rfl] : ptsTo (ab 0 + 400#64 + 36#64) .full (keyToBytes32 ck.key) = ptsTo (ab 0 + 436#64) .full (keyToBytes32 ck.key))
  ipm have hckI consuming [hckI] by Entails.of_eq (by rw [show ab 0 + 400#64 + 36#64 + 32#64 = ab 0 + 436#64 + 32#64 by bv_omega] : ptsTo (ab 0 + 400#64 + 36#64 + 32#64) .full (leBytes32 ck.index) = ptsTo (ab 0 + 436#64 + 32#64) .full (leBytes32 ck.index))
  ipm have [hr0, hr1, hr2, hr3] consuming [hrkP] by split_rk32_at (ab 0 + 404#64) rk hrk
  ipm have [hc0, hc1, hc2] consuming [hckK, hckI] by split_ck36_at (ab 0 + 436#64) ck
  ipm have hr1 consuming [hr1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 4) (c := 408) rfl] : ptsTo (ab 0 + 404#64 + 4#64) .full _ = ptsTo (ab 0 + 408#64) .full _)
  ipm have hr2 consuming [hr2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 12) (c := 416) rfl] : ptsTo (ab 0 + 404#64 + 12#64) .full _ = ptsTo (ab 0 + 416#64) .full _)
  ipm have hr3 consuming [hr3] by Entails.of_eq (by rw [ab_add (ab 0) (a := 404) (b := 28) (c := 432) rfl] : ptsTo (ab 0 + 404#64 + 28#64) .full _ = ptsTo (ab 0 + 432#64) .full _)
  ipm have hc1 consuming [hc1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 436) (b := 16) (c := 452) rfl] : ptsTo (ab 0 + 436#64 + 16#64) .full _ = ptsTo (ab 0 + 452#64) .full _)
  ipm have hc2 consuming [hc2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 436) (b := 20) (c := 456) rfl] : ptsTo (ab 0 + 436#64 + 20#64) .full _ = ptsTo (ab 0 + 456#64) .full _)
  ipm goal split left []; · ipm goal pure; exact hrk
  ipm frame

private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; ipm enter as h; ipm goal exists bs; ipm goal exists emp
  ipm goal split left []; · ipm goal pure; exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  ipm frame

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  ipm enter as hp; ipm have ⟨pure bs, pure B, pure hP, hsrc, hB⟩ consuming [hp] by h src
  ipm goal exists bs; ipm goal exists B
  ipm goal split left []; · ipm goal pure; exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  ipm frame

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; ipm enter as [pure _h, hp]
  ipm have ⟨pure bs, pure B, pure hP, hsrc, hB⟩ consuming [hp] by h src
  ipm goal exists bs; ipm goal exists B
  ipm goal split left []; · ipm goal pure; exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  ipm frame

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; ipm enter as ⟨pure x, hx⟩
  ipm have ⟨pure bs, pure B, pure hP, hsrc, hB⟩ consuming [hx] by h x src
  ipm goal exists bs; ipm goal exists B
  ipm goal split left []; · ipm goal pure; exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  ipm frame

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only; ipm enter as [hp1, hp2]
  ipm have ⟨pure bs1, pure B1, pure hP1, hs1, hB1⟩ consuming [hp1] by h1 src
  ipm have ⟨pure bs2, pure B2, pure hP2, hs2, hB2⟩ consuming [hp2] by h2 (src + BitVec.ofNat 64 n1)
  rcases hP1 with ⟨hl1, hr1⟩; rcases hP2 with ⟨hl2, hr2⟩
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    intro p; have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  ipm have hs12 consuming [hs1, hs2] by Entails.of_eq (hsum_eq src)
  ipm goal exists (bs1 ++ bs2); ipm goal exists (B1 ∗ B2)
  ipm goal split left []
  · ipm goal pure; refine ⟨by simp [hl1, hl2], fun dst hd => ?_⟩
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    ipm enter as [[hd1, hd2], hb1, hb2]
    ipm have h1out consuming [hd1, hb1] by hr1 dst (by omega)
    ipm have h2out consuming [hd2, hb2] by hr2 _ hdst2
    ipm frame
  · ipm frame

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp) (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vec_hdr (w0 w1 w2 : BitVec 64) (H : SepProp) (P : Prop) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ P⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  intro src; dsimp only; ipm enter as [pure hP, h0, h1, h2, hh]
  rcases hP with ⟨_, hP⟩
  ipm have ⟨pure raw, pure B, pure hR, hsrc, hB⟩ consuming [h0, h1, h2] by ireloc_hdr24 w0 w1 w2 src
  ipm goal exists raw; ipm goal exists (B ∗ H)
  ipm goal split left []
  · ipm goal pure; refine ⟨hR.1, fun dst hd => ?_⟩
    ipm enter as [hdst, hb, hh]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    ipm have [h0, h1, h2] consuming [hdst, hb] by hR2
    ipm goal split left []; · ipm goal pure; exact ⟨hd, hP⟩
    ipm frame
  · ipm frame

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]
  exact ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec_hdr (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length) _ _

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]
  exact ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec_hdr (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length) _ _

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; ipm enter as [pure hP, hw, ht]
    rcases hP with ⟨_, hlen⟩
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    ipm have ⟨pure raw, pure B, pure hR, hsrc, hB⟩ consuming [hw, ht] by h
    ipm goal exists raw; ipm goal exists B
    ipm goal split left []; · ipm goal pure; exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hlen⟩ (hR.2 dst hd)⟩
    ipm frame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; ipm enter as [pure hP, hv, hi, hp]
    rcases hP with ⟨_, hpad⟩
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index)) (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    ipm have hin consuming [hv, hi, hp] by Entails.of_eq (heq src)
    ipm have ⟨pure raw, pure B, pure hR, hsrc, hB⟩ consuming [hin] by h32
    ipm goal exists raw; ipm goal exists B
    ipm goal split left []; · ipm goal pure; exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hpad⟩ (Entails.trans (hR.2 dst hd) (Entails.of_eq (heq dst).symm))⟩
    ipm frame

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
    ipm enter; ipm goal exists []; ipm goal exists emp
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    rw [ptsTo_nil]; ipm frame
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

private theorem protoChainOwn_word0_and_tail96 (block : BitVec 64 → Nat → SepProp)
    (ch : ProtoChainData) (src dst : BitVec 64) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ProtoChainOwn block src .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (tail96 : List (BitVec 8)),
        ⌜tail96.length = 96 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail96 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail96) -∗ ProtoChainOwn block dst .full ch) := by
  dsimp only [ProtoChainOwn]
  ipm enter as [pure _h, hsrk, hpriv, hmks, hck]
  dsimp only [RustVecU8Own]
  ipm have ⟨pure cap, pure bufPtr, pure hP, hcap, hbuf, hlen, hback⟩ from hyp hsrk
  rcases hP with ⟨_, hle, hcap63, hbnz, hbbnd⟩
  have hw_ne : BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by bv_omega
  let hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hr96 := reloc_pair hr16
    (reloc_pair (reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
      (reloc_pair (reloc_vecMk block .full ch.messageKeys) (reloc_optChainKey block .full ch.chainKey)))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr96
  have heq80 : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (RustVecU8Own block ((p + 8#64) + 16#64) .full ch.senderRatchetKeyPrivate ∗
          (VecProtoMessageKeyOwn block (((p + 8#64) + 16#64) + 24#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn block ((((p + 8#64) + 16#64) + 24#64) + 24#64) .full ch.chainKey))) =
      (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) := by
    intro p; dsimp only [ptsToU64, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bufPtr).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq80 src, heq80 dst] at hr96
  dsimp only [RustVecU8Own] at hr96
  ipm have ⟨pure tail96, pure ht96, ht96p, hwand96⟩ consuming [hbuf, hlen, hpriv, hmks, hck] by hr96
  ipm goal exists (BitVec.ofNat 64 cap); ipm goal exists tail96
  ipm goal split left []; · ipm goal pure; exact ⟨ht96, hw_ne⟩
  ipm goal split left [hcap]; · ipm goal exact hcap
  ipm goal split left [ht96p]; · ipm goal exact ht96p
  ipm intro [hd0, hd96]
  ipm have [hdBuf, hdLen, hdPriv, hdMks, hdCk] consuming [hwand96, hd96] by sepImp_mp _ _
  ipm goal split left []; · ipm goal pure; exact hdst
  ipm goal split right [hdPriv, hdMks, hdCk]
  · ipm goal exists cap; ipm goal exists bufPtr
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, hle, hcap63, hbnz, hbbnd⟩
    ipm frame
  · ipm frame

private theorem pack_protoChain_newRc (block : BitVec 64 → Nat → SepProp) (elemPtr newBuf : BitVec 64)
    (pk : PublicKey) (recvCk : ChainKey) (helem : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hser33 : pk.serialize.length = 33) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) :
    (ptsTo elemPtr .full (leBytes64 33#64) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 33#64) ∗ ptsTo newBuf .full pk.serialize ∗ block newBuf 33 ∗
      ptsTo (elemPtr + 24#64) .full (leBytes64 0#64) ∗ ptsTo (elemPtr + 32#64) .full (leBytes128 0x1#128) ∗
      ptsTo (elemPtr + 48#64) .full (leBytes128 0x80000000000000000#128) ∗
      ptsTo (elemPtr + 64#64) .full (leBytes64 0#64) ∗
      OptProtoChainKeyOwn block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
    ProtoChainOwn block elemPtr .full (ProtoChainData.ofReceiverChain ⟨pk, some recvCk, []⟩) := by
  ipm enter as [he0, he8, he16, hnbBs, hnbBlk, he24, he32, he48, he64, hckAtElem]
  ipm have [he32a, he40a] consuming [he32] by
    Entails.of_eq (by
      rw [show leBytes128 0x1#128 = leBytes64 1#64 ++ leBytes64 0#64 by decide,
          ptsTo_append (addr := elemPtr + 32#64) (by simp [leBytes64]),
          show (leBytes64 1#64).length = 8 by simp,
          show (elemPtr + 32#64) + 8#64 = elemPtr + 40#64 by bv_omega] :
      ptsTo (elemPtr + 32#64) .full (leBytes128 0x1#128) =
        (ptsTo (elemPtr + 32#64) .full (leBytes64 1#64) ∗ ptsTo (elemPtr + 40#64) .full (leBytes64 0#64)))
  ipm have [he48a, he56a] consuming [he48] by
    Entails.of_eq (by
      rw [show leBytes128 0x80000000000000000#128 = leBytes64 0#64 ++ leBytes64 8#64 by decide,
          ptsTo_append (addr := elemPtr + 48#64) (by simp [leBytes64]),
          show (leBytes64 0#64).length = 8 by simp,
          show (elemPtr + 48#64) + 8#64 = elemPtr + 56#64 by bv_omega] :
      ptsTo (elemPtr + 48#64) .full (leBytes128 0x80000000000000000#128) =
        (ptsTo (elemPtr + 48#64) .full (leBytes64 0#64) ∗ ptsTo (elemPtr + 56#64) .full (leBytes64 8#64)))
  dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
  ipm goal split left []; · ipm goal pure; exact helem
  ipm goal split left [he0, he8, he16, hnbBs, hnbBlk]
  · dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists 33; ipm goal exists newBuf
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
    rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]; ipm frame
  · ipm goal split left [he24, he32a, he40a]
    · dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists 0; ipm goal exists 1#64
      ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
      simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame
    · ipm goal split left [he48a, he56a, he64]
      · dsimp only [VecProtoMessageKeyOwn, ptsToU64]; ipm goal exists 0; ipm goal exists 8#64
        ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
        simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame
      · dsimp only [Option.map]; ipm goal exact hckAtElem

private theorem pack_vecProtoChain_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hle : chs.length ≤ rcCap) (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hcne : rcCap ≠ 0) :
    (ptsTo (ab 0 + 56#64) .full (leBytes64 (BitVec.ofNat 64 rcCap)) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes64 rcBuf) ∗
      ptsTo (ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 chs.length)) ∗
      ProtoChainSliceOwn block rcBuf .full chs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
      block rcBuf (104 * rcCap)) ⊢
    VecProtoChainOwn block (ab 0 + 56#64) .full chs := by
  ipm enter as [hcap, hbuf, hlen, hsl, hun, hblk]
  dsimp only [VecProtoChainOwn, ptsToU64]; ipm goal exists rcCap; ipm goal exists rcBuf
  ipm goal split left []; · ipm goal pure; exact ⟨ab0_off_bound hab (off := 56) (len := 24) (by omega), hle, hc63, h104, hbnz, hbal, hbbnd⟩
  simp only [hcne, ↓reduceIte, ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl,
    ab_add (ab 0) (a := 56) (b := 16) (c := 72) rfl]; ipm frame

section TdBlocks2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
  (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
include E

set_option hygiene false in
local macro "tdWP " bid:term:max args:term:max : term =>
  `(tdWpBlock pl ctx m pops ab retPost tailPost $bid $args)

set_option hygiene false in
local macro:60 "TdBlk24Core" tr:term:max ck:term:max "," rest:term:60 : term =>
  `(TripleRatchetOwn m.Block (ab 0 + 56#64) .full $tr ∗
    (|==> ptsToUninit (ab 0 + 320#64) 368) ∗
    ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ($ck).key).drop 20 ++ leBytes32 ($ck).index) ∗
    ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ($ck).key).take 16) ∗
    ptsToUninit (ab 0 + 720#64) 36 ∗
    (|==> ptsToUninit (ab 0 + 756#64) 220) ∗
    ptsToUninit (ab 0 + 976#64) 24 ∗
    (|==> ptsToUninit (ab 0 + 1000#64) 24) ∗
    TdSlot24 (ab 0 + 1024#64) ∗
    (|==> ptsToUninit (ab 0 + 1048#64) 360) ∗ $rest)

set_option hygiene false in
local macro "TdBlk24WP" sm:term:max mt:term:max sret:term:max state:term:max ck:term:max : term =>
  `(tdWP 24 [.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $state, .int .w64 $sm,
      .int .w64 (ab 0 + 1280#64), .int .w64 $mt,
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ($ck).key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)])

set_option hygiene false in
local macro "TdBlk45WP" sm:term:max mt:term:max sret:term:max state:term:max : term =>
  `(tdWP 45 [.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $state, .int .w64 $sm,
      .int .w64 (ab 0 + 1280#64), .int .w64 $mt, .int .w64 (ab 0 + 1408#64),
      .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)])

set_option hygiene false in
local macro:60 "TdBlk45Core" tr:term:max oldSc:term:max rk1:term:max recvCk:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 56#64) .full (($tr).ratchet.receiverChains.map .ofReceiverChain) ∗
    OptSenderChainAt (ab 0 + 80#64) .full (some $oldSc) ∗
    ptsTo (ab 0 + 184#64) .full (List.replicate 32 0#8) ∗
    ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 ($tr).ratchet.maxForwardJumps) ∗
    ptsToU32 (ab 0 + 224#64) .full ($tr).ratchet.previousCounter ∗
    ptsToUninit (ab 0 + 228#64) 4 ∗
    RustVecU8Own m.Block (ab 0 + 232#64) .full ($tr).pqrState ∗
    IdentityKeyAt (ab 0 + 256#64) .full ($tr).localIdentityKey ∗
    IdentityKeyAt (ab 0 + 288#64) .full ($tr).remoteIdentityKey ∗
    ptsToUninit (ab 0 + 320#64) 80 ∗
    CreateChainResultOwn m.Block (ab 0 + 400#64) .full (.ok ($rk1, $recvCk)) ∗
    (|==> ptsToUninit (ab 0 + 472#64) 504) ∗
    ptsToUninit (ab 0 + 976#64) 432 ∗ $rest)

set_option hygiene false in
local macro:60 "TdHdr0," rest:term:60 : term =>
  `(ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
    ptsToU32 (ab 0 + 40#64) .full sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
    ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ $rest)

set_option hygiene false in
local macro:60 "TdErrSret" sret:term:max w0:term:max t40:term:max "," rest:term:60 : term =>
  `(ptsToUninit $sret 48 ∗
    ((ptsToU64 $sret .full $w0 ∗ ptsTo ($sret + 8#64) .full $t40) -∗
      SignalProtocolErrorAnyOwn m.Block $sret .full) ∗ $rest)

set_option hygiene false in
local macro:60 "TdErrSlots" chs:term:max pqrBs:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 56#64) .full $chs ∗
    ptsToUninit (ab 0 + 80#64) 152 ∗
    RustVecU8Own m.Block (ab 0 + 232#64) .full $pqrBs ∗ $rest)

set_option hygiene false in
local macro "TdErrPost" sret:term:max pa:term:max sa:term:max : term =>
  `((PollReadyVecResultOwn m.Block $sret none ∗ m.Heap $pa $sa ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])

set_option hygiene false in
local macro:60 "TdDhState" rk2:term:max pctr:term:max pad4:term:max "," rest:term:60 : term =>
  `(ptsToUninit (ab 0 + 80#64) 104 ∗ ptsTo (ab 0 + 184#64) .full $rk2 ∗
    ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
    ptsToU32 (ab 0 + 224#64) .full $pctr ∗ ptsTo (ab 0 + 228#64) .full $pad4 ∗
    RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
    IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
    IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗ $rest)

set_option hygiene false in
local macro:60 "TdDhKeys" np:term:max ns:term:max rck:term:max sck:term:max "," rest:term:60 : term =>
  `(ptsTo (ab 0 + 1024#64) .full ($np).bytes.toList ∗
    ptsTo (ab 0 + 1056#64) .full ($ns).bytes.toList ∗
    ptsToUninit (ab 0 + 1088#64) 128 ∗
    ptsTo (ab 0 + 1216#64) .full ((keyToBytes32 ($rck).key).drop 20 ++ leBytes32 ($rck).index) ∗
    ptsTo (ab 0 + 1232#64) .full ((keyToBytes32 ($rck).key).take 16) ∗
    ptsTo (ab 0 + 1248#64) .full ((keyToBytes32 ($sck).key).drop 20 ++ leBytes32 ($sck).index) ∗
    ptsTo (ab 0 + 1264#64) .full ((keyToBytes32 ($sck).key).take 16) ∗
    ptsToUninit (ab 0 + 1280#64) 128 ∗ $rest)

omit [SepPersistent ctx] E in
private theorem td_blk78_ok
    (hab : TdHab ab)
    (smPtr sretPtr statePtr : BitVec 64) (msgType32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs pad4 : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32) (hpad4 : pad4.length = 4) :
    (ptsToUninit (ab 0) 16 ∗
      ptsToU32 (ab 0 + 16#64) .full (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0) ∗
      ptsToUninit (ab 0 + 20#64) 8 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full (newRcs.map .ofReceiverChain) ∗
      TdDhState rk2Bs prevCtr pad4,
      ptsToUninit (ab 0 + 320#64) 704 ∗
      TdDhKeys newPub newPriv recvCk sendCk,
      (((|==> ptsToUninit (ab 0) 32) ∗
        TdBlk24Core { tr with ratchet :=
          { tr.ratchet with
            rootKey := bytesToKey32 rk2Bs
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := newRcs
            previousCounter := prevCtr } } recvCk, emp) -∗
       TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 78 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64),
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hu0_16, h16, hu20_8, hmt, hrcs, hu80, hrk2p, hmfj, hpc, hpad4p, hpqr, hlik, hrik, hu320, hnp, hns, hu1088, hrck0, hrck1, hsck0, hsck1, hu1280, hk24]
  let npb := newPub.bytes.toList; let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key; let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  have hs1l : (sckb.take 16).length = 16 := by simp [hsck32]
  have hr0l : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  have hr1l : (rckb.take 16).length = 16 := by simp [hrck32]
  ipm have [hnp0, hnp1] consuming [hnp] by Entails.of_eq (ptsTo_split_16_16_ab0 (ab 0) npb hnp32 rfl)
  ipm have [hns0, hns1] consuming [hns] by Entails.of_eq (ptsTo_split_16_16_ab0 (ab 0) nsb hns32 rfl)
  ipm have [hu80a, hu84r] consuming [hu80] by u_split_ab (ab 0) 80 4 100 84
  ipm have [hu84, hu100r] consuming [hu84r] by u_split_ab (ab 0) 84 16 84 100
  ipm have [hu100, hu116r] consuming [hu100r] by u_split_ab (ab 0) 100 16 68 116
  ipm have [hu116, hu132r] consuming [hu116r] by u_split_ab (ab 0) 116 16 52 132
  ipm have [hu132, hu148r] consuming [hu132r] by u_split_ab (ab 0) 132 16 36 148
  ipm have [hu148, hu164r] consuming [hu148r] by u_split_ab (ab 0) 148 16 20 164
  ipm have [hu164, hu168] consuming [hu164r] by u_split_ab (ab 0) 164 4 16 168
  ipm have [hu320a, hu688r] consuming [hu320] by u_split_ab (ab 0) 320 368 336 688
  ipm have [hu688, hu704r] consuming [hu688r] by u_split_ab (ab 0) 688 16 320 704
  ipm have [hu704, hu720r] consuming [hu704r] by u_split_ab (ab 0) 704 16 304 720
  ipm have [hu720_36, hu756r] consuming [hu720r] by u_split_ab (ab 0) 720 36 268 756
  ipm have [hu756_220, hu976r] consuming [hu756r] by u_split_ab (ab 0) 756 220 48 976
  ipm have [hu976_24, hu1000_24] consuming [hu976r] by u_split_ab (ab 0) 976 24 24 1000
  ipm have [hu1088a, hu1104r] consuming [hu1088] by u_split_ab (ab 0) 1088 16 112 1104
  ipm have [hu1104, hu1120r] consuming [hu1104r] by u_split_ab (ab 0) 1104 16 96 1120
  ipm have [hu1120, hu1136r] consuming [hu1120r] by u_split_ab (ab 0) 1120 16 80 1136
  ipm have [hu1136, hu1152r] consuming [hu1136r] by u_split_ab (ab 0) 1136 16 64 1152
  ipm have [hu1152, hu1168r] consuming [hu1152r] by u_split_ab (ab 0) 1152 16 48 1168
  ipm have [hu1168, hu1184] consuming [hu1168r] by u_split_ab (ab 0) 1168 16 32 1184
  ipm have ⟨pure K78, pure hK78, hk24⟩ consuming [hk24] by hide_hyp
  dsimp only [ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H11111111111111 to h80w
  ipm ctx rename H1111111111111 to h1168w
  ipm ctx rename H111111111111 to h148w
  ipm ctx rename H11111111111 to h1104w
  ipm ctx rename H1111111111 to h1120w
  ipm ctx rename H111111111 to h100w
  ipm ctx rename H11111111 to h84w
  ipm ctx rename H1111111 to h132w
  ipm ctx rename H111111 to h116w
  ipm ctx rename H11111 to h1136w
  ipm ctx rename H1111 to h1152w
  ipm ctx rename H111 to h164w
  ipm ctx rename H11 to h168w
  ipm ctx rename H1 to h704w
  ipm ctx rename H to h688w
  ipm have h84w consuming [h84w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hnp_t] : ptsTo (ab 0 + 84#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (npb.take 16))) = ptsTo (ab 0 + 84#64) .full (npb.take 16))
  ipm have h100w consuming [h100w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hnp_d] : ptsTo (ab 0 + 100#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (npb.drop 16))) = ptsTo (ab 0 + 100#64) .full (npb.drop 16))
  ipm have h116w consuming [h116w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hns_t] : ptsTo (ab 0 + 116#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (nsb.take 16))) = ptsTo (ab 0 + 116#64) .full (nsb.take 16))
  ipm have h132w consuming [h132w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hns_d] : ptsTo (ab 0 + 132#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (nsb.drop 16))) = ptsTo (ab 0 + 132#64) .full (nsb.drop 16))
  ipm have h148w consuming [h148w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hs1l] : ptsTo (ab 0 + 148#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (sckb.take 16))) = ptsTo (ab 0 + 148#64) .full (sckb.take 16))
  ipm have h168w consuming [h168w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hs0l] : ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (sckb.drop 20 ++ leBytes32 sendCk.index))) = ptsTo (ab 0 + 168#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index))
  ipm have h688w consuming [h688w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hr0l] : ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.drop 20 ++ leBytes32 recvCk.index))) = ptsTo (ab 0 + 688#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index))
  ipm have h704w consuming [h704w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hr1l] : ptsTo (ab 0 + 704#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.take 16))) = ptsTo (ab 0 + 704#64) .full (rckb.take 16))
  ipm have hpkAll consuming [h84w, h100w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 84) (b := 16) (c := 100) rfl, ptsTo_join_16_16 hnp32] : (ptsTo (ab 0 + 84#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 100#64) .full (npb.drop 16)) = ptsTo (ab 0 + 84#64) .full npb)
  ipm have hskAll consuming [h116w, h132w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 116) (b := 16) (c := 132) rfl, ptsTo_join_16_16 hns32] : (ptsTo (ab 0 + 116#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 132#64) .full (nsb.drop 16)) = ptsTo (ab 0 + 116#64) .full nsb)
  ipm have h164w consuming [h164w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 148) (b := 16) (c := 164) rfl] : ptsTo (ab 0 + 164#64) .full _ = ptsTo (ab 0 + 148#64 + 16#64) .full _)
  ipm have h168w consuming [h168w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 148) (b := 20) (c := 168) rfl] : ptsTo (ab 0 + 168#64) .full _ = ptsTo (ab 0 + 148#64 + 20#64) .full _)
  ipm have hckAll consuming [h148w, h164w, h168w] by pack_ck36_at (ab 0 + 148#64) sendCk (ab0_off_bound hab (off := 148) (len := 36) (by omega))
  let rs' : RatchetState :=
    { tr.ratchet with
      rootKey := bytesToKey32 rk2Bs, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
      receiverChains := newRcs, previousCounter := prevCtr }
  ipm have hrsOut consuming [hrcs, h80w, hpkAll, hskAll, hckAll, hrk2p, hmfj, hpc, hpad4p] by
    (show (VecProtoChainOwn m.Block (ab 0 + 56#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes32 1#32) ∗
        ptsTo (ab 0 + 84#64) .full npb ∗ ptsTo (ab 0 + 116#64) .full nsb ∗
        ChainKeyAt (ab 0 + 148#64) .full sendCk ∗ ptsTo (ab 0 + 184#64) .full rk2Bs ∗
        ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes32 prevCtr) ∗ ptsTo (ab 0 + 228#64) .full pad4) ⊢
        RatchetStateOwn m.Block (ab 0 + 56#64) .full rs' by
      dsimp only [RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32, rs']
      rw [keyToBytes32_bytesToKey32 hrk2, ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl,
          ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl, ab_add (ab 0) (a := 84) (b := 32) (c := 116) rfl,
          ab_add (ab 0) (a := 80) (b := 68) (c := 148) rfl, ab_add (ab 0) (a := 56) (b := 128) (c := 184) rfl,
          ab_add (ab 0) (a := 56) (b := 160) (c := 216) rfl, ab_add (ab 0) (a := 56) (b := 168) (c := 224) rfl,
          ab_add (ab 0) (a := 56) (b := 172) (c := 228) rfl]
      ipm enter as [hrcs, h80w, hpkAll, hskAll, hckAll, hrk2p, hmfj, hpc, hpad4p]
      ipm goal exists pad4
      ipm goal split left []; · ipm goal pure; exact ⟨ab0_off_bound hab (off := 56) (len := 176) (by omega), hpad4⟩
      ipm goal split left [hrcs]; · ipm goal exact hrcs
      ipm goal split right [hrk2p, hmfj, hpc, hpad4p]
      · ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 80) (len := 104) (by omega)
        ipm goal split left [h80w]; · ipm goal exact h80w
        ipm goal split right [hckAll]
        · ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 84) (len := 64) (by omega)
          ipm goal split left [hpkAll]
          · ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 84) (len := 32) (by omega)
            ipm goal exact hpkAll
          · ipm goal split left []; · ipm goal pure; exact ab0_off_bound hab (off := 116) (len := 32) (by omega)
            ipm goal exact hskAll
        · ipm goal exact hckAll
      · ipm frame)
  ipm have htrOut consuming [hrsOut, hpqr, hlik, hrik] by pack_tripleRatchet_ab0 m.Block ab hab { tr with ratchet := rs' }
  ipm have hb0_32 consuming [hu0_16, h16, hu20_8, hmt] by
    (show (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (leBytes32 (word32OfBytesLE ((sckb.drop 16).take 4) 0)) ∗
        ptsToUninit (ab 0 + 20#64) 8 ∗ ptsTo (ab 0 + 28#64) .full (leBytes32 msgType32)) ⊢ |==> ptsToUninit (ab 0) 32 by
      ipm enter as [ha, hb, hc, hd]
      ipm update hb consuming [hb] by u_reclaim4 (ab 0 + 16#64) _
      ipm update hd consuming [hd] by u_reclaim4 (ab 0 + 28#64) _
      ipm have ha consuming [ha, hb] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 4) (k := 20) rfl (by bv_omega)
      ipm have ha consuming [ha, hc] by u_merge (p := ab 0) (q := ab 0 + 20#64) (m := 20) (n := 8) (k := 28) rfl (by bv_omega)
      ipm have ha consuming [ha, hd] by u_merge (p := ab 0) (q := ab 0 + 28#64) (m := 28) (n := 4) (k := 32) rfl (by bv_omega)
      ipm update intro; ipm goal exact ha)
  ipm have [hnp1a, hnp1b] consuming [hnp1] by
    Entails.of_eq (ptsTo_split2 (p := ab 0 + 1040#64) (bs := npb.drop 16) (n := 8) (by simp [hnp32]) (by simp [hnp32]))
  ipm have hnp1b consuming [hnp1b] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1040) (b := 8) (c := 1048) rfl, List.drop_drop] : ptsTo (ab 0 + 1040#64 + 8#64) .full ((npb.drop 16).drop 8) = ptsTo (ab 0 + 1048#64) .full (npb.drop 24))
  ipm have h1024_24 consuming [hnp0, hnp1a] by
    Entails.of_eq (by
      rw [ptsTo_join_step (p := ab 0 + 1024#64) (q := ab 0 + 1040#64) (by rw [hnp_t]; bv_omega) (by simp [hnp32])]
      congr 1; rw [show npb.take 24 = npb.take 16 ++ (npb.drop 16).take 8 by
        rw [← List.take_append_drop 16 (npb.take 24), List.take_take, Nat.min_eq_left (by omega), List.drop_take]] :
      (ptsTo (ab 0 + 1024#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 1040#64) .full ((npb.drop 16).take 8)) =
        ptsTo (ab 0 + 1024#64) .full (npb.take 24))
  ipm have hs1024 consuming [h1024_24] by
    (show ptsTo (ab 0 + 1024#64) .full (npb.take 24) ⊢ TdSlot24 (ab 0 + 1024#64) by
      dsimp only [TdSlot24]
      refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
      refine Entails.trans (pure_sepConj_intro_left (by simp [hnp32]) Entails.rfl)
        (sepExists_intro (fun bs => ⌜bs.length = 24⌝ ∗ ptsTo (ab 0 + 1024#64) .full bs) (npb.take 24)))
  ipm have hb1048 consuming [hnp1b, hns0, hns1, hu1088a, h1104w, h1120w, h1136w, h1152w, h1168w, hu1184, hrck0, hrck1, hsck0, hsck1, hu1280] by
    (show (ptsTo (ab 0 + 1048#64) .full (npb.drop 24) ∗
        ptsTo (ab 0 + 1056#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 1072#64) .full (nsb.drop 16) ∗
        ptsToUninit (ab 0 + 1088#64) 16 ∗
        ptsTo (ab 0 + 1104#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (npb.take 16))) ∗
        ptsTo (ab 0 + 1120#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (npb.drop 16))) ∗
        ptsTo (ab 0 + 1136#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (nsb.take 16))) ∗
        ptsTo (ab 0 + 1152#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (nsb.drop 16))) ∗
        ptsTo (ab 0 + 1168#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (sckb.take 16))) ∗
        ptsToUninit (ab 0 + 1184#64) 32 ∗
        ptsTo (ab 0 + 1216#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1232#64) .full (rckb.take 16) ∗
        ptsTo (ab 0 + 1248#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 1264#64) .full (sckb.take 16) ∗
        ptsToUninit (ab 0 + 1280#64) 128) ⊢ |==> ptsToUninit (ab 0 + 1048#64) 360 by
      ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
      ipm update h1 consuming [h1] by ptsTo_reclaim_len (bs := npb.drop 24) 8 (by simp [hnp32])
      ipm update h2 consuming [h2] by ptsTo_reclaim_len 16 hns_t
      ipm update h3 consuming [h3] by ptsTo_reclaim_len 16 hns_d
      ipm update h5 consuming [h5] by u_reclaim_enc (ab 0 + 1104#64) .w128 _
      ipm update h6 consuming [h6] by u_reclaim_enc (ab 0 + 1120#64) .w128 _
      ipm update h7 consuming [h7] by u_reclaim_enc (ab 0 + 1136#64) .w128 _
      ipm update h8 consuming [h8] by u_reclaim_enc (ab 0 + 1152#64) .w128 _
      ipm update h9 consuming [h9] by u_reclaim_enc (ab 0 + 1168#64) .w128 _
      ipm update h11 consuming [h11] by ptsTo_reclaim_len 16 hr0l
      ipm update h12 consuming [h12] by ptsTo_reclaim_len 16 hr1l
      ipm update h13 consuming [h13] by ptsTo_reclaim_len 16 hs0l
      ipm update h14 consuming [h14] by ptsTo_reclaim_len 16 hs1l
      ipm have hall consuming [h1, h2] by u_merge_ab (ab 0) 1048 8 16 1056
      ipm have hall consuming [hall, h3] by u_merge_ab (ab 0) 1048 24 16 1072
      ipm have hall consuming [hall, h4] by u_merge_ab (ab 0) 1048 40 16 1088
      ipm have hall consuming [hall, h5] by u_merge_ab (ab 0) 1048 56 16 1104
      ipm have hall consuming [hall, h6] by u_merge_ab (ab 0) 1048 72 16 1120
      ipm have hall consuming [hall, h7] by u_merge_ab (ab 0) 1048 88 16 1136
      ipm have hall consuming [hall, h8] by u_merge_ab (ab 0) 1048 104 16 1152
      ipm have hall consuming [hall, h9] by u_merge_ab (ab 0) 1048 120 16 1168
      ipm have hall consuming [hall, h10] by u_merge_ab (ab 0) 1048 136 32 1184
      ipm have hall consuming [hall, h11] by u_merge_ab (ab 0) 1048 168 16 1216
      ipm have hall consuming [hall, h12] by u_merge_ab (ab 0) 1048 184 16 1232
      ipm have hall consuming [hall, h13] by u_merge_ab (ab 0) 1048 200 16 1248
      ipm have hall consuming [hall, h14] by u_merge_ab (ab 0) 1048 216 16 1264
      ipm have hall consuming [hall, h15] by u_merge_ab (ab 0) 1048 232 128 1280
      ipm update intro; ipm goal exact hall)
  ipm have hb320 consuming [hu320a] by AtomSep.bupd_intro (ptsToUninit (ab 0 + 320#64) 368)
  ipm have hb756 consuming [hu756_220] by AtomSep.bupd_intro (ptsToUninit (ab 0 + 756#64) 220)
  ipm have hb1000 consuming [hu1000_24] by AtomSep.bupd_intro (ptsToUninit (ab 0 + 1000#64) 24)
  ipm have hk24 consuming [hk24] by hK78
  ipm goal apply hyp hk24
  ipm frame

private theorem td_blk76_step
    (hab : TdHab ab)
    (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (_hbnz : rcBuf ≠ 0#64) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (hge5 : 5 ≤ rest.length) (hle : (ch0 :: rest).length ≤ rcCap) :
    (ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full (ch0 :: rest) ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (rcCap - (ch0 :: rest).length)) ∗
      ptsToUninit (ab 0 + 400#64) 104 ∗ ptsToUninit (ab 0 + 1280#64) 96 ∗ m.Heap pa sa ∗
      ((ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 rest.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full rest ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rest.length)) (104 * (rcCap - rest.length)) ∗
        ptsToUninit (ab 0 + 400#64) 104 ∗ ptsToUninit (ab 0 + 1280#64) 96 ∗ m.Heap pa sa) -∗
       if 5 < rest.length then
         tdWP 76 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
           .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 rest.length),
           .int .w64 recvCkMid4, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)]
       else
         tdWP 78 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
           .int .w64 (ab 0 + 1280#64), .int .w64 recvCkMid4, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)])) ⊢
    tdWP 76 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 (ch0 :: rest).length),
      .int .w64 recvCkMid4, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hbuf, hlen, hsl, hun, hu400, hu1280, hheap, hk]
  have hlen_cons : (ch0 :: rest).length = rest.length + 1 := rfl
  ipm have ⟨pure K76, pure hK76, hk⟩ consuming [hk] by hide_hyp
  dsimp only [ProtoChainSliceOwn]
  ipm have [hch0, hrestSl] from hyp hsl
  ipm have ⟨pure w0, pure tail96, pure hp0, hw0, ht96, hwand0⟩ consuming [hch0] by
    protoChainOwn_word0_and_tail96 m.Block ch0 rcBuf (ab 0 + 400#64)
      (ab0_off_bound hab (off := 400) (len := 104) (by omega))
  rcases hp0 with ⟨ht96, hw0_ne⟩
  ipm have ⟨pure restBs, pure B_rest, pure hrestP, hrestP_bs, hB_rest⟩ consuming [hrestSl] by
    ireloc_protoChainSlice m.Block rest (by omega) (rcBuf + 104#64)
  rcases hrestP with ⟨hrestBs, hpack_rest⟩
  have ht0l : (tail96.take 16).length = 16 := by simp [ht96]
  have ht1l : ((tail96.drop 16).take 16).length = 16 := by simp [ht96]
  have ht2l : ((tail96.drop 32).take 16).length = 16 := by simp [ht96]
  have ht3l : ((tail96.drop 48).take 16).length = 16 := by simp [ht96]
  have ht4l : ((tail96.drop 64).take 16).length = 16 := by simp [ht96]
  have ht5l : (tail96.drop 80).length = 16 := by simp [ht96]
  ipm have [hs0, hs1, hs2, hs3, hs4, hs5] consuming [ht96] by
    Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_split_6x16 (rcBuf + 8#64) tail96 ht96)
  ipm have [hu1280a, hu1296r] consuming [hu1280] by u_split_ab (ab 0) 1280 16 80 1296
  ipm have [hu1296, hu1312r] consuming [hu1296r] by u_split_ab (ab 0) 1296 16 64 1312
  ipm have [hu1312, hu1328r] consuming [hu1312r] by u_split_ab (ab 0) 1312 16 48 1328
  ipm have [hu1328, hu1344r] consuming [hu1328r] by u_split_ab (ab 0) 1328 16 32 1344
  ipm have [hu1344, hu1360] consuming [hu1344r] by u_split_ab (ab 0) 1344 16 16 1360
  dsimp only [ptsToU64]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H11111 to h1312w
  ipm ctx rename H1111 to h1328w
  ipm ctx rename H111 to h1344w
  ipm ctx rename H11 to h1360w
  ipm ctx rename H1 to h1280w
  ipm ctx rename H to h1296w
  ipm have htAll consuming [hs0, hs1, hs2, hs3, hs4, hs5] by
    Entails.of_eq (by
      have := (ptsTo_split_6x16 (rcBuf + 8#64) tail96 ht96).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this ⊢; exact this)
  ipm have hbufBs consuming [hw0, htAll, hrestP_bs] by
    Entails.of_eq (by
      rw [← sepConj_assoc,
          ptsTo_join_step (p := rcBuf) (q := rcBuf + 8#64) (by simp [leBytes64]) (by simp [leBytes64, ht96]),
          ptsTo_join_step (p := rcBuf) (q := rcBuf + 104#64) (by simp [leBytes64, ht96]) (by simp [leBytes64, ht96, hrestBs]; omega)] :
      (ptsTo rcBuf .full (leBytes64 w0) ∗ ptsTo (rcBuf + 8#64) .full tail96 ∗ ptsTo (rcBuf + 104#64) .full restBs) =
        ptsTo rcBuf .full ((leBytes64 w0 ++ tail96) ++ restBs))
  have hmadd_len : (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64).toNat =
      restBs.length := by
    have hbv : 0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64 =
        BitVec.ofNat 64 (104 * rest.length) := by
      rw [show (ch0 :: rest).length = rest.length + 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    rw [hbv, ofNat64_toNat (by omega), hrestBs]
  td_exec 37, 8, 3, 1, (E.memmoveOk rcBuf ((leBytes64 w0 ++ tail96) ++ restBs) 0 104), memmoveInBufSpec, [hbufBs] by
    ipm goal split left []
    · ipm goal pure
      change rcBuf = rcBuf + 0#64 ∧ rcBuf + 104#64 = rcBuf + 104#64 ∧
        0 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        104 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64).toNat < 2 ^ 63 ∧
        rcBuf.toNat + ((leBytes64 w0 ++ tail96) ++ restBs).length ≤ 2 ^ 64
      exact ⟨by bv_omega, rfl, by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega,
        by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega, by rw [hmadd_len]; omega,
        by simp [leBytes64, ht96, hrestBs]; omega⟩
    · ipm frame
  ipm intro pure _mmRet; ipm intro [hbufPost, pure _hretEq]
  ipm have hbufPost consuming [hbufPost] by
    Entails.of_eq (congrArg (ptsTo rcBuf .full) (by
      have h := writeSlice_shift_left (leBytes64 w0 ++ tail96) restBs
      rw [show (leBytes64 w0 ++ tail96).length = 104 by simp [leBytes64, ht96]] at h
      rw [hmadd_len]; exact h :
      AtomSep.Pure.writeSlice ((leBytes64 w0 ++ tail96) ++ restBs) 0
        (AtomSep.Pure.readSlice ((leBytes64 w0 ++ tail96) ++ restBs) 104
          (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * 0x68#64).toNat) =
        restBs ++ ((leBytes64 w0 ++ tail96) ++ restBs).drop restBs.length))
  ipm have [hrestOut, htailOut] consuming [hbufPost] by
    Entails.of_eq (by
      rw [ptsTo_append (addr := rcBuf) (by simp [leBytes64, ht96, hrestBs]; omega), hrestBs] :
      ptsTo rcBuf .full (restBs ++ ((leBytes64 w0 ++ tail96) ++ restBs).drop restBs.length) =
        (ptsTo rcBuf .full restBs ∗ ptsTo (rcBuf + BitVec.ofNat 64 (104 * rest.length)) .full (((leBytes64 w0 ++ tail96) ++ restBs).drop (104 * rest.length))))
  ipm have hrestSl consuming [hrestOut, hB_rest] by hpack_rest rcBuf (by omega)
  have htail104 : (((leBytes64 w0 ++ tail96) ++ restBs).drop (104 * rest.length)).length = 104 := by
    simp [leBytes64, ht96, hrestBs]; omega
  ipm have h1280w consuming [h1280w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht0l] : ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail96.take 16))) = ptsTo (ab 0 + 1280#64) .full (tail96.take 16))
  ipm have h1296w consuming [h1296w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht1l] : ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 16).take 16))) = ptsTo (ab 0 + 1296#64) .full ((tail96.drop 16).take 16))
  ipm have h1312w consuming [h1312w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht2l] : ptsTo (ab 0 + 1312#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 32).take 16))) = ptsTo (ab 0 + 1312#64) .full ((tail96.drop 32).take 16))
  ipm have h1328w consuming [h1328w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht3l] : ptsTo (ab 0 + 1328#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 48).take 16))) = ptsTo (ab 0 + 1328#64) .full ((tail96.drop 48).take 16))
  ipm have h1344w consuming [h1344w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht4l] : ptsTo (ab 0 + 1344#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 64).take 16))) = ptsTo (ab 0 + 1344#64) .full ((tail96.drop 64).take 16))
  ipm have h1360w consuming [h1360w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht5l] : ptsTo (ab 0 + 1360#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail96.drop 80))) = ptsTo (ab 0 + 1360#64) .full (tail96.drop 80))
  ipm have [hu400a, hu408r] consuming [hu400] by u_split_ab (ab 0) 400 8 96 408
  ipm have [hu408, hu424r] consuming [hu408r] by u_split_ab (ab 0) 408 16 80 424
  ipm have [hu424, hu440r] consuming [hu424r] by u_split_ab (ab 0) 424 16 64 440
  ipm have [hu440, hu456r] consuming [hu440r] by u_split_ab (ab 0) 440 16 48 456
  ipm have [hu456, hu472r] consuming [hu456r] by u_split_ab (ab 0) 456 16 32 472
  ipm have [hu472, hu488] consuming [hu472r] by u_split_ab (ab 0) 472 16 16 488
  td_step_ops
  ipm ctx rename H to hlen
  rw [show (w0 + 1#64 == 0#64) = false by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; exact hw0_ne (by bv_omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111111 to h400w
  ipm ctx rename H11111 to h440w
  ipm ctx rename H1111 to h456w
  ipm ctx rename H111 to h488w
  ipm ctx rename H11 to h472w
  ipm ctx rename H1 to h408w
  ipm ctx rename H to h424w
  ipm have h408w consuming [h408w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht0l] : ptsTo (ab 0 + 408#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail96.take 16))) = ptsTo (ab 0 + 408#64) .full (tail96.take 16))
  ipm have h424w consuming [h424w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht1l] : ptsTo (ab 0 + 424#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 16).take 16))) = ptsTo (ab 0 + 424#64) .full ((tail96.drop 16).take 16))
  ipm have h440w consuming [h440w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht2l] : ptsTo (ab 0 + 440#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 32).take 16))) = ptsTo (ab 0 + 440#64) .full ((tail96.drop 32).take 16))
  ipm have h456w consuming [h456w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht3l] : ptsTo (ab 0 + 456#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 48).take 16))) = ptsTo (ab 0 + 456#64) .full ((tail96.drop 48).take 16))
  ipm have h472w consuming [h472w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht4l] : ptsTo (ab 0 + 472#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail96.drop 64).take 16))) = ptsTo (ab 0 + 472#64) .full ((tail96.drop 64).take 16))
  ipm have h488w consuming [h488w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht5l] : ptsTo (ab 0 + 488#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail96.drop 80))) = ptsTo (ab 0 + 488#64) .full (tail96.drop 80))
  ipm have htDst consuming [h408w, h424w, h440w, h456w, h472w, h488w] by
    Entails.of_eq (by
      have := (ptsTo_split_6x16 (ab 0 + 408#64) tail96 ht96).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this ⊢; exact this)
  ipm have hwand0 consuming [hwand0] by
    Entails.of_eq (congrArg (fun p => (ptsToU64 (ab 0 + 400#64) .full w0 ∗ ptsTo p .full tail96) -∗
        ProtoChainOwn m.Block (ab 0 + 400#64) .full ch0) (ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl))
  ipm have h400w consuming [h400w] by (show ptsTo (ab 0 + 400#64) .full (leBytes64 w0) ⊢ ptsToU64 (ab 0 + 400#64) .full w0 from Entails.rfl)
  ipm have hch0At400 consuming [hwand0, h400w, htDst] by sepImp_mp _ _
  ipm update htailUn consuming [htailOut] by ptsTo_reclaim_len 104 htail104
  ipm have hunNew consuming [htailUn, hun] by
    u_merge (p := rcBuf + BitVec.ofNat 64 (104 * rest.length))
      (q := rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length))
      (m := 104) (n := 104 * (rcCap - (ch0 :: rest).length))
      (k := 104 * (rcCap - rest.length)) (by simp at hle ⊢; omega) (by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
          ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)]; simp; omega)
  ipm update hr1280 consuming [h1280w] by ptsTo_reclaim_len 16 ht0l
  ipm update hr1296 consuming [h1296w] by ptsTo_reclaim_len 16 ht1l
  ipm update hr1312 consuming [h1312w] by ptsTo_reclaim_len 16 ht2l
  ipm update hr1328 consuming [h1328w] by ptsTo_reclaim_len 16 ht3l
  ipm update hr1344 consuming [h1344w] by ptsTo_reclaim_len 16 ht4l
  ipm update hr1360 consuming [h1360w] by ptsTo_reclaim_len 16 ht5l
  ipm have hu1280_96 consuming [hr1280, hr1296] by u_merge_ab (ab 0) 1280 16 16 1296
  ipm have hu1280_96 consuming [hu1280_96, hr1312] by u_merge_ab (ab 0) 1280 32 16 1312
  ipm have hu1280_96 consuming [hu1280_96, hr1328] by u_merge_ab (ab 0) 1280 48 16 1328
  ipm have hu1280_96 consuming [hu1280_96, hr1344] by u_merge_ab (ab 0) 1280 64 16 1344
  ipm have hu1280_96 consuming [hu1280_96, hr1360] by u_merge_ab (ab 0) 1280 80 16 1360
  td_exec 6, 4, 1, 0, (E.dropChainOk (ab 0 + 400#64) ch0 pa sa), dropGlueChainSpec, [hch0At400, hheap] by
    ipm goal split left []; · ipm goal pure; exact rfl
    ipm frame
  ipm intro [hu400_104, hheap]
  ipm have hlen consuming [H11111111] by
    Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 72#64) .full (leBytes64 w)) (by
      apply BitVec.eq_of_toNat_eq; simp [List.length_cons] at hle ⊢; omega :
      BitVec.ofNat 64 (ch0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length))
  td_step_ops
  by_cases hgt5 : 5 < rest.length
  · rw [show (5#64).ult (BitVec.ofNat 64 rest.length) = true by
      rw [BitVec.ult, decide_eq_true_eq, ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega]
    simp only [↓reduceIte]
    ipm have hk consuming [hk] by hK76
    simp only [hgt5, ↓reduceIte]
    ipm goal apply hyp hk; dsimp only [ptsToU64]; ipm frame
  · rw [show (5#64).ult (BitVec.ofNat 64 rest.length) = false by
      rw [BitVec.ult, decide_eq_false_iff_not, ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hk consuming [hk] by hK76
    simp only [hgt5, ↓reduceIte]
    ipm goal apply hyp hk; dsimp only [ptsToU64]; ipm frame

private theorem td_blk76_loop_ok
    (hab : TdHab ab)
    (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (k : Nat) :
    ∀ (chs : List ProtoChainData),
      chs.length = k + 6 → chs.length ≤ rcCap →
      (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full chs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcBuf (104 * rcCap) ∗
        ptsToUninit (ab 0 + 400#64) 104 ∗ ptsToUninit (ab 0 + 1280#64) 96 ∗ m.Heap pa sa ∗
        ((VecProtoChainOwn m.Block (ab 0 + 56#64) .full (chs.drop (chs.length - 5)) ∗
          ptsToUninit (ab 0 + 400#64) 104 ∗ ptsToUninit (ab 0 + 1280#64) 96 ∗ m.Heap pa sa) -∗
         tdWP 78 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
           .int .w64 (ab 0 + 1280#64), .int .w64 recvCkMid4, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)])) ⊢
      tdWP 76 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
        .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 chs.length),
        .int .w64 recvCkMid4, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  induction k with
  | zero =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = 5 := by simp at hlen; omega
    ipm enter as [hcap, hbuf, hl, hsl, hun, hblk, hu400, hu1280, hheap, hk78]
    ipm goal apply by (td_blk76_step E ab retPost tailPost hab recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    ipm goal split left [hbuf]; · ipm frame
    ipm goal split left [hl]; · ipm frame
    ipm goal split left [hsl]; · ipm frame
    ipm goal split left [hun]; · ipm frame
    ipm goal split left [hu400]; · ipm frame
    ipm goal split left [hu1280]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hbuf, hl, hsl, hun, hu400, hu1280, hheap]
    simp only [show ¬(5 < rest.length) by omega, ↓reduceIte]
    ipm goal apply hyp hk78
    ipm goal split right [hu400, hu1280, hheap]
    · rw [show (ch0 :: rest).drop ((ch0 :: rest).length - 5) = rest by simp [hlen]]
      dsimp only [VecProtoChainOwn]; ipm goal exists rcCap; ipm goal exists rcBuf
      ipm goal split left []; · ipm goal pure; exact ⟨ab0_off_bound hab (off := 56) (len := 24) (by omega), by omega, hcap63, h104, hbnz, hbal, hbbnd⟩
      have hcnz : rcCap ≠ 0 := by omega
      simp only [hcnz, ↓reduceIte, ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl,
        ab_add (ab 0) (a := 56) (b := 16) (c := 72) rfl]; ipm frame
    · ipm frame
  | succ k' ih =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = k' + 6 := by simp at hlen; omega
    ipm enter as [hcap, hbuf, hl, hsl, hun, hblk, hu400, hu1280, hheap, hk78]
    ipm goal apply by (td_blk76_step E ab retPost tailPost hab recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    ipm goal split left [hbuf]; · ipm frame
    ipm goal split left [hl]; · ipm frame
    ipm goal split left [hsl]; · ipm frame
    ipm goal split left [hun]; · ipm frame
    ipm goal split left [hu400]; · ipm frame
    ipm goal split left [hu1280]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hbuf, hl, hsl, hun, hu400, hu1280, hheap]
    simp only [show 5 < rest.length by omega, ↓reduceIte]
    ipm goal apply by (ih rest hrest (by simp at hle; omega))
    rw [show rest.drop (rest.length - 5) = (ch0 :: rest).drop ((ch0 :: rest).length - 5) by simp [List.length_cons, hrest]]
    ipm frame

private theorem td_blk72_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr newBuf serPtr rcBuf : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 pad4 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (prevCtr : BitVec 32) (rcCap pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hpad4 : pad4.length = 4)
    (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) (hlt_cap : tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr }
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full newBuf ∗
      ptsToU32 (ab 0 + 16#64) .full (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0) ∗
      ptsToUninit (ab 0 + 20#64) 8 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 400#64) .full (some (.ofChainKey recvCk)) ∗
      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      TdDhState rk2 prevCtr pad4,
      ptsToUninit (ab 0 + 320#64) 80 ∗ (|==> ptsToUninit (ab 0 + 432#64) 592) ∗
      TdDhKeys newPub newPriv recvCk sendCk, m.Heap pa4 sa4 ∗
      (((|==> ptsToUninit (ab 0) 32) ∗
        TdBlk24Core { tr with ratchet := rs' } recvCk, m.Heap pa4 sa4) -∗
       TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 72 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 33#64, .int .w64 (BitVec.ofNat 64 oldChs.length),
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 serPtr] := by
  intro oldChs newRc appendedRcs rs'
  ipm enter as [hu0_8, h8_nb, h16, hu20_8, hmt, hcap, hbuf, hlen, hsl, hun, hblk, hckPb, hnbBs, hnbBlk, hserBs, hserBlk, hu80, hrk2p, hmfj, hpc, hpad4p, hpqr, hlik, hrik, hu320, hu432, hnp, hns, hu1088, hrck0, hrck1, hsck0, hsck1, hu1280, hheap, hk24]
  ipm have ⟨pure K72, pure hK72, hk24⟩ consuming [hk24] by hide_hyp
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * oldChs.length)
  have hmadd_eq : rcBuf + BitVec.ofNat 64 oldChs.length * 0x68#64 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := oldChs.length) (by omega)
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h1 : 104 * oldChs.length < 2 ^ 64 := by omega
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
    omega
  ipm have [hun104, hunRem] consuming [hun] by
    Entails.of_eq (by
      have hrem : 104 * (rcCap - oldChs.length) = 104 + 104 * (rcCap - (oldChs.length + 1)) := by omega
      rw [hrem, ptsToUninit_add (by omega)]
      congr 2; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega :
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) =
        (ptsToUninit elemPtr 104 ∗ ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))))
  ipm have [he0, he8r] consuming [hun104] by u_split (k := 104) (m := 8) (n := 96) rfl rfl
  ipm have [he8, he16r] consuming [he8r] by u_split (k := 96) (m := 8) (n := 88) rfl rfl
  ipm have [he16, he24r] consuming [he16r] by u_split (k := 88) (m := 8) (n := 80) rfl rfl
  ipm have [he24, he32r] consuming [he24r] by u_split (k := 80) (m := 8) (n := 72) rfl rfl
  ipm have [he32, he48r] consuming [he32r] by u_split (k := 72) (m := 16) (n := 56) rfl rfl
  ipm have [he48, he64r] consuming [he48r] by u_split (k := 56) (m := 16) (n := 40) rfl rfl
  ipm have [he64, he72r] consuming [he64r] by u_split (k := 40) (m := 8) (n := 32) rfl rfl
  ipm have [he72, he88] consuming [he72r] by u_split (k := 32) (m := 16) (n := 16) rfl rfl
  ipm have he16 consuming [he16] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64) 8 = ptsToUninit (elemPtr + 16#64) 8)
  ipm have he24 consuming [he24] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64) 8 = ptsToUninit (elemPtr + 24#64) 8)
  ipm have he32 consuming [he32] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl, ab_add elemPtr (a := 24) (b := 8) (c := 32) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64 + 8#64) 16 = ptsToUninit (elemPtr + 32#64) 16)
  ipm have he48 consuming [he48] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl, ab_add elemPtr (a := 24) (b := 8) (c := 32) rfl, ab_add elemPtr (a := 32) (b := 16) (c := 48) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64) 16 = ptsToUninit (elemPtr + 48#64) 16)
  ipm have he64 consuming [he64] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl, ab_add elemPtr (a := 24) (b := 8) (c := 32) rfl, ab_add elemPtr (a := 32) (b := 16) (c := 48) rfl, ab_add elemPtr (a := 48) (b := 16) (c := 64) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64) 8 = ptsToUninit (elemPtr + 64#64) 8)
  ipm have he72 consuming [he72] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl, ab_add elemPtr (a := 24) (b := 8) (c := 32) rfl, ab_add elemPtr (a := 32) (b := 16) (c := 48) rfl, ab_add elemPtr (a := 48) (b := 16) (c := 64) rfl, ab_add elemPtr (a := 64) (b := 8) (c := 72) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64) 16 = ptsToUninit (elemPtr + 72#64) 16)
  ipm have he88 consuming [he88] by Entails.of_eq (by rw [ab_add elemPtr (a := 8) (b := 8) (c := 16) rfl, ab_add elemPtr (a := 16) (b := 8) (c := 24) rfl, ab_add elemPtr (a := 24) (b := 8) (c := 32) rfl, ab_add elemPtr (a := 32) (b := 16) (c := 48) rfl, ab_add elemPtr (a := 48) (b := 16) (c := 64) rfl, ab_add elemPtr (a := 64) (b := 8) (c := 72) rfl, ab_add elemPtr (a := 72) (b := 16) (c := 88) rfl] : ptsToUninit (elemPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64) 16 = ptsToUninit (elemPtr + 88#64) 16)
  ipm have he0 consuming [he0] by Entails.of_eq (congrArg (fun p => ptsToUninit p 8) hmadd_eq.symm)
  ipm have he8 consuming [he8] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 8#64) 8) hmadd_eq.symm)
  ipm have he16 consuming [he16] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 16#64) 8) hmadd_eq.symm)
  ipm have he24 consuming [he24] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 24#64) 8) hmadd_eq.symm)
  ipm have he32 consuming [he32] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 32#64) 16) hmadd_eq.symm)
  ipm have he48 consuming [he48] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 48#64) 16) hmadd_eq.symm)
  ipm have he64 consuming [he64] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 64#64) 8) hmadd_eq.symm)
  ipm have he72 consuming [he72] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 72#64) 16) hmadd_eq.symm)
  ipm have he88 consuming [he88] by Entails.of_eq (congrArg (fun p => ptsToUninit (p + 88#64) 16) hmadd_eq.symm)
  ipm have ⟨pure ckBs, pure hckBs, hckBsP, hwandCk⟩ consuming [hckPb] by
    reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (ab 0 + 400#64) (elemPtr + 72#64) (by bv_omega)
  ipm have [hck0, hck1] consuming [hckBsP] by Entails.of_eq (ptsTo_split_16_16_ab0 (ab 0) ckBs hckBs rfl)
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  dsimp only [ptsToU64]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111111111 to he0w
  ipm ctx rename H11111111 to he8w
  ipm ctx rename H1111111 to he32w
  ipm ctx rename H111111 to he16w
  ipm ctx rename H11111 to he24w
  ipm ctx rename H1111 to he48w
  ipm ctx rename H111 to he64w
  ipm ctx rename H11 to he72w
  ipm ctx rename H1 to he88w
  ipm ctx rename H to hlen
  ipm have he0w consuming [he0w] by Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 33#64)) hmadd_eq)
  ipm have he8w consuming [he8w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 8#64) .full (leBytes64 newBuf)) hmadd_eq)
  ipm have he16w consuming [he16w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 16#64) .full (leBytes64 33#64)) hmadd_eq)
  ipm have he24w consuming [he24w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 24#64) .full (leBytes64 0#64)) hmadd_eq)
  ipm have he32w consuming [he32w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 32#64) .full (leBytes128 0x1#128)) hmadd_eq)
  ipm have he48w consuming [he48w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 48#64) .full (leBytes128 0x80000000000000000#128)) hmadd_eq)
  ipm have he64w consuming [he64w] by Entails.of_eq (congrArg (fun p => ptsTo (p + 64#64) .full (leBytes64 0#64)) hmadd_eq)
  ipm have he72w consuming [he72w] by
    Entails.of_eq (by
      rw [hmadd_eq, Val.encodeLE_decodeLE .w128 hck0l] :
      ptsTo (rcBuf + BitVec.ofNat 64 oldChs.length * 0x68#64 + 72#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (ckBs.take 16))) =
        ptsTo (elemPtr + 72#64) .full (ckBs.take 16))
  ipm have he88w consuming [he88w] by
    Entails.of_eq (by
      rw [hmadd_eq, Val.encodeLE_decodeLE .w128 hck1l] :
      ptsTo (rcBuf + BitVec.ofNat 64 oldChs.length * 0x68#64 + 88#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (ckBs.drop 16))) =
        ptsTo (elemPtr + 88#64) .full (ckBs.drop 16))
  ipm have he72All consuming [he72w, he88w] by
    Entails.of_eq (by rw [show elemPtr + 88#64 = (elemPtr + 72#64) + 16#64 by bv_omega, ptsTo_join_16_16 hckBs] :
      (ptsTo (elemPtr + 72#64) .full (ckBs.take 16) ∗ ptsTo (elemPtr + 88#64) .full (ckBs.drop 16)) = ptsTo (elemPtr + 72#64) .full ckBs)
  ipm have hckAtElem consuming [hwandCk, he72All] by sepImp_mp _ _
  let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
  ipm have hchOut consuming [he0w, he8w, he16w, hnbBs, hnbBlk, he24w, he32w, he48w, he64w, hckAtElem] by
    pack_protoChain_newRc m.Block elemPtr newBuf sm.senderRatchetKey recvCk helem_bnd hser33 hnb_nz hnb_bnd
  ipm have hslApp consuming [hsl, hchOut] by
    protoChainSlice_append_singleton m.Block oldChs rcBuf newCh (by omega)
  v5_ipm_do prog_enter
  td_step_ops
  ipm update hu432 from hyp hu432
  ipm update hr8 consuming [h8_nb] by u_reclaim8 (ab 0 + 8#64) newBuf
  ipm have hu0_16 consuming [hu0_8, hr8] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
  ipm update hr400 consuming [hck0] by ptsTo_reclaim_len 16 hck0l
  ipm update hr416 consuming [hck1] by ptsTo_reclaim_len 16 hck1l
  ipm have hu400_32 consuming [hr400, hr416] by u_merge_ab (ab 0) 400 16 16 416
  ipm update hserUn consuming [hserBs] by ptsTo_reclaim_len 33 hser33
  td_free serPtr, 33, pa4, sa4, [hserUn, hserBlk, hheap], hserNz
  let appendedChs := oldChs ++ [newCh]
  have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by simp [appendedRcs, appendedChs, oldChs, newCh]
  have happ_len : appendedChs.length = oldChs.length + 1 := by simp [appendedChs]
  have hdrop_map : (appendedRcs.drop (appendedRcs.length - 5)).map ProtoChainData.ofReceiverChain =
      appendedChs.drop (appendedChs.length - 5) := by
    rw [List.map_drop, happ_map, show appendedChs.length = appendedRcs.length by simp [appendedChs, appendedRcs, oldChs]]
  ipm have hlen consuming [hlen] by
    Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 72#64) .full (leBytes64 w)) (by
      rw [happ_len]; bv_omega : BitVec.ofNat 64 oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length))
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  by_cases hle5 : appendedChs.length ≤ 5
  · rw [show (BitVec.ofNat 64 appendedChs.length).ult 6#64 = true by
      rw [BitVec.ult, decide_eq_true_eq, ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega]
    simp only [↓reduceIte]
    ipm have hunRem consuming [hunRem] by
      Entails.of_eq (congrArg (fun n => ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * n)) (104 * (rcCap - n))) happ_len.symm)
    ipm have hvecOut consuming [hcap, hbuf, hlen, hslApp, hunRem, hblk] by
      pack_vecProtoChain_ab0 m.Block ab hab rcCap rcBuf appendedChs (by omega) hc63 h104 hbnz hbal hbbnd (by omega)
    have hvec_eq : appendedChs = (appendedRcs.drop (appendedRcs.length - 5)).map .ofReceiverChain := by
      rw [hdrop_map, Nat.sub_eq_zero_of_le hle5, List.drop_zero]
    ipm have hvecOut consuming [hvecOut] by Entails.of_eq (congrArg (VecProtoChainOwn m.Block (ab 0 + 56#64) .full) hvec_eq)
    ipm have hu320_704 consuming [hu320, hu400_32] by u_merge_ab (ab 0) 320 80 32 400
    ipm have hu320_704 consuming [hu320_704, hu432] by u_merge_ab (ab 0) 320 112 592 432
    ipm goal apply by (td_blk78_ok (ctx := ctx) (m := m) (pops := pops) ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
      rk2 pad4 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2 hpad4)
    ipm goal split left [hu0_16]; · ipm frame
    ipm goal split left [h16]; · ipm frame
    ipm goal split left [hu20_8]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hvecOut]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hrk2p]; · ipm frame
    ipm goal split left [hmfj]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hpc]; · ipm frame
    ipm goal split left [hpad4p]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_704]; · ipm frame
    ipm goal split left [hnp]; · ipm frame
    ipm goal split left [hns]; · ipm frame
    ipm goal split left [hu1088]; · ipm frame
    ipm goal split left [hrck0]; · ipm frame
    ipm goal split left [hrck1]; · ipm frame
    ipm goal split left [hsck0]; · ipm frame
    ipm goal split left [hsck1]; · ipm frame
    ipm goal split left [hu1280]; · ipm frame
    ipm intro [hb0_32, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, _]
    ipm have hk24 consuming [hk24] by hK72
    ipm goal apply hyp hk24; ipm frame
  · rw [show (BitVec.ofNat 64 appendedChs.length).ult 6#64 = false by
      rw [BitVec.ult, decide_eq_false_iff_not, ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_enter
    td_step_ops
    ipm have [hu432a, hu504] consuming [hu432] by u_split_ab (ab 0) 432 72 520 504
    ipm have hu400_104 consuming [hu400_32, hu432a] by u_merge_ab (ab 0) 400 32 72 432
    ipm have [hu1280_96, hu1376] consuming [hu1280] by u_split_ab (ab 0) 1280 96 32 1376
    ipm have hunRem consuming [hunRem] by
      Entails.of_eq (congrArg (fun n => ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * n)) (104 * (rcCap - n))) happ_len.symm)
    ipm goal apply by (td_blk76_loop_ok E ab retPost tailPost hab
      (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0))
      smPtr sretPtr statePtr rcCap rcBuf pa4 sa4 hc63 h104 hbnz hbal hbbnd
      (appendedChs.length - 6) appendedChs (by omega) (by omega))
    ipm goal split left [hcap]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hbuf]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hlen]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hslApp]; · ipm frame
    ipm goal split left [hunRem]; · ipm frame
    ipm goal split left [hblk]; · ipm frame
    ipm goal split left [hu400_104]; · ipm frame
    ipm goal split left [hu1280_96]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hvecOut, hu400_104, hu1280_96, hheap]
    ipm have hvecOut consuming [hvecOut] by Entails.of_eq (congrArg (VecProtoChainOwn m.Block (ab 0 + 56#64) .full) hdrop_map.symm)
    ipm have hu320_704 consuming [hu320, hu400_104] by u_merge_ab (ab 0) 320 80 104 400
    ipm have hu320_704 consuming [hu320_704, hu504] by u_merge_ab (ab 0) 320 184 520 504
    ipm have hu1280_128 consuming [hu1280_96, hu1376] by u_merge_ab (ab 0) 1280 96 32 1376
    ipm goal apply by (td_blk78_ok (ctx := ctx) (m := m) (pops := pops) ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
      rk2 pad4 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2 hpad4)
    ipm goal split left [hu0_16]; · ipm frame
    ipm goal split left [h16]; · ipm frame
    ipm goal split left [hu20_8]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hvecOut]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hrk2p]; · ipm frame
    ipm goal split left [hmfj]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hpc]; · ipm frame
    ipm goal split left [hpad4p]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_704]; · ipm frame
    ipm goal split left [hnp]; · ipm frame
    ipm goal split left [hns]; · ipm frame
    ipm goal split left [hu1088]; · ipm frame
    ipm goal split left [hrck0]; · ipm frame
    ipm goal split left [hrck1]; · ipm frame
    ipm goal split left [hsck0]; · ipm frame
    ipm goal split left [hsck1]; · ipm frame
    ipm goal split left [hu1280_128]; · ipm frame
    ipm intro [hb0_32, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, _]
    ipm have hk24 consuming [hk24] by hK72
    ipm goal apply hyp hk24; ipm frame

private theorem td_blk52_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 pad4 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hpad4 : pad4.length = 4)
    (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr }
    (ptsToUninit (ab 0) 28 ∗ ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 80#64) .full (some oldSc) ∗
      ptsToUninit (ab 0 + 184#64) 32 ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToUninit (ab 0 + 224#64) 4 ∗ ptsTo (ab 0 + 228#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 320#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 400#64) .full (.ok (rk2, sendCk)) ∗
      ptsToUninit (ab 0 + 472#64) 504 ∗
      ptsTo (ab 0 + 976#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 992#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 996#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1012#64) 12 ∗
      ptsTo (ab 0 + 1024#64) .full newPub.bytes.toList ∗ ptsTo (ab 0 + 1056#64) .full newPriv.bytes.toList ∗
      (|==> ptsToUninit (ab 0 + 1088#64) 128) ∗
      ptsTo (ab 0 + 1216#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1232#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1248#64) 160 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        ((|==> ptsToUninit (ab 0) 32) ∗
          TdBlk24Core { tr with ratchet := rs' } recvCk,
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 52 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 976#64),
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  intro newRc appendedRcs prevCtr rs'
  ipm enter as [hu0_28, hmt, hrcs, hosc, hu184, hmfj, hu224, hpad4p, hpqr, hlik, hrik, hu320, hcc2, hu472, h976, h992, h996, hu1012, hnp, hns, hu1088, h1216, h1232, hu1248, hsmPk, hheap, hk24]
  ipm have ⟨pure K52, pure hK52, hk24⟩ consuming [hk24] by hide_hyp
  let sckb := keyToBytes32 sendCk.key
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  ipm have [pure _hrk2, hcct, hrk2a, hrk2b, hrk2c, hrk2d, hsckT, hsckM, hsckD] consuming [hcc2] by
    unfold_cc_ok_ab0 m.Block ab rk2 sendCk
  dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
  ipm have [pure _h1, ho80, [pure _h2, ho84pk, [pure _h4, ho116]], [pure _h5, ho148, ho180]] from hyp hosc
  ipm have [pure _h3, ho84] consuming [ho84pk] by
    (Entails.rfl : PublicKeyAt (ab 0 + 80#64 + 4#64) .full oldSc.ratchetKey.publicKey ⊢
      ⌜(ab 0 + 80#64 + 4#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 80#64 + 4#64) .full oldSc.ratchetKey.publicKey.bytes.toList)
  ipm have ho84 consuming [ho84] by Entails.of_eq (by rw [ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl] : ptsTo (ab 0 + 80#64 + 4#64) .full _ = ptsTo (ab 0 + 84#64) .full _)
  ipm have ho116 consuming [ho116] by Entails.of_eq (by rw [ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl, ab_add (ab 0) (a := 84) (b := 32) (c := 116) rfl] : ptsTo (ab 0 + 80#64 + 4#64 + 32#64) .full _ = ptsTo (ab 0 + 116#64) .full _)
  ipm have ho148 consuming [ho148] by Entails.of_eq (by rw [ab_add (ab 0) (a := 80) (b := 68) (c := 148) rfl] : ptsTo (ab 0 + 80#64 + 68#64) .full _ = ptsTo (ab 0 + 148#64) .full _)
  ipm have ho180 consuming [ho180] by Entails.of_eq (by rw [ab_add (ab 0) (a := 80) (b := 68) (c := 148) rfl, ab_add (ab 0) (a := 148) (b := 32) (c := 180) rfl] : ptsTo (ab 0 + 80#64 + 68#64 + 32#64) .full _ = ptsTo (ab 0 + 180#64) .full _)
  ipm have [hu184a, hu188r] consuming [hu184] by u_split_ab (ab 0) 184 4 28 188
  ipm have [hu188, hu196r] consuming [hu188r] by u_split_ab (ab 0) 188 8 20 196
  ipm have [hu196, hu212] consuming [hu196r] by u_split_ab (ab 0) 196 16 4 212
  ipm have [hu1248a, hu1264r] consuming [hu1248] by u_split_ab (ab 0) 1248 16 144 1264
  ipm have [hu1264, hu1280] consuming [hu1264r] by u_split_ab (ab 0) 1264 16 128 1280
  have hrk2cl : ((rk2.drop 12).take 16).length = 16 := by simp [hrk2]
  have hsckTl : (sckb.take 16).length = 16 := by simp [hsck32]
  have hsckDl : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111111 to h1248w
  ipm ctx rename H11111 to h1264w
  ipm ctx rename H1111 to h196w
  ipm ctx rename H111 to hpcw
  ipm ctx rename H11 to h212w
  ipm ctx rename H1 to h184w
  ipm ctx rename H to h188w
  ipm have h1248w consuming [h1248w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hsckDl] : ptsTo (ab 0 + 1248#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (sckb.drop 20 ++ leBytes32 sendCk.index))) = ptsTo (ab 0 + 1248#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index))
  ipm have h1264w consuming [h1264w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hsckTl] : ptsTo (ab 0 + 1264#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (sckb.take 16))) = ptsTo (ab 0 + 1264#64) .full (sckb.take 16))
  ipm have h196w consuming [h196w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hrk2cl] : ptsTo (ab 0 + 196#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((rk2.drop 12).take 16))) = ptsTo (ab 0 + 196#64) .full ((rk2.drop 12).take 16))
  ipm have hpcw consuming [hpcw] by Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 224#64) .full (leBytes32 w)) (prevCtr_select_eq oldSc.chainKey.index))
  ipm have h188w consuming [h188w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 184) (b := 4) (c := 188) rfl] : ptsTo (ab 0 + 188#64) .full _ = ptsTo (ab 0 + 184#64 + 4#64) .full _)
  ipm have h196w consuming [h196w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 184) (b := 12) (c := 196) rfl] : ptsTo (ab 0 + 196#64) .full _ = ptsTo (ab 0 + 184#64 + 12#64) .full _)
  ipm have h212w consuming [h212w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 184) (b := 28) (c := 212) rfl] : ptsTo (ab 0 + 212#64) .full _ = ptsTo (ab 0 + 184#64 + 28#64) .full _)
  ipm have hrk2At184 consuming [h184w, h188w, h196w, h212w] by join_rk32_at (ab 0 + 184#64) rk2 hrk2
  ipm update hr80 consuming [ho80] by u_reclaim4 (ab 0 + 80#64) _
  ipm update hr84 consuming [ho84] by ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length
  ipm update hr116 consuming [ho116] by ptsTo_reclaim_len 32 oldSc.ratchetKey.privateKey.bytes.toList_length
  ipm update hr148 consuming [ho148] by ptsTo_reclaim_len (bs := keyToBytes32 oldSc.chainKey.key) 32 (by simp [keyToBytes32])
  ipm update hr180 consuming [ho180] by u_reclaim4 (ab 0 + 180#64) _
  ipm have hu80_104 consuming [hr80, hr84] by u_merge_ab (ab 0) 80 4 32 84
  ipm have hu80_104 consuming [hu80_104, hr116] by u_merge_ab (ab 0) 80 36 32 116
  ipm have hu80_104 consuming [hu80_104, hr148] by u_merge_ab (ab 0) 80 68 32 148
  ipm have hu80_104 consuming [hu80_104, hr180] by u_merge_ab (ab 0) 80 100 4 180
  ipm update hr400 consuming [hcct] by u_reclaim4 (ab 0 + 400#64) _
  ipm update hr404 consuming [hrk2a] by u_reclaim4 (ab 0 + 404#64) _
  ipm update hr408 consuming [hrk2b] by u_reclaim8 (ab 0 + 408#64) _
  ipm update hr416 consuming [hrk2c] by ptsTo_reclaim_len 16 hrk2cl
  ipm have hu400_32 consuming [hr400, hr404] by u_merge_ab (ab 0) 400 4 4 404
  ipm have hu400_32 consuming [hu400_32, hr408] by u_merge_ab (ab 0) 400 8 8 408
  ipm have hu400_32 consuming [hu400_32, hr416] by u_merge_ab (ab 0) 400 16 16 416
  ipm update hr432 consuming [hrk2d] by u_reclaim4 (ab 0 + 432#64) _
  ipm update hr436 consuming [hsckT] by ptsTo_reclaim_len 16 hsckTl
  ipm update hr452 consuming [hsckM] by u_reclaim4 (ab 0 + 452#64) _
  ipm update hr456 consuming [hsckD] by ptsTo_reclaim_len 16 hsckDl
  ipm have hu432_40 consuming [hr432, hr436] by u_merge_ab (ab 0) 432 4 16 436
  ipm have hu432_40 consuming [hu432_40, hr452] by u_merge_ab (ab 0) 432 20 4 452
  ipm have hu432_40 consuming [hu432_40, hr456] by u_merge_ab (ab 0) 432 24 16 456
  ipm have h992 consuming [h992] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 976) (b := 16) (c := 992) rfl] : ptsTo (ab 0 + 992#64) .full _ = ptsTo (ab 0 + 976#64 + 16#64) .full _)
  ipm have h996 consuming [h996] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 976) (b := 20) (c := 996) rfl] : ptsTo (ab 0 + 996#64) .full _ = ptsTo (ab 0 + 976#64 + 20#64) .full _)
  ipm have hck976 consuming [h976, h992, h996] by pack_ck36_at (ab 0 + 976#64) recvCk (ab0_off_bound hab (off := 976) (len := 36) (by omega))
  ipm update hu1088 from hyp hu1088
  td_exec 27, 13, 1, 2, (E.pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1), publicKeySerializeSpec, [hsmPk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, by omega, by omega⟩
    ipm frame
  ipm intro pure serPtr; ipm intro pure serLen
  ipm intro [hsmPk, hbox, hheap]
  ipm have [pure hserP, hserBack] consuming [hbox] by
    (Entails.rfl : BoxSliceRegsOwn m.Block serPtr serLen sm.senderRatchetKey.serialize ⊢ _)
  rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩; rw [hser33] at hserLen hserBnd
  ipm have [hserBs, hserBlk] consuming [hserBack] by
    Entails.of_eq (by rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] :
      (if sm.senderRatchetKey.serialize.length = 0 then emp
        else ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr sm.senderRatchetKey.serialize.length) =
      (ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33))
  subst hserLen
  ipm have [hu0_8, hu8r] consuming [hu0_28] by u_split_0 (ab 0) 8 20
  ipm have [hu8_8, hu16r] consuming [hu8r] by u_split_ab (ab 0) 8 8 12 16
  ipm have [hu16_4, hu20_8] consuming [hu16r] by u_split_ab (ab 0) 16 4 8 20
  td_step_ops
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to h16w
  ipm have h16w consuming [h16w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0)))
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to h0w
  ipm have h0w consuming [h0w] by Entails.of_eq (rfl : _ = ptsTo (ab 0) .full (leBytes64 serPtr))
  td_noalloc
  td_step_ops
  td_exec 30, 6, 2, 1, (E.allocOk 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)), tdAllocSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
    ipm frame
  ipm intro pure newBuf; ipm intro [pure hnbP, hnbUn, hnbBlk, hheap]
  rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
  dsimp only [List.getElem?_cons_zero, Option.getD_some] at hnb_nz hnb_bnd
  ipm have hnbUn consuming [hnbUn] by Entails.of_eq (rfl : _ = ptsToUninit newBuf 33)
  ipm have hnbBlk consuming [hnbBlk] by Entails.of_eq (rfl : _ = m.Block newBuf 33)
  td_step_ops
  rw [show (newBuf == 0#64) = false by simp only [beq_eq_false_iff_ne, ne_eq]; exact hnb_nz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to h8w
  ipm have h8w consuming [h8w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 8#64) .full (leBytes64 newBuf))
  ipm update hu0_8 consuming [h0w] by u_reclaim8 (ab 0) serPtr
  td_exec 11, 8, 3, 1, (E.memcpyOk .full sm.senderRatchetKey.serialize), memcpyUninitSpec, [hnbUn, hserBs] by
    ipm goal split left []; · ipm goal pure; exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
    ipm frame
  ipm intro pure _mc; ipm intro [hnbBs, hserBs, pure _hmcEq]
  ipm have hnbBs consuming [hnbBs] by Entails.of_eq (rfl : _ = ptsTo newBuf .full sm.senderRatchetKey.serialize)
  ipm have hserBs consuming [hserBs] by Entails.of_eq (rfl : _ = ptsTo serPtr .full sm.senderRatchetKey.serialize)
  dsimp only [wpOps]
  v5_ipm_do prog_term
  v5_ipm_do prog_enter
  td_step_ops
  td_sret 35, 1, 1, (E.pext.chain_key_to_pb_ok (ab 0 + 400#64) (ab 0 + 976#64) .full recvCk (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)), chainKeyToPbSpec, [hu400_32, hck976, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, ab0_off_bound hab (off := 400) (len := 32) (by omega), by omega, by omega⟩
    ipm frame
  ipm intro [hckPb, hck976, hheap]
  dsimp only [ChainKeyAt, ptsToU32]
  ipm have [pure _h976b, hk976, hi976] from hyp hck976
  ipm have hi976 consuming [hi976] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 32) (c := 1008) rfl] : ptsTo (ab 0 + 976#64 + 32#64) .full _ = ptsTo (ab 0 + 1008#64) .full _)
  dsimp only [VecProtoChainOwn]
  ipm have ⟨pure rcCap, pure rcBuf, pure hrcP, hrcCap, hrcBuf, hrcLen, hrcBack⟩ from hyp hrcs
  rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
  let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hold_eq : oldChs = tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain := rfl
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  ipm have hrcBack consuming [hrcBack] by
    Entails.of_eq (by simp only [↓reduceIte]; rfl :
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) ∗
        (if (Dfrac.full : Dfrac) = .full then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)) (104 * (rcCap - (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)) ∗ m.Block rcBuf (104 * rcCap) else emp)) =
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗ m.Block rcBuf (104 * rcCap)))
  ipm have hrcBuf consuming [hrcBuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl] : ptsToU64 (ab 0 + 56#64 + 8#64) .full rcBuf = ptsToU64 (ab 0 + 64#64) .full rcBuf)
  ipm have hrcLen consuming [hrcLen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 16) (c := 72) rfl] : ptsToU64 (ab 0 + 56#64 + 16#64) .full _ = ptsToU64 (ab 0 + 72#64) .full _)
  let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
  let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
  ipm have hb432 consuming [hu432_40, hu472, hk976, hi976, hu1012] by
    (show (ptsToUninit (ab 0 + 432#64) 40 ∗ ptsToUninit (ab 0 + 472#64) 504 ∗
        ptsTo (ab 0 + 976#64) .full (keyToBytes32 recvCk.key) ∗
        ptsTo (ab 0 + 1008#64) .full (leBytes32 recvCk.index) ∗
        ptsToUninit (ab 0 + 1012#64) 12) ⊢ |==> ptsToUninit (ab 0 + 432#64) 592 by
      ipm enter as [h1, h2, h3, h4, h5]
      ipm update h3 consuming [h3] by ptsTo_reclaim_len (bs := keyToBytes32 recvCk.key) 32 (by simp [keyToBytes32])
      ipm update h4 consuming [h4] by u_reclaim4 (ab 0 + 1008#64) _
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 432 40 504 472
      ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 432 544 32 976
      ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 432 576 4 1008
      ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 432 580 12 1012
      ipm update intro; ipm goal exact ha)
  dsimp only [ptsToU64]
  td_step_ops
  by_cases hlt_c : oldChs.length < rcCap
  · have hcnz : rcCap ≠ 0 := by omega
    ipm have [hsl, hun, hblk] consuming [hrcBack] by
      Entails.of_eq (by simp only [hcnz, ↓reduceIte] :
        (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗ m.Block rcBuf (104 * rcCap)) =
        (ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗ m.Block rcBuf (104 * rcCap)))
    rw [show (BitVec.ofNat 64 oldChs.length != BitVec.ofNat 64 rcCap) = true by
      simp only [bne_iff_ne, ne_eq]; intro h
      have ht := congrArg BitVec.toNat h
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega]
    simp only [↓reduceIte]
    ipm goal apply by (td_blk72_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr rcBuf
      tr sm newPub newPriv rk2 pad4 sendCk recvCk prevCtr rcCap pa3 sa3 hrk2 hpad4 hserNz hnb_nz (by omega)
      (by omega) hcap63 h104 hbnz hbal hbbnd)
    ipm goal split left [hu0_8]; · ipm frame
    ipm goal split left [h8w]; · ipm frame
    ipm goal split left [h16w]; · ipm frame
    ipm goal split left [hu20_8]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hrcCap]; · ipm frame
    ipm goal split left [hrcBuf]; · ipm frame
    ipm goal split left [hrcLen]; · ipm frame
    ipm goal split left [hsl]; · ipm frame
    ipm goal split left [hun]; · ipm frame
    ipm goal split left [hblk]; · ipm frame
    ipm goal split left [hckPb]; · ipm frame
    ipm goal split left [hnbBs]; · ipm frame
    ipm goal split left [hnbBlk]; · ipm frame
    ipm goal split left [hserBs]; · ipm frame
    ipm goal split left [hserBlk]; · ipm frame
    ipm goal split left [hu80_104]; · ipm frame
    ipm goal split left [hrk2At184]; · ipm frame
    ipm goal split left [hmfj]; · ipm frame
    ipm goal split left [hpcw]; · ipm frame
    ipm goal split left [hpad4p]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320]; · ipm frame
    ipm goal split left [hb432]; · ipm frame
    ipm goal split left [hnp]; · ipm frame
    ipm goal split left [hns]; · ipm frame
    ipm goal split left [hu1088]; · ipm frame
    ipm goal split left [h1216]; · ipm frame
    ipm goal split left [h1232]; · ipm frame
    ipm goal split left [h1248w]; · ipm frame
    ipm goal split left [h1264w]; · ipm frame
    ipm goal split left [hu1280]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hb0_32, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hheap]
    ipm have hk24 consuming [hk24] by hK52
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ pa3
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ sa3
    ipm goal apply hyp hk24
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame
  · have heq_c : oldChs.length = rcCap := by dsimp only [oldChs] at hlt_c ⊢; omega
    rw [show (BitVec.ofNat 64 oldChs.length != BitVec.ofNat 64 rcCap) = false by
      rw [heq_c]; simp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrcCap_le : rcCap ≤ 1000 := by omega
    ipm have hrcBuf consuming [hrcBuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl] : ptsTo (ab 0 + 64#64) .full (leBytes64 rcBuf) = ptsTo (ab 0 + 56#64 + 8#64) .full (leBytes64 rcBuf))
    have hgrowIn : (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢
        ∃ₛ (usedBs : List (BitVec 8)) (B_used : SepProp),
          ⌜usedBs.length = 104 * oldChs.length ∧
            ∀ dst : BitVec 64, dst.toNat + 104 * oldChs.length ≤ 2 ^ 64 →
              (ptsTo dst .full usedBs ∗ B_used ⊢ ProtoChainSliceOwn m.Block dst .full oldChs)⌝ ∗
          (if rcCap = 0 then emp else ptsTo rcBuf .full usedBs ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
            m.Block rcBuf (104 * rcCap)) ∗ B_used := by
      by_cases hcz : rcCap = 0
      · have hold_nil : oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hcz, ↓reduceIte]; ipm enter; ipm goal exists []; ipm goal exists emp
        ipm goal split left []; · ipm goal pure; exact ⟨by simp [hold_nil], fun dst _ => by rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
        ipm frame
      · simp only [hcz, ↓reduceIte]; ipm enter as [hsl, hun, hblk]
        ipm have ⟨pure usedBs, pure B_used, pure huP, husedBs, hB_used⟩ consuming [hsl] by
          ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf
        rcases huP with ⟨husedLen, hpack_used⟩
        ipm have hun consuming [hun] by Entails.of_eq (by rw [← husedLen, show 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length by omega] : ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) = ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length))
        ipm goal exists usedBs; ipm goal exists B_used
        ipm goal split left []; · ipm goal pure; exact ⟨husedLen, hpack_used⟩
        ipm frame
    ipm have ⟨pure usedBs, pure B_used, pure husedP, hgrowBack, hB_used⟩ consuming [hrcBack] by hgrowIn
    rcases husedP with ⟨husedLen, hpack_used⟩
    v5_ipm_do prog_enter
    td_step_ops
    td_exec 36, 4, 1, 0, (E.pext.grow_one_chain_ok (ab 0 + 56#64) rcBuf rcCap usedBs pa3 sa3 hrcCap_le), rawVecGrowOneSpec, [hrcCap, hrcBuf, hgrowBack, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 56) (len := 16) (by omega),
          by decide, by omega, by omega, by omega, by omega⟩
      · dsimp only [ptsToU64]; ipm frame
    ipm intro ⟨pure newCap, pure newBufG, pure pa4, pure sa4, pure hgp, hcapG, hbufG, husedG, hunG, hblkG, hheap⟩
    rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
    ipm have hbufG consuming [hbufG] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64) rfl] : ptsToU64 (ab 0 + 56#64 + 8#64) .full newBufG = ptsToU64 (ab 0 + 64#64) .full newBufG)
    ipm have hslG consuming [husedG, hB_used] by hpack_used newBufG (by omega)
    ipm have hunG consuming [hunG] by Entails.of_eq (by rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega] : ptsToUninit (newBufG + BitVec.ofNat 64 usedBs.length) (104 * newCap - usedBs.length) = ptsToUninit (newBufG + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (newCap - oldChs.length)))
    td_step_ops
    ipm goal apply by (td_blk72_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr newBufG
      tr sm newPub newPriv rk2 pad4 sendCk recvCk prevCtr newCap pa4 sa4 hrk2 hpad4 hserNz hnb_nz (by omega)
      (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd')
    ipm goal split left [hu0_8]; · ipm frame
    ipm goal split left [h8w]; · ipm frame
    ipm goal split left [h16w]; · ipm frame
    ipm goal split left [hu20_8]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hcapG]; · ipm frame
    ipm goal split left [hbufG]; · ipm frame
    ipm goal split left [hrcLen]; · ipm frame
    ipm goal split left [hslG]; · ipm frame
    ipm goal split left [hunG]; · ipm frame
    ipm goal split left [hblkG]; · ipm frame
    ipm goal split left [hckPb]; · ipm frame
    ipm goal split left [hnbBs]; · ipm frame
    ipm goal split left [hnbBlk]; · ipm frame
    ipm goal split left [hserBs]; · ipm frame
    ipm goal split left [hserBlk]; · ipm frame
    ipm goal split left [hu80_104]; · ipm frame
    ipm goal split left [hrk2At184]; · ipm frame
    ipm goal split left [hmfj]; · ipm frame
    ipm goal split left [hpcw]; · ipm frame
    ipm goal split left [hpad4p]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320]; · ipm frame
    ipm goal split left [hb432]; · ipm frame
    ipm goal split left [hnp]; · ipm frame
    ipm goal split left [hns]; · ipm frame
    ipm goal split left [hu1088]; · ipm frame
    ipm goal split left [h1216]; · ipm frame
    ipm goal split left [h1232]; · ipm frame
    ipm goal split left [h1248w]; · ipm frame
    ipm goal split left [h1264w]; · ipm frame
    ipm goal split left [hu1280]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hb0_32, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hheap]
    ipm have hk24 consuming [hk24] by hK52
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ pa4
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ sa4
    ipm goal apply hyp hk24
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame

private theorem td_blk46_ok
    (sretPtr smPtr statePtr : BitVec 64) (msgType32 : BitVec 32)
    (err : SignalProtocolError) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
      SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full err ∗
      ptsToUninit (ab 0 + 688#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 32 ∗ m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗ ptsToUninit (ab 0 + 232#64) 24 ∗
        ptsToUninit (ab 0 + 320#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40 ∗
        ptsToUninit (ab 0 + 408#64) 48 ∗ ptsToUninit (ab 0 + 688#64) 32 ∗
        ptsToUninit (ab 0 + 832#64) 32) -∗ retPost [])) ⊢
    tdWP 46 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hsret, hmt, hrcs, hpqr, hu320, hu360, herr, hu688_32, hu832_32, hheap, hret]
  ipm have ⟨pure w0, pure tail40, pure hp, hw0, ht40p, hwand⟩ consuming [herr] by
    speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 408#64) (dst := sretPtr) (err := err) hsret48
  rcases hp with ⟨ht40, hw0_ne⟩
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hm4 : ((tail40.drop 16).take 4).length = 4 := by simp [ht40]
  have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
  have he4 : (tail40.drop 36).length = 4 := by simp [ht40]
  ipm have ht40p consuming [ht40p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl] : ptsTo (ab 0 + 408#64 + 8#64) .full tail40 = ptsTo (ab 0 + 416#64) .full tail40)
  ipm have [hb0p, hm4p, hc16p, he4p] consuming [ht40p] by
    Entails.of_eq (ptsTo_split4 (p := ab 0 + 416#64) (bs := tail40) 16 4 16 (by omega) (by omega))
  ipm have hm4p consuming [hm4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 16) (c := 432) rfl] : ptsTo (ab 0 + 416#64 + 16#64) .full ((tail40.drop 16).take 4) = ptsTo (ab 0 + 432#64) .full ((tail40.drop 16).take 4))
  ipm have hc16p consuming [hc16p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 20) (c := 436) rfl] : ptsTo (ab 0 + 416#64 + 20#64) .full ((tail40.drop 20).take 16) = ptsTo (ab 0 + 436#64) .full ((tail40.drop 20).take 16))
  ipm have he4p consuming [he4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 36) (c := 452) rfl] : ptsTo (ab 0 + 416#64 + 36#64) .full (tail40.drop 36) = ptsTo (ab 0 + 452#64) .full (tail40.drop 36))
  ipm have hm4p consuming [hm4p] by ptsTo_as_le32 (ab 0 + 432#64) hm4
  ipm have he4p consuming [he4p] by ptsTo_as_le32 (ab 0 + 452#64) he4
  dsimp only [ptsToU64, ptsToU32]
  ipm have [hu688, hu704] consuming [hu688_32] by u_split_ab (ab 0) 688 16 16 704
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h704w
  ipm ctx rename H to h688w
  ipm have h688w consuming [h688w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hc16] : ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail40.drop 20).take 16))) = ptsTo (ab 0 + 688#64) .full ((tail40.drop 20).take 16))
  ipm have h704w consuming [h704w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hb0] : ptsTo (ab 0 + 704#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail40.take 16))) = ptsTo (ab 0 + 704#64) .full (tail40.take 16))
  rw [show (w0 + 2#64 != 0#64) = true by simp only [bne_iff_ne, ne_eq]; intro h; exact hw0_ne (by bv_omega)]
  simp only [↓reduceIte]
  ipm goal apply by (td_blk12_ok E ab retPost tailPost sretPtr w0
    (BitVec.zeroExtend 64 (word32OfBytesLE ((tail40.drop 16).take 4) 0))
    (BitVec.zeroExtend 64 (word32OfBytesLE (tail40.drop 36) 0))
    tail40 chs pqrBs pa sa ht40
    (by rw [zext64_trunc32, le32_word32 hm4])
    (by rw [zext64_trunc32, le32_word32 he4]))
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand]; · ipm frame
  ipm goal split left [hrcs]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu320]; · ipm frame
  ipm goal split left [hu360]; · ipm frame
  ipm goal split left [h688w]; · ipm frame
  ipm goal split left [h704w]; · ipm frame
  ipm goal split left [hu832_32]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [hpoll, hheap, hu56, hu232, hu320, hu360, hu688_32, hu832_32]
  ipm update hr28 consuming [hmt] by u_reclaim4 (ab 0 + 28#64) msgType32
  ipm update hr408 consuming [hw0] by u_reclaim8 (ab 0 + 408#64) w0
  ipm update hr416 consuming [hb0p] by ptsTo_reclaim_len 16 hb0
  ipm update hr432 consuming [hm4p] by u_reclaim4 (ab 0 + 432#64) _
  ipm update hr436 consuming [hc16p] by ptsTo_reclaim_len 16 hc16
  ipm update hr452 consuming [he4p] by u_reclaim4 (ab 0 + 452#64) _
  ipm have hu408 consuming [hr408, hr416] by u_merge_ab (ab 0) 408 8 16 416
  ipm have hu408 consuming [hu408, hr432] by u_merge_ab (ab 0) 408 24 4 432
  ipm have hu408 consuming [hu408, hr436] by u_merge_ab (ab 0) 408 28 16 436
  ipm have hu408 consuming [hu408, hr452] by u_merge_ab (ab 0) 408 44 4 452
  ipm goal apply hyp hret; ipm frame

section
set_option maxHeartbeats 800000

private theorem td_blk45_to_24_ok
    (hab : TdHab ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 28 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rs' : RatchetState) (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa'⌝ -∗
          (ptsToUninit sretPtr 48 ∗ (|==> ptsToUninit (ab 0) 32) ∗
            ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
            ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
            TdBlk24Core { tr with ratchet := rs' } recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa' sa') -∗
          TdBlk24WP smPtr (BitVec.zeroExtend 64 (msgType32.truncate 32)) sretPtr statePtr recvCk))) ⊢
    TdBlk45WP smPtr msgType32 sretPtr statePtr := by
  ipm enter as [hsret, hu0_28, hu28, hrecv, hcnt, hu44, hsender, hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hcc1p, hb472, hu976, hsmPk, hcoins, hheap, hk]
  ipm have ⟨pure K45, pure hK45, hk⟩ consuming [hk] by hide_hyp
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  ipm have [pure hrk1, hcct, hrk1a, hrk1b, hrk1c, hrk1d, hrckT, hrckM, hrckD] consuming [hcc1p] by
    unfold_cc_ok_ab0 m.Block ab rk1 recvCk
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  ipm have [hu976a, hu992r] consuming [hu976] by u_split_ab (ab 0) 976 16 416 992
  ipm have [hu992, hu996r] consuming [hu992r] by u_split_ab (ab 0) 992 4 412 996
  ipm have [hu996, hu1012r] consuming [hu996r] by u_split_ab (ab 0) 996 16 396 1012
  ipm have [hu1012, hu1024r] consuming [hu1012r] by u_split_ab (ab 0) 1012 12 384 1024
  ipm have [hu1024, hu1040r] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 368 1040
  ipm have [hu1040, hu1056r] consuming [hu1040r] by u_split_ab (ab 0) 1040 16 352 1056
  ipm have [hu1056, hu1072r] consuming [hu1056r] by u_split_ab (ab 0) 1056 16 336 1072
  ipm have [hu1072, hu1088r] consuming [hu1072r] by u_split_ab (ab 0) 1072 16 320 1088
  ipm have [hu1088, hu1104r] consuming [hu1088r] by u_split_ab (ab 0) 1088 16 304 1104
  ipm have [hu1104, hu1184r] consuming [hu1104r] by u_split_ab (ab 0) 1104 80 224 1184
  ipm have [hu1184, hu1188r] consuming [hu1184r] by u_split_ab (ab 0) 1184 4 220 1188
  ipm have [hu1188, hu1196r] consuming [hu1188r] by u_split_ab (ab 0) 1188 8 212 1196
  ipm have [hu1196, hu1212r] consuming [hu1196r] by u_split_ab (ab 0) 1196 16 196 1212
  ipm have [hu1212, hu1216r] consuming [hu1212r] by u_split_ab (ab 0) 1212 4 192 1216
  ipm have [hu1216, hu1232r] consuming [hu1216r] by u_split_ab (ab 0) 1216 16 176 1232
  ipm have [hu1232, hu1248r] consuming [hu1232r] by u_split_ab (ab 0) 1232 16 160 1248
  ipm have [hu1248, hu1280r] consuming [hu1248r] by u_split_ab (ab 0) 1248 32 128 1280
  ipm have [hu1280, hu1296r] consuming [hu1280r] by u_split_ab (ab 0) 1280 16 112 1296
  ipm have [hu1296, hu1312] consuming [hu1296r] by u_split_ab (ab 0) 1296 16 96 1312
  v5_ipm_do prog_enter
  td_step_ops
  -- Stops right before store.w128(ab 0 + 400, 0#128) because 400..415 is split as [4, 4, 8]!
  ipm ctx rename H111111111111 to h1024w
  ipm ctx rename H11111111111 to h1188w
  ipm ctx rename H1111111111 to h1280w
  ipm ctx rename H111111111 to h1196w
  ipm ctx rename H11111111 to h1088w
  ipm ctx rename H1111111 to h1212w
  ipm ctx rename H111111 to h976w
  ipm ctx rename H11111 to hmtw
  ipm ctx rename H1111 to h996w
  ipm ctx rename H111 to h1184w
  ipm ctx rename H11 to h1216w
  ipm ctx rename H1 to h1232w
  ipm ctx rename H to h992w
  ipm have hmtw consuming [hmtw] by Entails.of_eq (rfl : _ = ptsToU32 (ab 0 + 28#64) .full (msgType32.truncate 32))
  ipm have h992w consuming [h992w] by Entails.of_eq (rfl : _ = ptsToU32 (ab 0 + 992#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0))
  ipm have h400_16 consuming [hcct, hrk1a, hrk1b] by
    Entails.of_eq (by
      rw [← sepConj_assoc,
          ptsTo_join_step (p := ab 0 + 400#64) (q := ab 0 + 404#64) (by simp [leBytes32]) (by simp [leBytes32]),
          ptsTo_join_step (p := ab 0 + 400#64) (q := ab 0 + 408#64) (by simp [leBytes32]) (by simp [leBytes32, leBytes64])] :
      (ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
        ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0))) =
        ptsTo (ab 0 + 400#64) .full ((leBytes32 0#32 ++ leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ++ leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0)))
  td_step_ops
  ipm ctx rename H1 to hz400
  ipm ctx rename H to hz416
  ipm update hu472_504 from hyp hb472
  ipm update hr400 consuming [hz400] by u_reclaim_enc (ab 0 + 400#64) .w128 _
  ipm update hr416 consuming [hz416] by u_reclaim_enc (ab 0 + 416#64) .w128 _
  ipm have hu400_32 consuming [hr400, hr416] by u_merge_ab (ab 0) 400 16 16 416
  ipm update hr432 consuming [hrk1d] by u_reclaim4 (ab 0 + 432#64) _
  ipm update hr436 consuming [hrckT] by ptsTo_reclaim_len 16 hrckTl
  ipm update hr452 consuming [hrckM] by u_reclaim4 (ab 0 + 452#64) _
  ipm update hr456 consuming [hrckD] by ptsTo_reclaim_len 16 hrckDl
  ipm have hu432_40 consuming [hr432, hr436] by u_merge_ab (ab 0) 432 4 16 436
  ipm have hu432_40 consuming [hu432_40, hr452] by u_merge_ab (ab 0) 432 20 4 452
  ipm have hu432_40 consuming [hu432_40, hr456] by u_merge_ab (ab 0) 432 24 16 456
  ipm update hr1024 consuming [h1024w] by u_reclaim_enc (ab 0 + 1024#64) .w128 _
  ipm have hu1024_32 consuming [hr1024, hu1040] by u_merge_ab (ab 0) 1024 16 16 1040
  ipm update hr1088 consuming [h1088w] by u_reclaim_enc (ab 0 + 1088#64) .w128 _
  ipm update hr1280 consuming [h1280w] by u_reclaim_enc (ab 0 + 1280#64) .w128 _
  ipm have h1188w consuming [h1188w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 1184) (b := 4) (c := 1188) rfl] : ptsTo (ab 0 + 1188#64) .full _ = ptsTo (ab 0 + 1184#64 + 4#64) .full _)
  ipm have h1196w consuming [h1196w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hrk1cl, ← ab_add (ab 0) (a := 1184) (b := 12) (c := 1196) rfl] : ptsTo (ab 0 + 1196#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((rk1.drop 12).take 16))) = ptsTo (ab 0 + 1184#64 + 12#64) .full ((rk1.drop 12).take 16))
  ipm have h1212w consuming [h1212w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 1184) (b := 28) (c := 1212) rfl] : ptsTo (ab 0 + 1212#64) .full _ = ptsTo (ab 0 + 1184#64 + 28#64) .full _)
  ipm have hrk1At1184 consuming [h1184w, h1188w, h1196w, h1212w] by join_rk32_at (ab 0 + 1184#64) rk1 hrk1
  ipm have h976w consuming [h976w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 (Val.encodeLE_length .w128 _), Val.encodeLE_decodeLE .w128 hrckTl] : ptsTo (ab 0 + 976#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.take 16))))) = ptsTo (ab 0 + 976#64) .full (rckb.take 16))
  ipm have h996w consuming [h996w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 (Val.encodeLE_length .w128 _), Val.encodeLE_decodeLE .w128 hrckDl] : ptsTo (ab 0 + 996#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.drop 20 ++ leBytes32 recvCk.index))))) = ptsTo (ab 0 + 996#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index))
  ipm have h1216w consuming [h1216w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hrckDl] : ptsTo (ab 0 + 1216#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.drop 20 ++ leBytes32 recvCk.index))) = ptsTo (ab 0 + 1216#64) .full (rckb.drop 20 ++ leBytes32 recvCk.index))
  ipm have h1232w consuming [h1232w] by Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hrckTl] : ptsTo (ab 0 + 1232#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (rckb.take 16))) = ptsTo (ab 0 + 1232#64) .full (rckb.take 16))
  td_exec 21, 6, 2, 1, (E.coinsFillOk dqTape (ab 0 + 400#64) nextPtr 32 tape), coinsFillUninitSpec, [hu400_32, hcoins] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, ab0_off_bound hab (off := 400) (len := 32) (by omega)⟩
    ipm frame
  ipm intro pure _cf; ipm intro [hraw, htapeCons, hcoinsNext]
  rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
  have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
  let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
  let cl := newPriv.bytes.toList
  let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
  have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  ipm have hraw consuming [hraw] by Entails.of_eq (congrArg (ptsTo (ab 0 + 400#64) .full) hdraw)
  ipm have hcoinsNext consuming [hcoinsNext] by
    Entails.of_eq (by rw [hmin] :
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) =
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))
  ipm ctx clear [htapeCons]
  ipm have [hb0, hb1_30, hb31] consuming [hraw] by
    Entails.of_eq (by rw [ptsTo_split_1_30_1 (ab 0 + 400#64) (tape.take 32) hraw32,
        ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl, ab_add (ab 0) (a := 400) (b := 31) (c := 431) rfl] :
      ptsTo (ab 0 + 400#64) .full (tape.take 32) =
        (ptsTo (ab 0 + 400#64) .full [(tape.take 32).getD 0 0#8] ∗
         ptsTo (ab 0 + 401#64) .full (((tape.take 32).drop 1).take 30) ∗
         ptsTo (ab 0 + 431#64) .full [(tape.take 32).getD 31 0#8]))
  td_step_ops
  -- Stops right before load.w128(ab 0 + 400) because 400..431 is split as [1, 30, 1]!
  ipm ctx rename H1 to hb0'
  ipm ctx rename H to hb31'
  ipm have hb0' consuming [hb0'] by Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 400#64) .full [b]) (and32_0xf8_clamp ((tape.take 32).getD 0 0#8)))
  ipm have hb31' consuming [hb31'] by Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 431#64) .full [b]) (insertBits_0_6_clamp ((tape.take 32).getD 31 0#8)))
  ipm have hcl400 consuming [hb0', hb1_30, hb31'] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 400) (b := 1) (c := 401) rfl,
        ← ab_add (ab 0) (a := 400) (b := 31) (c := 431) rfl, ← sepConj_assoc,
        clampScalar_merge_1_30_1 (ab 0 + 400#64) (tape.take 32) hraw32] :
      (ptsTo (ab 0 + 400#64) .full [(tape.take 32).getD 0 0#8 &&& 0xf8#8] ∗
        ptsTo (ab 0 + 401#64) .full (((tape.take 32).drop 1).take 30) ∗
        ptsTo (ab 0 + 431#64) .full [((tape.take 32).getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
        ptsTo (ab 0 + 400#64) .full cl)
  ipm have [hcl400a, hcl416] consuming [hcl400] by Entails.of_eq (ptsTo_split_16_16_ab0 (ab 0) cl hcl32 rfl)
  td_step_ops
  ipm ctx rename H1 to h1280c0
  ipm ctx rename H to h1296c1
  ipm have hcl1280 consuming [h1280c0, h1296c1] by
    (show (ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (cl.take 16))) ∗
        ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (cl.drop 16)))) ⊢
        ptsTo (ab 0 + 1280#64) .full cl by
      simp only [Val.encodeLE_decodeLE .w128 hcl_t, Val.encodeLE_decodeLE .w128 hcl_d]
      exact Entails.of_eq (by rw [← ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl, ptsTo_join_16_16 hcl32]))
  td_sret 22, 1, 1, (E.pext.private_key_derive_pub_ok (ab 0 + 1024#64) (ab 0 + 1280#64) .full cl), privateKeyDerivePubBytesSpec, [hu1024_32, hcl1280] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 1024) (len := 32) (by omega), ab0_off_bound hab (off := 1280) (len := 32) (by omega)⟩
    ipm frame
  ipm intro [hpub1024, hcl1280]
  ipm have [hcl1280a, hcl1296] consuming [hcl1280] by Entails.of_eq (ptsTo_split_16_16_ab0 (ab 0) cl hcl32 rfl)
  td_step_ops
  ipm ctx rename H1 to h1056c0
  ipm ctx rename H to h1072c1
  ipm have h1056All consuming [h1056c0, h1072c1] by
    (show (ptsTo (ab 0 + 1056#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (cl.take 16))) ∗
        ptsTo (ab 0 + 1072#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (cl.drop 16)))) ⊢
        ptsTo (ab 0 + 1056#64) .full cl by
      simp only [Val.encodeLE_decodeLE .w128 hcl_t, Val.encodeLE_decodeLE .w128 hcl_d]
      exact Entails.of_eq (by rw [← ab_add (ab 0) (a := 1056) (b := 16) (c := 1072) rfl, ptsTo_join_16_16 hcl32]))
  ipm have hcl1280All consuming [hcl1280a, hcl1296] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl, ptsTo_join_16_16 hcl32] :
      (ptsTo (ab 0 + 1280#64) .full (cl.take 16) ∗ ptsTo (ab 0 + 1296#64) .full (cl.drop 16)) = ptsTo (ab 0 + 1280#64) .full cl)
  td_exec 23, 4, 1, 0, (E.pext.x25519_static_drop_ok (ab 0 + 1280#64) cl), x25519Drop32CallSpec, [hcl1280All] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1280) (len := 32) (by omega)⟩
    ipm frame
  ipm intro hu1280_32
  td_step_ops
  ipm have hpriv1056 consuming [h1056All] by pack_priv_ab0 hab (off := 1056) (by omega) newPriv
  ipm update hr400c consuming [hcl400a] by ptsTo_reclaim_len 16 hcl_t
  ipm update hr416c consuming [hcl416] by ptsTo_reclaim_len 16 hcl_d
  ipm have hu400_72 consuming [hr400c, hr416c] by u_merge_ab (ab 0) 400 16 16 416
  ipm have hu400_72 consuming [hu400_72, hu432_40] by u_merge_ab (ab 0) 400 32 40 432
  ipm update hu184_32 consuming [hz32] by ptsTo_reclaim_len (bs := List.replicate 32 0#8) 32 (by decide)
  ipm update hu224_4 consuming [hpc] by u_reclaim4 (ab 0 + 224#64) _
  ipm update ⟨pure pad4, pure hpad4, hpad4p⟩ from hyp hu228
  td_sret 14, 11, 3, (E.pext.root_key_create_chain_ok (ab 0 + 400#64) (ab 0 + 1184#64) (smPtr + 0x38#64) (ab 0 + 1056#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa), rootKeyCreateChainSpec, [hu400_72, hrk1At1184, hsmPk, hpriv1056, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1184) (by omega) (by omega), hrk1,
        ab0_off_bound hab (off := 1184) (len := 32) (by omega),
        by have h8 := ab0_align8 hab (off := 400) (by decide) (by omega); omega,
        ab0_off_bound hab (off := 400) (len := 72) (by omega), by omega, by omega⟩
    · ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hp1, hcc2, h1184, hsmPk, hpriv1056, hheap⟩
  rcases hp1 with ⟨hpa1, hsa1⟩
  dsimp only [PrivateKeyAt]; ipm have [pure _h1056b, h1056] from hyp hpriv1056
  cases hcc2_eq : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
  | error err =>
    dsimp only [CreateChainResultOwn, ptsToU32]
    ipm have ⟨pure pad4, pure tail16, pure herrP, hcct, hpad4, herr, htail16⟩ from hyp hcc2
    rcases herrP with ⟨_, hp4, ht16⟩
    td_step_ops
    ipm have herr consuming [herr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : SignalProtocolErrorOwn m.Block (ab 0 + 400#64 + 8#64) .full err = SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full err)
    ipm have hpad4 consuming [hpad4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full pad4 = ptsTo (ab 0 + 404#64) .full pad4)
    ipm have htail16 consuming [htail16] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 56) (c := 456) rfl] : ptsTo (ab 0 + 400#64 + 56#64) .full tail16 = ptsTo (ab 0 + 456#64) .full tail16)
    ipm have [hu320b, hu344r] consuming [hu320] by u_split_ab (ab 0) 320 24 56 344
    ipm have [hu344, hu360] consuming [hu344r] by u_split_ab (ab 0) 344 16 40 360
    ipm have [hu472a, hu688r] consuming [hu472_504] by u_split_ab (ab 0) 472 216 288 688
    ipm have [hu688_32, hu720r] consuming [hu688r] by u_split_ab (ab 0) 688 32 256 720
    ipm have [hu720a, hu832r] consuming [hu720r] by u_split_ab (ab 0) 720 112 144 832
    ipm have [hu832_32, hu864] consuming [hu832r] by u_split_ab (ab 0) 832 32 112 864
    ipm goal apply by (td_blk46_ok E ab retPost tailPost sretPtr smPtr statePtr (msgType32.truncate 32) err
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 hsret48)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hmtw]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu320b]; · ipm frame
    ipm goal split left [hu360]; · ipm frame
    ipm goal split left [herr]; · ipm frame
    ipm goal split left [hu688_32]; · ipm frame
    ipm goal split left [hu832_32]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu28, hu56, hu232, hu320b, hu360, hu408, hu688_32, hu832_32]
    dsimp only [ptsToU64, ptsToU32]
    ipm update hr256 consuming [hlik] by
      (show IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ⊢ |==> ptsToUninit (ab 0 + 256#64) 32 by
        dsimp only [IdentityKeyAt, PublicKeyAt]; ipm enter as [pure _, h]
        ipm update h consuming [h] by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
        ipm update intro; ipm goal exact h)
    ipm update hr288 consuming [hrik] by
      (show IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ⊢ |==> ptsToUninit (ab 0 + 288#64) 32 by
        dsimp only [IdentityKeyAt, PublicKeyAt]; ipm enter as [pure _, h]
        ipm update h consuming [h] by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
        ipm update intro; ipm goal exact h)
    ipm update hr32 consuming [hrecv] by u_reclaim8 (ab 0 + 32#64) _
    ipm update hr40 consuming [hcnt] by u_reclaim4 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) _
    ipm update hr80 consuming [hosc] by reclaim_optSenderChain (ab 0 + 80#64) (some oldSc)
    ipm update hr216 consuming [hmfj] by u_reclaim8 (ab 0 + 216#64) _
    ipm update hu228 consuming [hpad4p] by ptsTo_reclaim_len 4 hpad4
    ipm update hr400 consuming [hcct] by u_reclaim4 (ab 0 + 400#64) _
    ipm update hr404 consuming [hpad4] by ptsTo_reclaim_len 4 hp4
    ipm update hr456 consuming [htail16] by ptsTo_reclaim_len 16 ht16
    ipm update hr976 consuming [h976w] by ptsTo_reclaim_len 16 hrckTl
    ipm update hr992 consuming [h992w] by u_reclaim4 (ab 0 + 992#64) _
    ipm update hr996 consuming [h996w] by ptsTo_reclaim_len 16 hrckDl
    ipm update hr1024 consuming [hpub1024] by ptsTo_reclaim_len (bs := x25519Pubkey cl) 32 (hs_x25519Pubkey_len cl)
    ipm update hr1056 consuming [h1056] by ptsTo_reclaim_len 32 hcl32
    ipm update hr1184 consuming [h1184] by ptsTo_reclaim_len 32 hrk1
    ipm update hr1216 consuming [h1216w] by ptsTo_reclaim_len 16 hrckDl
    ipm update hr1232 consuming [h1232w] by ptsTo_reclaim_len 16 hrckTl
    ipm have hall consuming [hu28, hr32] by u_merge_ab (ab 0) 28 4 8 32
    ipm have hall consuming [hall, hr40] by u_merge_ab (ab 0) 28 12 4 40
    ipm have hall consuming [hall, hu44] by u_merge_ab (ab 0) 28 16 4 44
    ipm have hall consuming [hall, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hall consuming [hall, hu56] by u_merge_ab (ab 0) 28 28 24 56
    ipm have hall consuming [hall, hr80] by u_merge_ab (ab 0) 28 52 104 80
    ipm have hall consuming [hall, hu184_32] by u_merge_ab (ab 0) 28 156 32 184
    ipm have hall consuming [hall, hr216] by u_merge_ab (ab 0) 28 188 8 216
    ipm have hall consuming [hall, hu224_4] by u_merge_ab (ab 0) 28 196 4 224
    ipm have hall consuming [hall, hu228] by u_merge_ab (ab 0) 28 200 4 228
    ipm have hall consuming [hall, hu232] by u_merge_ab (ab 0) 28 204 24 232
    ipm have hall consuming [hall, hr256] by u_merge_ab (ab 0) 28 228 32 256
    ipm have hall consuming [hall, hr288] by u_merge_ab (ab 0) 28 260 32 288
    ipm have hall consuming [hall, hu320b] by u_merge_ab (ab 0) 28 292 24 320
    ipm have hall consuming [hall, hu344] by u_merge_ab (ab 0) 28 316 16 344
    ipm have hall consuming [hall, hu360] by u_merge_ab (ab 0) 28 332 40 360
    ipm have hall consuming [hall, hr400] by u_merge_ab (ab 0) 28 372 4 400
    ipm have hall consuming [hall, hr404] by u_merge_ab (ab 0) 28 376 4 404
    ipm have hall consuming [hall, hu408] by u_merge_ab (ab 0) 28 380 48 408
    ipm have hall consuming [hall, hr456] by u_merge_ab (ab 0) 28 428 16 456
    ipm have hall consuming [hall, hu472a] by u_merge_ab (ab 0) 28 444 216 472
    ipm have hall consuming [hall, hu688_32] by u_merge_ab (ab 0) 28 660 32 688
    ipm have hall consuming [hall, hu720a] by u_merge_ab (ab 0) 28 692 112 720
    ipm have hall consuming [hall, hu832_32] by u_merge_ab (ab 0) 28 804 32 832
    ipm have hall consuming [hall, hu864] by u_merge_ab (ab 0) 28 836 112 864
    ipm have hall consuming [hall, hr976] by u_merge_ab (ab 0) 28 948 16 976
    ipm have hall consuming [hall, hr992] by u_merge_ab (ab 0) 28 964 4 992
    ipm have hall consuming [hall, hr996] by u_merge_ab (ab 0) 28 968 16 996
    ipm have hall consuming [hall, hu1012] by u_merge_ab (ab 0) 28 984 12 1012
    ipm have hall consuming [hall, hr1024] by u_merge_ab (ab 0) 28 996 32 1024
    ipm have hall consuming [hall, hr1056] by u_merge_ab (ab 0) 28 1028 32 1056
    ipm have hall consuming [hall, hr1088] by u_merge_ab (ab 0) 28 1060 16 1088
    ipm have hall consuming [hall, hu1104] by u_merge_ab (ab 0) 28 1076 80 1104
    ipm have hall consuming [hall, hr1184] by u_merge_ab (ab 0) 28 1156 32 1184
    ipm have hall consuming [hall, hr1216] by u_merge_ab (ab 0) 28 1188 16 1216
    ipm have hall consuming [hall, hr1232] by u_merge_ab (ab 0) 28 1204 16 1232
    ipm have hall consuming [hall, hu1248] by u_merge_ab (ab 0) 28 1220 32 1248
    ipm have hall consuming [hall, hu1280_32] by u_merge_ab (ab 0) 28 1252 32 1280
    ipm have hall consuming [hall, hu1312] by u_merge_ab (ab 0) 28 1284 96 1312
    ipm have hkErr consuming [hk] by Entails.trans hK45 sepAnd_fst
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ pa1
    ipm have hkErr consuming [hkErr] by AtomSep.sepForall_elim _ sa1
    ipm goal apply hyp hkErr
    ipm goal split left []
    · ipm goal pure; refine ⟨?_, hpa1, hsa1⟩
      unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
      rw [dite_eq_left hraw32]; simp [newPriv, hcc2_eq]
    · ipm frame
  | ok pair2 =>
    rcases pair2 with ⟨rk2, sendCk⟩
    dsimp only [CreateChainResultOwn, ptsToU32]
    ipm have [pure hcc2P, hcct, hrk2p, hsendCk] from hyp hcc2
    rcases hcc2P with ⟨_, hrk2⟩
    td_step_ops
    ipm have hcc2Out consuming [hcct, hrk2p, hsendCk] by pack_createChainOk_ab0 m.Block ab hab rk2 sendCk hrk2
    ipm have hu1248_160 consuming [hu1248, hu1280_32] by u_merge_ab (ab 0) 1248 32 32 1280
    ipm have hu1248_160 consuming [hu1248_160, hu1312] by u_merge_ab (ab 0) 1248 64 96 1312
    ipm have hb1088 consuming [hr1088, hu1104, h1184] by
      (show (ptsToUninit (ab 0 + 1088#64) 16 ∗ ptsToUninit (ab 0 + 1104#64) 80 ∗ ptsTo (ab 0 + 1184#64) .full rk1) ⊢
          |==> ptsToUninit (ab 0 + 1088#64) 128 by
        ipm enter as [h1, h2, h3]
        ipm update h3 consuming [h3] by ptsTo_reclaim_len 32 hrk1
        ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 1088 16 80 1104
        ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 1088 96 32 1184
        ipm update intro; ipm goal exact ha)
    ipm have hpub1024 consuming [hpub1024] by
      Entails.of_eq (rfl : ptsTo (ab 0 + 1024#64) .full (x25519Pubkey cl) = ptsTo (ab 0 + 1024#64) .full newPub.bytes.toList)
    ipm goal apply by (td_blk52_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr dqSm tr oldSc sm
      newPub newPriv rk2 pad4 sendCk recvCk pa1 sa1 hrk2 hpad4 hrcs_le (by omega) (by omega))
    ipm goal split left [hu0_28]; · ipm frame
    ipm goal split left [hmtw]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hosc]; · ipm frame
    ipm goal split left [hu184_32]; · ipm frame
    ipm goal split left [hmfj]; · ipm frame
    ipm goal split left [hu224_4]; · ipm frame
    ipm goal split left [hpad4p]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320]; · ipm frame
    ipm goal split left [hcc2Out]; · ipm frame
    ipm goal split left [hu472_504]; · ipm frame
    ipm goal split left [h976w]; · ipm frame
    ipm goal split left [h992w]; · ipm frame
    ipm goal split left [h996w]; · ipm frame
    ipm goal split left [hu1012]; · ipm frame
    ipm goal split left [hpub1024]; · ipm goal exact hpub1024
    ipm goal split left [h1056]; · ipm goal exact h1056
    ipm goal split left [hb1088]; · ipm frame
    ipm goal split left [h1216w]; · ipm frame
    ipm goal split left [h1232w]; · ipm frame
    ipm goal split left [hu1248_160]; · ipm frame
    ipm goal split left [hsmPk]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro pure pa4; ipm intro pure sa4; ipm intro pure hp4
    ipm intro [hb0_32, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hsmPk, hheap]
    ipm have hk24 consuming [hk] by Entails.trans hK45 sepAnd_snd
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr }
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ pa4
    ipm have hk24 consuming [hk24] by AtomSep.sepForall_elim _ sa4
    ipm goal apply hyp hk24
    ipm goal split left []
    · ipm goal pure; refine ⟨?_, by omega, by omega⟩
      unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
      rw [dite_eq_left hraw32]
      have hdrop : tr.ratchet.receiverChains.length + 1 - 5 = tr.ratchet.receiverChains.length - 4 := by omega
      simp [hcc2_eq, newPub, newPriv, cl, prevCtr, appendedRcs, newRc, hdrop, hevict]
    · ipm frame

end

end TdBlocks2

/-! ### Stage 3 & 4 Pure/Reloc Helpers, `TdCallCtx`, `TdMkgPack`, & Region F (`B24–B28, B35–B43, B48–B51, B55–B61, B66–B68, B79–B82`) -/

private abbrev VecBack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private structure VecBackOk (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : Prop where
  le  : bs.length ≤ cap
  c63 : cap < 2 ^ 63
  nz  : ptr ≠ 0#64
  bnd : cap ≠ 0 → ptr.toNat + cap ≤ 2 ^ 64

private theorem vecBack_of_full {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {cap : Nat}
    {bs : List (BitVec 8)} :
    (if cap = 0 then emp else ptsTo ptr .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap else emp)) =
    VecBack block ptr cap bs := by simp only [↓reduceIte, VecBack]

private theorem expose_spqrErrorOwn_to (p q : BitVec 64) (err : Error) (hq24 : q.toNat + 0x18 ≤ 2 ^ 64) :
    SpqrErrorOwn p .full err ⊢ ∃ₛ (bs16 hi8 : List (BitVec 8)), ⌜bs16.length = 16 ∧ hi8.length = 8⌝ ∗
      ptsTo p .full bs16 ∗ ptsTo (p + 16#64) .full hi8 ∗
      ((ptsTo q .full bs16 ∗ ptsTo (q + 16#64) .full hi8) -∗ SpqrErrorOwn q .full err) := by
  dsimp only [SpqrErrorOwn]
  ipm enter as ⟨pure bs, pure hp, hbs, herr⟩
  have hlen : bs.length = 24 := hp.2.1
  ipm have [h16, h8] consuming [hbs] by
    Entails.of_eq (ptsTo_split2 (p := p) (bs := bs) (n := 16) (by omega) (by omega))
  ipm goal exists (bs.take 16); ipm goal exists (bs.drop 16)
  ipm goal split left []; · ipm goal pure; exact ⟨by simp [hlen], by simp [hlen]⟩
  ipm goal split left [h16]; · ipm frame
  ipm goal split left [h8]; · ipm frame
  ipm intro [hq16, hq8]; ipm goal exists bs
  ipm goal split left []; · ipm goal pure; exact ⟨hq24, hp.2⟩
  ipm have hqAll consuming [hq16, hq8] by
    Entails.of_eq (ptsTo_split2 (p := q) (bs := bs) (n := 16) (by omega) (by omega)).symm
  ipm frame

private def spqrErrLenOk : Error → Prop
  | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
  | _ => True

private theorem ptsTo_ab_pair64 (p : BitVec 64) {a b : Nat} (v0 v1 : BitVec 64) (hab : a + 8 = b) :
    (ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0) ∗ ptsTo (p + BitVec.ofNat 64 b) .full (leBytes64 v1)) =
      ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0 ++ leBytes64 v1) := by
  rw [← ab_add p (a := a) (b := 8) (c := b) (congrArg (BitVec.ofNat 64) hab)]
  exact ptsToU64_pair_eq (p + BitVec.ofNat 64 a) v0 v1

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

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | some bs => exact reloc_vecU8 block .full bs
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own, ptsToU64]
    ipm enter as ⟨pure t16, pure hp, hw, ht⟩
    rcases hp with ⟨_, ht16⟩
    ipm have hall consuming [hw, ht] by
      Entails.of_eq (ptsTo_join_step (p := src) (q := src + 8#64) (a := leBytes64 vecNoneNicheWord) (b := t16)
        rfl (by rw [ht16]; decide))
    ipm goal exists (leBytes64 vecNoneNicheWord ++ t16)
    ipm goal split left []; · ipm goal pure; simp [leBytes64, ht16]
    ipm goal split left [hall]; · ipm frame
    ipm intro hdst24; ipm goal exists t16
    ipm goal split left []; · ipm goal pure; exact ⟨hdst, ht16⟩
    ipm have [hd0, hd1] consuming [hdst24] by
      Entails.of_eq (by
        rw [ptsTo_append (by simp [leBytes64, ht16]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl] :
        ptsTo dst .full (leBytes64 vecNoneNicheWord ++ t16) =
          (ptsTo dst .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (dst + 8#64) .full t16))
    ipm frame

private theorem spe_withString_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (tag : Nat) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full) := by
  ipm enter as [hvec, ht16p]
  ipm have ⟨pure v24, pure hv24, hv24p, hwand⟩ consuming [hvec] by
    reloc_vecU8 block .full strBs src (sretPtr + 8#64) (by bv_omega)
  ipm have hsrc40 consuming [hv24p, ht16p] by
    Entails.of_eq (ptsTo_join_step (p := src) (q := src + 24#64) (a := v24) (b := tail16)
      (by rw [hv24]) (by rw [hv24, ht16]; decide))
  ipm goal exists (v24 ++ tail16)
  ipm goal split left []; · ipm goal pure; simp [hv24, ht16]
  ipm goal split left [hsrc40]; · ipm frame
  ipm intro [hw0, hdst40]
  ipm have [hd24, hd16] consuming [hdst40] by
    Entails.of_eq (ptsTo_join_step (p := sretPtr + 8#64) (q := sretPtr + 32#64) (a := v24) (b := tail16)
      (by rw [hv24]; bv_omega) (by rw [hv24, ht16]; decide)).symm
  ipm have hstrDst consuming [hwand, hd24] by sepImp_mp _ _
  dsimp only [SignalProtocolErrorAnyOwn]; ipm goal exists (.withString tag strBs tail16)
  dsimp only [SignalProtocolErrorValOwn]
  ipm goal split left []; · ipm goal pure; exact ⟨hsret48, htag, ht16⟩
  ipm frame

private theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs) -∗
          RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  ipm enter as ⟨pure ctPtr, pure hp, h0, h1, hback⟩
  rcases hp with ⟨h16, h63, hnz, hbnd⟩
  have hct0 : (if bs.length = 0 then emp else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗ (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  ipm have [hct, hblk] consuming [hback] by Entails.of_eq hct0
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  ipm have [pure hstrict, hct] consuming [hct] by hlt
  ipm goal exists ctPtr
  ipm goal split left []; · ipm goal pure; exact ⟨h63, hnz, hstrict⟩
  ipm goal split left [h0]; · ipm frame
  ipm goal split left [h1]; · ipm frame
  ipm goal split left [hct]; · ipm frame
  ipm intro [h0, h1, hct]; ipm goal exists ctPtr
  ipm goal split left []; · ipm goal pure; exact ⟨h16, h63, hnz, hbnd⟩
  ipm have hback consuming [hct, hblk] by Entails.of_eq hct0.symm
  ipm frame

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  ipm enter as [hpt, hun]
  ipm have [pure hu, hun] consuming [hun] by extract_pers (ptsToUninit_va_bound (len := ctLen - pt.length) (hpos := by omega))
  cases pt with
  | nil =>
    ipm goal split left []; · ipm goal pure; simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
    ipm frame
  | cons b bs =>
    ipm have [pure hp, hpt] consuming [hpt] by extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs))
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu
    ipm goal split left []; · ipm goal pure; omega
    ipm frame

private def evalStage34 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet
  match mkRes with
  | .error .panic => .panic
  | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic
    | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic
      | some salt =>
        let mks := evalMkgGenerateKeys F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
        if !pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
            (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err
          | some pt =>
            let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
            .ok (pt, { applyTrProto tr' sd1 with pendingPreKey := none, pendingKyberPreKey := none })

private theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) :
    (RatchetStateOwn block (ab 0 + 56#64) .full rs2 ∗
     RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
     IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
     IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn block (ab 0 + 56#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 80#64) 152 ∗ RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 256#64) 64) :=
  Entails.trans (pack_tripleRatchet_ab0 block ab hab { tr with ratchet := rs2 })
    (reclaim_tr_to_err_slots block ab { tr with ratchet := rs2 })

private theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
    (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hvb : VecBackOk bp cap bs) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 bp) ∗
     ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     VecBack block bp cap bs) ⊢
      RustVecU8Own block p .full bs := by
  ipm enter as [h0, h1, h2, hback]
  dsimp only [RustVecU8Own, ptsToU64, VecBack]
  ipm goal exists cap; ipm goal exists bp
  ipm goal split left []
  · ipm goal pure; exact ⟨hp24, hvb.le, hvb.c63, hvb.nz, if hc : cap = 0 then hc ▸ Nat.le_of_lt bp.isLt else hvb.bnd hc⟩
  · ipm frame

private structure TdCallCtx where
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  receiverPtr : BitVec 64
  senderPtr : BitVec 64
  dqS : Dfrac
  dqR : Dfrac
  dqSm : Dfrac
  sd1 : ProtoSessionData
  sm : SignalMessage
  smAddrs : Option (List (BitVec 8))
  smPad : List (BitVec 8)
  senderName : List (BitVec 8)
  senderDev32 : BitVec 32
  recipientName : List (BitVec 8)
  recipientDev32 : BitVec 32

private abbrev TdCallCtx.serAddrs (c : TdCallCtx) : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse c.senderName c.senderDev32 c.recipientName c.recipientDev32

private structure TdCallCtx.Ok (c : TdCallCtx) (pops : CliProtocolModelOps) : Prop where
  hsret48    : c.sretPtr.toNat + 48 ≤ 2 ^ 64
  hsender_nz : c.senderPtr ≠ 0#64
  hsm_nz     : c.smPtr ≠ 0#64
  hsm_al     : c.smPtr.toNat % 8 = 0
  hsm120     : c.smPtr.toNat + 120 ≤ 2 ^ 64
  hsmPad     : c.smPad.length = 7
  hsm_ser_lo : 8 ≤ c.sm.serialized.length
  hsm_ser_hi : c.sm.serialized.length < 2 ^ 58
  hsm_addrs  : c.smAddrs = c.sm.addresses
  hsm_pqr    : c.sm.pqRatchet.length ≤ 2097152
  hsm_ct     : c.sm.ciphertext.length ≤ MAX_MALLOC_REQ
  hsnd_sid   : (serviceIdParse uuidTryParse c.senderName).isSome = true
  hrcp_sid   : (serviceIdParse uuidTryParse c.recipientName).isSome = true
  hvm        : pops.allowSignalMsgVerifyMac
  hfmt       : pops.allowAllocFormat

private structure TdMkgPack (ab : AllocaId → BitVec 64) (mkg : MessageKeyGenerator) where
  ptr : BitVec 64
  cap : Nat
  pad4 : List (BitVec 8)
  tail52 : List (BitVec 8)
  q0 : List (BitVec 8)
  q1 : List (BitVec 8)
  q2 : List (BitVec 8)
  q3 : List (BitVec 8)
  seed_lt : mkg.seed.length < 2 ^ 61
  hp4 : pad4.length = 4
  ht52 : tail52.length = 52
  vb : VecBackOk ptr cap mkg.seed
  hq0 : q0.length = 16
  hq1 : q1.length = 16
  hq2 : q2.length = 16
  hq3 : q3.length = 16
  hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0)
  hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 432#64) .full mkg.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
    (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
     ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3)

private theorem td_symAddr8_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 8 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 8 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr24_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 24 = pl.symAddr spqrErrorFmtSym := by
  change (tdEnvCtx pl ctx m pops).symAddr 24 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_sym_zero _ _ _

private theorem td_symAddr25_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 25 = pl.atomAddr str1_1_off2faAtom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 25 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr31_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 31 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId := by
  change (tdEnvCtx pl ctx m pops).symAddr 31 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr32_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 32 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 32 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr33_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 33 =
      pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 33 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr34_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 34 = pl.atomAddr str1_1_off89Atom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 34 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem td_symAddr38_eq {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (tdEnvCtx pl ctx m pops) 38 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id := by
  change (tdEnvCtx pl ctx m pops).symAddr 38 = _
  dsimp only [tdEnvCtx, tdSymAddr, tdEntrySym, cliTryDecryptHs_hints, List.find?]
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private def tdOpsAbsorbBupd : List Op → Bool
  | .pure _ _ :: rest => tdOpsAbsorbBupd rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

private def tdBlkAbsorbsBupd (blkId : BlockId) : Bool :=
  match cliTryDecryptHs_l2.blocks[blkId]? with
  | some blk => tdOpsAbsorbBupd blk.ops
  | none => false

private class TdBlkAbsorbsBupd (blkId : BlockId) : Prop where
  ok : tdBlkAbsorbsBupd blkId = true

private theorem tdWpOps_bupd_of_ops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    (h : tdOpsAbsorbBupd ops = true) :
    (|==> tdWpOps pl ctx m pops ab ops env k) ⊢ tdWpOps pl ctx m pops ab ops env k := by
  induction ops generalizing env with
  | nil => simp [tdOpsAbsorbBupd] at h
  | cons op rest ih =>
    cases op with
    | pure pop argVars =>
      simp only [tdOpsAbsorbBupd] at h
      exact (@instElimBupdArm64WpOpsPure tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) pop argVars rest env k ⟨ih h⟩).elim_bupd
    | load w a =>
      exact (instElimBupdArm64ProgWpOpsLoad tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) w a rest env k).elim_bupd
    | store w a v =>
      exact (instElimBupdArm64WpOpsStore tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) w a v rest env k).elim_bupd
    | call sym cc argVars =>
      exact (instElimBupdArm64WpOpsProgCall tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) sym cc argVars rest env k).elim_bupd
    | _ => simp [tdOpsAbsorbBupd] at h

local instance instTdElimBupdWpBlockMem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} [hAbs : TdBlkAbsorbsBupd blkId] :
    AtomSep.IPM.ElimBupd (tdWpBlock pl ctx m pops ab retPost tailPost blkId args) := by
  constructor
  have h := hAbs.ok
  unfold tdBlkAbsorbsBupd at h
  cases hBlk : cliTryDecryptHs_l2.blocks[blkId]? with
  | none => simp [hBlk] at h
  | some blk =>
    simp only [hBlk] at h
    have heq := wpBlockTerm_eq_step
      (progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } cliTryDecryptHs_l2 ab retPost tailPost (fun o _ => onExit o) blkId args
    dsimp only [tdWpBlock]
    rw [heq]
    unfold wpBlockStep; rw [hBlk]; dsimp only
    rw [(progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak_erased,
        AtomSep.IPM.IpmLogic.emp_sepConj]
    exact tdWpOps_bupd_of_ops h

private theorem td_blk_absorbs_of_blkEq {blkId : BlockId} {blk : V4Block}
    (hEq : cliTryDecryptHs_l2.blocks[blkId]? = some blk)
    (hOps : tdOpsAbsorbBupd blk.ops = true) :
    TdBlkAbsorbsBupd blkId := by
  constructor
  unfold tdBlkAbsorbsBupd
  rw [hEq]
  exact hOps

local elab "declare_td_bupd_instances " "[" ids:num,* "]" : command => do
  let ns ← Lean.getCurrNamespace
  for idStx in ids.getElems do
    let k := idStx.getNat
    let thmName ← Lean.Elab.Command.liftCoreM (tdBlkEqName ns k)
    let instName ← Lean.Elab.Command.liftCoreM do
      return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"instTdBlkAbsorbsBupd_{k}")
    Lean.Elab.Command.liftTermElabM do
      let some ci := (← Lean.getEnv).find? thmName
        | throwError "declare_td_bupd_instances: missing {thmName}"
      let rhs := ci.type.getArg! 2
      let blkE := rhs.appArg!
      let opsE := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Block.ops) blkE
      let lhsOps := Lean.mkApp (Lean.mkConst ``tdOpsAbsorbBupd) opsE
      let hOps := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ Lean.Level.zero])
        (Lean.mkConst ``Bool) lhsOps
      let kE := Lean.mkNatLit k
      let val := Lean.mkApp4 (Lean.mkConst ``td_blk_absorbs_of_blkEq) kE blkE (Lean.mkConst thmName) hOps
      let ty := Lean.mkApp (Lean.mkConst ``TdBlkAbsorbsBupd) kE
      Lean.addDecl (.thmDecl { name := instName, levelParams := [], type := ty, value := val })
      Lean.Meta.addInstance instName .local (eval_prio default)

declare_td_bupd_instances [13, 24, 25, 26, 27, 29, 35, 36, 37, 38, 40, 41, 48, 49, 55, 57, 58, 59, 60, 61, 62, 66]

private abbrev TdRetC {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (ab : AllocaId → BitVec 64)
    (c : TdCallCtx) (optPt : Option (List (BitVec 8))) (sdOut : ProtoSessionData) (pa sa : Nat) : SepProp :=
  PollReadyVecResultOwn m.Block c.sretPtr optPt ∗ SessionStructureOwn m.Block c.statePtr .full sdOut ∗
  ProtocolAddressOwn m.Block c.senderPtr c.dqS c.senderName c.senderDev32 ∗
  ProtocolAddressOwn m.Block c.receiverPtr c.dqR c.recipientName c.recipientDev32 ∗
  SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
  CliHwStorageInv pl ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380

private abbrev TdStage34Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    (ab : AllocaId → BitVec 64) (retPost : List Val → SepProp)
    (c : TdCallCtx) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (pa sa costP costS : Nat) : SepProp :=
  (∀ₛ pa' sa' : Nat,
      ⌜evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .err ∧
        pa - costP ≤ pa' ∧ sa - costS ≤ sa'⌝ -∗
      TdRetC (m := m) ab c none c.sd1 pa' sa' -∗ retPost []) ∧ₛ
  (∀ₛ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
      ⌜evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .ok (pt, sd'') ∧
        pa - costP ≤ pa' ∧ sa - costS ≤ sa'⌝ -∗
      TdRetC (m := m) ab c (some pt) sd'' pa' sa' -∗ retPost [])

private theorem td_stage34_post_weaken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    (ab : AllocaId → BitVec 64) (retPost : List Val → SepProp)
    (c : TdCallCtx) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) {pa1 sa1 cP1 cS1 : Nat} (pa2 sa2 cP2 cS2 : Nat)
    (hp : pa1 - cP1 ≤ pa2 - cP2) (hs : sa1 - cS1 ≤ sa2 - cS2) :
    TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa1 sa1 cP1 cS1 ⊢
    TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa2 sa2 cP2 cS2 := by
  dsimp only [TdStage34Post]
  ipm enter as hk; ipm goal split
  · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure h
    ipm have hk consuming [hk] by sepAnd_fst
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ pa'
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ sa'
    ipm goal apply hyp hk; ipm goal pure; exact ⟨h.1, by omega, by omega⟩
  · ipm intro pure pt; ipm intro pure sd''; ipm intro pure pa'; ipm intro pure sa'; ipm intro pure h
    ipm have hk consuming [hk] by sepAnd_snd
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ pt
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ sd''
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ pa'
    ipm have hk consuming [hk] by AtomSep.sepForall_elim _ sa'
    ipm goal apply hyp hk; ipm goal pure; exact ⟨h.1, by omega, by omega⟩

section TdBlocks3

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
  (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)

include E

local macro "tdWP" blk:term:arg args:term:arg : term =>
  `(tdWpBlock pl ctx m pops ab retPost tailPost $blk $args)

local macro "TdErrSret" sret:term:arg w0:term:arg t40:term:arg "," rest:term : term =>
  `(ptsToUninit $sret 48 ∗
    ((ptsToU64 $sret .full $w0 ∗ ptsTo ($sret + 8#64) .full $t40) -∗
      SignalProtocolErrorAnyOwn m.Block $sret .full) ∗ $rest)

local macro "TdErrPost" sret:term:arg pa:term:arg sa:term:arg : term =>
  `((PollReadyVecResultOwn m.Block $sret none ∗ m.Heap $pa $sa ∗
      ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])

set_option hygiene false in
local macro "TdTrTail," rest:term : term =>
  `(RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
    IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
    IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗ $rest)

local macro "TdAddrsC" c:term:arg "," rest:term : term =>
  `(ProtocolAddressOwn m.Block ($c).senderPtr ($c).dqS ($c).senderName ($c).senderDev32 ∗
    ProtocolAddressOwn m.Block ($c).receiverPtr ($c).dqR ($c).recipientName ($c).recipientDev32 ∗ $rest)

local macro "TdMkgQ" mp:term:arg "," rest:term : term =>
  `(ptsTo (ab 0 + 1104#64) .full ($mp).q0 ∗ ptsTo (ab 0 + 1120#64) .full ($mp).q1 ∗
    ptsTo (ab 0 + 1136#64) .full ($mp).q2 ∗ ptsTo (ab 0 + 1152#64) .full ($mp).q3 ∗ $rest)

local macro "TdBlk24Core" tr:term:arg ck:term:arg "," rest:term : term =>
  `(TripleRatchetOwn m.Block (ab 0 + 56#64) .full $tr ∗
    (|==> ptsToUninit (ab 0 + 320#64) 368) ∗
    ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ($ck).key).drop 20 ++ leBytes32 ($ck).index) ∗
    ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ($ck).key).take 16) ∗
    ptsToUninit (ab 0 + 720#64) 36 ∗
    (|==> ptsToUninit (ab 0 + 756#64) 220) ∗
    ptsToUninit (ab 0 + 976#64) 24 ∗
    (|==> ptsToUninit (ab 0 + 1000#64) 24) ∗
    TdSlot24 (ab 0 + 1024#64) ∗
    (|==> ptsToUninit (ab 0 + 1048#64) 360) ∗ $rest)

local macro "TdBlk24WP" smP:term:arg mtW:term:arg sret:term:arg stP:term:arg ck:term:arg : term =>
  `(tdWP 24 [.int .w64 $sret, .int .w64 (ab 0 + 320#64), .int .w64 $stP, .int .w64 $smP,
      .int .w64 (ab 0 + 1280#64), .int .w64 $mtW,
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ($ck).key).drop 16).take 4) 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)])

omit [SepPersistent ctx] E in
private theorem if_ofNat64_eq_zero {n : Nat} (hn : n < 2 ^ 63) {α : Type} (a b : α) :
    (if (BitVec.ofNat 64 n == 0#64) = true then a else b) = (if n = 0 then a else b) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · have hne : (BitVec.ofNat 64 n == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; exact h0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
    simp [h0, hne]

omit [SepPersistent ctx] E in
private theorem if_ofNat64_ne_zero {n : Nat} (hn : n < 2 ^ 63) {α : Type} (a b : α) :
    (if (BitVec.ofNat 64 n != 0#64) = true then a else b) = (if n = 0 then b else a) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · have hne : (BitVec.ofNat 64 n != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; exact h0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
    simp [h0, hne]

private theorem td_spqr_err_finish
    (hab : TdHab ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 t40,
      (|==> ptsToUninit (ab 0) 28) ∗
      (|==> ptsToUninit (ab 0 + 28#64) 12) ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗ TdTrTail,
      ptsToUninit (ab 0 + 320#64) 40 ∗ ptsTo (ab 0 + 360#64) .full t40 ∗
      (|==> ptsToUninit (ab 0 + 400#64) 1008) ∗ VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap paE saE ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap paE saE ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    if spqrCap = 0 then tdWP 13 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0]
    else tdWP 57 [.int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  ipm enter as [hsret, hwand, hb0_28, hb28, hspP, hu48, hrs2, hpqr, hlik, hrik, hu320, ht40p, hb400, hspBack, hheap, hret]
  by_cases hsz : spqrCap = 0
  · subst hsz; simp only [↓reduceIte]
    ipm update hu0_28 from hyp hb0_28
    ipm update hu28 from hyp hb28
    ipm update hu400 from hyp hb400
    ipm update [hrcs, hu80, hpqr, hu256_64] consuming [hrs2, hpqr, hlik, hrik] by
      reclaim_tr_from_parts m.Block ab hab tr rs2
    ipm have hu256_104 consuming [hu256_64, hu320] by u_merge_ab (ab 0) 256 64 40 320
    ipm update hr40 consuming [hspP] by u_reclaim8 (ab 0 + 40#64) spqrPtr
    ipm have hu28_28 consuming [hu28, hr40] by u_merge_ab (ab 0) 28 12 8 40
    ipm have hu28_28 consuming [hu28_28, hu48] by u_merge_ab (ab 0) 28 20 8 48
    ipm have hspBack consuming [hspBack] by Entails.of_eq (by simp only [VecBack, ↓reduceIte] : VecBack m.Block spqrPtr 0 spqrState = emp)
    ipm ctx clear [hspBack]
    ipm goal apply by (td_blk13_full_ok E ab retPost tailPost sretPtr w0 t40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand]; · ipm frame
    ipm goal split left [hu28_28]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu256_104]; · ipm frame
    ipm goal split left [ht40p]; · ipm frame
    ipm goal split left [hu400]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu28_1380]
    ipm goal apply hyp hret; ipm frame
  · simp only [hsz, ↓reduceIte]
    ipm update hu0_28 from hyp hb0_28
    ipm update hu28 from hyp hb28
    ipm update hu400 from hyp hb400
    ipm update [hrcs, hu80, hpqr, hu256_64] consuming [hrs2, hpqr, hlik, hrik] by
      reclaim_tr_from_parts m.Block ab hab tr rs2
    ipm have hu256_104 consuming [hu256_64, hu320] by u_merge_ab (ab 0) 256 64 40 320
    ipm have [hspBs, hspUn, hspBlk] consuming [hspBack] by
      Entails.of_eq (by simp only [VecBack, hsz, ↓reduceIte] :
        VecBack m.Block spqrPtr spqrCap spqrState =
          (ptsTo spqrPtr .full spqrState ∗ ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗ m.Block spqrPtr spqrCap))
    ipm update hspUnAll consuming [hspBs, hspUn] by reclaim_vec_backing hspqr.le
    dsimp only [ptsToU64]
    v5_ipm_do prog_enter
    td_step_ops
    ipm update hr40 consuming [hspP] by u_reclaim8 (ab 0 + 40#64) spqrPtr
    ipm have hu28_28 consuming [hu28, hr40] by u_merge_ab (ab 0) 28 12 8 40
    ipm have hu28_28 consuming [hu28_28, hu48] by u_merge_ab (ab 0) 28 20 8 48
    ipm goal apply by (td_blk62_ok E ab retPost tailPost sretPtr w0 spqrPtr spqrCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40 hspqr.nz)
    ipm goal split left [hspUnAll]; · ipm frame
    ipm goal split left [hspBlk]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand]; · ipm frame
    ipm goal split left [hu28_28]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu256_104]; · ipm frame
    ipm goal split left [ht40p]; · ipm frame
    ipm goal split left [hu400]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu28_1380]
    ipm goal apply hyp hret; ipm frame

private theorem td_spqr_err_b68_or_57
    (hab : TdHab ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 t40,
      (|==> ptsToUninit (ab 0) 28) ∗
      (|==> ptsToUninit (ab 0 + 28#64) 12) ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗ TdTrTail,
      ptsToUninit (ab 0 + 320#64) 40 ∗ ptsTo (ab 0 + 360#64) .full t40 ∗
      (|==> ptsToUninit (ab 0 + 400#64) 1008) ∗ VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap paE saE ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap paE saE ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    if spqrCap = 0 then tdWP 68 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0]
    else tdWP 57 [.int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  by_cases hsz : spqrCap = 0
  · simp only [hsz, ↓reduceIte]
    have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr w0 tr rs2 spqrState t40 spqrCap paE saE ht40 hspqr
    simp only [hsz, ↓reduceIte] at hf
    refine Entails.trans hf ?_
    prog_enter; dsimp only [wpOps]; prog_term; exact Entails.rfl
  · simp only [hsz, ↓reduceIte]
    have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr w0 tr rs2 spqrState t40 spqrCap paE saE ht40 hspqr
    simp only [hsz, ↓reduceIte] at hf; exact hf

private theorem td_spqr_err_b82_or_57
    (hab : TdHab ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (TdErrSret sretPtr w0 t40,
      (|==> ptsToUninit (ab 0) 28) ∗
      (|==> ptsToUninit (ab 0 + 28#64) 12) ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗ TdTrTail,
      ptsToUninit (ab 0 + 320#64) 40 ∗ ptsTo (ab 0 + 360#64) .full t40 ∗
      (|==> ptsToUninit (ab 0 + 400#64) 1008) ∗ VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap paE saE ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap paE saE ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    if spqrCap = 0 then tdWP 82 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0]
    else tdWP 57 [.int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  by_cases hsz : spqrCap = 0
  · simp only [hsz, ↓reduceIte]
    have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr w0 tr rs2 spqrState t40 spqrCap paE saE ht40 hspqr
    simp only [hsz, ↓reduceIte] at hf
    refine Entails.trans hf ?_
    prog_enter; dsimp only [wpOps]; prog_term; exact Entails.rfl
  · simp only [hsz, ↓reduceIte]
    have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr w0 tr rs2 spqrState t40 spqrCap paE saE ht40 hspqr
    simp only [hsz, ↓reduceIte] at hf; exact hf

private theorem td_blk43_ok
    (hab : TdHab ab)
    (sretPtr statePtr spqrPtr outPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rs2 : RatchetState) (sd1 : ProtoSessionData) (spqrState pt : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat) (oldPqrCap oldPqrPtr : BitVec 64) (oldPqrLen : BitVec 64)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hct63 : ctLen < 2 ^ 63)
    (hout_nz : outPtr ≠ 0#64) (hpt_lt : pt.length < ctLen) (hout_bnd : outPtr.toNat + ctLen ≤ 2 ^ 64)
    (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗ ptsToUninit (ab 0 + 16#64) 12 ∗
      ptsToUninit (ab 0 + 28#64) 12 ∗ ptsTo (ab 0 + 40#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      ptsTo (ab 0 + 232#64) .full (leBytes64 oldPqrCap) ∗
      ptsTo (ab 0 + 240#64) .full (leBytes64 oldPqrPtr) ∗
      ptsTo (ab 0 + 248#64) .full (leBytes64 oldPqrLen) ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 320#64) 40 ∗ ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 384#64) 384 ∗
      ptsTo (ab 0 + 768#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr) ∗
      ptsTo (ab 0 + 784#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
      ptsToUninit (ab 0 + 792#64) 184 ∗
      ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr) ∗
      ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 43 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
      .int .w64 (BitVec.ofNat 64 spqrState.length), .int .w64 (ab 0 + 704#64)] := by
  ipm enter as [hsret, hu0, hspC, hu16, hu28, hspP, hu48, hrs2, hoCap, hoPtr, hoLen, hlik, hrik, hu320a, hu360, hu376, hu384, h768w, h784w, hu792, h976p, h992, hu1000, hspBack, houtBlk, houtPt, houtUn, hstate, hheap, hret]
  ipm have ⟨pure K43, pure hK43, hret⟩ consuming [hret] by hide_hyp
  have h16l : (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr).length = 16 := by simp [leBytes64]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1111 to h248w
  ipm ctx rename H111 to h232w
  ipm ctx rename H11 to h240w
  ipm ctx rename H1 to h360w
  ipm ctx rename H to h376w
  ipm have h248w consuming [h248w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 248#64) .full (leBytes64 (BitVec.ofNat 64 spqrState.length)))
  ipm have h232w consuming [h232w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 232#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
  ipm have h240w consuming [h240w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 240#64) .full (leBytes64 spqrPtr))
  ipm have h360w consuming [h360w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 h16l] :
      ptsTo (ab 0 + 360#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr))) =
        ptsTo (ab 0 + 360#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr))
  ipm have h376w consuming [h376w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 376#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)))
  ipm have [h360a, h368a] consuming [h360w] by
    Entails.of_eq (ptsToU64_pair_eq (ab 0 + 360#64) (BitVec.ofNat 64 ctLen) outPtr).symm
  ipm update hr8 consuming [hspC] by u_reclaim8 (ab 0 + 8#64) _
  ipm have hu0_28 consuming [hu0, hr8] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have hu0_28 consuming [hu0_28, hu16] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 12) (k := 28) rfl rfl
  ipm update hr40 consuming [hspP] by u_reclaim8 (ab 0 + 40#64) spqrPtr
  ipm have hu28_28 consuming [hu28, hr40] by u_merge_ab (ab 0) 28 12 8 40
  ipm have hu28_28 consuming [hu28_28, hu48] by u_merge_ab (ab 0) 28 20 8 48
  ipm update hr768 consuming [h768w] by ptsTo_reclaim_len 16 h16l
  ipm update hr784 consuming [h784w] by u_reclaim8 (ab 0 + 784#64) _
  ipm update hr976 consuming [h976p] by ptsTo_reclaim_len 16 h16l
  ipm update hr992 consuming [h992] by u_reclaim8 (ab 0 + 992#64) _
  ipm have hu384_1024 consuming [hu384, hr768] by u_merge_ab (ab 0) 384 384 16 768
  ipm have hu384_1024 consuming [hu384_1024, hr784] by u_merge_ab (ab 0) 384 400 8 784
  ipm have hu384_1024 consuming [hu384_1024, hu792] by u_merge_ab (ab 0) 384 408 184 792
  ipm have hu384_1024 consuming [hu384_1024, hr976] by u_merge_ab (ab 0) 384 592 16 976
  ipm have hu384_1024 consuming [hu384_1024, hr992] by u_merge_ab (ab 0) 384 608 8 992
  ipm have hu384_1024 consuming [hu384_1024, hu1000] by u_merge_ab (ab 0) 384 616 408 1000
  ipm have h240w consuming [h240w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 232) (b := 8) (c := 240) rfl] : ptsTo (ab 0 + 240#64) .full _ = ptsTo (ab 0 + 232#64 + 8#64) .full _)
  ipm have h248w consuming [h248w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 232) (b := 16) (c := 248) rfl] : ptsTo (ab 0 + 248#64) .full _ = ptsTo (ab 0 + 232#64 + 16#64) .full _)
  ipm have hspVec consuming [h232w, h240w, h248w, hspBack] by
    pack_rustVecU8_at m.Block (ab 0 + 232#64) spqrPtr spqrCap spqrState
      (ab0_off_bound hab (off := 232) (len := 24) (by omega)) hspqr
  have hct_nz : ctLen ≠ 0 := by omega
  ipm have houtBack consuming [houtPt, houtUn, houtBlk] by
    Entails.of_eq (by simp only [VecBack, hct_nz, ↓reduceIte] :
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗ m.Block outPtr ctLen) =
        VecBack m.Block outPtr ctLen pt)
  ipm have h376w consuming [h376w] by Entails.of_eq (by rw [← ab_add (ab 0) (a := 360) (b := 16) (c := 376) rfl] : ptsTo (ab 0 + 376#64) .full _ = ptsTo (ab 0 + 360#64 + 16#64) .full _)
  ipm have hptVec consuming [h360a, h368a, h376w, houtBack] by
    pack_rustVecU8_at m.Block (ab 0 + 360#64) outPtr ctLen pt
      (ab0_off_bound hab (off := 360) (len := 24) (by omega)) ⟨by omega, hct63, hout_nz, fun _ => hout_bnd⟩
  ipm have htrOut consuming [hrs2, hspVec, hlik, hrik] by
    pack_tripleRatchet_ab0 m.Block ab hab { tr with ratchet := rs2, pqrState := spqrState }
  ipm goal apply by (td_blk29_ok E ab retPost tailPost sretPtr statePtr { tr with ratchet := rs2, pqrState := spqrState } sd1 pt pa6 sa6 hab hsret48 hpa6 hsa6)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hstate]; · ipm frame
  ipm goal split left [hu28_28]; · ipm frame
  ipm goal split left [htrOut]; · ipm frame
  ipm goal split left [hu320a]; · ipm frame
  ipm goal split left [hptVec]; · ipm frame
  ipm goal split left [hu384_1024]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro ⟨pure pa', pure sa', pure hp', hpoll, hstate, hheap, hu28_1380⟩
  ipm have hret consuming [hret] by hK43
  ipm goal apply hyp hret
  ipm goal exists pa'; ipm goal exists sa'
  ipm goal split left []; · ipm goal pure; exact hp'
  ipm frame

private theorem td_blk41_to_43_ok
    (hab : TdHab ab)
    (sretPtr statePtr spqrPtr outPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rs2 : RatchetState) (sd1 : ProtoSessionData) (spqrState pt : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hct63 : ctLen < 2 ^ 63)
    (hout_nz : outPtr ≠ 0#64) (hpt_lt : pt.length < ctLen)
    (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (ab 0 + 16#64) 12 ∗
      ptsToUninit (ab 0 + 28#64) 12 ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 656 ∗
      ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 ctLen) ∗
      ptsToU64 (ab 0 + 984#64) .full outPtr ∗
      ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 pt.length) ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 41 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
      .int .w64 (ab 0 + 976#64), .int .w64 (BitVec.ofNat 64 spqrState.length)] := by
  ipm enter as [hsret, hu0, hspC, hu16, hu28, hspP, hu48, hrs2, hpqr, hlik, hrik, hu320, h976, h984, h992, hu1000, hspBack, houtBlk, houtPt, houtUn, hstate, hheap, hret]
  ipm have [pure hout_bnd, houtPt, houtUn] consuming [houtPt, houtUn] by aes_out_va_bound hpt_lt hct63
  dsimp only [RustVecU8Own]
  ipm have ⟨pure oldPqrCap, pure oldPqrPtr, pure holdP, hoCap, hoPtr, hoLen, hoBack⟩ from hyp hpqr
  rcases holdP with ⟨_, hold_le, hold_63, hold_nz, _⟩
  dsimp only [ptsToU64]
  ipm have h976p consuming [h976, h984] by
    Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 976) (b := 984) (BitVec.ofNat 64 ctLen) outPtr rfl)
  ipm have hoPtr consuming [hoPtr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 232) (b := 8) (c := 240) rfl] : ptsTo (ab 0 + 232#64 + 8#64) .full _ = ptsTo (ab 0 + 240#64) .full _)
  ipm have hoLen consuming [hoLen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 232) (b := 16) (c := 248) rfl] : ptsTo (ab 0 + 232#64 + 16#64) .full _ = ptsTo (ab 0 + 248#64) .full _)
  ipm have hoBack consuming [hoBack] by
    Entails.of_eq (by simp only [↓reduceIte] :
      (if oldPqrCap = 0 then emp else ptsTo oldPqrPtr .full tr.pqrState ∗
        (if (Dfrac.full : Dfrac) = .full then ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr.pqrState.length) (oldPqrCap - tr.pqrState.length) ∗ m.Block oldPqrPtr oldPqrCap else emp)) =
      VecBack m.Block oldPqrPtr oldPqrCap tr.pqrState)
  ipm have [hu320a, hu360r] consuming [hu320] by u_split_ab (ab 0) 320 40 616 360
  ipm have [hu360, hu376r] consuming [hu360r] by u_split_ab (ab 0) 360 16 600 376
  ipm have [hu376, hu384r] consuming [hu376r] by u_split_ab (ab 0) 376 8 592 384
  ipm have [hu384, hu768r] consuming [hu384r] by u_split_ab (ab 0) 384 384 208 768
  ipm have [hu768, hu784r] consuming [hu768r] by u_split_ab (ab 0) 768 16 192 784
  ipm have [hu784, hu792] consuming [hu784r] by u_split_ab (ab 0) 784 8 184 792
  have h16l : (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr).length = 16 := by simp [leBytes64]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1 to h768w
  ipm ctx rename H to h784w
  ipm have h768w consuming [h768w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 h16l] :
      ptsTo (ab 0 + 768#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr))) =
        ptsTo (ab 0 + 768#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr))
  ipm have h784w consuming [h784w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 784#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)))
  rw [if_ofNat64_eq_zero hold_63]
  by_cases hc0 : oldPqrCap = 0
  · subst hc0; simp only [↓reduceIte]
    ipm have hoBack consuming [hoBack] by Entails.of_eq (by simp only [VecBack, ↓reduceIte] : VecBack m.Block oldPqrPtr 0 tr.pqrState = emp)
    ipm ctx clear [hoBack]
    ipm goal apply by (td_blk43_ok E ab retPost tailPost hab sretPtr statePtr spqrPtr outPtr tr rs2 sd1 spqrState pt
      spqrCap ctLen pa6 sa6 (BitVec.ofNat 64 0) oldPqrPtr (BitVec.ofNat 64 tr.pqrState.length)
      hsret48 hct63 hout_nz hpt_lt hout_bnd hspqr hpa6 hsa6)
    ipm frame
  · simp only [hc0, ↓reduceIte]
    ipm have [hoBs, hoUn, hoBlk] consuming [hoBack] by
      Entails.of_eq (by simp only [VecBack, hc0, ↓reduceIte] :
        VecBack m.Block oldPqrPtr oldPqrCap tr.pqrState =
          (ptsTo oldPqrPtr .full tr.pqrState ∗ ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr.pqrState.length) (oldPqrCap - tr.pqrState.length) ∗ m.Block oldPqrPtr oldPqrCap))
    v5_ipm_do prog_enter
    td_step_ops
    ipm update hoUnAll consuming [hoBs, hoUn] by reclaim_vec_backing hold_le
    td_free oldPqrPtr, oldPqrCap, pa6, sa6, [hoUnAll, hoBlk, hheap], hold_nz
    td_step_ops
    ipm goal apply by (td_blk43_ok E ab retPost tailPost hab sretPtr statePtr spqrPtr outPtr tr rs2 sd1 spqrState pt
      spqrCap ctLen pa6 sa6 (BitVec.ofNat 64 oldPqrCap) oldPqrPtr (BitVec.ofNat 64 tr.pqrState.length)
      hsret48 hct63 hout_nz hpt_lt hout_bnd hspqr hpa6 hsa6)
    ipm frame

private theorem td_blk66_to_82_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hfmt : pops.allowAllocFormat)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let errAtom := if ctLen = 0 ∨ ctLen % 16 ≠ 0 then aesDecBadLenErrAtom else aesDecFailedErrAtom
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (ab 0 + 16#64) 12 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 656 ∗
      ptsToU64 (ab 0 + 976#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (ab 0 + 984#64) .full (pl.atomAddr errAtom.id) ∗
      ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 errAtom.bytes.length) ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap pa6 sa6 ∗
      (∀ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ -∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 66 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64)] := by
  intro errAtom
  ipm enter as [hctx, hsret, hu0, hspC, hu16, hmt, hu32, hspP, hu48, hrs2, hpqr, hlik, hrik, hu320, h976, h984, h992, hu1000, hspBack, hheap, hret]
  ipm have ⟨pure K66, pure hK66, hret⟩ consuming [hret] by hide_hyp
  have herr_len : errAtom.bytes.length = if ctLen = 0 ∨ ctLen % 16 ≠ 0 then 51 else 17 := by
    dsimp only [errAtom]; split <;> decide
  have herr_ne_nil : errAtom.bytes ≠ [] := by
    intro h; rw [h] at herr_len; simp at herr_len; split at herr_len <;> omega
  have herr_ctx : ctx ⊢ ptsTo (pl.atomAddr errAtom.id) .discarded errAtom.bytes := by
    dsimp only [errAtom]; split; exact E.aesBadLen; exact E.aesFailed
  have hb0_lem : (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗ ptsToUninit (ab 0 + 16#64) 12) ⊢ |==> ptsToUninit (ab 0) 28 := by
    ipm enter as [h1, h2, h3]
    ipm update h2 consuming [h2] by u_reclaim8 (ab 0 + 8#64) _
    ipm have ha consuming [h1, h2] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 8) (k := 16) rfl rfl
    ipm have ha consuming [ha, h3] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 12) (k := 28) rfl rfl
    ipm update intro; ipm goal exact ha
  have hb28_lem : (ptsTo (ab 0 + 28#64) .full (leBytes32 msgType32) ∗ ptsToUninit (ab 0 + 32#64) 8) ⊢ |==> ptsToUninit (ab 0 + 28#64) 12 := by
    ipm enter as [h1, h2]
    ipm update h1 consuming [h1] by u_reclaim4 (ab 0 + 28#64) msgType32
    ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 28 4 8 32
    ipm update intro; ipm goal exact ha
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  by_cases herrz : pl.atomAddr errAtom.id = 0#64
  · rw [show (pl.atomAddr errAtom.id == 0#64) = true by simp [herrz]]
    simp only [↓reduceIte]
    ipm have [hu320a, hu360r] consuming [hu320] by u_split_ab (ab 0) 320 40 616 360
    ipm have [h360a, h368r] consuming [hu360r] by u_split_ab (ab 0) 360 8 608 368
    ipm have [h368a, hu376r] consuming [h368r] by u_split_ab (ab 0) 368 8 600 376
    ipm have [hu376, hu400_576] consuming [hu376r] by u_split_ab (ab 0) 376 24 576 400
    v5_ipm_do prog_enter
    v5_ipm_do (repeat prog_pure)
    rw [td_symAddr2_eq pl ctx m pops]
    ipm update ⟨pure pad24, pure hpad24, hpad24p⟩ from hyp hu376
    ipm have [hlog0, hu320a] consuming [hctx, hu320a] by
      (show (ctx ∗ ptsToUninit (ab 0 + 320#64) 40) ⊢
        (ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 320#64) 40) from
        sepConj_mono_left _ E.maxLogOff)
    td_step_ops
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H1 to h360w
    ipm ctx rename H to h368w
    rw [td_symAddr38_eq pl ctx m pops]
    rw [show (9223372036854775832#64 - 4#64 : BitVec 64) = speTagBaseWord + 20#64 by decide]
    rw [if_ofNat64_ne_zero hspqr.c63]
    ipm have h360w consuming [h360w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 360#64) .full (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id)))
    ipm have h368w consuming [h368w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 368#64) .full (leBytes64 0x23#64))
    ipm have h360_16 consuming [h360w, h368w] by
      Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 360) (b := 368) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) 0x23#64 rfl)
    let t40 := (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) ++ leBytes64 0x23#64) ++ pad24
    have ht40 : t40.length = 40 := by simp [t40, leBytes64, hpad24]
    ipm have ht40p consuming [h360_16, hpad24p] by
      Entails.of_eq (ptsTo_join_step (p := ab 0 + 360#64) (q := ab 0 + 376#64)
        (a := leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) ++ leBytes64 0x23#64) (b := pad24)
        (by simp [leBytes64]) (by simp [leBytes64, hpad24]))
    ipm have hb0_28 consuming [hu0, hspC, hu16] by hb0_lem
    ipm have hb28_12 consuming [hmt, hu32] by hb28_lem
    ipm have hb400_1008 consuming [hu400_576, h976, h984, h992, hu1000] by
      (show (ptsToUninit (ab 0 + 400#64) 576 ∗ ptsTo (ab 0 + 976#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo (ab 0 + 984#64) .full (leBytes64 (pl.atomAddr errAtom.id)) ∗
          ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)) ∗
          ptsToUninit (ab 0 + 1000#64) 408) ⊢ |==> ptsToUninit (ab 0 + 400#64) 1008 by
        ipm enter as [h1, h2, h3, h4, h5]
        ipm update h2 consuming [h2] by u_reclaim8 (ab 0 + 976#64) _
        ipm update h3 consuming [h3] by u_reclaim8 (ab 0 + 984#64) _
        ipm update h4 consuming [h4] by u_reclaim8 (ab 0 + 992#64) _
        ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 400 576 8 976
        ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 400 584 8 984
        ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 400 592 8 992
        ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 400 600 408 1000
        ipm update intro; ipm goal exact ha)
    ipm have hwand20 by spe_copy_wand m.Block sretPtr 20 t40 hsret48 (by decide) ht40
    ipm goal apply by (td_spqr_err_b82_or_57 E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 20#64)
      tr rs2 spqrState t40 spqrCap pa6 sa6 ht40 hspqr)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand20]; · ipm frame
    ipm goal split left [hb0_28]; · ipm frame
    ipm goal split left [hb28_12]; · ipm frame
    ipm goal split left [hspP]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320a]; · ipm frame
    ipm goal split left [ht40p]; · ipm frame
    ipm goal split left [hb400_1008]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu0_28, hu28_1380]
    ipm have hret consuming [hret] by hK66
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ pa6
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ sa6
    ipm goal apply hyp hret
    ipm goal split left []; · ipm goal pure; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    ipm frame
  · rw [show (pl.atomAddr errAtom.id == 0#64) = false by simp [herrz]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have [pure herr_va, herrP] consuming [hctx] by
      Entails.trans herr_ctx (extract_pers (ptsTo_va_bound herr_ne_nil))
    ipm have [hu320a, hu360r] consuming [hu320] by u_split_ab (ab 0) 320 40 616 360
    ipm have [hu360, hu384r] consuming [hu360r] by u_split_ab (ab 0) 360 24 592 384
    ipm have [hu384, hu385r] consuming [hu384r] by u_split_ab (ab 0) 384 1 591 385
    ipm have [hu385, hu400r] consuming [hu385r] by u_split_ab (ab 0) 385 15 576 400
    ipm have [h400a, h408r] consuming [hu400r] by u_split_ab (ab 0) 400 8 568 408
    ipm have [h408a, hu416] consuming [h408r] by u_split_ab (ab 0) 408 8 560 416
    ipm have [hu1000a, hu1024r] consuming [hu1000] by u_split_ab (ab 0) 1000 24 384 1024
    ipm have [hu1024, hu1032r] consuming [hu1024r] by u_split_ab (ab 0) 1024 8 376 1032
    ipm have [hu1032, hu1040] consuming [hu1032r] by u_split_ab (ab 0) 1032 8 368 1040
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H111 to h1024w
    ipm ctx rename H11 to h400w
    ipm ctx rename H1 to h408w
    ipm ctx rename H to h1032w
    rw [td_symAddr33_eq pl ctx m pops, td_symAddr34_eq pl ctx m pops]
    ipm have h400w consuming [h400w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 400#64) .full (leBytes64 (ab 0 + 1024#64)))
    ipm have h408w consuming [h408w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 408#64) .full (leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)))
    ipm have h400_16 consuming [h400w, h408w] by
      Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 400) (b := 408) (ab 0 + 1024#64)
        (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) rfl)
    ipm have h1024w consuming [h1024w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 1024#64) .full (leBytes64 (pl.atomAddr errAtom.id)))
    ipm have h1032w consuming [h1032w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)))
    ipm have h1024_16 consuming [h1024w, h1032w] by
      Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 1024) (b := 1032) (pl.atomAddr errAtom.id)
        (BitVec.ofNat 64 errAtom.bytes.length) rfl)
    have hlim_va : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    ipm update ⟨pure pad15, pure hpad15, hpad15p⟩ from hyp hu385
    td_sret 26, 3, 2, (E.pext.alloc_format_inner_str_ok hfmt (pl.atomAddr str1_1_off89Atom.id) (ab 0 + 400#64) (ab 0 + 1024#64) (pl.atomAddr errAtom.id) (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) (ab 0 + 360#64) .full .discarded errAtom.bytes pa6 sa6 rfl), allocFmtFormatInnerStrSpec, [hu360, h400_16, h1024_16, herrP, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 400) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 1024) (len := 16) (by omega),
          herrz, by omega, by rw [herr_len]; split <;> omega,
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 360) (len := 24) (by omega),
          Or.inl rfl, hpa6, hsa6⟩
      · ipm frame
    ipm intro ⟨pure fmtBs, pure pa7, pure sa7, pure hp7, hfmtVec, h400_16, h1024_16, _herrOut, hheap⟩
    rcases hp7 with ⟨hpa7, hsa7⟩
    td_step_ops
    ipm ctx rename H to h384w
    ipm have h384w consuming [h384w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 384#64) .full [msgType32.truncate 8])
    have htag24 : (9223372036854775832#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
    rw [htag24, if_ofNat64_ne_zero hspqr.c63]
    ipm have h384_16 consuming [h384w, hpad15p] by
      Entails.of_eq (ptsTo_join_step (p := ab 0 + 384#64) (q := ab 0 + 385#64) (a := [msgType32.truncate 8]) (b := pad15)
        (by simp only [List.length_singleton]; bv_omega) (by simp only [List.length_singleton, hpad15]; decide))
    have hspe24 := spe_withString_wand m.Block (ab 0 + 360#64) sretPtr 24 fmtBs (msgType32.truncate 8 :: pad15)
      hsret48 (by decide) (by simp [hpad15])
    rw [ab_add (ab 0) (a := 360) (b := 24) (c := 384) rfl] at hspe24
    ipm have ⟨pure t40, pure ht40, ht40p, hwand24⟩ consuming [hfmtVec, h384_16] by hspe24
    ipm have hb0_28 consuming [hu0, hspC, hu16] by hb0_lem
    ipm have hb28_12 consuming [hmt, hu32] by hb28_lem
    have h16_400 : (leBytes64 (ab 0 + 1024#64) ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)).length = 16 := by simp [leBytes64]
    have h16_1024 : (leBytes64 (pl.atomAddr errAtom.id) ++ leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)).length = 16 := by simp [leBytes64]
    ipm have hb400_1008 consuming [h400_16, hu416, h976, h984, h992, hu1000a, h1024_16, hu1040] by
      (show (ptsTo (ab 0 + 400#64) .full (leBytes64 (ab 0 + 1024#64) ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)) ∗
          ptsToUninit (ab 0 + 416#64) 560 ∗
          ptsTo (ab 0 + 976#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo (ab 0 + 984#64) .full (leBytes64 (pl.atomAddr errAtom.id)) ∗
          ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)) ∗
          ptsToUninit (ab 0 + 1000#64) 24 ∗
          ptsTo (ab 0 + 1024#64) .full (leBytes64 (pl.atomAddr errAtom.id) ++ leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)) ∗
          ptsToUninit (ab 0 + 1040#64) 368) ⊢ |==> ptsToUninit (ab 0 + 400#64) 1008 by
        ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8]
        ipm update h1 consuming [h1] by ptsTo_reclaim_len 16 h16_400
        ipm update h3 consuming [h3] by u_reclaim8 (ab 0 + 976#64) _
        ipm update h4 consuming [h4] by u_reclaim8 (ab 0 + 984#64) _
        ipm update h5 consuming [h5] by u_reclaim8 (ab 0 + 992#64) _
        ipm update h7 consuming [h7] by ptsTo_reclaim_len 16 h16_1024
        ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 400 16 560 416
        ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 400 576 8 976
        ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 400 584 8 984
        ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 400 592 8 992
        ipm have ha consuming [ha, h6] by u_merge_ab (ab 0) 400 600 24 1000
        ipm have ha consuming [ha, h7] by u_merge_ab (ab 0) 400 624 16 1024
        ipm have ha consuming [ha, h8] by u_merge_ab (ab 0) 400 640 368 1040
        ipm update intro; ipm goal exact ha)
    ipm goal apply by (td_spqr_err_b68_or_57 E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
      tr rs2 spqrState t40 spqrCap pa7 sa7 ht40 hspqr)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand24]; · ipm frame
    ipm goal split left [hb0_28]; · ipm frame
    ipm goal split left [hb28_12]; · ipm frame
    ipm goal split left [hspP]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320a]; · ipm frame
    ipm goal split left [ht40p]; · ipm frame
    ipm goal split left [hb400_1008]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu0_28, hu28_1380]
    ipm have hret consuming [hret] by hK66
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ pa7
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ sa7
    ipm goal apply hyp hret
    ipm goal split left []; · ipm goal pure; exact ⟨hpa7, hsa7⟩
    ipm frame

private theorem td_blk40_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr spqrPtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (sd1 : ProtoSessionData)
    (sm : SignalMessage) (spqrState : List (BitVec 8)) (spqrCap : Nat) (mks : MessageKeys)
    (pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hspqr : VecBackOk spqrPtr spqrCap spqrState) (hfmt : pops.allowAllocFormat)
    (hpa5 : pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa5)
    (hsa5 : pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa5)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (ab 0 + 16#64) 12 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 960 ∗
      ptsTo (ab 0 + 1280#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsToUninit (ab 0 + 1312#64) 32 ∗
      ptsTo (ab 0 + 1344#64) .full (blockToBytesLE mks.iv) ∗
      ptsToUninit (ab 0 + 1360#64) 48 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      AesHwStorageInv pl ∗ m.Heap pa5 sa5 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []))) ⊢
    tdWP 40 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
      .int .w64 (ab 0 + 976#64), .int .w64 (BitVec.ofNat 64 spqrState.length), .int .w64 (ab 0 + 1408#64)] := by
  ipm enter as [hctx, hsret, hu0, hspC, hu16, hmt, hu32, hspP, hu48, hrs2, hpqr, hlik, hrik, hu320, hckey, hu1312, hiv, hu1360, hspBack, hstate, hctBox, haesHw, hheap, hk]
  ipm have ⟨pure K40, pure hK40, hk⟩ consuming [hk] by hide_hyp
  ipm have ⟨pure ctPtr, pure hctP, hctH0, hctH1, hctBs, hctWand⟩ consuming [hctBox] by
    expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext
  rcases hctP with ⟨hct63, _, hct_lt⟩
  ipm have [hu320_656, hu976r] consuming [hu320] by u_split_ab (ab 0) 320 656 304 976
  ipm have [hu976, hu1000_280] consuming [hu976r] by u_split_ab (ab 0) 976 24 280 1000
  dsimp only [ptsToU64]
  v5_ipm_do prog_enter
  td_step_ops
  td_sret 19, 12, 6, (E.pext.aes256_cbc_decrypt_ok (ab 0 + 976#64) ctPtr (ab 0 + 1280#64) (ab 0 + 1344#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa5 sa5), aes256CbcDecryptSpec, [hu976, hctBs, hckey, hiv, haesHw, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32], by simp [blockToBytesLE],
        hct63, hsm_ct, hct_lt, by omega, by omega⟩
    · ipm frame
  ipm intro ⟨pure pa6, pure sa6, pure hp6, haesRes, hctBs, hckey, hiv, haesHw, hheap⟩
  rcases hp6 with ⟨hpa6, hsa6⟩
  ipm have hctBox consuming [hctWand, hctH0, hctH1, hctBs] by
    (show ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗ ptsToU64 (smPtr + 0x18#64 + 8#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗ ptsTo ctPtr dqSm sm.ciphertext) -∗
        RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
        ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr) ∗
        ptsTo (smPtr + 0x18#64 + 8#64) dqSm (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗
        ptsTo ctPtr dqSm sm.ciphertext ⊢ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext by
      dsimp only [ptsToU64]; ipm enter as [hw, h0, h1, hbs]; ipm goal apply hyp hw; ipm frame)
  have hckey32 : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv16 : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  ipm have hb1000_408 consuming [hu1000_280, hckey, hu1312, hiv, hu1360] by
    (show (ptsToUninit (ab 0 + 1000#64) 280 ∗ ptsTo (ab 0 + 1280#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsToUninit (ab 0 + 1312#64) 32 ∗ ptsTo (ab 0 + 1344#64) .full (blockToBytesLE mks.iv) ∗
        ptsToUninit (ab 0 + 1360#64) 48) ⊢ |==> ptsToUninit (ab 0 + 1000#64) 408 by
      ipm enter as [h1, h2, h3, h4, h5]
      ipm update h2 consuming [h2] by ptsTo_reclaim_len 32 hckey32
      ipm update h4 consuming [h4] by ptsTo_reclaim_len 16 hiv16
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 1000 280 32 1280
      ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 1000 312 32 1312
      ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 1000 344 16 1344
      ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 1000 360 48 1360
      ipm update intro; ipm goal exact ha)
  dsimp only [AesCbcDecResultOwn]
  cases haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
  | none =>
    dsimp only
    let errAtom := if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
      then aesDecBadLenErrAtom else aesDecFailedErrAtom
    have herr_ptr_eq : (if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
        then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64)
        else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)) =
        (pl.atomAddr errAtom.id, BitVec.ofNat 64 errAtom.bytes.length) := by
      dsimp only [errAtom]; split <;> rfl
    rw [herr_ptr_eq]; dsimp only
    ipm have [h976, h984, h992] from hyp haesRes
    ipm have h984 consuming [h984] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 8) (c := 984) rfl] : ptsToU64 (ab 0 + 976#64 + 8#64) .full _ = ptsToU64 (ab 0 + 984#64) .full _)
    ipm have h992 consuming [h992] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 16) (c := 992) rfl] : ptsToU64 (ab 0 + 976#64 + 16#64) .full _ = ptsToU64 (ab 0 + 992#64) .full _)
    dsimp only [ptsToU64]
    td_step_ops
    simp only [BitVec.reduceAdd, beq_self_eq_true, ↓reduceIte]
    ipm update hu1000_408 from hyp hb1000_408
    ipm goal apply by (td_blk66_to_82_ok E ab retPost tailPost hab msgType32 sretPtr spqrPtr tr rs2 spqrState
      spqrCap sm.ciphertext.length pa6 sa6 hsret48 hspqr hfmt (by omega) (by omega))
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [hspC]; · ipm frame
    ipm goal split left [hu16]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hu32]; · ipm frame
    ipm goal split left [hspP]; · ipm frame
    ipm goal split left [hu48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_656]; · ipm frame
    ipm goal split left [h976]; · ipm frame
    ipm goal split left [h984]; · ipm frame
    ipm goal split left [h992]; · ipm frame
    ipm goal split left [hu1000_408]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro pure pa'; ipm intro pure sa'; ipm intro pure hp'
    ipm intro [hpoll, hheap, hu0_28, hu28_1380]
    ipm have hret_err consuming [hk] by Entails.trans hK40 sepAnd_fst
    ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa'
    ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa'
    ipm goal apply hyp hret_err
    ipm goal split left []; · ipm goal pure; exact ⟨haes, by omega, by omega⟩
    ipm frame
  | some pt =>
    dsimp only
    ipm have ⟨pure outPtr, pure houtP, h976, h984, h992, houtBlk, houtPt, houtUn⟩ from hyp haesRes
    rcases houtP with ⟨hout_nz, hpt_lt⟩
    ipm have h984 consuming [h984] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 8) (c := 984) rfl] : ptsToU64 (ab 0 + 976#64 + 8#64) .full _ = ptsToU64 (ab 0 + 984#64) .full _)
    ipm have h992 consuming [h992] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 16) (c := 992) rfl] : ptsToU64 (ab 0 + 976#64 + 16#64) .full _ = ptsToU64 (ab 0 + 992#64) .full _)
    dsimp only [ptsToU64]
    td_step_ops
    rw [ofNat64_add_one_ne_zero hct63]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm update hu1000_408 from hyp hb1000_408
    ipm update hr28 consuming [hmt] by u_reclaim4 (ab 0 + 28#64) msgType32
    ipm have hu28_12 consuming [hr28, hu32] by u_merge_ab (ab 0) 28 4 8 32
    ipm goal apply by (td_blk41_to_43_ok E ab retPost tailPost hab sretPtr statePtr spqrPtr outPtr tr rs2 sd1
      spqrState pt spqrCap sm.ciphertext.length pa6 sa6 hsret48 hct63 hout_nz hpt_lt hspqr (by omega) (by omega))
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [hspC]; · ipm frame
    ipm goal split left [hu16]; · ipm frame
    ipm goal split left [hu28_12]; · ipm frame
    ipm goal split left [hspP]; · ipm frame
    ipm goal split left [hu48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_656]; · ipm frame
    ipm goal split left [h976]; · ipm frame
    ipm goal split left [h984]; · ipm frame
    ipm goal split left [h992]; · ipm frame
    ipm goal split left [hu1000_408]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [houtBlk]; · ipm frame
    ipm goal split left [houtPt]; · ipm frame
    ipm goal split left [houtUn]; · ipm frame
    ipm goal split left [hstate]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro ⟨pure pa', pure sa', pure hp', hpoll, hstate, hheap, hu0_28, hu28_1380⟩
    ipm have hret_ok consuming [hk] by Entails.trans hK40 sepAnd_snd
    ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pt
    ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pa'
    ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ sa'
    ipm goal apply hyp hret_ok
    ipm goal split left []; · ipm goal pure; exact ⟨haes, by omega, by omega⟩
    ipm frame

private theorem td_blk55_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hpa5 : mallocPhysCost 23 ≤ pa5) (hsa5 : mallocSlotsCost 23 ≤ sa5)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (ab 0 + 16#64) 12 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsTo (ab 0 + 40#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 1008 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap pa5 sa5 ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 55 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64)] := by
  ipm enter as [hctx, hsret, hu0, hspC, hu16, hmt, hu32, h40, hu48, hrs2, hpqr, hlik, hrik, hu320_80, hu400_1008, hspBack, hheap, hret]
  ipm have ⟨pure K55, pure hK55, hret⟩ consuming [hret] by hide_hyp
  v5_ipm_do prog_enter
  td_step_ops
  td_noalloc
  td_step_ops
  td_exec 30, 6, 2, 1, (E.allocOk 23 1 pa5 sa5), tdAllocSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa5, hsa5⟩
    ipm frame
  ipm intro pure buf23; ipm intro [pure hbufP, hbufUn, hbufBlk, hheap]
  rcases hbufP with ⟨hbuf_nz, _, hbuf_bnd⟩
  dsimp only [List.getElem?_cons_zero, Option.getD_some] at hbuf_nz hbuf_bnd
  ipm have hbufUn consuming [hbufUn] by Entails.of_eq (rfl : _ = ptsToUninit buf23 23)
  ipm have hbufBlk consuming [hbufBlk] by Entails.of_eq (rfl : _ = m.Block buf23 23)
  td_step_ops
  rw [show (buf23 == 0#64) = false by simp only [beq_eq_false_iff_ne, ne_eq]; exact hbuf_nz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let bs23 := lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
  have hbs23 : bs23.length = 23 := by decide
  have h23_16 : (bs23.take 16).length = 16 := by simp [hbs23]
  have h23_8 : (bs23.drop 15).length = 8 := by simp [hbs23]
  have hrod_lo : ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) := by
    refine Entails.trans E.rodata5 ?_
    rw [ptsTo_split2 (bs := bs23) (n := 16) (by omega) (by omega)]; ipm enter as [h, _]; ipm goal exact h
  have hrod_hi : ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) := by
    refine Entails.trans E.rodata5 ?_
    rw [ptsTo_split2 (bs := bs23) (n := 15) (by omega) (by omega)]; ipm enter as [_, h]; ipm goal exact h
  ipm have [hu320a, hu360r] consuming [hu320_80] by u_split_ab (ab 0) 320 40 40 360
  ipm have [hu360, hu368r] consuming [hu360r] by u_split_ab (ab 0) 360 8 32 368
  ipm have [hu368, hu376r] consuming [hu368r] by u_split_ab (ab 0) 368 8 24 376
  ipm have [hu376, hu384r] consuming [hu376r] by u_split_ab (ab 0) 376 8 16 384
  ipm have [hu384, hu385] consuming [hu384r] by u_split_ab (ab 0) 384 1 15 385
  ipm have [hbuf16, hbuf7] consuming [hbufUn] by u_split_0 buf23 16 7
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  v5_ipm_do (prog_pure; prog_pure)
  rw [td_symAddr31_eq pl ctx m pops]
  ipm update ⟨pure b7, pure hb7, hbuf7p⟩ from hyp hbuf7
  ipm update ⟨pure pad15, pure hpad15, hpad15p⟩ from hyp hu385
  ipm have [hrodLo, hrodHi, hu320a] consuming [hctx, hu320a] by
    (show (ctx ∗ ptsToUninit (ab 0 + 320#64) 40) ⊢
      (ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) ∗
       ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) ∗
       ptsToUninit (ab 0 + 320#64) 40) from
      Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hrod_lo hrod_hi)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  td_step_ops
  -- Stops right before store.w64(buf23 + 15, v5) because buf23 is split [16, 7]!
  ipm ctx rename H11 to h360w
  ipm ctx rename H1 to h368w
  ipm ctx rename H to hbuf16w
  ipm have h360w consuming [h360w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 360#64) .full (leBytes64 23#64))
  ipm have h368w consuming [h368w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 360) (b := 8) (c := 368) rfl]; rfl :
      ptsTo (ab 0 + 368#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 buf23)) = ptsTo (ab 0 + 360#64 + 8#64) .full (leBytes64 buf23))
  ipm have hbuf16w consuming [hbuf16w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 h23_16] :
      ptsTo buf23 .full (Val.encodeLE .w128 (Val.decodeLE .w128 (bs23.take 16))) = ptsTo buf23 .full (bs23.take 16))
  ipm have [hbuf15, hbufB15] consuming [hbuf16w] by
    Entails.of_eq (ptsTo_split2 (p := buf23) (bs := bs23.take 16) (n := 15) (by omega) (by omega))
  ipm have hbufB15p consuming [hbufB15] by
    Entails.of_eq (by rw [show (bs23.take 16).drop 15 = [bs23.getD 15 0#8] by decide] :
      ptsTo (buf23 + 15#64) .full ((bs23.take 16).drop 15) = ptsTo (buf23 + 15#64) .full [bs23.getD 15 0#8])
  ipm have hbuf8p consuming [hbufB15p, hbuf7p] by
    Entails.of_eq (by
      rw [ptsTo_join_step (p := buf23 + 15#64) (q := buf23 + 16#64) (a := [bs23.getD 15 0#8]) (b := b7)
        (by simp only [List.length_singleton]; bv_omega) (by simp only [List.length_singleton, hb7]; decide)] :
      (ptsTo (buf23 + 15#64) .full [bs23.getD 15 0#8] ∗ ptsTo (buf23 + 16#64) .full b7) =
        ptsTo (buf23 + 15#64) .full ([bs23.getD 15 0#8] ++ b7))
  td_step_ops
  ipm ctx rename H11 to hbuf8w
  ipm ctx rename H1 to h376w
  ipm ctx rename H to h384w
  ipm have hbuf8w consuming [hbuf8w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w64 h23_8] :
      ptsTo (buf23 + 15#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 (bs23.drop 15))) = ptsTo (buf23 + 15#64) .full (bs23.drop 15))
  ipm have hbufFull consuming [hbuf15, hbuf8w] by
    Entails.of_eq (by
      rw [List.take_take, Nat.min_eq_left (by decide),
          ptsTo_join_step (p := buf23) (q := buf23 + 15#64) (by simp [hbs23]) (by simp [hbs23]), List.take_append_drop] :
      (ptsTo buf23 .full ((bs23.take 16).take 15) ∗ ptsTo (buf23 + 15#64) .full (bs23.drop 15)) = ptsTo buf23 .full bs23)
  ipm have h376w consuming [h376w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 360) (b := 16) (c := 376) rfl, show (23#64 : BitVec 64) = BitVec.ofNat 64 bs23.length by rw [hbs23]]; rfl :
      ptsTo (ab 0 + 376#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 23#64)) = ptsTo (ab 0 + 360#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs23.length)))
  ipm have h384w consuming [h384w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 384#64) .full [msgType32.truncate 8])
  ipm have hv23Back consuming [hbufFull, hbufBlk] by
    Entails.of_eq (by
      simp only [VecBack, hbs23, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte] :
      (ptsTo buf23 .full bs23 ∗ m.Block buf23 23) = VecBack m.Block buf23 23 bs23)
  ipm have hv23Out consuming [h360w, h368w, h376w, hv23Back] by
    pack_rustVecU8_at m.Block (ab 0 + 360#64) buf23 23 bs23
      (ab0_off_bound hab (off := 360) (len := 24) (by omega)) ⟨by omega, by decide, hbuf_nz, fun _ => hbuf_bnd⟩
  ipm have h384_16 consuming [h384w, hpad15p] by
    Entails.of_eq (ptsTo_join_step (p := ab 0 + 384#64) (q := ab 0 + 385#64) (a := [msgType32.truncate 8]) (b := pad15)
      (by simp only [List.length_singleton]; bv_omega) (by simp only [List.length_singleton, hpad15]; decide))
  have hspe24 := spe_withString_wand m.Block (ab 0 + 360#64) sretPtr 24 bs23 (msgType32.truncate 8 :: pad15)
    hsret48 (by decide) (by simp [hpad15])
  rw [ab_add (ab 0) (a := 360) (b := 24) (c := 384) rfl] at hspe24
  ipm have ⟨pure t40, pure ht40, ht40p, hwand24⟩ consuming [hv23Out, h384_16] by hspe24
  have htag24 : (9223372036854775832#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
  rw [htag24, if_ofNat64_eq_zero hspqr.c63]
  ipm have hb0_28 consuming [hu0, hspC, hu16] by
    (show (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗ ptsToUninit (ab 0 + 16#64) 12) ⊢ |==> ptsToUninit (ab 0) 28 by
      ipm enter as [h1, h2, h3]
      ipm update h2 consuming [h2] by u_reclaim8 (ab 0 + 8#64) _
      ipm have ha consuming [h1, h2] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have ha consuming [ha, h3] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 12) (k := 28) rfl rfl
      ipm update intro; ipm goal exact ha)
  ipm have hb28_12 consuming [hmt, hu32] by
    (show (ptsTo (ab 0 + 28#64) .full (leBytes32 msgType32) ∗ ptsToUninit (ab 0 + 32#64) 8) ⊢ |==> ptsToUninit (ab 0 + 28#64) 12 by
      ipm enter as [h1, h2]
      ipm update h1 consuming [h1] by u_reclaim4 (ab 0 + 28#64) msgType32
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 28 4 8 32
      ipm update intro; ipm goal exact ha)
  ipm have hb400 consuming [hu400_1008] by AtomSep.bupd_intro _
  ipm goal apply by (td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
    tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hwand24]; · ipm frame
  ipm goal split left [hb0_28]; · ipm frame
  ipm goal split left [hb28_12]; · ipm frame
  ipm goal split left [h40]; · dsimp only [ptsToU64]; ipm frame
  ipm goal split left [hu48]; · ipm frame
  ipm goal split left [hrs2]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hlik]; · ipm frame
  ipm goal split left [hrik]; · ipm frame
  ipm goal split left [hu320a]; · ipm frame
  ipm goal split left [ht40p]; · ipm frame
  ipm goal split left [hb400]; · ipm frame
  ipm goal split left [hspBack]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm intro [hpoll, hheap, hu0_28, hu28_1380]
  ipm have hret consuming [hret] by hK55
  ipm goal apply hyp hret; ipm frame

private theorem td_blk38_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 32) (spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg)
    (spqrOut : Recv) (spqrCap : Nat) (hspqr : VecBackOk spqrPtr spqrCap spqrOut.state)
    (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa3)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full mp.ptr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToU64 (ab 0 + 32#64) .full c.receiverPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 48#64) .full c.senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1168#64) 112 ∗
      ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
      ptsToUninit (ab 0 + 1328#64) 80 ∗
      VecBack m.Block spqrPtr spqrCap spqrOut.state ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      AesHwStorageInv pl ∗ m.Heap pa3 sa3 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜(pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
              aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = none) ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block c.sretPtr none ∗
            SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
            TdAddrsC c,
            SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = some pt ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block c.sretPtr (some pt) ∗
            SessionStructureOwn m.Block c.statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            TdAddrsC c,
            SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []))) ⊢
    tdWP 38 [.int .w64 c.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 c.statePtr, .int .w64 c.smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 (BitVec.zeroExtend 64 1#32),
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE mp.pad4 0)),
      .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 1408#64),
      .int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  intro mks
  ipm enter as [hctx, hsret, hu0, hu8, h16, hu24, hmt, hrecv, h40, hsender, hrs2, hpqr, hlik, hrik, hu320, hq0p, hq1p, hq2p, hq3p, hu1168, h1280, h1288, h1296, hpqOpt, hu1328, hspBack, hmkgBack, hstate, hsAddr, hrAddr, hsmUnp, haesHw, hheap, hk]
  ipm have ⟨pure K38, pure hK38, hk⟩ consuming [hk] by hide_hyp
  have hsm_pack : SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ c.smPad)
    exact pure_sepConj_intro_left ⟨hc.hsm120, hc.hsmPad⟩ Entails.rfl
  ipm have ⟨pure pq24, pure hpq24, hpq24p, hpqWand⟩ consuming [hpqOpt] by
    reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1304#64) (ab 0 + 864#64)
      (ab0_off_bound hab (off := 864) (len := 24) (by omega))
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  ipm have [hpqLo, hpqHi] consuming [hpq24p] by
    Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 1304#64) (bs := pq24) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 1304) (b := 16) (c := 1320) rfl, leBytes64_word64_exact hpq8l] :
      ptsTo (ab 0 + 1304#64) .full pq24 =
        (ptsTo (ab 0 + 1304#64) .full (pq24.take 16) ∗
         ptsTo (ab 0 + 1320#64) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0))))
  ipm have [hu320_80, hu400r] consuming [hu320] by u_split_ab (ab 0) 320 80 704 400
  ipm have [hu400, hu404r] consuming [hu400r] by u_split_ab (ab 0) 400 4 700 404
  ipm have [hu404, hu408r] consuming [hu404r] by u_split_ab (ab 0) 404 4 696 408
  ipm have [h408a, hu416r] consuming [hu408r] by u_split_ab (ab 0) 408 8 688 416
  ipm have [h416a, hu424r] consuming [hu416r] by u_split_ab (ab 0) 416 8 680 424
  ipm have [hu424, hu440r] consuming [hu424r] by u_split_ab (ab 0) 424 16 664 440
  ipm have [hu440, hu456r] consuming [hu440r] by u_split_ab (ab 0) 440 16 648 456
  ipm have [hu456, hu472r] consuming [hu456r] by u_split_ab (ab 0) 456 16 632 472
  ipm have [hu472, hu488r] consuming [hu472r] by u_split_ab (ab 0) 472 16 616 488
  ipm have [hu488, hu864r] consuming [hu488r] by u_split_ab (ab 0) 488 376 240 864
  ipm have [hu864, hu880r] consuming [hu864r] by u_split_ab (ab 0) 864 16 224 880
  ipm have [hu880, hu888] consuming [hu880r] by u_split_ab (ab 0) 880 8 216 888
  have hq0l := mp.hq0
  have hq1l := mp.hq1
  have hq2l := mp.hq2
  have hq3l := mp.hq3
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H11111111111 to h8w
  ipm ctx rename H1111111111 to h400w
  ipm ctx rename H111111111 to h864w
  ipm ctx rename H11111111 to h880w
  ipm ctx rename H1111111 to h404w
  ipm ctx rename H111111 to h424w
  ipm ctx rename H11111 to h440w
  ipm ctx rename H1111 to h40w
  ipm ctx rename H111 to h408w
  ipm ctx rename H11 to h416w
  ipm ctx rename H1 to h456w
  ipm ctx rename H to h472w
  ipm have h8w consuming [h8w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
  ipm have h40w consuming [h40w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 40#64) .full (leBytes64 spqrPtr))
  ipm have h864w consuming [h864w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hpq16l] :
      ptsTo (ab 0 + 864#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (pq24.take 16))) = ptsTo (ab 0 + 864#64) .full (pq24.take 16))
  ipm have h880w consuming [h880w] by
    Entails.of_eq (by rw [le64_word64 hpq8l] :
      ptsTo (ab 0 + 880#64) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)) = ptsTo (ab 0 + 880#64) .full (pq24.drop 16))
  ipm have hpqDst consuming [h864w, h880w] by
    Entails.of_eq (by
      rw [ptsTo_join_step (p := ab 0 + 864#64) (q := ab 0 + 880#64) (a := pq24.take 16) (b := pq24.drop 16)
        (by rw [hpq16l]; bv_omega) (by rw [hpq16l, hpq8l]; decide), List.take_append_drop] :
      (ptsTo (ab 0 + 864#64) .full (pq24.take 16) ∗ ptsTo (ab 0 + 880#64) .full (pq24.drop 16)) =
        ptsTo (ab 0 + 864#64) .full pq24)
  ipm have hpqAt864 consuming [hpqWand, hpqDst] by sepImp_mp _ _
  ipm have h424w consuming [h424w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 mp.hq0] :
      ptsTo (ab 0 + 424#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 mp.q0)) = ptsTo (ab 0 + 424#64) .full mp.q0)
  ipm have h440w consuming [h440w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 mp.hq1] :
      ptsTo (ab 0 + 440#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 mp.q1)) = ptsTo (ab 0 + 440#64) .full mp.q1)
  ipm have h456w consuming [h456w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 mp.hq2] :
      ptsTo (ab 0 + 456#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 mp.q2)) = ptsTo (ab 0 + 456#64) .full mp.q2)
  ipm have h472w consuming [h472w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 mp.hq3] :
      ptsTo (ab 0 + 472#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 mp.q3)) = ptsTo (ab 0 + 472#64) .full mp.q3)
  ipm have h400w consuming [h400w] by
    Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 400#64) .full (leBytes32 w)) (show (BitVec.zeroExtend 64 1#32).truncate 32 = 1#32 by decide))
  ipm have h404w consuming [h404w] by
    Entails.of_eq (mp.hp4_eq.symm : ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE mp.pad4 0)) = ptsTo (ab 0 + 404#64) .full mp.pad4)
  ipm have [h424L, h432C, h436T] consuming [h424w, h440w, h456w, h472w] by Entails.of_eq mp.hsp_mkg64.symm
  ipm have h408w consuming [h408w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 408#64) .full (leBytes64 (BitVec.ofNat 64 mp.cap)))
  ipm have h416w consuming [h416w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl] : ptsTo (ab 0 + 416#64) .full (leBytes64 mp.ptr) = ptsTo (ab 0 + 408#64 + 8#64) .full (leBytes64 mp.ptr))
  ipm have h424L consuming [h424L] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl]; rfl : ptsToU64 (ab 0 + 424#64) .full _ = ptsTo (ab 0 + 408#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 mkg.seed.length)))
  ipm have hvOut consuming [h408w, h416w, h424L, hmkgBack] by
    pack_rustVecU8_at m.Block (ab 0 + 408#64) mp.ptr mp.cap mkg.seed
      (ab0_off_bound hab (off := 408) (len := 24) (by omega)) mp.vb
  ipm have hmkgVal consuming [h400w, h404w, hvOut, h432C, h436T] by
    (show (ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗ ptsTo (ab 0 + 404#64) .full mp.pad4 ∗
        RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed ∗ ptsToU32 (ab 0 + 432#64) .full mkg.counter ∗
        ptsTo (ab 0 + 436#64) .full mp.tail52) ⊢ MessageKeyGenValOwn m.Block (ab 0 + 400#64) .full (.seed mkg) by
      dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]
      ipm enter as [h1, h2, h3, h4, h5]
      ipm goal exists mp.pad4; ipm goal exists mp.tail52
      ipm goal split left []
      · ipm goal pure; exact ⟨ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 88) (by omega), mp.hp4, mp.ht52⟩
      · rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl, ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl,
            ab_add (ab 0) (a := 400) (b := 32) (c := 432) rfl, ab_add (ab 0) (a := 400) (b := 36) (c := 436) rfl]
        ipm frame)
  ipm update hr16 consuming [h16] by u_reclaim8 (ab 0 + 16#64) mp.ptr
  ipm have hu16_12 consuming [hr16, hu24] by u_merge_ab (ab 0) 16 8 4 24
  ipm update hrq0 consuming [hq0p] by ptsTo_reclaim_len 16 mp.hq0
  ipm update hrq1 consuming [hq1p] by ptsTo_reclaim_len 16 mp.hq1
  ipm update hrq2 consuming [hq2p] by ptsTo_reclaim_len 16 mp.hq2
  ipm update hrq3 consuming [hq3p] by ptsTo_reclaim_len 16 mp.hq3
  ipm have hu888_392 consuming [hu888, hrq0] by u_merge_ab (ab 0) 888 216 16 1104
  ipm have hu888_392 consuming [hu888_392, hrq1] by u_merge_ab (ab 0) 888 232 16 1120
  ipm have hu888_392 consuming [hu888_392, hrq2] by u_merge_ab (ab 0) 888 248 16 1136
  ipm have hu888_392 consuming [hu888_392, hrq3] by u_merge_ab (ab 0) 888 264 16 1152
  ipm have hu888_392 consuming [hu888_392, hu1168] by u_merge_ab (ab 0) 888 280 112 1168
  ipm update hr1280 consuming [h1280] by u_reclaim8 (ab 0 + 1280#64) _
  ipm update hr1288 consuming [h1288] by u_reclaim8 (ab 0 + 1288#64) _
  ipm update hr1296 consuming [h1296] by u_reclaim8 (ab 0 + 1296#64) _
  ipm update hr1304 consuming [hpqLo] by ptsTo_reclaim_len 16 hpq16l
  ipm update hr1320 consuming [hpqHi] by u_reclaim8 (ab 0 + 1320#64) _
  ipm have hu1280_128 consuming [hr1280, hr1288] by u_merge_ab (ab 0) 1280 8 8 1288
  ipm have hu1280_128 consuming [hu1280_128, hr1296] by u_merge_ab (ab 0) 1280 16 8 1296
  ipm have hu1280_128 consuming [hu1280_128, hr1304] by u_merge_ab (ab 0) 1280 24 16 1304
  ipm have hu1280_128 consuming [hu1280_128, hr1320] by u_merge_ab (ab 0) 1280 40 8 1320
  ipm have hu1280_128 consuming [hu1280_128, hu1328] by u_merge_ab (ab 0) 1280 48 80 1328
  ipm have [hu1280_84, hu1364_44] consuming [hu1280_128] by u_split_ab (ab 0) 1280 84 44 1364
  td_sret 17, 3, 2, (E.pext.mkg_generate_keys_ok hc.hvm (ab 0 + 400#64) (ab 0 + 864#64) (ab 0 + 1280#64) (.seed mkg) spqrOut.key salt pa3 sa3), mkgGenerateKeysSpec, [hu1280_84, hmkgVal, hpqAt864, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 88) (by omega),
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 864) (len := 24) (by omega),
        ab0_off_bound hab (off := 1280) (len := 84) (by omega),
        hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact mp.seed_lt)⟩
    · ipm frame
  ipm intro ⟨pure pa4, pure sa4, pure hp4, hmksAt, hu400_88, hu864_24, hheap⟩
  rcases hp4 with ⟨hpa4, hsa4⟩
  dsimp only [MessageKeysAt]
  ipm have ⟨pure _hmkB, hckey, hmack, hiv, hmctr⟩ from hyp hmksAt
  ipm have hmack consuming [hmack] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 32) (c := 1312) rfl] : ptsTo (ab 0 + 1280#64 + 32#64) .full _ = ptsTo (ab 0 + 1312#64) .full _)
  ipm have hiv consuming [hiv] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 64) (c := 1344) rfl] : ptsTo (ab 0 + 1280#64 + 64#64) .full _ = ptsTo (ab 0 + 1344#64) .full _)
  ipm have hmctr consuming [hmctr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 80) (c := 1360) rfl]; rfl : ptsToU32 (ab 0 + 1280#64 + 80#64) .full _ = ptsTo (ab 0 + 1360#64) .full (leBytes32 mks.counter))
  ipm have [hu400_48, hu448_40] consuming [hu400_88] by u_split_ab (ab 0) 400 48 40 448
  td_step_ops
  ipm have hsmOwn consuming [hsmUnp] by hsm_pack
  have hser_some : c.serAddrs ≠ none := by
    have hs := serializeProtocolAddresses_isSome c.senderDev32 c.recipientDev32 hc.hsnd_sid hc.hrcp_sid
    intro hn; simp [hn] at hs
  td_sret 18, 7, 7, (E.pext.signal_msg_verify_mac_ok hc.hvm (ab 0 + 400#64) c.smPtr c.senderPtr c.receiverPtr (ab 0 + 288#64) (ab 0 + 256#64) (ab 0 + 1312#64) c.dqSm .full .full .full c.sm c.smAddrs (ProtocolAddressOwn m.Block c.senderPtr c.dqS c.senderName c.senderDev32 ∗ ProtocolAddressOwn m.Block c.receiverPtr c.dqR c.recipientName c.recipientDev32) c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 (fun _ => ⟨c.dqS, c.dqR, c.senderName, c.recipientName, c.senderDev32, c.recipientDev32, rfl, rfl⟩)), signalMessageVerifyMacSpec, [hu400_48, hsmOwn, hsAddr, hrAddr, hrik, hlik, hmack, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 48) (by omega),
        ab0_off_bound hab (off := 1312) (len := 32) (by omega),
        hc.hsm_ser_lo, hc.hsm_ser_hi, hc.hsm_addrs,
        ⟨fun h0 => absurd h0 hc.hsender_nz, fun hn => absurd hn hser_some⟩,
        by omega, by omega⟩
    · ipm frame
  ipm intro ⟨pure pa5, pure sa5, pure hp5, hvmRes, hsmOwn, [hsAddr, hrAddr], hrik, hlik, hmack, hheap⟩
  rcases hp5 with ⟨hpa5, hsa5⟩
  v5_ipm_do prog_pure
  ipm update hr32 consuming [hrecv] by u_reclaim8 (ab 0 + 32#64) c.receiverPtr
  ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) c.senderPtr
  have hmack32 : (keyToBytes32 mks.macKey).length = 32 := by simp [keyToBytes32]
  ipm update hr1312 consuming [hmack] by ptsTo_reclaim_len 32 hmack32
  ipm update hr1360 consuming [hmctr] by u_reclaim4 (ab 0 + 1360#64) mks.counter
  ipm have hu1360_48 consuming [hr1360, hu1364_44] by u_merge_ab (ab 0) 1360 4 44 1364
  have hvm_eq : (if pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true
      then some true else some false) =
      some (pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey) := by
    cases pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey <;> rfl
  ipm have hvmRes consuming [hvmRes] by
    Entails.of_eq (congrArg (ResultNeg2AnyErrOwn m.Block 1 (fun p d (v : Bool) => ptsToU8 p d (if v then 1#8 else 0#8)) (ab 0 + 400#64) .full) hvm_eq)
  dsimp only [ResultNeg2AnyErrOwn]
  ipm have ⟨pure macPad, pure hmacP, h400w, h408b, h409p⟩ from hyp hvmRes
  rcases hmacP with ⟨_, _, hmacPad⟩
  ipm have h408b consuming [h408b] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : ptsToU8 (ab 0 + 400#64 + 8#64) .full _ = ptsToU8 (ab 0 + 408#64) .full _)
  ipm have h409p consuming [h409p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 9) (c := 409) rfl] : ptsTo (ab 0 + 400#64 + 9#64) .full _ = ptsTo (ab 0 + 409#64) .full macPad)
  dsimp only [ptsToU64, ptsToU8]
  td_step_ops
  rw [show (Protocol.DefsLayout.resultOkNeg2Word + 2#64 != 0#64) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_enter
  td_step_ops
  cases hmac : pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (BitVec.zeroExtend 64 0#8 &&& 1#64 == 0#64) = true by decide]
    simp only [↓reduceIte]
    ipm update hr400 consuming [h400w] by u_reclaim8 (ab 0 + 400#64) _
    ipm update hr408 consuming [h408b] by u_reclaim1 (ab 0 + 408#64) _
    ipm update hr409 consuming [h409p] by ptsTo_reclaim_len 39 hmacPad
    have hckey32 : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
    have hiv16 : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
    ipm update hr1280 consuming [hckey] by ptsTo_reclaim_len 32 hckey32
    ipm update hr1344 consuming [hiv] by ptsTo_reclaim_len 16 hiv16
    ipm have hu400_1008 consuming [hr400, hr408] by u_merge_ab (ab 0) 400 8 1 408
    ipm have hu400_1008 consuming [hu400_1008, hr409] by u_merge_ab (ab 0) 400 9 39 409
    ipm have hu400_1008 consuming [hu400_1008, hu448_40] by u_merge_ab (ab 0) 400 48 40 448
    ipm have hu400_1008 consuming [hu400_1008, hu488] by u_merge_ab (ab 0) 400 88 376 488
    ipm have hu400_1008 consuming [hu400_1008, hu864_24] by u_merge_ab (ab 0) 400 464 24 864
    ipm have hu400_1008 consuming [hu400_1008, hu888_392] by u_merge_ab (ab 0) 400 488 392 888
    ipm have hu400_1008 consuming [hu400_1008, hr1280] by u_merge_ab (ab 0) 400 880 32 1280
    ipm have hu400_1008 consuming [hu400_1008, hr1312] by u_merge_ab (ab 0) 400 912 32 1312
    ipm have hu400_1008 consuming [hu400_1008, hr1344] by u_merge_ab (ab 0) 400 944 16 1344
    ipm have hu400_1008 consuming [hu400_1008, hu1360_48] by u_merge_ab (ab 0) 400 960 48 1360
    ipm goal apply by (td_blk55_ok E ab retPost tailPost hab msgType32 c.sretPtr spqrPtr tr rs2 spqrOut.state spqrCap pa5 sa5
      hc.hsret48 hspqr (by omega) (by omega))
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [h8w]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu16_12]; · ipm frame
    ipm goal split left [hmt]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hr32]; · ipm frame
    ipm goal split left [h40w]; · ipm frame
    ipm goal split left [hr48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_80]; · ipm frame
    ipm goal split left [hu400_1008]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu0_28, hu28_1380]
    ipm have hret_err consuming [hk] by Entails.trans hK38 sepAnd_fst
    ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ (pa5 - mallocPhysCost 23)
    ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ (sa5 - mallocSlotsCost 23)
    ipm goal apply hyp hret_err
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl hmac, by omega, by omega⟩
    ipm frame
  | true =>
    simp only [↓reduceIte]
    rw [show (BitVec.zeroExtend 64 1#8 &&& 1#64 == 0#64) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm update hr400 consuming [h400w] by u_reclaim8 (ab 0 + 400#64) _
    ipm update hr408 consuming [h408b] by u_reclaim1 (ab 0 + 408#64) _
    ipm update hr409 consuming [h409p] by ptsTo_reclaim_len 39 hmacPad
    ipm have hu320_960 consuming [hu320_80, hr400] by u_merge_ab (ab 0) 320 80 8 400
    ipm have hu320_960 consuming [hu320_960, hr408] by u_merge_ab (ab 0) 320 88 1 408
    ipm have hu320_960 consuming [hu320_960, hr409] by u_merge_ab (ab 0) 320 89 39 409
    ipm have hu320_960 consuming [hu320_960, hu448_40] by u_merge_ab (ab 0) 320 128 40 448
    ipm have hu320_960 consuming [hu320_960, hu488] by u_merge_ab (ab 0) 320 168 376 488
    ipm have hu320_960 consuming [hu320_960, hu864_24] by u_merge_ab (ab 0) 320 544 24 864
    ipm have hu320_960 consuming [hu320_960, hu888_392] by u_merge_ab (ab 0) 320 568 392 888
    dsimp only [SignalMessageOwn]
    ipm have ⟨pure smP7, pure hsmP7P, hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p⟩ from hyp hsmOwn
    ipm goal apply by (td_blk40_ok E ab retPost tailPost hab msgType32 c.smPtr c.sretPtr c.statePtr spqrPtr c.dqSm
      tr rs2 c.sd1 c.sm spqrOut.state spqrCap mks pa5 sa5 hc.hsret48 hc.hsm_ct hspqr hc.hfmt (by omega) (by omega))
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [h8w]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu16_12]; · ipm frame
    ipm goal split left [hmt]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hr32]; · ipm frame
    ipm goal split left [h40w]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hr48]; · ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_960]; · ipm frame
    ipm goal split left [hckey]; · ipm frame
    ipm goal split left [hr1312]; · ipm frame
    ipm goal split left [hiv]; · ipm frame
    ipm goal split left [hu1360_48]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hstate]; · ipm frame
    ipm goal split left [hsmCt]; · ipm frame
    ipm goal split left [haesHw]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split
    · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure haesN
      ipm intro [hpoll, hstate, hsmCt, haesHw, hheap, hu0_28, hu28_1380]
      ipm have hret_err consuming [hk] by Entails.trans hK38 sepAnd_fst
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa'
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_err
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inr haesN.1, by omega, by omega⟩
      ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
        (show SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs smP7 ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs by
          dsimp only [SignalMessageOwn, SmUnpacked]
          refine Entails.trans ?_ (sepExists_intro _ smP7)
          exact pure_sepConj_intro_left hsmP7P Entails.rfl)
      ipm frame
    · ipm intro pure pt; ipm intro pure pa'; ipm intro pure sa'; ipm intro pure haesS
      ipm intro [hpoll, hstate, hsmCt, haesHw, hheap, hu0_28, hu28_1380]
      ipm have hret_ok consuming [hk] by Entails.trans hK38 sepAnd_snd
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pt
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pa'
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_ok
      ipm goal split left []; · ipm goal pure; exact ⟨hmac, haesS.1, by omega, by omega⟩
      ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
        (show SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs smP7 ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs by
          dsimp only [SignalMessageOwn, SmUnpacked]
          refine Entails.trans ?_ (sepExists_intro _ smP7)
          exact pure_sepConj_intro_left hsmP7P Entails.rfl)
      ipm frame

private theorem td_blk59_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkgSeed fmtBs t16 : List (BitVec 8)) (tag mkgCap pa4 sa4 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : t16.length = 16)
    (hmkg : VecBackOk mkgPtr mkgCap mkgSeed)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 88 ∗
      RustVecU8Own m.Block (ab 0 + 408#64) .full fmtBs ∗
      ptsTo (ab 0 + 432#64) .full t16 ∗
      ptsToUninit (ab 0 + 448#64) 960 ∗
      VecBack m.Block mkgPtr mkgCap mkgSeed ∗
      m.Heap pa4 sa4 ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa4 sa4 ∗
          ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost [])) ⊢
    tdWP 59 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 (BitVec.zeroExtend 64 1#32),
      .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hsret, hu0, h16, hu24, hmt, hrecv, h40, hsender, hrs2, hpqr, hlik, hrik, hu320, hfmt, ht16p, hu448, hmkgBack, hheap, hret]
  have hspe := spe_withString_wand m.Block (ab 0 + 408#64) sretPtr tag fmtBs t16 hsret48 htag ht16
  rw [ab_add (ab 0) (a := 408) (b := 24) (c := 432) rfl] at hspe
  ipm have ⟨pure t40, pure ht40, ht40p, hwand⟩ consuming [hfmt, ht16p] by hspe
  have ht0l : (t40.take 8).length = 8 := by simp [ht40]
  have ht1l : ((t40.drop 8).take 8).length = 8 := by simp [ht40]
  have ht2l : ((t40.drop 16).take 16).length = 16 := by simp [ht40]
  have ht3l : (t40.drop 32).length = 8 := by simp [ht40]
  ipm have [hb0, hb1, hb2, hb3] consuming [ht40p] by
    Entails.of_eq (ptsTo_split4 8 8 16 (p := ab 0 + 408#64) (bs := t40) (by omega) (by omega))
  ipm have hb1 consuming [hb1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl] : ptsTo (ab 0 + 408#64 + 8#64) .full _ = ptsTo (ab 0 + 416#64) .full _)
  ipm have hb2 consuming [hb2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl] : ptsTo (ab 0 + 408#64 + 16#64) .full _ = ptsTo (ab 0 + 424#64) .full _)
  ipm have hb3 consuming [hb3] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl] : ptsTo (ab 0 + 408#64 + 32#64) .full _ = ptsTo (ab 0 + 440#64) .full _)
  ipm have hb0 consuming [hb0] by Entails.of_eq (congrArg (ptsTo _ .full) (leBytes64_word64_exact ht0l).symm)
  ipm have hb1 consuming [hb1] by Entails.of_eq (congrArg (ptsTo _ .full) (leBytes64_word64_exact ht1l).symm)
  ipm have hb3 consuming [hb3] by Entails.of_eq (congrArg (ptsTo _ .full) (leBytes64_word64_exact ht3l).symm)
  ipm have [hu320a, hu360r] consuming [hu320] by u_split_ab (ab 0) 320 40 48 360
  ipm have [h360a, hu368r] consuming [hu360r] by u_split_ab (ab 0) 360 8 40 368
  ipm have [h368a, hu376r] consuming [hu368r] by u_split_ab (ab 0) 368 8 32 376
  ipm have [hu376, hu392r] consuming [hu376r] by u_split_ab (ab 0) 376 16 16 392
  ipm have [hu392, hu400] consuming [hu392r] by u_split_ab (ab 0) 392 8 8 400
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H111 to h392w
  ipm ctx rename H11 to h376w
  ipm ctx rename H1 to h360w
  ipm ctx rename H to h368w
  ipm have h376w consuming [h376w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht2l] :
      ptsTo (ab 0 + 376#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((t40.drop 16).take 16))) = ptsTo (ab 0 + 376#64) .full ((t40.drop 16).take 16))
  ipm have ht40Dst consuming [h360w, h368w, h376w, h392w] by
    Entails.of_eq (by
      rw [le64_word64 ht0l, le64_word64 ht1l, le64_word64 ht3l]
      simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        ptsTo_join4 8 8 16 (p := ab 0 + 360#64) (bs := t40) (by omega) (by omega) :
      (ptsTo (ab 0 + 360#64) .full (leBytes64 (word64OfBytesLE (t40.take 8) 0)) ∗
       ptsTo (ab 0 + 368#64) .full (leBytes64 (word64OfBytesLE ((t40.drop 8).take 8) 0)) ∗
       ptsTo (ab 0 + 376#64) .full ((t40.drop 16).take 16) ∗
       ptsTo (ab 0 + 392#64) .full (leBytes64 (word64OfBytesLE (t40.drop 32) 0))) =
        ptsTo (ab 0 + 360#64) .full t40)
  v5_ipm_do prog_enter
  td_step_ops
  rw [if_ofNat64_eq_zero hmkg.c63]
  by_cases hc0 : mkgCap = 0
  · subst hc0; simp only [↓reduceIte]
    ipm update [hrcs, hu80, hpqr, hu256_64] consuming [hrs2, hpqr, hlik, hrik] by
      reclaim_tr_from_parts m.Block ab hab tr rs2
    ipm have hu256_104 consuming [hu256_64, hu320a] by u_merge_ab (ab 0) 256 64 40 320
    ipm update hr16 consuming [h16] by u_reclaim8 (ab 0 + 16#64) mkgPtr
    ipm have hu0_28 consuming [hu0, hr16] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 8) (k := 24) rfl rfl
    ipm have hu0_28 consuming [hu0_28, hu24] by u_merge (p := ab 0) (q := ab 0 + 24#64) (m := 24) (n := 4) (k := 28) rfl rfl
    ipm update hr28 consuming [hmt] by u_reclaim4 (ab 0 + 28#64) msgType32
    ipm update hr32 consuming [hrecv] by u_reclaim8 (ab 0 + 32#64) receiverPtr
    ipm update hr40 consuming [h40] by u_reclaim8 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) senderPtr
    ipm have hu28_28 consuming [hr28, hr32] by u_merge_ab (ab 0) 28 4 8 32
    ipm have hu28_28 consuming [hu28_28, hr40] by u_merge_ab (ab 0) 28 12 8 40
    ipm have hu28_28 consuming [hu28_28, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm update hrb0 consuming [hb0] by u_reclaim8 (ab 0 + 408#64) _
    ipm update hrb1 consuming [hb1] by u_reclaim8 (ab 0 + 416#64) _
    ipm update hrb2 consuming [hb2] by ptsTo_reclaim_len 16 ht2l
    ipm update hrb3 consuming [hb3] by u_reclaim8 (ab 0 + 440#64) _
    ipm have hu400_1008 consuming [hu400, hrb0] by u_merge_ab (ab 0) 400 8 8 408
    ipm have hu400_1008 consuming [hu400_1008, hrb1] by u_merge_ab (ab 0) 400 16 8 416
    ipm have hu400_1008 consuming [hu400_1008, hrb2] by u_merge_ab (ab 0) 400 24 16 424
    ipm have hu400_1008 consuming [hu400_1008, hrb3] by u_merge_ab (ab 0) 400 40 8 440
    ipm have hu400_1008 consuming [hu400_1008, hu448] by u_merge_ab (ab 0) 400 48 960 448
    ipm have hmkgBack consuming [hmkgBack] by Entails.of_eq (by simp only [VecBack, ↓reduceIte] : VecBack m.Block mkgPtr 0 mkgSeed = emp)
    ipm ctx clear [hmkgBack]
    ipm goal apply by (td_blk13_full_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand]; · ipm frame
    ipm goal split left [hu28_28]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu256_104]; · ipm frame
    ipm goal split left [ht40Dst]; · ipm frame
    ipm goal split left [hu400_1008]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu28_1380]
    ipm goal apply hyp hret; ipm frame
  · simp only [hc0, ↓reduceIte]
    v5_ipm_do prog_enter
    td_step_ops
    ipm update [hrcs, hu80, hpqr, hu256_64] consuming [hrs2, hpqr, hlik, hrik] by
      reclaim_tr_from_parts m.Block ab hab tr rs2
    ipm have hu256_104 consuming [hu256_64, hu320a] by u_merge_ab (ab 0) 256 64 40 320
    ipm update hr16 consuming [h16] by u_reclaim8 (ab 0 + 16#64) mkgPtr
    ipm have hu0_28 consuming [hu0, hr16] by u_merge (p := ab 0) (q := ab 0 + 16#64) (m := 16) (n := 8) (k := 24) rfl rfl
    ipm have hu0_28 consuming [hu0_28, hu24] by u_merge (p := ab 0) (q := ab 0 + 24#64) (m := 24) (n := 4) (k := 28) rfl rfl
    ipm update hr28 consuming [hmt] by u_reclaim4 (ab 0 + 28#64) msgType32
    ipm update hr32 consuming [hrecv] by u_reclaim8 (ab 0 + 32#64) receiverPtr
    ipm update hr40 consuming [h40] by u_reclaim8 (ab 0 + 40#64) _
    ipm update hr48 consuming [hsender] by u_reclaim8 (ab 0 + 48#64) senderPtr
    ipm have hu28_28 consuming [hr28, hr32] by u_merge_ab (ab 0) 28 4 8 32
    ipm have hu28_28 consuming [hu28_28, hr40] by u_merge_ab (ab 0) 28 12 8 40
    ipm have hu28_28 consuming [hu28_28, hr48] by u_merge_ab (ab 0) 28 20 8 48
    ipm update hrb0 consuming [hb0] by u_reclaim8 (ab 0 + 408#64) _
    ipm update hrb1 consuming [hb1] by u_reclaim8 (ab 0 + 416#64) _
    ipm update hrb2 consuming [hb2] by ptsTo_reclaim_len 16 ht2l
    ipm update hrb3 consuming [hb3] by u_reclaim8 (ab 0 + 440#64) _
    ipm have hu400_1008 consuming [hu400, hrb0] by u_merge_ab (ab 0) 400 8 8 408
    ipm have hu400_1008 consuming [hu400_1008, hrb1] by u_merge_ab (ab 0) 400 16 8 416
    ipm have hu400_1008 consuming [hu400_1008, hrb2] by u_merge_ab (ab 0) 400 24 16 424
    ipm have hu400_1008 consuming [hu400_1008, hrb3] by u_merge_ab (ab 0) 400 40 8 440
    ipm have hu400_1008 consuming [hu400_1008, hu448] by u_merge_ab (ab 0) 400 48 960 448
    ipm have [hmBs, hmUn, hmBlk] consuming [hmkgBack] by
      Entails.of_eq (by simp only [VecBack, hc0, ↓reduceIte] :
        VecBack m.Block mkgPtr mkgCap mkgSeed =
          (ptsTo mkgPtr .full mkgSeed ∗ ptsToUninit (mkgPtr + BitVec.ofNat 64 mkgSeed.length) (mkgCap - mkgSeed.length) ∗ m.Block mkgPtr mkgCap))
    ipm update hmUnAll consuming [hmBs, hmUn] by reclaim_vec_backing hmkg.le
    ipm goal apply by (td_blk62_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) mkgPtr mkgCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40 hmkg.nz)
    ipm goal split left [hmUnAll]; · ipm frame
    ipm goal split left [hmBlk]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hwand]; · ipm frame
    ipm goal split left [hu28_28]; · ipm frame
    ipm goal split left [hrcs]; · ipm frame
    ipm goal split left [hu80]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hu256_104]; · ipm frame
    ipm goal split left [ht40Dst]; · ipm frame
    ipm goal split left [hu400_1008]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hpoll, hheap, hu28_1380]
    ipm goal apply hyp hret; ipm frame

private theorem td_blk48_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrErr : Error)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg) (tail16 : List (BitVec 8)) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht16 : tail16.length = 16)
    (hlen_spqr : spqrErrLenOk spqrErr) (hfmt : pops.allowAllocFormat)
    (hpa3 : pops.callPhys ≤ pa3) (hsa3 : pops.callSlots ≤ sa3)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full mp.ptr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1168#64) 112 ∗
      ptsToU64 (ab 0 + 1280#64) .full vecNoneNicheWord ∗
      SpqrErrorOwn (ab 0 + 1288#64) .full spqrErr ∗
      ptsTo (ab 0 + 1312#64) .full tail16 ∗
      ptsToUninit (ab 0 + 1328#64) 80 ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      m.Heap pa3 sa3 ∗
      (∀ₛ pa4 sa4 : Nat, ⌜pa3 - pops.callPhys ≤ pa4 ∧ sa3 - pops.callSlots ≤ sa4⌝ -∗
        ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa4 sa4 ∗
            ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 1380) -∗ retPost []))) ⊢
    tdWP 48 [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 (BitVec.zeroExtend 64 1#32),
      .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hsret, hu0, h16, hu24, hmt, hrecv, h40, hsender, hrs2, hpqr, hlik, hrik, hu320, hq0p, hq1p, hq2p, hq3p, hu1168, h1280, herr, ht16p, hu1328, hmkgBack, hheap, hret]
  have h16_944 : (leBytes64 (ab 0 + 1024#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)).length = 16 := by simp [leBytes64]
  have hrecl_spqr : SpqrErrorOwn (ab 0 + 1024#64) .full spqrErr ⊢ |==> ptsToUninit (ab 0 + 1024#64) 24 := by
    dsimp only [SpqrErrorOwn]
    refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
    exact Entails.trans (AtomSep.sepConj_elim_left _ _) (ptsTo_reclaim_len 24 hbm.1)
  ipm have ⟨pure ebs16, pure ehi8, pure heP, he16, he8, heWand⟩ consuming [herr] by
    expose_spqrErrorOwn_to (ab 0 + 1288#64) (ab 0 + 1024#64) spqrErr
      (ab0_off_bound hab (off := 1024) (len := 24) (by omega))
  rcases heP with ⟨hebs16, hehi8⟩
  ipm have he8 consuming [he8] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1288) (b := 16) (c := 1304) rfl, leBytes64_word64_exact hehi8] :
      ptsTo (ab 0 + 1288#64 + 16#64) .full ehi8 = ptsTo (ab 0 + 1304#64) .full (leBytes64 (word64OfBytesLE ehi8 0)))
  ipm have [hu320_88, hu408r] consuming [hu320] by u_split_ab (ab 0) 320 88 696 408
  ipm have [hu408, hu432r] consuming [hu408r] by u_split_ab (ab 0) 408 24 672 432
  ipm have [hu432, hu448r] consuming [hu432r] by u_split_ab (ab 0) 432 16 656 448
  ipm have [hu448_496, hu944r] consuming [hu448r] by u_split_ab (ab 0) 448 496 160 944
  ipm have [hu944, hu952r] consuming [hu944r] by u_split_ab (ab 0) 944 8 152 952
  ipm have [hu952, hu960r] consuming [hu952r] by u_split_ab (ab 0) 952 8 144 960
  ipm have [hu960, hu1024r] consuming [hu960r] by u_split_ab (ab 0) 960 64 80 1024
  ipm have [hu1024, hu1040r] consuming [hu1024r] by u_split_ab (ab 0) 1024 16 64 1040
  ipm have [hu1040, hu1048] consuming [hu1040r] by u_split_ab (ab 0) 1040 8 56 1048
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to h1024w
  ipm have h1024w consuming [h1024w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hebs16] :
      ptsTo (ab 0 + 1024#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ebs16)) = ptsTo (ab 0 + 1024#64) .full ebs16)
  have he16_sp : ptsTo (ab 0 + 1024#64) .full ebs16 =
      (ptsTo (ab 0 + 1024#64) .full [ebs16.getD 0 0#8] ∗ ptsTo (ab 0 + 1025#64) .full (ebs16.drop 1)) := by
    rw [ptsTo_split2 (p := ab 0 + 1024#64) (bs := ebs16) (n := 1) (by omega) (by omega),
        ab_add (ab 0) (a := 1024) (b := 1) (c := 1025) rfl]
    have h0 : ebs16.take 1 = [ebs16.getD 0 0#8] := by simpa using list_take1_drop ebs16 0 0#8 (by omega)
    rw [h0]
  ipm have [h1024b, h1025r] consuming [h1024w] by Entails.of_eq he16_sp
  td_step_ops
  ipm ctx rename H to h1040w
  ipm have h1024w consuming [h1024b, h1025r] by Entails.of_eq he16_sp.symm
  ipm have h1040w consuming [h1040w] by
    Entails.of_eq (by rw [leBytes64_word64_exact hehi8, ← ab_add (ab 0) (a := 1024) (b := 16) (c := 1040) rfl] :
      ptsTo (ab 0 + 1040#64) .full (leBytes64 (word64OfBytesLE ehi8 0)) = ptsTo (ab 0 + 1024#64 + 16#64) .full ehi8)
  ipm have herr1024 consuming [heWand, h1024w, h1040w] by sepImp_mp _ _
  ipm have hb1048_360 consuming [hu1048, hq0p, hq1p, hq2p, hq3p, hu1168, h1280, he16, he8, ht16p, hu1328] by
    (show (ptsToUninit (ab 0 + 1048#64) 56 ∗ ptsTo (ab 0 + 1104#64) .full mp.q0 ∗
        ptsTo (ab 0 + 1120#64) .full mp.q1 ∗ ptsTo (ab 0 + 1136#64) .full mp.q2 ∗
        ptsTo (ab 0 + 1152#64) .full mp.q3 ∗ ptsToUninit (ab 0 + 1168#64) 112 ∗
        ptsTo (ab 0 + 1280#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ab 0 + 1288#64) .full ebs16 ∗
        ptsTo (ab 0 + 1304#64) .full (leBytes64 (word64OfBytesLE ehi8 0)) ∗
        ptsTo (ab 0 + 1312#64) .full tail16 ∗ ptsToUninit (ab 0 + 1328#64) 80) ⊢ |==> ptsToUninit (ab 0 + 1048#64) 360 by
      ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      ipm update h2 consuming [h2] by ptsTo_reclaim_len 16 mp.hq0
      ipm update h3 consuming [h3] by ptsTo_reclaim_len 16 mp.hq1
      ipm update h4 consuming [h4] by ptsTo_reclaim_len 16 mp.hq2
      ipm update h5 consuming [h5] by ptsTo_reclaim_len 16 mp.hq3
      ipm update h7 consuming [h7] by u_reclaim8 (ab 0 + 1280#64) _
      ipm update h8 consuming [h8] by ptsTo_reclaim_len 16 hebs16
      ipm update h9 consuming [h9] by u_reclaim8 (ab 0 + 1304#64) _
      ipm update h10 consuming [h10] by ptsTo_reclaim_len 16 ht16
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 1048 56 16 1104
      ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 1048 72 16 1120
      ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 1048 88 16 1136
      ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 1048 104 16 1152
      ipm have ha consuming [ha, h6] by u_merge_ab (ab 0) 1048 120 112 1168
      ipm have ha consuming [ha, h7] by u_merge_ab (ab 0) 1048 232 8 1280
      ipm have ha consuming [ha, h8] by u_merge_ab (ab 0) 1048 240 16 1288
      ipm have ha consuming [ha, h9] by u_merge_ab (ab 0) 1048 256 8 1304
      ipm have ha consuming [ha, h10] by u_merge_ab (ab 0) 1048 264 16 1312
      ipm have ha consuming [ha, h11] by u_merge_ab (ab 0) 1048 280 80 1328
      ipm update intro; ipm goal exact ha)
  split
  all_goals
    ipm update hu1048_360 from hyp hb1048_360
    v5_ipm_do prog_enter
    td_step_ops
    ipm ctx rename H1 to h944w
    ipm ctx rename H to h952w
    rw [td_symAddr24_eq pl ctx m pops, td_symAddr25_eq pl ctx m pops]
    ipm have h944w consuming [h944w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 944#64) .full (leBytes64 (ab 0 + 1024#64)))
    ipm have h952w consuming [h952w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 952#64) .full (leBytes64 (pl.symAddr spqrErrorFmtSym)))
    ipm have h944_16 consuming [h944w, h952w] by
      Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 944) (b := 952) (ab 0 + 1024#64) (pl.symAddr spqrErrorFmtSym) rfl)
    ipm update ⟨pure pad16, pure hpad16, hpad16p⟩ from hyp hu432
    td_sret 26, 3, 2, (E.pext.alloc_format_inner_err_ok hfmt (pl.atomAddr str1_1_off2faAtom.id) (ab 0 + 944#64) (ab 0 + 1024#64) (ab 0 + 408#64) .full spqrErr pa3 sa3 (Or.inr rfl) hlen_spqr), allocFmtFormatInnerErrSpec, [hu408, h944_16, herr1024, hheap] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 944) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 408) (len := 24) (by omega), hpa3, hsa3⟩
      · ipm frame
    ipm intro ⟨pure fmtBs, pure pa4, pure sa4, pure hp4, hfmt, h944_16, herr1024, hheap⟩
    rcases hp4 with ⟨hpa4, hsa4⟩
    ipm have hb448_960 consuming [hu448_496, h944_16, hu960, herr1024, hu1048_360] by
      (show (ptsToUninit (ab 0 + 448#64) 496 ∗
          ptsTo (ab 0 + 944#64) .full (leBytes64 (ab 0 + 1024#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) ∗
          ptsToUninit (ab 0 + 960#64) 64 ∗ SpqrErrorOwn (ab 0 + 1024#64) .full spqrErr ∗
          ptsToUninit (ab 0 + 1048#64) 360) ⊢ |==> ptsToUninit (ab 0 + 448#64) 960 by
        ipm enter as [h1, h2, h3, h4, h5]
        ipm update h2 consuming [h2] by ptsTo_reclaim_len 16 h16_944
        ipm update h4 consuming [h4] by hrecl_spqr
        ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 448 496 16 944
        ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 448 512 64 960
        ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 448 576 24 1024
        ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 448 600 360 1048
        ipm update intro; ipm goal exact ha)
  on_goal 1 =>
    have hp8a : (pad16.take 8).length = 8 := by simp [hpad16]
    have hp8b : (pad16.drop 8).length = 8 := by simp [hpad16]
    ipm have [h432a, h440a] consuming [hpad16p] by
      Entails.of_eq (by rw [ptsTo_split2 (p := ab 0 + 432#64) (bs := pad16) (n := 8) (by omega) (by omega), ab_add (ab 0) (a := 432) (b := 8) (c := 440) rfl] :
        ptsTo (ab 0 + 432#64) .full pad16 = (ptsTo (ab 0 + 432#64) .full (pad16.take 8) ∗ ptsTo (ab 0 + 440#64) .full (pad16.drop 8)))
    ipm have h432a consuming [h432a] by Entails.of_eq (congrArg (ptsTo _ .full) (le64_word64 hp8a).symm)
    ipm have h440a consuming [h440a] by Entails.of_eq (congrArg (ptsTo _ .full) (le64_word64 hp8b).symm)
    td_step_ops
    ipm ctx rename H1 to h432w
    ipm ctx rename H to h440w
    rw [td_symAddr32_eq pl ctx m pops]
    ipm have h432w consuming [h432w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 432#64) .full (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id)))
    ipm have h440w consuming [h440w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 440#64) .full (leBytes64 (BitVec.zeroExtend 64 7#32)))
    ipm have h432_16 consuming [h432w, h440w] by
      Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 432) (b := 440)
        (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) (BitVec.zeroExtend 64 7#32) rfl)
    rw [show (9223372036854775809#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 1 by decide]
    ipm update hu448_960 from hyp hb448_960
    ipm goal apply by (td_blk59_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mp.ptr
      tr rs2 mkg.seed fmtBs (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) ++ leBytes64 (BitVec.zeroExtend 64 7#32))
      1 mp.cap pa4 sa4 hsret48 (by decide) (by simp [leBytes64]) mp.vb)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [h16]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu24]; · ipm frame
    ipm goal split left [hmt]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h40]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_88]; · ipm frame
    ipm goal split left [hfmt]; · ipm frame
    ipm goal split left [h432_16]; · ipm frame
    ipm goal split left [hu448_960]; · ipm frame
    ipm goal split left [hmkgBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
  on_goal 2 =>
    have hpad15 : (pad16.drop 1).length = 15 := by simp [hpad16]
    have hpad1 : pad16.take 1 = [pad16.getD 0 0#8] := by
      cases pad16 with | nil => simp at hpad16 | cons b _ => rfl
    ipm have [hu432a, hpad15p] consuming [hpad16p] by
      Entails.of_eq (by rw [ptsTo_split2 (p := ab 0 + 432#64) (bs := pad16) (n := 1) (by omega) (by omega), ab_add (ab 0) (a := 432) (b := 1) (c := 433) rfl, hpad1] :
        ptsTo (ab 0 + 432#64) .full pad16 = (ptsTo (ab 0 + 432#64) .full [pad16.getD 0 0#8] ∗ ptsTo (ab 0 + 433#64) .full (pad16.drop 1)))
    td_step_ops
    ipm ctx rename H to h432w
    ipm have h432w consuming [h432w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 432#64) .full [msgType32.truncate 8])
    ipm have h432_16 consuming [h432w, hpad15p] by
      Entails.of_eq (ptsTo_join_step (p := ab 0 + 432#64) (q := ab 0 + 433#64) (a := [msgType32.truncate 8]) (b := pad16.drop 1)
        (by simp only [List.length_singleton]; bv_omega) (by simp only [List.length_singleton, hpad15]; decide))
    rw [show (9223372036854775832#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 24 by decide]
    ipm update hu448_960 from hyp hb448_960
    ipm goal apply by (td_blk59_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mp.ptr
      tr rs2 mkg.seed fmtBs (msgType32.truncate 8 :: pad16.drop 1)
      24 mp.cap pa4 sa4 hsret48 (by decide) (by simp [hpad16]) mp.vb)
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [h16]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu24]; · ipm frame
    ipm goal split left [hmt]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h40]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_88]; · ipm frame
    ipm goal split left [hfmt]; · ipm frame
    ipm goal split left [h432_16]; · ipm frame
    ipm goal split left [hu448_960]; · ipm frame
    ipm goal split left [hmkgBack]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
  all_goals
    ipm intro [hpoll, hheap, hu0_28, hu28_1380]
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ pa4
    ipm have hret consuming [hret] by AtomSep.sepForall_elim _ sa4
    ipm goal apply hyp hret
    ipm goal split left []; · ipm goal pure; exact ⟨hpa4, hsa4⟩
    ipm frame

private theorem td_blk37_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg)
    (pa2 sa2 : Nat) (stage34Panic : Bool)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true → stage34Panic = true)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa2)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full mp.ptr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
      ptsToU32 (ab 0 + 28#64) .full msgType32 ∗ ptsToU64 (ab 0 + 32#64) .full c.receiverPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 48#64) .full c.senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1168#64) 112 ∗
      ptsToUninit (ab 0 + 1280#64) 48 ∗ ptsToUninit (ab 0 + 1328#64) 80 ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜((∃ spqrErr, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .error (.err spqrErr)) ∨
            ∃ spqrOut salt, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .ok spqrOut ∧
              recvKeyToSalt? spqrOut.key = some salt ∧
              let mks := evalMkgGenerateKeys F (.seed mkg) salt
              (pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
               aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                 (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = none)) ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          TdRetC (m := m) ab c none c.sd1 pa' sa' -∗ retPost []) ∧ₛ
       (∀ₛ (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .ok spqrOut ∧
            recvKeyToSalt? spqrOut.key = some salt ∧
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = some pt ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          TdRetC (m := m) ab c (some pt)
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } pa' sa' -∗ retPost []))) ⊢
    tdWP 37 [.int .w64 c.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 c.statePtr, .int .w64 c.smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 (BitVec.zeroExtend 64 1#32),
      .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE mp.pad4 0)),
      .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [hctx, hsret, hu0, hu8, h16, hu24, hmt, hrecv, h40, hsender, hrs2, hpqr, hlik, hrik, hu320, hq0p, hq1p, hq2p, hq3p, hu1168, hu1280, hu1328, hmkgBack, hstate, hsAddr, hrAddr, hsmUnp, hhw, hheap, habort, hk]
  ipm have ⟨pure K37, pure hK37, hk⟩ consuming [hk] by hide_hyp
  dsimp only [CliHwStorageInv, SmUnpacked]
  ipm have [haesHw, hspqrHw] from hyp hhw
  ipm have [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] from hyp hsmUnp
  have hcom : spqrRecvCommonPure pops (ab 0 + 232#64) c.smPtr (ab 0 + 1280#64) tr.pqrState c.sm.pqRatchet pa2 sa2 :=
    ⟨ab0_off_ne_zero hab (off := 232) (by omega) (by omega), ab0_align8 hab (by decide) (by omega),
     ab0_off_bound hab (off := 232) (len := 24) (by omega), hc.hsm_nz, hc.hsm_al, by have := hc.hsm120; omega,
     ab0_off_ne_zero hab (off := 1280) (by omega) (by omega), ab0_align8 hab (by decide) (by omega),
     ab0_off_bound hab (off := 1280) (len := 48) (by omega),
     hpqr_len, hpqr_val, hc.hsm_pqr, by omega, by omega⟩
  v5_ipm_do prog_enter
  td_step_ops
  by_cases hterm : pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet
  on_goal 2 =>
    td_sret_div 16, 3, 2, (E.spqrStuckOk (ab 0 + 232#64) c.smPtr (ab 0 + 1280#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvStuckSpec, [hu1280, hpqr, hsmPqr, hspqrHw, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, hcom, hspqr_term_ok.resolve_right hterm, hterm⟩
      · dsimp only [spqrRecvCommonSep]; ipm frame
  by_cases hsp_pan : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true
  on_goal 1 =>
    ipm have habort consuming [habort] by Entails.of_eq (by rw [hpan_imp hsp_pan]; simp only [↓reduceIte] : (if stage34Panic then abortPre else emp) = abortPre)
    td_sret_div 16, 3, 2, (E.spqrPanicOk (ab 0 + 232#64) c.smPtr (ab 0 + 1280#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvPanicSpec, [hu1280, hpqr, hsmPqr, hspqrHw, hheap, habort] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, hcom, hsp_pan, hterm⟩
      · dsimp only [spqrRecvCommonSep]; ipm frame
  have hsp_npan : !(recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true := by
    cases hb : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic
    · rfl
    · exact absurd hb hsp_pan
  td_sret 16, 3, 2, (E.pext.spqr_recv_ok E.hmlkem (ab 0 + 232#64) c.smPtr (ab 0 + 1280#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvSpec, [hu1280, hpqr, hsmPqr, hheap, hspqrHw] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.2.2.1, hsp_npan, hterm,
        hcom.2.2.2.2.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · ipm frame
  ipm intro ⟨pure pa3, pure sa3, pure hp3, hspRes, hpqr, hsmPqr, hheap, hspqrHw⟩
  rcases hp3 with ⟨hpa3, hsa3⟩
  cases hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet with
  | error serr =>
    cases serr with
    | panic _ => rw [hrecv] at hsp_npan; cases hsp_npan
    | err spqrErr =>
      dsimp only [SpqrRecvResultOwn]
      ipm have ⟨pure tail16, pure ht16P, h1280, herr, ht16p⟩ from hyp hspRes
      rcases ht16P with ⟨_, ht16⟩
      ipm have herr consuming [herr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288) rfl] : SpqrErrorOwn (ab 0 + 1280#64 + 8#64) .full spqrErr = SpqrErrorOwn (ab 0 + 1288#64) .full spqrErr)
      ipm have ht16p consuming [ht16p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 32) (c := 1312) rfl] : ptsTo (ab 0 + 1280#64 + 32#64) .full tail16 = ptsTo (ab 0 + 1312#64) .full tail16)
      dsimp only [ptsToU64]
      td_step_ops
      rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]
      simp only [↓reduceIte]
      have hlen_spqr : spqrErrLenOk spqrErr := by
        revert hrecv
        cases spqrErr with
        | invalidParams msg => intro hr; exact False.elim (spqrRecv_not_invalidParams F K tr.pqrState c.sm.pqRatchet hr msg rfl)
        | _ => intro _; trivial
      ipm ctx clear [habort]
      ipm have hu0_16 consuming [hu0, hu8] by u_merge (p := ab 0) (q := ab 0 + 8#64) (m := 8) (n := 8) (k := 16) rfl rfl
      ipm goal apply by (td_blk48_ok E ab retPost tailPost hab msgType32 c.sretPtr c.receiverPtr c.senderPtr
        tr rs2 spqrErr mkg mp tail16 pa3 sa3 hc.hsret48 ht16 hlen_spqr hc.hfmt (by omega) (by omega))
      ipm goal split left [hsret]; · ipm frame
      ipm goal split left [hu0_16]; · ipm frame
      ipm goal split left [h16]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [hu24]; · ipm frame
      ipm goal split left [hmt]; · ipm frame
      ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [h40]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [hrs2]; · ipm frame
      ipm goal split left [hpqr]; · ipm frame
      ipm goal split left [hlik]; · ipm frame
      ipm goal split left [hrik]; · ipm frame
      ipm goal split left [hu320]; · ipm frame
      ipm goal split left [hq0p]; · ipm frame
      ipm goal split left [hq1p]; · ipm frame
      ipm goal split left [hq2p]; · ipm frame
      ipm goal split left [hq3p]; · ipm frame
      ipm goal split left [hu1168]; · ipm frame
      ipm goal split left [h1280]; · dsimp only [ptsToU64]; ipm frame
      ipm goal split left [herr]; · ipm frame
      ipm goal split left [ht16p]; · ipm frame
      ipm goal split left [hu1328]; · ipm frame
      ipm goal split left [hmkgBack]; · ipm frame
      ipm goal split left [hheap]; · ipm frame
      ipm intro pure pa4; ipm intro pure sa4; ipm intro pure hp4
      ipm intro [hpoll, hheap, hu0_28, hu28_1380]
      ipm have hret_err consuming [hk] by Entails.trans hK37 sepAnd_fst
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa4
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa4
      ipm goal apply hyp hret_err
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inl ⟨spqrErr, hrecv⟩, by omega, by omega⟩
      ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
        (show SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs by
          dsimp only [SignalMessageOwn, SmUnpacked]
          refine Entails.trans ?_ (sepExists_intro _ c.smPad)
          exact pure_sepConj_intro_left ⟨hc.hsm120, hc.hsmPad⟩ Entails.rfl)
      dsimp only [TdRetC, CliHwStorageInv]; ipm frame
  | ok spqrOut =>
    ipm have ⟨pure PQR, pure hPQR, hpqr⟩ consuming [hpqr] by hide_hyp
    ipm have ⟨pure SMPQR, pure hSMPQR, hsmPqr⟩ consuming [hsmPqr] by hide_hyp
    dsimp only [SpqrRecvResultOwn, RustVecU8Own]
    ipm have ⟨pure _hspB, ⟨pure spqrCap, pure spqrPtr, pure hspP, h1280, h1288, h1296, hspBack⟩, hpqOpt⟩ from hyp hspRes
    ipm have hpqr consuming [hpqr] by hPQR
    ipm have hsmPqr consuming [hsmPqr] by hSMPQR
    rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
    ipm have hspBack consuming [hspBack] by Entails.of_eq vecBack_of_full
    ipm have h1288 consuming [h1288] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288) rfl]; rfl : ptsToU64 (ab 0 + 1280#64 + 8#64) .full _ = ptsTo (ab 0 + 1288#64) .full (leBytes64 spqrPtr))
    ipm have h1296 consuming [h1296] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 16) (c := 1296) rfl]; rfl : ptsToU64 (ab 0 + 1280#64 + 16#64) .full _ = ptsTo (ab 0 + 1296#64) .full (leBytes64 (BitVec.ofNat 64 spqrOut.state.length)))
    ipm have hpqOpt consuming [hpqOpt] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1280) (b := 24) (c := 1304) rfl] : OptVecU8Own m.Block (ab 0 + 1280#64 + 24#64) .full spqrOut.key = OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key)
    dsimp only [ptsToU64]
    td_step_ops
    rw [ofNat64_add_one_ne_zero hspqr_63]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm ctx clear [habort]
    rcases Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps F K) F tr.pqrState c.sm.pqRatchet hrecv) with ⟨salt, hsalt⟩
    ipm goal apply by (td_blk38_ok E ab retPost tailPost hab c hc msgType32 spqrPtr tr rs2 mkg mp
      spqrOut spqrCap ⟨hspqr_le, hspqr_63, hspqr_nz, fun _ => hspqr_bnd⟩ salt pa3 sa3 hsalt (by omega) (by omega))
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [hu8]; · ipm frame
    ipm goal split left [h16]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu24]; · ipm frame
    ipm goal split left [hmt]; · ipm frame
    ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h40]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320]; · ipm frame
    ipm goal split left [hq0p]; · ipm frame
    ipm goal split left [hq1p]; · ipm frame
    ipm goal split left [hq2p]; · ipm frame
    ipm goal split left [hq3p]; · ipm frame
    ipm goal split left [hu1168]; · ipm frame
    ipm goal split left [h1280]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h1288]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h1296]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hpqOpt]; · ipm frame
    ipm goal split left [hu1328]; · ipm frame
    ipm goal split left [hspBack]; · ipm frame
    ipm goal split left [hmkgBack]; · ipm frame
    ipm goal split left [hstate]; · ipm frame
    ipm goal split left [hsAddr]; · ipm frame
    ipm goal split left [hrAddr]; · ipm frame
    ipm goal split left [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p]; · dsimp only [SmUnpacked, RustVecU8Own]; ipm frame
    ipm goal split left [haesHw]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split
    · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure herrP
      ipm intro [hpoll, hstate, hsAddr, hrAddr, hsmOwn, haesHw, hheap, hu0_28, hu28_1380]
      ipm have hret_err consuming [hk] by Entails.trans hK37 sepAnd_fst
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa'
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_err
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inr ⟨spqrOut, salt, hrecv, hsalt, herrP.1⟩, by omega, by omega⟩
      dsimp only [TdRetC, CliHwStorageInv]; ipm frame
    · ipm intro pure pt; ipm intro pure pa'; ipm intro pure sa'; ipm intro pure hokP
      ipm intro [hpoll, hstate, hsAddr, hrAddr, hsmOwn, haesHw, hheap, hu0_28, hu28_1380]
      ipm have hret_ok consuming [hk] by Entails.trans hK37 sepAnd_snd
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ spqrOut
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ salt
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pt
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pa'
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_ok
      ipm goal split left []; · ipm goal pure; exact ⟨hrecv, hsalt, hokP.1, hokP.2.1, by omega, by omega⟩
      dsimp only [TdRetC, CliHwStorageInv]; ipm frame

private theorem td_blk35_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 fmtPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (rs2 : RatchetState)
    (msgType : MessageType) (mkg : MessageKeyGenerator) (fmtBytes pad4 tail52 : List (BitVec 8))
    (fmtCap pa2 sa2 : Nat)
    (hcmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa2)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      ptsTo (ab 0 + 28#64) .full (leBytes32 (msgType32.truncate 32)) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 c.receiverPtr) ∗
      ptsTo (ab 0 + 40#64) .full (leBytes32 c.sm.counter) ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsTo (ab 0 + 48#64) .full (leBytes64 c.senderPtr) ∗
      RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 404#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed ∗
      ptsTo (ab 0 + 432#64) .full (leBytes32 mkg.counter) ∗
      ptsTo (ab 0 + 436#64) .full tail52 ∗
      ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
      ptsToUninit (ab 0 + 756#64) 220 ∗
      ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗
      ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap) ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa2 sa2
        (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    tdWP 35 [.int .w64 c.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 c.statePtr, .int .w64 c.smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
      .int .w64 (BitVec.ofNat 64 fmtCap), .int .w64 (ab 0 + 1408#64),
      .int .w64 (ab 0 + 400#64), .int .w64 fmtPtr] := by
  intro stage34Panic
  ipm enter as [hctx, hsret, hu0_28, h28, hrecv, hcnt, hu44, hsender, hrs2, hpqr, hlik, hrik, hu320_80, h400t, h404p, hmkgVec, h432c, h436p, hu488_232, hu720, hu756, h976, h984, h992, hu1000, hfmtBs, hfmtRest, hstate, hsAddr, hrAddr, hsmUnp, hhw, hheap, habort2, hk]
  ipm have ⟨pure K35, pure hK35, hk⟩ consuming [hk] by hide_hyp
  dsimp only [TdStage34Post] at hK35
  ipm have ⟨pure PQR, pure hPQR, hpqr⟩ consuming [hpqr] by hide_hyp
  dsimp only [RustVecU8Own]
  ipm have ⟨pure mkgCap, pure mkgPtr, pure hmkgP, h408, h416, h424, hmkgBack⟩ from hyp hmkgVec
  ipm have hpqr consuming [hpqr] by hPQR
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  ipm have hmkgBack consuming [hmkgBack] by Entails.of_eq vecBack_of_full
  ipm have h416 consuming [h416] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl]; rfl : ptsToU64 (ab 0 + 408#64 + 8#64) .full _ = ptsTo (ab 0 + 416#64) .full (leBytes64 mkgPtr))
  ipm have h424 consuming [h424] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl] : ptsToU64 (ab 0 + 408#64 + 16#64) .full _ = ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length))
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 432#64) .full mkg.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
      (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
       ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split4 4 16 16 (bs := tail52) (by omega) (by omega)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (p := ab 0 + 424#64) (q := ab 0 + 432#64) (a := leBytes64 (BitVec.ofNat 64 mkg.seed.length)) (b := leBytes32 mkg.counter)
          (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (p := ab 0 + 424#64) (q := ab 0 + 436#64) (a := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter) (b := tail52.take 4)
          (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [le32_word32 hp4]
  let mp : TdMkgPack ab mkg :=
    ⟨mkgPtr, mkgCap, pad4, tail52, q0, q1, q2, q3, hmkg_seed_lt, hp4, ht52,
     ⟨hmkg_le, hmkg_63, hmkg_nz, fun _ => hmkg_bnd⟩, hq0, hq1, hq2, hq3, hp4_eq, hsp_mkg64⟩
  ipm have [hq0s, hq1s, hq2s, hq3s] consuming [h424, h432c, h436p] by
    Entails.of_eq (hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full _ ∗
      ptsTo (ab 0 + 432#64) .full _ ∗ ptsTo (ab 0 + 436#64) .full _) = _)
  ipm have h404p consuming [h404p] by Entails.of_eq hp4_eq
  ipm update hr40 consuming [hcnt] by u_reclaim4 (ab 0 + 40#64) c.sm.counter
  ipm have hu40_8 consuming [hr40, hu44] by u_merge_ab (ab 0) 40 4 4 44
  ipm have [hu0_16, hu16r] consuming [hu0_28] by u_split_0 (ab 0) 16 12
  ipm have [hu0, hu8] consuming [hu0_16] by u_split_0 (ab 0) 8 8
  ipm have [hu16, hu24] consuming [hu16r] by u_split_ab (ab 0) 16 8 4 24
  ipm have [hu1000_104, hu1104r] consuming [hu1000] by u_split_ab (ab 0) 1000 104 304 1104
  ipm have [hu1104, hu1120r] consuming [hu1104r] by u_split_ab (ab 0) 1104 16 288 1120
  ipm have [hu1120, hu1136r] consuming [hu1120r] by u_split_ab (ab 0) 1120 16 272 1136
  ipm have [hu1136, hu1152r] consuming [hu1136r] by u_split_ab (ab 0) 1136 16 256 1152
  ipm have [hu1152, hu1168r] consuming [hu1152r] by u_split_ab (ab 0) 1152 16 240 1168
  ipm have [hu1168, hu1280r] consuming [hu1168r] by u_split_ab (ab 0) 1168 112 128 1280
  ipm have [hu1280, hu1296r] consuming [hu1280r] by u_split_ab (ab 0) 1280 16 112 1296
  ipm have [hu1296, hu1312] consuming [hu1296r] by u_split_ab (ab 0) 1296 16 96 1312
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H1111111 to h1280w
  ipm ctx rename H111111 to h1296w
  ipm ctx rename H11111 to h40w
  ipm ctx rename H1111 to h1104w
  ipm ctx rename H111 to h1120w
  ipm ctx rename H11 to h1136w
  ipm ctx rename H1 to h1152w
  ipm ctx rename H to h16w
  ipm have h1104w consuming [h1104w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq0] :
      ptsTo (ab 0 + 1104#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q0)) = ptsTo (ab 0 + 1104#64) .full q0)
  ipm have h1120w consuming [h1120w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq1] :
      ptsTo (ab 0 + 1120#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q1)) = ptsTo (ab 0 + 1120#64) .full q1)
  ipm have h1136w consuming [h1136w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq2] :
      ptsTo (ab 0 + 1136#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q2)) = ptsTo (ab 0 + 1136#64) .full q2)
  ipm have h1152w consuming [h1152w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq3] :
      ptsTo (ab 0 + 1152#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q3)) = ptsTo (ab 0 + 1152#64) .full q3)
  ipm have h1280w consuming [h1280w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq0] :
      ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q0)) = ptsTo (ab 0 + 1280#64) .full q0)
  ipm have h1296w consuming [h1296w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hq1] :
      ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 q1)) = ptsTo (ab 0 + 1296#64) .full q1)
  ipm have hb320_784 consuming [hu320_80, h400t, h404p, h408, h416, hq0s, hq1s, hq2s, hq3s, hu488_232, hu720, hu756, h976, h984, h992, hu1000_104] by
    (show (ptsToUninit (ab 0 + 320#64) 80 ∗ ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗
        ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE pad4 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes64 mkgPtr) ∗
        ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
        ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3 ∗
        ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
        ptsToUninit (ab 0 + 756#64) 220 ∗
        ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
        ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr) ∗
        ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
        ptsToUninit (ab 0 + 1000#64) 104) ⊢ |==> ptsToUninit (ab 0 + 320#64) 784 by
      ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
      ipm update h2 consuming [h2] by u_reclaim4 (ab 0 + 400#64) _
      ipm update h3 consuming [h3] by u_reclaim4 (ab 0 + 404#64) _
      ipm update h4 consuming [h4] by u_reclaim8 (ab 0 + 408#64) _
      ipm update h5 consuming [h5] by u_reclaim8 (ab 0 + 416#64) _
      ipm update h6 consuming [h6] by ptsTo_reclaim_len 16 hq0
      ipm update h7 consuming [h7] by ptsTo_reclaim_len 16 hq1
      ipm update h8 consuming [h8] by ptsTo_reclaim_len 16 hq2
      ipm update h9 consuming [h9] by ptsTo_reclaim_len 16 hq3
      ipm update h13 consuming [h13] by u_reclaim8 (ab 0 + 976#64) _
      ipm update h14 consuming [h14] by u_reclaim8 (ab 0 + 984#64) _
      ipm update h15 consuming [h15] by u_reclaim8 (ab 0 + 992#64) _
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 320 80 4 400
      ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 320 84 4 404
      ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 320 88 8 408
      ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 320 96 8 416
      ipm have ha consuming [ha, h6] by u_merge_ab (ab 0) 320 104 16 424
      ipm have ha consuming [ha, h7] by u_merge_ab (ab 0) 320 120 16 440
      ipm have ha consuming [ha, h8] by u_merge_ab (ab 0) 320 136 16 456
      ipm have ha consuming [ha, h9] by u_merge_ab (ab 0) 320 152 16 472
      ipm have ha consuming [ha, h10] by u_merge_ab (ab 0) 320 168 232 488
      ipm have ha consuming [ha, h11] by u_merge_ab (ab 0) 320 400 36 720
      ipm have ha consuming [ha, h12] by u_merge_ab (ab 0) 320 436 220 756
      ipm have ha consuming [ha, h13] by u_merge_ab (ab 0) 320 656 8 976
      ipm have ha consuming [ha, h14] by u_merge_ab (ab 0) 320 664 8 984
      ipm have ha consuming [ha, h15] by u_merge_ab (ab 0) 320 672 8 992
      ipm have ha consuming [ha, h16] by u_merge_ab (ab 0) 320 680 104 1000
      ipm update intro; ipm goal exact ha)
  ipm have hb1280_128 consuming [h1280w, h1296w, hu1312] by
    (show (ptsTo (ab 0 + 1280#64) .full q0 ∗ ptsTo (ab 0 + 1296#64) .full q1 ∗ ptsToUninit (ab 0 + 1312#64) 96) ⊢
        |==> ptsToUninit (ab 0 + 1280#64) 128 by
      ipm enter as [h1, h2, h3]
      ipm update h1 consuming [h1] by ptsTo_reclaim_len 16 hq0
      ipm update h2 consuming [h2] by ptsTo_reclaim_len 16 hq1
      ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 1280 16 16 1296
      ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 1280 32 96 1312
      ipm update intro; ipm goal exact ha)
  have hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true → stage34Panic = true := by
    intro hsp_pan; dsimp only [stage34Panic]; unfold evalStage34
    rw [hcmk]; dsimp only
    cases hr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet with
    | ok _ => rw [hr] at hsp_pan; cases hsp_pan
    | error e =>
      cases e with
      | err _ => rw [hr] at hsp_pan; cases hsp_pan
      | panic _ => rfl
  rw [if_ofNat64_eq_zero hfmt_63]
  by_cases hc0 : fmtCap = 0
  on_goal 1 =>
    subst hc0; simp only [↓reduceIte]
    ipm ctx clear [hfmtRest, hfmtBs]
  on_goal 2 =>
    simp only [hc0, ↓reduceIte]
    ipm have [hfmtUn, hfmtBlk] from hyp hfmtRest
    v5_ipm_do prog_enter
    td_step_ops
    ipm update hfmtUnAll consuming [hfmtBs, hfmtUn] by reclaim_vec_backing hfmt_le
    td_free fmtPtr, fmtCap, pa2, sa2, [hfmtUnAll, hfmtBlk, hheap], hfmt_nz
    td_step_ops
    v5_ipm_do prog_term
    dsimp only [wpTerm, envGetList, envGet, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  all_goals
    ipm update hu320_784 from hyp hb320_784
    ipm update hu1280_128 from hyp hb1280_128
    ipm have [hu1280_48, hu1328_80] consuming [hu1280_128] by u_split_ab (ab 0) 1280 48 80 1328
    ipm goal apply by (td_blk37_ok E ab retPost tailPost hab c hc (msgType32.truncate 32) tr rs2 mkg mp
      pa2 sa2 stage34Panic hpqr_len hpqr_val hspqr_term_ok hpan_imp hpa2 hsa2)
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hu0]; · ipm frame
    ipm goal split left [hu8]; · ipm frame
    ipm goal split left [h16w]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hu24]; · ipm frame
    ipm goal split left [h28]; · dsimp only [ptsToU32]; ipm frame
    ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [h40w]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
    ipm goal split left [hrs2]; · ipm frame
    ipm goal split left [hpqr]; · ipm frame
    ipm goal split left [hlik]; · ipm frame
    ipm goal split left [hrik]; · ipm frame
    ipm goal split left [hu320_784]; · ipm frame
    ipm goal split left [h1104w]; · ipm frame
    ipm goal split left [h1120w]; · ipm frame
    ipm goal split left [h1136w]; · ipm frame
    ipm goal split left [h1152w]; · ipm frame
    ipm goal split left [hu1168]; · ipm frame
    ipm goal split left [hu1280_48]; · ipm frame
    ipm goal split left [hu1328_80]; · ipm frame
    ipm goal split left [hmkgBack]; · ipm frame
    ipm goal split left [hstate]; · ipm frame
    ipm goal split left [hsAddr]; · ipm frame
    ipm goal split left [hrAddr]; · ipm frame
    ipm goal split left [hsmUnp]; · ipm frame
    ipm goal split left [hhw]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split left [habort2]; · ipm frame
    ipm goal split
    · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure herrP; ipm intro hret
      ipm have hret_err consuming [hk] by Entails.trans hK35 sepAnd_fst
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa'
      ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_err
      ipm goal split left []
      · ipm goal pure
        refine ⟨?_, herrP.2.1, herrP.2.2⟩
        rcases herrP.1 with ⟨spqrErr, hrecv⟩ | ⟨spqrOut, salt, hrecv, hsalt, hmac | haes⟩
        · simp [evalStage34, hcmk, hrecv]
        · simp [evalStage34, hcmk, hrecv, hsalt, hmac]
        · simp only [evalStage34, hcmk, hrecv, hsalt, haes]; split <;> rfl
      · ipm goal exact hret
    · ipm intro pure spqrOut; ipm intro pure salt; ipm intro pure pt; ipm intro pure pa'; ipm intro pure sa'; ipm intro pure hokP; ipm intro hret
      rcases hokP with ⟨hrecv, hsalt, hmac, haes, hpa', hsa'⟩
      ipm have hret_ok consuming [hk] by Entails.trans hK35 sepAnd_snd
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pt
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _
        { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with pendingPreKey := none, pendingKyberPreKey := none }
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ pa'
      ipm have hret_ok consuming [hret_ok] by AtomSep.sepForall_elim _ sa'
      ipm goal apply hyp hret_ok
      ipm goal split left []; · ipm goal pure; exact ⟨by simp [evalStage34, hcmk, hrecv, hsalt, hmac, haes], hpa', hsa'⟩
      ipm goal exact hret

private theorem td_blk25_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa1)
    (hsa1 : pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa1)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToU64 (ab 0 + 32#64) .full c.receiverPtr ∗
      ptsToU32 (ab 0 + 40#64) .full c.sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToU64 (ab 0 + 48#64) .full c.senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
      ptsToUninit (ab 0 + 320#64) 400 ∗
      ChainKeyAt (ab 0 + 720#64) .full ck ∗
      ptsToUninit (ab 0 + 756#64) 220 ∗
      RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa1 sa1
        (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    tdWP 25 [.int .w64 c.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 c.statePtr, .int .w64 c.smPtr,
      .int .w64 (ab 0 + 1280#64), .int .w64 msgType32, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  intro stage34Panic
  ipm enter as [hctx, hsret, hu0_28, hu28, hrecv, hcnt, hu44, hsender, htr, hu320, hck, hu756, hfmt, hu1000, hstate, hsAddr, hrAddr, hsmUnp, hhw, hheap, habort, hk]
  ipm have ⟨pure K25, pure hK25, hk⟩ consuming [hk] by hide_hyp
  dsimp only [RustVecU8Own]
  ipm have ⟨pure fmtCap, pure fmtPtr, pure hfmtP, h976, h984, h992, hfmtBack⟩ from hyp hfmt
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
  ipm have h984 consuming [h984] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 8) (c := 984) rfl]; rfl : ptsToU64 (ab 0 + 976#64 + 8#64) .full _ = ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr))
  ipm have h992 consuming [h992] by Entails.of_eq (by rw [ab_add (ab 0) (a := 976) (b := 16) (c := 992) rfl]; rfl : ptsToU64 (ab 0 + 976#64 + 16#64) .full _ = ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)))
  ipm have [hfmtBs, hfmtRest] consuming [hfmtBack] by
    Entails.of_eq (by
      simp only [↓reduceIte]; exact vec_backing_split_ptsTo hfmt_le :
      (if fmtCap = 0 then emp else ptsTo fmtPtr .full fmtBytes ∗
        (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap
         else emp)) = _)
  ipm have [hu320_80, hu400r] consuming [hu320] by u_split_ab (ab 0) 320 80 320 400
  ipm have [hu400_88, hu488_232] consuming [hu400r] by u_split_ab (ab 0) 400 88 232 488
  dsimp only [TripleRatchetOwn, SmUnpacked]
  ipm have ⟨pure _htrB, hrs, hpqr, hlik, hrik⟩ from hyp htr
  ipm have hpqr consuming [hpqr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl] : RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState = RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState)
  ipm have hlik consuming [hlik] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl] : IdentityKeyAt (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey = IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey)
  ipm have hrik consuming [hrik] by Entails.of_eq (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl] : IdentityKeyAt (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey = IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey)
  ipm have [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] from hyp hsmUnp
  have habort_split : (if stage34Panic then abortPre else emp) =
      ((if (pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet).1 = .error .panic then abortPre else emp) ∗
       (if (pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet).1 = .error .panic then emp
        else if stage34Panic then abortPre else emp)) := by
    cases hmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet with
    | mk r s =>
      cases r with
      | ok _ => simp [emp_sepConj]
      | error e => cases e <;> simp [stage34Panic, evalStage34, hmk, HrmEval.isPanic, sepConj_emp]
  ipm have [habort1, habort2] consuming [habort] by Entails.of_eq habort_split
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H to h28w
  ipm have h28w consuming [h28w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 28#64) .full (leBytes32 (msgType32.truncate 32)))
  td_sret 10, 7, 7, (E.pext.ratchet_consume_mk_ok hcmk_ok (ab 0 + 400#64) (ab 0 + 56#64) (c.smPtr + 0x38#64) (ab 0 + 720#64) fmtPtr c.dqSm .full .full tr.ratchet c.sm.senderRatchetKey ck c.sm.counter msgType fmtBytes pa1 sa1), ratchetConsumeMessageKeySpec, [hu400_88, hrs, hsmPk, hck, hfmtBs, hheap, habort1] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, rfl, by simp,
        by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rw [← hmt]; bv_omega,
        rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 88) (by omega),
        by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    · ipm frame
  cases hcmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet with
  | mk mkRes rs2 =>
    simp only [hcmk]
    cases mkRes with
    | error mkErr =>
      by_cases hpan : mkErr = .panic
      · subst hpan; simp only [↓reduceIte]; ipm intro pure hf; exact False.elim hf
      · have hne_pan : Except.error mkErr ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) := by
          intro h; exact hpan (by injection h)
        simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn]
        ipm intro ⟨pure pa2, pure sa2, pure hp2, ⟨pure pad4, pure tail32, pure hresP, h400t, h404p, herr, h456p⟩, hrs2, hsmPk, hu720, hfmtBs, hheap⟩
        rcases hp2 with ⟨hpa2, hsa2⟩
        rcases hresP with ⟨_, _, hp4, ht32⟩
        ipm have h404p consuming [h404p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full pad4 = ptsTo (ab 0 + 404#64) .full pad4)
        ipm have herr consuming [herr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : SignalProtocolErrorOwn m.Block (ab 0 + 400#64 + 8#64) .full mkErr = SignalProtocolErrorOwn m.Block (ab 0 + 408#64) .full mkErr)
        ipm have h456p consuming [h456p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 56) (c := 456) rfl] : ptsTo (ab 0 + 400#64 + 56#64) .full tail32 = ptsTo (ab 0 + 456#64) .full tail32)
        dsimp only [ptsToU32]
        td_step_ops
        ipm have ⟨pure w0, pure tail40, pure ht40P, h408w, h416p, hwand⟩ consuming [herr] by
          speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 408#64) (dst := c.sretPtr) (err := mkErr) hc.hsret48
        rcases ht40P with ⟨ht40, hw0_ne⟩
        have ht0l : (tail40.take 8).length = 8 := by simp [ht40]
        have ht1l : ((tail40.drop 8).take 16).length = 16 := by simp [ht40]
        have ht2l : (tail40.drop 24).length = 16 := by simp [ht40]
        ipm have h416p consuming [h416p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416) rfl] : ptsTo (ab 0 + 408#64 + 8#64) .full tail40 = ptsTo (ab 0 + 416#64) .full tail40)
        ipm have [ht40a, ht40b, ht40c] consuming [h416p] by
          Entails.of_eq (ptsTo_split3 8 16 (p := ab 0 + 416#64) (bs := tail40) (by omega) (by omega))
        ipm have ht40b consuming [ht40b] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 8) (c := 424) rfl] : ptsTo (ab 0 + 416#64 + 8#64) .full _ = ptsTo (ab 0 + 424#64) .full _)
        ipm have ht40c consuming [ht40c] by Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 24) (c := 440) rfl] : ptsTo (ab 0 + 416#64 + 24#64) .full _ = ptsTo (ab 0 + 440#64) .full _)
        ipm have ht40a consuming [ht40a] by Entails.of_eq (congrArg (ptsTo _ .full) (le64_word64 ht0l).symm)
        ipm have [hu320a, hu360r] consuming [hu320_80] by u_split_ab (ab 0) 320 40 40 360
        ipm have [hu360, hu368r] consuming [hu360r] by u_split_ab (ab 0) 360 8 32 368
        ipm have [hu368, hu384] consuming [hu368r] by u_split_ab (ab 0) 368 16 16 384
        ipm have [hu1000a, hu1280r] consuming [hu1000] by u_split_ab (ab 0) 1000 280 128 1280
        ipm have [hu1280, hu1296r] consuming [hu1280r] by u_split_ab (ab 0) 1280 16 112 1296
        ipm have [hu1296, hu1312] consuming [hu1296r] by u_split_ab (ab 0) 1296 16 96 1312
        dsimp only [ptsToU64]
        v5_ipm_do prog_enter
        td_step_ops
        ipm ctx rename H1111 to h1280w
        ipm ctx rename H111 to h1296w
        ipm ctx rename H11 to h368w
        ipm ctx rename H1 to h384w
        ipm ctx rename H to h360w
        ipm have h368w consuming [h368w] by
          Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht1l] :
            ptsTo (ab 0 + 368#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail40.drop 8).take 16))) = ptsTo (ab 0 + 368#64) .full ((tail40.drop 8).take 16))
        ipm have h384w consuming [h384w] by
          Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht2l] :
            ptsTo (ab 0 + 384#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail40.drop 24))) = ptsTo (ab 0 + 384#64) .full (tail40.drop 24))
        ipm have h1280w consuming [h1280w] by
          Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht1l] :
            ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 ((tail40.drop 8).take 16))) = ptsTo (ab 0 + 1280#64) .full ((tail40.drop 8).take 16))
        ipm have h1296w consuming [h1296w] by
          Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 ht2l] :
            ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (tail40.drop 24))) = ptsTo (ab 0 + 1296#64) .full (tail40.drop 24))
        ipm have ht40Dst consuming [h360w, h368w, h384w] by
          Entails.of_eq (by
            rw [le64_word64 ht0l]
            simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
              ptsTo_join3 8 16 (p := ab 0 + 360#64) (bs := tail40) (by omega) (by omega) :
            (ptsTo (ab 0 + 360#64) .full (leBytes64 (word64OfBytesLE (tail40.take 8) 0)) ∗
             ptsTo (ab 0 + 368#64) .full ((tail40.drop 8).take 16) ∗
             ptsTo (ab 0 + 384#64) .full (tail40.drop 24)) =
              ptsTo (ab 0 + 360#64) .full tail40)
        ipm have hb_tr consuming [hrs2, hpqr, hlik, hrik] by reclaim_tr_from_parts m.Block ab hab tr rs2
        ipm have hb28_28 consuming [h28w, hrecv, hcnt, hu44, hsender] by
          (show (ptsTo (ab 0 + 28#64) .full (leBytes32 (msgType32.truncate 32)) ∗
              ptsTo (ab 0 + 32#64) .full (leBytes64 c.receiverPtr) ∗
              ptsTo (ab 0 + 40#64) .full (leBytes32 c.sm.counter) ∗
              ptsToUninit (ab 0 + 44#64) 4 ∗
              ptsTo (ab 0 + 48#64) .full (leBytes64 c.senderPtr)) ⊢ |==> ptsToUninit (ab 0 + 28#64) 28 by
            ipm enter as [h1, h2, h3, h4, h5]
            ipm update h1 consuming [h1] by u_reclaim4 (ab 0 + 28#64) _
            ipm update h2 consuming [h2] by u_reclaim8 (ab 0 + 32#64) _
            ipm update h3 consuming [h3] by u_reclaim4 (ab 0 + 40#64) _
            ipm update h5 consuming [h5] by u_reclaim8 (ab 0 + 48#64) _
            ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 28 4 8 32
            ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 28 12 4 40
            ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 28 16 4 44
            ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 28 20 8 48
            ipm update intro; ipm goal exact ha)
        ipm have hb400_1008 consuming [h400t, h404p, h408w, ht40a, ht40b, ht40c, h456p, hu488_232, hu720, hu756, h976, h984, h992, hu1000a, h1280w, h1296w, hu1312] by
          (show (ptsTo (ab 0 + 400#64) .full (leBytes32 2#32) ∗ ptsTo (ab 0 + 404#64) .full pad4 ∗
              ptsTo (ab 0 + 408#64) .full (leBytes64 w0) ∗
              ptsTo (ab 0 + 416#64) .full (leBytes64 (word64OfBytesLE (tail40.take 8) 0)) ∗
              ptsTo (ab 0 + 424#64) .full ((tail40.drop 8).take 16) ∗
              ptsTo (ab 0 + 440#64) .full (tail40.drop 24) ∗
              ptsTo (ab 0 + 456#64) .full tail32 ∗ ptsToUninit (ab 0 + 488#64) 232 ∗
              ptsToUninit (ab 0 + 720#64) 36 ∗ ptsToUninit (ab 0 + 756#64) 220 ∗
              ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
              ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr) ∗
              ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
              ptsToUninit (ab 0 + 1000#64) 280 ∗
              ptsTo (ab 0 + 1280#64) .full ((tail40.drop 8).take 16) ∗
              ptsTo (ab 0 + 1296#64) .full (tail40.drop 24) ∗
              ptsToUninit (ab 0 + 1312#64) 96) ⊢ |==> ptsToUninit (ab 0 + 400#64) 1008 by
            ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
            ipm update h1 consuming [h1] by u_reclaim4 (ab 0 + 400#64) _
            ipm update h2 consuming [h2] by ptsTo_reclaim_len 4 hp4
            ipm update h3 consuming [h3] by u_reclaim8 (ab 0 + 408#64) _
            ipm update h4 consuming [h4] by u_reclaim8 (ab 0 + 416#64) _
            ipm update h5 consuming [h5] by ptsTo_reclaim_len 16 ht1l
            ipm update h6 consuming [h6] by ptsTo_reclaim_len 16 ht2l
            ipm update h7 consuming [h7] by ptsTo_reclaim_len 32 ht32
            ipm update h11 consuming [h11] by u_reclaim8 (ab 0 + 976#64) _
            ipm update h12 consuming [h12] by u_reclaim8 (ab 0 + 984#64) _
            ipm update h13 consuming [h13] by u_reclaim8 (ab 0 + 992#64) _
            ipm update h15 consuming [h15] by ptsTo_reclaim_len 16 ht1l
            ipm update h16 consuming [h16] by ptsTo_reclaim_len 16 ht2l
            ipm have ha consuming [h1, h2] by u_merge_ab (ab 0) 400 4 4 404
            ipm have ha consuming [ha, h3] by u_merge_ab (ab 0) 400 8 8 408
            ipm have ha consuming [ha, h4] by u_merge_ab (ab 0) 400 16 8 416
            ipm have ha consuming [ha, h5] by u_merge_ab (ab 0) 400 24 16 424
            ipm have ha consuming [ha, h6] by u_merge_ab (ab 0) 400 40 16 440
            ipm have ha consuming [ha, h7] by u_merge_ab (ab 0) 400 56 32 456
            ipm have ha consuming [ha, h8] by u_merge_ab (ab 0) 400 88 232 488
            ipm have ha consuming [ha, h9] by u_merge_ab (ab 0) 400 320 36 720
            ipm have ha consuming [ha, h10] by u_merge_ab (ab 0) 400 356 220 756
            ipm have ha consuming [ha, h11] by u_merge_ab (ab 0) 400 576 8 976
            ipm have ha consuming [ha, h12] by u_merge_ab (ab 0) 400 584 8 984
            ipm have ha consuming [ha, h13] by u_merge_ab (ab 0) 400 592 8 992
            ipm have ha consuming [ha, h14] by u_merge_ab (ab 0) 400 600 280 1000
            ipm have ha consuming [ha, h15] by u_merge_ab (ab 0) 400 880 16 1280
            ipm have ha consuming [ha, h16] by u_merge_ab (ab 0) 400 896 16 1296
            ipm have ha consuming [ha, h17] by u_merge_ab (ab 0) 400 912 96 1312
            ipm update intro; ipm goal exact ha)
        ipm ctx clear [habort2]
        dsimp only [TdStage34Post] at hK25
        have herr_ev : evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .err := by
          unfold evalStage34; rw [hcmk]
          cases mkErr with
          | panic => exact absurd rfl hpan
          | _ => rfl
        have hpa2_lo : pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa2 := by omega
        have hsa2_lo : sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa2 := by omega
        rw [if_ofNat64_eq_zero hfmt_63]
        by_cases hc0 : fmtCap = 0
        on_goal 1 =>
          subst hc0; simp only [↓reduceIte]
          ipm ctx clear [hfmtRest, hfmtBs]
        on_goal 2 =>
          simp only [hc0, ↓reduceIte]
          ipm have [hfmtUn, hfmtBlk] from hyp hfmtRest
          v5_ipm_do prog_enter
          td_step_ops
          ipm update hfmtUnAll consuming [hfmtBs, hfmtUn] by reclaim_vec_backing hfmt_le
          td_free fmtPtr, fmtCap, pa2, sa2, [hfmtUnAll, hfmtBlk, hheap], hfmt_nz
          td_step_ops
          v5_ipm_do prog_term
          dsimp only [wpTerm, envGetList, envGet, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        all_goals
          v5_ipm_do prog_enter
          td_step_ops
          rw [show (w0 + 2#64 != 0#64) = true by
            simp only [bne_iff_ne, ne_eq]
            intro h; exact hw0_ne (by bv_omega)]
          simp only [↓reduceIte]
          ipm update [hrcs, hu80, hpqr, hu256_64] from hyp hb_tr
          ipm have hu256_104 consuming [hu256_64, hu320a] by u_merge_ab (ab 0) 256 64 40 320
          ipm update hu28_28 from hyp hb28_28
          ipm update hu400_1008 from hyp hb400_1008
          ipm goal apply by (td_blk13_full_ok E ab retPost tailPost c.sretPtr w0 tail40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa2 sa2 ht40)
          ipm goal split left [hsret]; · ipm frame
          ipm goal split left [hwand]; · ipm frame
          ipm goal split left [hu28_28]; · ipm frame
          ipm goal split left [hrcs]; · ipm frame
          ipm goal split left [hu80]; · ipm frame
          ipm goal split left [hpqr]; · ipm frame
          ipm goal split left [hu256_104]; · ipm frame
          ipm goal split left [ht40Dst]; · ipm frame
          ipm goal split left [hu400_1008]; · ipm frame
          ipm goal split left [hheap]; · ipm frame
          ipm intro [hpoll, hheap, hu28_1380]
          ipm have hret_err consuming [hk] by Entails.trans hK25 sepAnd_fst
          ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ pa2
          ipm have hret_err consuming [hret_err] by AtomSep.sepForall_elim _ sa2
          ipm goal apply hyp hret_err
          ipm goal split left []; · ipm goal pure; exact ⟨herr_ev, hpa2_lo, hsa2_lo⟩
          ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
            (show SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs by
              dsimp only [SignalMessageOwn, SmUnpacked]
              refine Entails.trans ?_ (sepExists_intro _ c.smPad)
              exact pure_sepConj_intro_left ⟨hc.hsm120, hc.hsmPad⟩ Entails.rfl)
          dsimp only [TdRetC]; ipm frame
    | ok mkg =>
      have hne_pan : Except.ok mkg ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) :=
        fun h => nomatch h
      simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
      ipm intro ⟨pure pa2, pure sa2, pure hp2, ⟨pure pad4, pure tail52, pure hresP, h400t, h404p, hmkgVec, h432c, h436p⟩, hrs2, hsmPk, hu720, hfmtBs, hheap⟩
      rcases hp2 with ⟨hpa2, hsa2⟩
      rcases hresP with ⟨_, _, hp4, ht52⟩
      have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk
      ipm have h404p consuming [h404p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404) rfl] : ptsTo (ab 0 + 400#64 + 4#64) .full pad4 = ptsTo (ab 0 + 404#64) .full pad4)
      ipm have hmkgVec consuming [hmkgVec] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408) rfl] : RustVecU8Own m.Block (ab 0 + 400#64 + 8#64) .full mkg.seed = RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed)
      ipm have h432c consuming [h432c] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 32) (c := 432) rfl]; rfl : ptsToU32 (ab 0 + 400#64 + 32#64) .full mkg.counter = ptsTo (ab 0 + 432#64) .full (leBytes32 mkg.counter))
      ipm have h436p consuming [h436p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 400) (b := 36) (c := 436) rfl] : ptsTo (ab 0 + 400#64 + 36#64) .full tail52 = ptsTo (ab 0 + 436#64) .full tail52)
      dsimp only [ptsToU32]
      td_step_ops
      ipm have hk consuming [hk] by hK25
      have hpa2_w : pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤
          pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) := by omega
      have hsa2_w : sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤
          sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) := by omega
      ipm have hk consuming [hk] by
        td_stage34_post_weaken ab retPost c tr ck msgType pa2 sa2
          (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
          (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)
          hpa2_w hsa2_w
      ipm goal apply by (td_blk35_ok E ab retPost tailPost hab c hc msgType32 fmtPtr tr ck rs2 msgType
        mkg fmtBytes pad4 tail52 fmtCap pa2 sa2 hcmk hpqr_len hpqr_val hspqr_term_ok hmkg_seed_lt
        hp4 ht52 hfmt_le hfmt_63 hfmt_nz (by omega) (by omega))
      ipm goal split left [hctx]; · ipm frame
      ipm goal split left [hsret]; · ipm frame
      ipm goal split left [hu0_28]; · ipm frame
      ipm goal split left [h28w]; · ipm frame
      ipm goal split left [hrecv]; · ipm frame
      ipm goal split left [hcnt]; · ipm frame
      ipm goal split left [hu44]; · ipm frame
      ipm goal split left [hsender]; · ipm frame
      ipm goal split left [hrs2]; · ipm frame
      ipm goal split left [hpqr]; · ipm frame
      ipm goal split left [hlik]; · ipm frame
      ipm goal split left [hrik]; · ipm frame
      ipm goal split left [hu320_80]; · ipm frame
      ipm goal split left [h400t]; · ipm frame
      ipm goal split left [h404p]; · ipm frame
      ipm goal split left [hmkgVec]; · ipm frame
      ipm goal split left [h432c]; · ipm frame
      ipm goal split left [h436p]; · ipm frame
      ipm goal split left [hu488_232]; · ipm frame
      ipm goal split left [hu720]; · ipm frame
      ipm goal split left [hu756]; · ipm frame
      ipm goal split left [h976]; · ipm frame
      ipm goal split left [h984]; · ipm frame
      ipm goal split left [h992]; · ipm frame
      ipm goal split left [hu1000]; · ipm frame
      ipm goal split left [hfmtBs]; · ipm frame
      ipm goal split left [hfmtRest]; · ipm frame
      ipm goal split left [hstate]; · ipm frame
      ipm goal split left [hsAddr]; · ipm frame
      ipm goal split left [hrAddr]; · ipm frame
      ipm goal split left [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p]; · dsimp only [SmUnpacked]; ipm frame
      ipm goal split left [hhw]; · ipm frame
      ipm goal split left [hheap]; · ipm frame
      ipm goal split left [habort2]; · ipm frame
      ipm frame

private theorem td_blk24_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      (|==> ptsToUninit (ab 0) 32) ∗
      ptsToU64 (ab 0 + 32#64) .full c.receiverPtr ∗
      ptsToU32 (ab 0 + 40#64) .full c.sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToU64 (ab 0 + 48#64) .full c.senderPtr ∗
      TdBlk24Core tr ck,
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa sa ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa sa
        (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    TdBlk24WP c.smPtr msgType32 c.sretPtr c.statePtr ck := by
  intro stage34Panic
  ipm enter as [hctx, hsret, hb0_32, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hstate, hsAddr, hrAddr, hsmUnp, hhw, hheap, habort, hk]
  ipm update hu0_32 from hyp hb0_32
  ipm have [hu0_28, hu28] consuming [hu0_32] by u_split_0 (ab 0) 28 4
  ipm update hu320 from hyp hb320
  ipm update hu756 from hyp hb756
  ipm update hu1000 from hyp hb1000
  ipm update hu1048 from hyp hb1048
  ipm update hu1024 consuming [hs1024] by
    (show TdSlot24 (ab 0 + 1024#64) ⊢ |==> ptsToUninit (ab 0 + 1024#64) 24 by
      dsimp only [TdSlot24]
      exact AtomSep.sepOr_elim (AtomSep.bupd_intro _)
        (sepExists_elim fun bs => pure_sepConj_elim_left fun hbs => ptsTo_reclaim_len 24 hbs))
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  ipm have [hu720a, hu736r] consuming [hu720] by u_split_ab (ab 0) 720 16 20 736
  ipm have [hu736, hu740] consuming [hu736r] by u_split_ab (ab 0) 736 4 16 740
  ipm have [hu976a, hu984r] consuming [hu976] by u_split_ab (ab 0) 976 8 16 984
  ipm have [hu984, hu992] consuming [hu984r] by u_split_ab (ab 0) 984 8 8 992
  ipm have [hu1024a, hu1032r] consuming [hu1024] by u_split_ab (ab 0) 1024 8 16 1032
  ipm have [hu1032, hu1040] consuming [hu1032r] by u_split_ab (ab 0) 1032 8 8 1040
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_enter
  td_step_ops
  ipm ctx rename H11111111 to h984w
  ipm ctx rename H1111111 to h1040w
  ipm ctx rename H111111 to h736w
  ipm ctx rename H11111 to h720w
  ipm ctx rename H1111 to h740w
  ipm ctx rename H111 to h976w
  ipm ctx rename H11 to h992w
  ipm ctx rename H1 to h1024w
  ipm ctx rename H to h1032w
  rw [td_symAddr8_eq pl ctx m pops]
  ipm have h720w consuming [h720w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hck_t16] :
      ptsTo (ab 0 + 720#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (ckb.take 16))) = ptsTo (ab 0 + 720#64) .full (ckb.take 16))
  ipm have h740w consuming [h740w] by
    Entails.of_eq (by rw [Val.encodeLE_decodeLE .w128 hck_d20, ← ab_add (ab 0) (a := 720) (b := 20) (c := 740) rfl] :
      ptsTo (ab 0 + 740#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (ckb.drop 20 ++ leBytes32 ck.index))) =
        ptsTo (ab 0 + 720#64 + 20#64) .full (ckb.drop 20 ++ leBytes32 ck.index))
  ipm have h736w consuming [h736w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 720) (b := 16) (c := 736) rfl]; rfl :
      ptsTo (ab 0 + 736#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 (word32OfBytesLE ((ckb.drop 16).take 4) 0))) =
        ptsTo (ab 0 + 720#64 + 16#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)))
  ipm have hck720 consuming [h720w, h736w, h740w] by
    pack_ck36_at (ab 0 + 720#64) ck (ab0_off_bound hab (off := 720) (len := 36) (by omega))
  ipm update hr688 consuming [h688] by ptsTo_reclaim_len 16 hck_d20
  ipm update hr704 consuming [h704] by ptsTo_reclaim_len 16 hck_t16
  ipm have hu320_400 consuming [hu320, hr688] by u_merge_ab (ab 0) 320 368 16 688
  ipm have hu320_400 consuming [hu320_400, hr704] by u_merge_ab (ab 0) 320 384 16 704
  ipm have h976w consuming [h976w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 976#64) .full (leBytes64 0#64))
  ipm have h984w consuming [h984w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 976) (b := 8) (c := 984) rfl]; rfl :
      ptsTo (ab 0 + 984#64) .full (leBytes64 (BitVec.zeroExtend 64 1#32)) = ptsTo (ab 0 + 976#64 + 8#64) .full (leBytes64 1#64))
  ipm have h992w consuming [h992w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 976) (b := 16) (c := 992) rfl] :
      ptsTo (ab 0 + 992#64) .full (leBytes64 0#64) = ptsTo (ab 0 + 976#64 + 16#64) .full (leBytes64 0#64))
  ipm have h1024w consuming [h1024w] by Entails.of_eq (rfl : _ = ptsTo (ab 0 + 1024#64) .full (leBytes64 (ab 0 + 976#64)))
  ipm have h1032w consuming [h1032w] by
    Entails.of_eq (by rw [← ab_add (ab 0) (a := 1024) (b := 8) (c := 1032) rfl] :
      ptsTo (ab 0 + 1032#64) .full (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id)) =
        ptsTo (ab 0 + 1024#64 + 8#64) .full (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id)))
  ipm have h1040w consuming [h1040w] by
    Entails.of_eq (by
      rw [← ab_add (ab 0) (a := 1024) (b := 16) (c := 1040) rfl]
      exact congrArg (ptsTo (ab 0 + 1024#64 + 16#64) .full) (by decide) :
      ptsTo (ab 0 + 1040#64) .full (leBytes64 (BitVec.zeroExtend 64 (bvInsertBits 16 16 ((BitVec.zeroExtend 64 32#32).truncate 32) 24576#32))) =
        ptsTo (ab 0 + 1024#64 + 16#64) .full (leBytes64 0x60000020#64))
  td_exec 9, 6, 2, 1, (E.hfmt_ok c.senderPtr (ab 0 + 1024#64) (ab 0 + 976#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) c.dqS c.senderName c.senderDev32 pa sa), protocolAddressFmtSpec, [hsAddr, h1024w, h1032w, h1040w, h976w, h984w, h992w, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1024) (len := 24) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 976) (len := 24) (by omega),
        Or.inr rfl, serviceIdParse_length_le_1048576 hc.hsnd_sid, by omega, by omega⟩
    · dsimp only [ptsToU64]; ipm frame
  ipm intro pure rfmt; ipm intro ⟨pure pa1, pure sa1, pure fmtBytes, pure hfmtP, hsAddr, hu1024, hfmtVec, hheap⟩
  rcases hfmtP with ⟨hfmt0, hpa1, hsa1⟩
  dsimp only [List.getElem?_cons_zero, Option.getD_some] at hfmt0
  td_step_ops
  rw [hfmt0]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  ipm have hu1000_408 consuming [hu1000, hu1024] by u_merge_ab (ab 0) 1000 24 24 1024
  ipm have hu1000_408 consuming [hu1000_408, hu1048] by u_merge_ab (ab 0) 1000 48 360 1048
  have hpa1_w : pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤
      pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) := by omega
  have hsa1_w : sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤
      sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) := by omega
  ipm have hk consuming [hk] by
    td_stage34_post_weaken ab retPost c tr ck msgType pa1 sa1
      (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
      (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)
      hpa1_w hsa1_w
  ipm goal apply by (td_blk25_ok E ab retPost tailPost hab c hc msgType32 tr ck msgType fmtBytes pa1 sa1
    hmt hch_ok hmfj hpqr_len hpqr_val hspqr_term_ok hcmk_ok hcmk_dom hseed_lt (by omega) (by omega))
  ipm goal split left [hctx]; · ipm frame
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hu0_28]; · ipm frame
  ipm goal split left [hu28]; · ipm frame
  ipm goal split left [hrecv]; · dsimp only [ptsToU64]; ipm frame
  ipm goal split left [hcnt]; · dsimp only [ptsToU32]; ipm frame
  ipm goal split left [hu44]; · ipm frame
  ipm goal split left [hsender]; · dsimp only [ptsToU64]; ipm frame
  ipm goal split left [htr]; · ipm frame
  ipm goal split left [hu320_400]; · ipm frame
  ipm goal split left [hck720]; · ipm frame
  ipm goal split left [hu756]; · ipm frame
  ipm goal split left [hfmtVec]; · ipm frame
  ipm goal split left [hu1000_408]; · ipm frame
  ipm goal split left [hstate]; · ipm frame
  ipm goal split left [hsAddr]; · ipm frame
  ipm goal split left [hrAddr]; · ipm frame
  ipm goal split left [hsmUnp]; · ipm frame
  ipm goal split left [hhw]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm goal split left [habort]; · ipm frame
  ipm frame

end TdBlocks3

/-! ### Top-Level V5 Entry Proof & Headline `AbiCallOk` Theorems -/

private theorem td_v5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    let abi := tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdHab ab →
      (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ∗
        ptsToUninit (ab 0) 1408) ⊢
      tdWpBlock pl ctx m pops ab
        (fun rv => |==> (if rv = [] then ptsToUninit (ab 0) 1408 ∗ abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default else ⌜False⌝))
        (fun rv => |==> (if rv = [] then ptsToUninit (ab 0) 1408 ∗ abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default else ⌜False⌝))
        0 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  dsimp only [abi, tryDecryptWithStateSpec, tdRegsOfGprs, List.getD]
  ipm enter as [hctx, [pure hpre, hsret, hstate, hsAddr, hrAddr, hsmOwn, hcoins, hhw, hheap, habort], huAll]
  ipm have [hctx1, hctx2] consuming [hctx] by Entails.of_eq (pers_dup ctx)
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, _, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
  dsimp only [SignalMessageOwn]
  ipm have ⟨pure smPad, pure hsmP, hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p⟩ from hyp hsmOwn
  rcases hsmP with ⟨hsm120, hsmPad⟩
  let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  let c : TdCallCtx :=
    ⟨smPtr, sretPtr, statePtr, receiverPtr, senderPtr, dqS, dqR, dqSm,
     pops.trSessionAfter sd, sm, smAddrs, smPad, senderName, senderDev32, recipientName, recipientDev32⟩
  let resPost (optPt : Option (List (BitVec 8))) (sd' : ProtoSessionData)
      (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) : SepProp :=
    ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
    PollReadyVecResultOwn m.Block sretPtr optPt ∗ SessionStructureOwn m.Block statePtr .full sd' ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa sa
  let topPost : List Val → SepProp := fun rv =>
    |==> (if rv = [] then
      ptsToUninit (ab 0) 1408 ∗
      (let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
       match res with
       | .panic => ⌜False⌝
       | .err => ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
           resPost none sdErr pa sa np' tp'
       | .ok (pt, sd'') => ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
           resPost (some pt) sd'' pa sa np' tp')
    else ⌜False⌝)
  have hret_err_top : ∀ (pa' sa' : Nat) (sd' : ProtoSessionData) (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .err →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (TdRetC (m := m) ab { c with sd1 := sd' } none sd' pa' sa' ∗ CoinsState pl dqTape next' tape') ⊢
      topPost [] := by
    intro pa' sa' sd' next' tape' hre hpa' hsa'
    dsimp only [topPost, resPost, TdRetC, c]
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .err from hre]
    simp only [↓reduceIte]
    ipm enter as [[hpoll, hstate, hsAddr, hrAddr, hsmOwn, hhw, hheap, hu0_28, hu28_1380], hcoins]
    ipm have huAll consuming [hu0_28, hu28_1380] by u_merge (p := ab 0) (q := ab 0 + 28#64) (m := 28) (n := 1380) (k := 1408) rfl rfl
    ipm update intro
    ipm goal split left [huAll]; · ipm frame
    ipm goal exists pa'; ipm goal exists sa'; ipm goal exists sd'; ipm goal exists next'; ipm goal exists tape'
    ipm goal split left []; · ipm goal pure; exact ⟨hpa', hsa'⟩
    ipm frame
  have hret_ok_top : ∀ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat)
      (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .ok (pt, sd'') →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (TdRetC (m := m) ab c (some pt) sd'' pa' sa' ∗ CoinsState pl dqTape next' tape') ⊢
      topPost [] := by
    intro pt sd'' pa' sa' next' tape' hro hpa' hsa'
    dsimp only [topPost, resPost, TdRetC, c]
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .ok (pt, sd'') from hro]
    simp only [↓reduceIte]
    ipm enter as [[hpoll, hstate, hsAddr, hrAddr, hsmOwn, hhw, hheap, hu0_28, hu28_1380], hcoins]
    ipm have huAll consuming [hu0_28, hu28_1380] by u_merge (p := ab 0) (q := ab 0 + 28#64) (m := 28) (n := 1380) (k := 1408) rfl rfl
    ipm update intro
    ipm goal split left [huAll]; · ipm frame
    ipm goal exists pa'; ipm goal exists sa'; ipm goal exists next'; ipm goal exists tape'
    ipm goal split left []; · ipm goal pure; exact ⟨hpa', hsa'⟩
    ipm frame
  have hcall24 : ∀ (mtW next' : BitVec 64) (tape' : List (BitVec 8)) (tr' : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (pa' sa' : Nat),
      mtW.truncate 8 = messageTypeByte msgType →
      c.Ok pops →
      ChainsOk tr'.ratchet → tr'.ratchet.maxForwardJumps ≤ 25000 →
      tr'.pqrState.length ≤ 300000 → pops.trPqrValid tr'.pqrState →
      (pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr'.pqrState sm.pqRatchet) →
      pops.allowConsumeMk → pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr'.ratchet →
      (∀ rc ∈ tr'.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) →
      res = evalStage34 F K pops tr' ck c.sd1 sm msgType senderName senderDev32 recipientName recipientDev32 →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤
        pa' - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤
        sa' - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) →
      pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa' →
      pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa' →
      (ctx ∗ ptsToUninit sretPtr 48 ∗
        (|==> ptsToUninit (ab 0) 32) ∗
        ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 40#64) .full sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr' ∗
        (|==> ptsToUninit (ab 0 + 320#64) 368) ∗
        ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 720#64) 36 ∗
        (|==> ptsToUninit (ab 0 + 756#64) 220) ∗
        ptsToUninit (ab 0 + 976#64) 24 ∗
        (|==> ptsToUninit (ab 0 + 1000#64) 24) ∗
        TdSlot24 (ab 0 + 1024#64) ∗
        (|==> ptsToUninit (ab 0 + 1048#64) 360) ∗
        SessionStructureOwn m.Block statePtr .full c.sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape next' tape' ∗ CliHwStorageInv pl ∗ m.Heap pa' sa' ∗
        (if res.isPanic then abortPre else emp)) ⊢
      tdWpBlock pl ctx m pops ab topPost topPost 24
        [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr, .int .w64 smPtr,
         .int .w64 (ab 0 + 1280#64), .int .w64 mtW,
         .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
         .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)] := by
    intro mtW next' tape' tr' ck pa' sa' hmt hc hch hmfj hpqr_l hpqr_v hterm hcmk hdom hseed hres_eq hpa_lo hsa_lo hpa' hsa'
    ipm enter as [hctx, hsret, hb0_32, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hstate, hsAddr, hrAddr, hsmUnp, hcoins, hhw, hheap, habort]
    ipm have habort consuming [habort] by Entails.of_eq (congrArg (fun b => if b then abortPre else emp) (congrArg HrmEval.isPanic hres_eq))
    ipm goal apply by (td_blk24_ok E ab topPost topPost hab c hc mtW tr' ck msgType pa' sa'
      hmt hch hmfj hpqr_l hpqr_v hterm hcmk hdom hseed hpa' hsa')
    ipm goal split left [hctx]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hb0_32]; · ipm frame
    ipm goal split left [hrecv]; · ipm frame
    ipm goal split left [hcnt]; · ipm frame
    ipm goal split left [hu44]; · ipm frame
    ipm goal split left [hsender]; · ipm frame
    ipm goal split left [htr]; · ipm frame
    ipm goal split left [hb320]; · ipm frame
    ipm goal split left [h688]; · ipm frame
    ipm goal split left [h704]; · ipm frame
    ipm goal split left [hu720]; · ipm frame
    ipm goal split left [hb756]; · ipm frame
    ipm goal split left [hu976]; · ipm frame
    ipm goal split left [hb1000]; · ipm frame
    ipm goal split left [hs1024]; · ipm frame
    ipm goal split left [hb1048]; · ipm frame
    ipm goal split left [hstate]; · ipm frame
    ipm goal split left [hsAddr]; · ipm frame
    ipm goal split left [hrAddr]; · ipm frame
    ipm goal split left [hsmUnp]; · ipm frame
    ipm goal split left [hhw]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm goal split left [habort]; · ipm frame
    dsimp only [TdStage34Post]
    ipm goal split
    · ipm intro pure pa''; ipm intro pure sa''; ipm intro pure herrP; ipm intro hret
      ipm goal apply by (hret_err_top pa'' sa'' c.sd1 next' tape' (by rw [hres_eq]; exact herrP.1)
        (by dsimp only [c] at herrP; omega) (by dsimp only [c] at herrP; omega))
      ipm frame
    · ipm intro pure pt; ipm intro pure sd''; ipm intro pure pa''; ipm intro pure sa''; ipm intro pure hokP; ipm intro hret
      ipm goal apply by (hret_ok_top pt sd'' pa'' sa'' next' tape' (by rw [hres_eq]; exact hokP.1)
        (by dsimp only [c] at hokP; omega) (by dsimp only [c] at hokP; omega))
      ipm frame
  ipm goal apply by (td_blk0_to_8_ok E ab topPost topPost hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd senderName senderDev32 recipientName recipientDev32 hlik_len hrik_len)
  ipm goal split left [hctx1]; · ipm frame
  ipm goal split left [huAll]; · ipm frame
  ipm goal split left [hstate]; · ipm frame
  ipm goal split left [hsAddr]; · ipm frame
  ipm goal split left [hrAddr]; · ipm frame
  ipm intro pure selfW; ipm intro pure hself
  ipm intro [hu0_28, hu28, hsender, hu56, hstate, hsAddr, hrAddr]
  ipm goal apply by (td_blk8_to_24_45_ok E ab topPost topPost hab statePtr selfW sretPtr smPtr
    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr (BitVec.zeroExtend 64 (a5.truncate 32)) senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) sm physAvail slotsAvail
    hself hsret48
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex)
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hu28]; · ipm frame
  ipm goal split left [hsender]; · ipm frame
  ipm goal split left [hu56]; · ipm frame
  ipm goal split left [hstate]; · ipm frame
  ipm goal split left [hsmPk]; · ipm frame
  ipm goal split left [hsmC]; · ipm frame
  ipm goal split left [hheap]; · ipm frame
  ipm goal split
  · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure herrP
    ipm intro [hpoll, hstate, hsmPk, hsmC, hheap, hu28_1380]
    have hres_err : res = .err := by
      dsimp only [res, evalTryDecryptWithState]
      rcases herrP.1 with htr | ⟨tr, htr, hfind | ⟨hfind, hsc | ⟨oldSc, hsc, hcc1⟩⟩⟩
      · cases hex : pops.trExtract sd (evalIsSelfSend sd recipientName senderName) with
        | error _ => rfl
        | ok _ => rw [hex] at htr; cases htr
      · rw [htr]; dsimp only; rw [hfind]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]; dsimp only
        cases hc : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey with
        | error _ => rfl
        | ok _ => rw [hc] at hcc1; cases hcc1
    ipm ctx clear [habort]
    ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
      (show SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs by
        dsimp only [SignalMessageOwn, SmUnpacked]
        refine Entails.trans ?_ (sepExists_intro _ smPad)
        exact pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl)
    ipm goal apply by (hret_err_top pa' sa' c.sd1 nextPtr tape hres_err
      (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
    dsimp only [TdRetC, c]; ipm frame
  · ipm goal split
    · ipm intro pure tr; ipm intro pure ck; ipm intro pure pa1; ipm intro pure sa1; ipm intro pure hp1
      ipm intro [hsret, hu28, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hstate, hsmPk, hsmC, hheap]
      rcases hp1 with ⟨htr, hfind, hpa1, hsa1⟩
      rcases htr_all _ tr htr with ⟨_, hch_ok, hmfj, _, hpqr_len, hpqr_val, _, hseed_lt, _, hspqr_term_ok, hvm, hfmt, hcmk_ok, hcmk_find, _⟩
      ipm have hu0_32 consuming [hu0_28, hu28] by u_merge (p := ab 0) (q := ab 0 + 28#64) (m := 28) (n := 4) (k := 32) rfl rfl
      ipm have hb0_32 consuming [hu0_32] by AtomSep.bupd_intro _
      ipm goal apply by (hcall24 (BitVec.zeroExtend 64 (a5.truncate 32)) nextPtr tape tr ck pa1 sa1 hmt_zext
        ⟨hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad, hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsm_ct, hsnd_sid, hrcp_sid, hvm, hfmt⟩
        hch_ok (hmfj rfl) hpqr_len hpqr_val hspqr_term_ok hcmk_ok (hcmk_find ck msgType hfind) hseed_lt
        (by dsimp only [res, evalTryDecryptWithState, evalStage34, c]; rw [htr]; dsimp only; rw [hfind, hcommit]; rfl)
        (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega)
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
      ipm goal split left [hctx2]; · ipm frame
      ipm goal split left [hsret]; · ipm frame
      ipm goal split left [hb0_32]; · ipm frame
      ipm goal split left [hrecv]; · ipm frame
      ipm goal split left [hcnt]; · ipm frame
      ipm goal split left [hu44]; · ipm frame
      ipm goal split left [hsender]; · ipm frame
      ipm goal split left [htr]; · ipm frame
      ipm goal split left [hb320]; · ipm frame
      ipm goal split left [h688]; · ipm frame
      ipm goal split left [h704]; · ipm frame
      ipm goal split left [hu720]; · ipm frame
      ipm goal split left [hb756]; · ipm frame
      ipm goal split left [hu976]; · ipm frame
      ipm goal split left [hb1000]; · ipm frame
      ipm goal split left [hs1024]; · ipm frame
      ipm goal split left [hb1048]; · ipm frame
      ipm goal split left [hstate]; · ipm frame
      ipm goal split left [hsAddr]; · ipm frame
      ipm goal split left [hrAddr]; · ipm frame
      ipm goal split left [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p]; · dsimp only [SmUnpacked]; ipm frame
      ipm frame
    · ipm intro pure tr; ipm intro pure oldSc; ipm intro pure rk1; ipm intro pure recvCk; ipm intro pure pa2; ipm intro pure sa2; ipm intro pure hp2
      ipm intro [hsret, hu28, hrecv, hcnt, hu44, hsender, hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hcc1, hb472, hu976, hstate, hsmPk, hsmC, hheap]
      rcases hp2 with ⟨htr, hfind, hsc, hcc1, hpa2, hsa2⟩
      rcases htr_all _ tr htr with ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, hrcs_le, hseed_lt, htape32_fn, hspqr_term_ok, hvm, hfmt, hcmk_ok, _, hcmk_dh⟩
      have htape32 : 32 ≤ tape.length := htape32_fn hfind
      ipm goal apply by (td_blk45_to_24_ok E ab topPost topPost hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr
        receiverPtr senderPtr nextPtr dqSm dqTape tr oldSc rk1 recvCk sm tape pa2 sa2 hsc hcc1 htape32 hrcs_le hsret48
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hevict)
      ipm goal split left [hsret]; · ipm frame
      ipm goal split left [hu0_28]; · ipm frame
      ipm goal split left [hu28]; · ipm frame
      ipm goal split left [hrecv]; · ipm frame
      ipm goal split left [hcnt]; · ipm frame
      ipm goal split left [hu44]; · ipm frame
      ipm goal split left [hsender]; · ipm frame
      ipm goal split left [hrcs]; · ipm frame
      ipm goal split left [hosc]; · ipm frame
      ipm goal split left [hz32]; · ipm frame
      ipm goal split left [hmfj]; · ipm frame
      ipm goal split left [hpc]; · ipm frame
      ipm goal split left [hu228]; · ipm frame
      ipm goal split left [hpqr]; · ipm frame
      ipm goal split left [hlik]; · ipm frame
      ipm goal split left [hrik]; · ipm frame
      ipm goal split left [hu320]; · ipm frame
      ipm goal split left [hcc1]; · ipm frame
      ipm goal split left [hb472]; · ipm frame
      ipm goal split left [hu976]; · ipm frame
      ipm goal split left [hsmPk]; · ipm frame
      ipm goal split left [hcoins]; · ipm frame
      ipm goal split left [hheap]; · ipm frame
      ipm goal split
      · ipm intro pure pa'; ipm intro pure sa'; ipm intro pure hdhN
        ipm intro [hpoll, hsmPk, hcoins, hheap, hu0_28, hu28_1380]
        have hres_err : res = .err := by
          dsimp only [res, evalTryDecryptWithState]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdhN.1]
        ipm ctx clear [habort]
        ipm have hsmOwn consuming [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p] by
          (show SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs by
            dsimp only [SignalMessageOwn, SmUnpacked]
            refine Entails.trans ?_ (sepExists_intro _ smPad)
            exact pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl)
        ipm goal apply by (hret_err_top pa' sa' c.sd1 (nextPtr + 32#64) (tape.drop 32) hres_err
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
        dsimp only [TdRetC, c]; ipm frame
      · ipm intro pure rs'; ipm intro pure pa3; ipm intro pure sa3; ipm intro pure hdhP
        ipm intro [hsret, hb0_32, hrecv, hcnt, hu44, hsender, htr, hb320, h688, h704, hu720, hb756, hu976, hb1000, hs1024, hb1048, hsmPk, hcoins, hheap]
        rcases hdhP with ⟨hdh, hpa3, hsa3⟩
        have hmfj' : rs'.maxForwardJumps ≤ 25000 := by
          have hmfj0 := hmfj rfl
          unfold evalDhRatchetStep at hdh
          rw [hsc] at hdh; dsimp only at hdh; rw [hcc1] at hdh; dsimp only at hdh
          have h32 : (tape.take 32).length = 32 := by simp [htape32]
          rw [dite_eq_left h32] at hdh
          cases hc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
          | error _ => rw [hc2] at hdh; cases hdh
          | ok p2 => rcases p2 with ⟨rk2, sck⟩; simp only [hc2, Option.some.injEq, Prod.mk.injEq] at hdh; rw [← hdh.1]; exact hmfj0
        ipm goal apply by (hcall24 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32))
          (nextPtr + 32#64) (tape.drop 32) { tr with ratchet := rs' } recvCk pa3 sa3
          (by rw [zext64_trunc32]; exact hmt_zext)
          ⟨hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad, hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsm_ct, hsnd_sid, hrcp_sid, hvm, hfmt⟩
          (hdh_ok rs' recvCk hdh) hmfj' hpqr_len hpqr_val hspqr_term_ok hcmk_ok
          (hcmk_dh hfind rs' recvCk msgType hdh) (dhRatchetStep_seed_len_lt hseed_lt hdh)
          (by dsimp only [res, evalTryDecryptWithState, evalStage34, c]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdh, hcommit]; rfl)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
        ipm goal split left [hctx2]; · ipm frame
        ipm goal split left [hsret]; · ipm frame
        ipm goal split left [hb0_32]; · ipm frame
        ipm goal split left [hrecv]; · ipm frame
        ipm goal split left [hcnt]; · ipm frame
        ipm goal split left [hu44]; · ipm frame
        ipm goal split left [hsender]; · ipm frame
        ipm goal split left [htr]; · ipm frame
        ipm goal split left [hb320]; · ipm frame
        ipm goal split left [h688]; · ipm frame
        ipm goal split left [h704]; · ipm frame
        ipm goal split left [hu720]; · ipm frame
        ipm goal split left [hb756]; · ipm frame
        ipm goal split left [hu976]; · ipm frame
        ipm goal split left [hb1000]; · ipm frame
        ipm goal split left [hs1024]; · ipm frame
        ipm goal split left [hb1048]; · ipm frame
        ipm goal split left [hstate]; · ipm frame
        ipm goal split left [hsAddr]; · ipm frame
        ipm goal split left [hrAddr]; · ipm frame
        ipm goal split left [hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p]; · dsimp only [SmUnpacked]; ipm frame
        ipm frame

public section

/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`),
requiring only the 6-atom `TryDecryptLoadedCtx` so byte-identical monomorphizations (`RatchetTryDecrypt`)
can transfer directly via a remapped `LinkPlacement`. -/
theorem try_decrypt_with_state_of_narrow_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  let E : TdEnv (ctx := ctx) m F K pops abortPre := ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hspqr_panic, hmlkem⟩
  exact td_lift_v5 m pops
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptWithStateSpec, tryDecryptStackNeed, tdMcs, cliTryDecryptHs_hints]; omega)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (td_v5_ok E sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit)

/-- Headline `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`). -/
theorem try_decrypt_with_state_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl hndef_mc (hrm_ctx_try_decrypt_loaded hctx htry) hrt hm
    pext hfmt_ok hspqr_panic sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

/-- Convenience wrapper instantiating `try_decrypt_with_state_hrm_ok` from `CliExtStoresSpqr`. -/
theorem try_decrypt_with_state_of_sdeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_hrm_ok m F K pops abortPre hpl hndef_mc hctx htry sdeps.runtimeCtx hm pext sdeps.protocol_addr_fmt_ok sdeps.spqr_recv_panic
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
    senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

end

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
