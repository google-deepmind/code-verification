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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# Zero-ML-KEM `Ordering::Greater` `spqr::recv` Contract (`SynRatchet.SpqrRecvGreater`)

Proves `cli_spqr_recv_greater_of_nonProtocol`: a pooled `.gib2` `spqr::recv` contract restricted
to `synSpqrRecvGreater` (`stBs = init .a2b pqr0`, `msgBs = [2, 1, 0]`) requiring **zero** ML-KEM
contracts and **zero** `SampleNttExcuseCtx`.

Along this single straight-line `Ordering::Greater` path
(`B0..B16 → B17 → B19 → B20 → B21 → B22 → B23 → B24 → B102 → B27 → B78 → B51`), `spqr::recv`
invokes only 7 non-ML-KEM callees (`decode_state`, `memcpy`, `Chain::new`, `Chain::recv_key`,
`Chain::into_pb`, `encode_to_vec`, `drop_glue<PqRatchetState>`), all discharged from
`CliNonProtocolLoaded` alone. Reused by Synthetic Bug 03, Bug 11, and Bug 12.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.SpqrRecvGreater

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails GName Qp Reaches SepPersistent SepProp StackBelow
  emp pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepImp_mp_symm
  bupd_mono bupd_sepConj
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec rustAllocSym rustAllocZeroedSym
  rustDeallocSym rustReallocSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain ChainPB ChainParamsPB Direction Epoch MlKem MsgPreamble
  PqRatchetState PqRatchetStatePB States V1State VersionNegotiationPB
  decodeState msgPreamble pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.E2E (pqxdhSpqrSession)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPEParams realPqxdhPrims
)
open CryptoVerification.SpqrV1Sync.TopSync (decodeState_topBytes topBytes topPb vnOf)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full cli_memmove_of_nonProtocol
  cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol nonProtocol_to_calloc_allzerop
  nonProtocol_to_runtime nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChainOwn ChainPBOwn ChainResultOwn OptChainPBOwn OptChainParamsPBOwn OptVersionNegotiationPBOwn
  SpqrByteVecOwn SpqrOptByteVecOwn extMemcpySym extMemsetSym spqrChainIntoPbSym
  spqrDecodeStateSym spqrRecvSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainNewAtom chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps hkdf_to_slice_chain_ok slice_concat2_chain_ok
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  dropGluePqRatchetStatePbAtom optAllocPhysCost optAllocSlotsCost pqRatchetEncodeToVecAtom
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn V1StatePBOwn nicheMinus2Word
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodePhysNeed_le_reserveStepPhys
  pqRatchetEncodeSlotsNeed pqRatchetEncodeSlotsNeed_le_32 pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (reserveStepPhys)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn spqrRecvAtom spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  ChainRecvKeyPostOwn chainIntoPbCallSpec chainNewSpec chainRecvKeySpec
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnWord_to_pb)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (optPqInner_unpack_word0 recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live uninit_merge uninit_merge_off uninit_split uninit_split_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  add1_beq_zero_iff add3_beq_zero_iff forget_u64
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0_gen)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (
  forget_ptsTo forget_q128 optChainPB_unpack_word0 optVnPB_unpack_b17
  optVnSome_repack_fields optVnSome_unpack_fields pqRatchetState_pack_3 pqRatchetState_split_3
  ptsToU32_split_b0 ptsTo_80_forget5_off ptsTo_80_rejoin5_off ptsTo_80_split5_off
  spqrDecodeState_eq_map
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (chain_recv_key_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS chainRecvKeyPoolPhys chainRecvKeyPoolSN
  chainRecvKeyPoolSlots chainRecvKeySmallB
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4 (
  spqrDecodeStatePoolPhys spqrDecodeStatePoolPhys_eq_of_tight spqrDecodeStatePoolSN
  spqrDecodeStatePoolSlots spqr_decode_state_shared_sym_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  compress_mSharedSha_ok hkdf_to_slice_sha_chain_ok mSharedOnce mSharedOnce_block
  mSharedOnce_heap mSharedSha mSharedSha_block mSharedSha_freeStackNeed mSharedSha_heap
  mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed rust_alloc_zeroed_callout_mShared_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (chain_into_pb_top_ok chain_new_top_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  alloc_once_ok chain_loaded_of_full dealloc_once_ok encode_to_vec_once_ok memcpy_ctx_ok
  realloc_once_ok shim_once_ok
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvHints spqrTopRecvIR spqrTopRecvMachCFG spqrTopRecv_all64 spqrTopRecv_decompiled
  spqrTopRecv_noVen_at
)
open VDec.IR (AllocaBaseOk AllocaId CalleeEnv IRReaches Val allocasUninit)
open VDec.Lift (
  CalleeAbiEnv abiCallPostSret abiCallPreSret abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEntryOk_data calleeEnvOfList liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
  packArgsSret
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  synPqMsg synSpqrAfterState synSpqrAfterState_len_le synSpqrRecvGreater synSpqrRecv_greater_ok
)

/-! ## 1. Pure Byte-Splitting & Alloca Offset Helpers -/

private theorem ptsTo_split_len {p : BitVec 64} {bs : List (BitVec 8)} (k : Nat)
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have heq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hkt : (bs.take k).length = k := by simp [List.length_take]; omega
  conv_lhs => rw [heq]
  rw [ptsTo_append (by rw [← List.length_append, ← heq]; exact hlen), hkt]

private theorem ptsTo_take16_eq_leBytes128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    bs = leBytes128 (word128OfBytesLE bs 0) := by
  have h1 := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)] at h1
  exact h1.symm

private theorem ptsTo_48_split3_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 48) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 16)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 32)) .full
          (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) := by
  have ha : ∀ a b : Nat,
      (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 32) (by simp; omega)]

private theorem ptsTo_224_split14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full
          (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full
          (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ a b : Nat,
      (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 32) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 48) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 64) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 80) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 96) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 112) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 128) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 144) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 160) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 176) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 192) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 32).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 48).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 64).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 80).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 96).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 112).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 128).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 144).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 160).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 176).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 192).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 208) (by simp; omega)]

private theorem ptsTo_224_rejoin14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
        (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full
        (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full bs := by
  rw [ptsTo_224_split14_off base off bs hlen]; exact Entails.rfl

private theorem ptsTo_224_forget14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
        (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full
        (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full
        (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 := by
  rw [← ptsTo_224_split14_off base off bs hlen]; exact forget_ptsTo hlen

private theorem uninit_split14_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := by
  refine Entails.trans (uninit_split_off base off 16 208 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 16) 16 192 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 32) 16 176 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 48) 16 160 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 64) 16 144 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 80) 16 128 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 96) 16 112 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 112) 16 96 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 128) 16 80 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 144) 16 64 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 160) 16 48 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 176) 16 32 (by decide)) (sepConj_mono_right _
    (uninit_split_off base (off + 192) 16 16 (by decide)))))))))))))))))))))))))

private theorem spqrByteVec_split_16_8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜(∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16) ∗ ptsToU64 (dst + 16#64) .full w8 ∗ H) ⊢
            SpqrByteVecOwn block dst .full bs)⌝ ∗
        ptsTo ptr .full (leBytes128 w16) ∗ ptsToU64 (ptr + 16#64) .full w8 ∗ H := by
  unfold SpqrByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hle, hcap, hnz, hbb⟩ => ?_
  let b16 : List (BitVec 8) := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf
  have hb16 : b16.length = 16 := by simp [b16, leBytes64_length]
  let w16 : BitVec 128 := word128OfBytesLE b16 0
  have hw16 : leBytes128 w16 = b16 := (ptsTo_take16_eq_leBytes128 hb16).symm
  let H := if cap = 0 then emp else ptsTo buf .full bs ∗
    ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap
  refine Entails.trans ?_ (sepExists_intro _ w16)
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left (fun dst hdst => ?_) ?_
  · refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨hdst, hle, hcap, hnz, hbb⟩ ?_
    rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    change (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full buf) ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H ⊢ _
    simp only [H, ↓reduceIte]; sep_frame
  · rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    simp only [H, ↓reduceIte]; sep_frame

private theorem ab0_ok {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  hab 0 4896 rfl

private theorem ab0_bnd {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) :
    (ab 0).toNat + 4896 ≤ 2 ^ 64 := by
  have h := (ab0_ok hab).2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega

private theorem ab0_off_nz {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off : Nat) (h : off ≤ 4896) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := ab0_ok hab; dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < (ab 0).toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

private theorem ab0_off_al8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := ab0_ok hab; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem ab0_off_bnd {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off sz : Nat) (h : off + sz ≤ 4896) :
    (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := ab0_ok hab; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

/-! ## 2. Pure `synSpqrRecvGreater` Budget & Decode Lemmas -/

private noncomputable def greaterInitState (pqr0 : BitVec 256) :
    States spqrPolyApi (spqrAuthApi realCrypto.F) :=
  .keysUnsampled { uc := { epoch := 1#64, auth := Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64 } }

private noncomputable def greaterChain0 (pqr0 : BitVec 256) : Chain :=
  let ak := keyToBytes32 pqr0
  let hkdf := spqrHkdfWith realCrypto.F
  let genr8r := hkdf (List.replicate 32 0#8) ak
    CryptoVerification.LibsignalSpqrV1.chainStartInfo 96
  { dir := .a2b
    currentEpoch := 0#64
    sendEpoch := 0#64
    links := [{ send := Chain.cedForDirection genr8r .a2b
                recv := Chain.cedForDirection genr8r .b2a }]
    nextRoot := genr8r.take 32
    params := { maxJump := 0#32, maxOooKeys := 0#32 } }

private theorem greater_init_eq_topBytes (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      topBytes realCrypto.F realPqxdhPrims.K (greaterInitState pqr0)
        (some (vnOf .a2b (keyToBytes32 pqr0))) none := rfl

private theorem greater_decodeState_initA (pqr0 : BitVec 256)
    (hlen : ((pqxdhSpqrSession realPEParams).init .a2b pqr0).length < 2 ^ 64) :
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (topPb (greaterInitState pqr0) (some (vnOf .a2b (keyToBytes32 pqr0))) none) := by
  rw [greater_init_eq_topBytes] at hlen ⊢
  exact decodeState_topBytes realCrypto.F realPqxdhPrims.K
    (greaterInitState pqr0) (some (vnOf .a2b (keyToBytes32 pqr0))) none hlen

private theorem greater_chainNew_eq (pqr0 : BitVec 256) :
    Chain.new (spqrHkdfWith realCrypto.F) (keyToBytes32 pqr0) .a2b
        { maxJump := 0#32, maxOooKeys := 0#32 } =
      .ok (greaterChain0 pqr0) := rfl

private theorem greater_chainRecvKey_eq (pqr0 : BitVec 256) :
    (greaterChain0 pqr0).recvKey (spqrHkdfWith realCrypto.F) 0#64 0#32 =
      .ok (greaterChain0 pqr0, []) := rfl

private theorem greater_chain0_smallB (pqr0 : BitVec 256) :
    chainRecvKeySmallB (greaterChain0 pqr0) = true := by
  unfold chainRecvKeySmallB greaterChain0
  simp only [decide_eq_true_eq, List.mem_singleton, forall_eq]
  refine ⟨by decide, by decide, ?_⟩
  simp [CryptoVerification.LibsignalSpqrV1.Chain.cedForDirection,
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new]; decide

private theorem greater_chain0_recvKey_phys (pqr0 : BitVec 256) :
    chainRecvKeyPoolPhys (greaterChain0 pqr0) 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS := by
  simp [chainRecvKeyPoolPhys, greater_chain0_smallB]

private theorem greater_chain0_recvKey_slots (pqr0 : BitVec 256) :
    chainRecvKeyPoolSlots (greaterChain0 pqr0) 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS := by
  simp [chainRecvKeyPoolSlots, greater_chain0_smallB]

private theorem greater_stOut_encode (pqr0 : BitVec 256) :
    encodeState { chain := some (greaterChain0 pqr0).intoPb
                  versionNegotiation := some (vnOf .a2b (keyToBytes32 pqr0))
                  inner := some (.v1 (greaterInitState pqr0).into_pb) } =
      synSpqrAfterState pqr0 := rfl

private theorem reserveStepPhys_mono {a b : Nat} (h : a ≤ b) :
    reserveStepPhys a ≤ reserveStepPhys b := by
  unfold reserveStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))) 16384)
      (Nat.le_max_right _ _)⟩

private theorem greater_enc_phys_le (pqr0 : BitVec 256)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)) :
    pqRatchetEncodePhysNeed
      { chain := some (greaterChain0 pqr0).intoPb
        versionNegotiation := some (vnOf .a2b (keyToBytes32 pqr0))
        inner := some (.v1 (greaterInitState pqr0).into_pb) } ≤ reserveStepPhys 286196 := by
  refine Nat.le_trans (pqRatchetEncodePhysNeed_le_reserveStepPhys _) ?_
  rw [greater_stOut_encode]
  exact reserveStepPhys_mono (synSpqrAfterState_len_le pqr0 htight)

private theorem greater_total_phys_le :
    3500000 + chainNewPhysCost + CHAIN_RECV_KEY_POOL_PHYS + optAllocPhysCost 112 +
      reserveStepPhys 286196 ≤ SPQR_SHARED_MARGINAL_PHYS := by
  decide

private theorem greater_total_slots_le :
    512 + chainNewSlotsCost + CHAIN_RECV_KEY_POOL_SLOTS + optAllocSlotsCost 112 +
      32 ≤ SPQR_SHARED_MARGINAL_SLOTS := by
  decide

/-! ## 3. Seven-Callee Zero-ML-KEM `CalleeEnv` on `mSharedOnce` -/

private abbrev greaterMcs : Nat := 18240

private abbrev greaterStackNeed : Nat := spqrTopRecvHints.layout.frameSize + greaterMcs

private theorem greater_stackNeed_le : greaterStackNeed ≤ cliProtocolOps.callStack := by
  dsimp only [greaterStackNeed, greaterMcs, spqrTopRecvHints, cliProtocolOps]; decide

private def greaterPoolEnv {pl : LinkPlacement} {entryAddr phdrAddr : BitVec 64}
    {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng
  muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2 _ hfull.cliAll
    hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
  randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
  secureByte := 0#8
  hplR := hfull.runtime
  hrt := hrt
  hm := hm

private noncomputable def greaterCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: dealloc (unused)
    fun _ => False,
    -- 1: decode_state (sret 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K bs)
          (spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K bs)
          spqrDecodeStatePoolSN),
    -- 2..4: unused
    fun _ => False, fun _ => False, fun _ => False,
    -- 5: Chain::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
          (optAllocPhysCost (112 * ch.links.length))
          (optAllocSlotsCost (112 * ch.links.length))
          (352 + 4880 + 1680)),
    -- 6..7: unused
    fun _ => False, fun _ => False,
    -- 8: memcpy (3, 1)
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    -- 9..11: unused
    fun _ => False, fun _ => False, fun _ => False,
    -- 12: drop_glue<PqRatchetState> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa (96 + 1680)),
    -- 13..19: unused
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False,
    -- 20: Chain::new (6, 1)
    fun s => ∃ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
        (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
      s = abiCallSpec 6 1
        (chainNewSpec realCrypto.F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
          chainNewPhysCost chainNewSlotsCost (368 + (1232 + 208) + 4880 + 4960)),
    -- 21: Chain::recv_key (4, 0)
    fun s => ∃ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
        (pa sa : Nat),
      s = abiCallSpec 4 0
        (chainRecvKeySpec realCrypto.F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx)
          (chainRecvKeyPoolSN (1232 + 208))),
    -- 22: encode_to_vec (2, 0)
    fun s => ∃ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 2 0
        (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
          (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st)
          (pqRatchetEncodeStackNeed 4880)),
    -- 23..31: .rodata / data symbols
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem greaterCallees_ok {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hwire : ctx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx pl)
    (hcalloc_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.callocAtom pl)
    (hallzerop_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.malloc_allzeropAtom pl)
    (hmemsetU : AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx VerifiedLibraries.MuslRust.memsetUninitSpec)
    (hmemset : ∀ oldBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hcomp : ∀ stPtr blkPtr dq st bs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extSha256CompressSym) ctx
        (sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208))
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := greaterPoolEnv hfull i Q sp0 γ hrt hm
    let mS := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
    CalleeAbiEnv onExit spqrRecvAtom pl ctx greaterMcs
      spqrTopRecvMachCFG.symSigs (greaterCallees pl mS) spqrTopRecvMachCFG.sretSyms := by
  intro onExit env mS
  let shaInv := cliShaHwStorageInv pl
  have hlive := topApi_noVen_live hfull.spqrFull.topApi
  have haz_shared := rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt
    hcalloc_c hallzerop_c hmemsetU gid0 ma0 m0 paFloor saFloor
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr hro
  have hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  have hal := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  have hre := realloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  have hchLoaded := chain_loaded_of_full hspqr
  have hdropCtx := spqrLoaded_to_protoDropCodeCtx hspqr
  have hdec_once : ∀ vP srP dq bs pa sa,
      AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
        (spqrDecodeStateSpec mS.Heap mS.Block vP srP dq bs pa sa
          (spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K bs)
          (spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K bs)
          spqrDecodeStatePoolSN) := by
    intro vP srP dq bs pa sa
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv)
      (spqr_decode_state_shared_sym_ok realCrypto.F realPqxdhPrims.K
        { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := hro,
          hplW := hfull.wire, hwctx := hwire }
        gid0 ma0 m0 paFloor saFloor vP srP dq bs pa sa)
      (Nat.le_refl _)
      (fun _ => by dsimp only [spqrDecodeStateSpec, mS, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      (fun _ _ => by
        dsimp only [spqrDecodeStateSpec, mS, mSharedOnce_heap, mSharedOnce_block]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
  have hkdfDeps_once :
      SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mS 4880 4928 1680 208 :=
    { shim_ok := shim_once_ok env
      alloc_ok := hal
      alloc_zeroed_ok := fun pa sa =>
        abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) (haz_shared pa sa) (Nat.le_refl _)
          (fun _ => by dsimp only [rdlAllocZeroedSpec, mS, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
          (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mS, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      dealloc_ok := hde
      memcpy_ok := memcpy_ctx_ok env
      memset_ok := hmemset
      compress_ok := fun pa sa stPtr blkPtr dq st bs =>
        abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗ SpqrOnceStorageInv pl)
          (hcomp stPtr blkPtr dq st bs) (Nat.le_refl _)
          (fun _ => by dsimp only [sha256CompressSpec, mS, mSharedOnce_heap]; sep_perm)
          (fun _ _ => by dsimp only [sha256CompressSpec, mS, mSharedOnce_heap]; sep_perm) }
  have hchainDeps_once :
      ChainExtDeps onExit pl ctx realCrypto.F mS 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by decide) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps_once
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps_once
      shim_ok := shim_once_ok env
      alloc_ok := hal
      realloc_ok := hre
      dealloc_ok := hde
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs
      memmove_ok := hmemmove }
  have hrecvKey_once : ∀ sretPtr selfPtr ch ep idx pa sa,
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeySpec realCrypto.F mS.Heap mS.Block sretPtr selfPtr ch ep idx pa sa
          (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx)
          (chainRecvKeyPoolSN (1232 + 208))) := by
    intro sretPtr selfPtr ch ep idx pa sa
    let mSha := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
    have hmSha : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
    have halSha : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec mSha.Heap mSha.Block a s 4880) := fun a s => by
      have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmSha
      rw [mSharedSha_mallocStackNeed] at h; exact h
    have hdeSha : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (VerifiedLibraries.Mallocng.freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) :=
      fun p r a s => by
        have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmSha
        rw [mSharedSha_freeStackNeed] at h; exact h
    have hreSha : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) := fun p bs r a s => by
      have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hmSha
      rw [mSharedSha_reallocStackNeed] at h; exact h
    have hazSha : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928) := fun a s =>
      abiCallOk_frame_conseq shaInv (haz_shared a s) (Nat.le_refl _)
        (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
        (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
    have hkdfSha : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
      { shim_ok := shim_once_ok env, alloc_ok := halSha, alloc_zeroed_ok := hazSha
        dealloc_ok := hdeSha, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
        compress_ok := compress_mSharedSha_ok env shaInv hcomp gid0 ma0 m0 paFloor saFloor }
    have hchainSha :
        ChainExtDeps onExit pl ctx realCrypto.F mSha 4976 (1232 + 208) 4880 4960 1680 :=
      { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
        ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
        slice_concat_ok := slice_concat2_chain_ok (by decide) hfull.spqrFull.kdfAuth hkdfCtx hkdfSha
        hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfSha
        shim_ok := shim_once_ok env, alloc_ok := halSha, realloc_ok := hreSha, dealloc_ok := hdeSha
        memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
    have hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + 208)
      shaInv (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx (memcpy_ctx_ok env) hmemset hcomp
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
      (chain_recv_key_shared_ok realCrypto.F env shaInv gid0 ma0 m0 paFloor saFloor
        hfull.spqrFull.chain hfull.spqrFull.rawVec
        (Entails.trans hspqr (by extract_loaded_ctx))
        (Entails.trans hspqr (by extract_loaded_ctx))
        (Entails.trans hspqr (by extract_loaded_ctx))
        hfull.spqrFull.kdfAuth.ven_cat_shim hfull.spqrFull.kdfAuth.ven_cat_alloc
        hfull.spqrFull.kdfAuth.ven_cat_mc0 hfull.spqrFull.kdfAuth.ven_cat_mc1
        (memcpy_ctx_ok env) hchainSha hhkdf_sha sretPtr selfPtr ch ep idx pa sa)
      (Nat.le_refl _)
      (fun _ => by unfold chainRecvKeySpec; dsimp only [mS, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm)
      (fun _ _ => by
        unfold chainRecvKeySpec; dsimp only [mS, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
  apply calleeAbiEnv_ofList; intro idx sym hget
  match idx with
  | 0 => cases hget; exact calleeEntryOk_data
  | 1 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [spqrDecodeStateSpec, spqrDecodeStatePoolSN, greaterMcs]; decide,
          hdec_once vp sp dq bs pa sa⟩
  | 2 | 3 | 4 => cases hget; exact calleeEntryOk_data
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := spqrChainIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainIntoPbCallSpec, greaterMcs]; decide,
          chain_into_pb_top_ok mS hfull.spqrFull hchLoaded 4880 1680 (shim_once_ok env) hal hde
            sfp sp ch pa sa⟩
  | 6 | 7 => cases hget; exact calleeEntryOk_data
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, greaterMcs]; decide, memcpy_ctx_ok env dq src⟩
  | 9 | 10 | 11 => cases hget; exact calleeEntryOk_data
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := dropGluePqRatchetStatePbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [dropGlueSpec, greaterMcs]; decide,
          drop_glue_pq_ratchet_state_pb_ok mS ptr st pa sa 1680 hfull.spqrFull.protoDrop hdropCtx hde⟩
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 => cases hget; exact calleeEntryOk_data
  | 20 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 20) (calleeId := chainNewAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, akp, dqa, ak, dir, cp, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainNewSpec, greaterMcs]; decide,
          chain_new_top_ok mS hfull.spqrFull hchLoaded hchainDeps_once sp akp dqa ak dir cp pa sa⟩
  | 21 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, sfp, ch, ep, idx', pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainRecvKeySpec, chainRecvKeyPoolSN, greaterMcs]; decide,
          hrecvKey_once sp sfp ch ep idx' pa sa⟩
  | 22 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 22) (calleeId := pqRatchetEncodeToVecAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ovp, sfp, dq, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [pqRatchetEncodeToVecSpec, pqRatchetEncodeStackNeed, greaterMcs]; decide,
          encode_to_vec_once_ok env shaInv hfull.spqrFull hspqr gid0 ma0 m0 paFloor saFloor
            ovp sfp dq st pa sa⟩
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => cases hget; exact calleeEntryOk_data
  | n + 32 => simp at hget

/-! ## 4. Straight-Line `Ordering::Greater` VDec Proof & `.gib2` Entrypoint -/

set_option maxHeartbeats 600000 in
private theorem spqr_recv_greater_b78_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mS : MallocngIface onExit pl)
    (ab : Nat → BitVec 64) (sretPtr vnW0 : BitVec 64)
    (pqr0 : BitVec 256) (frameAll : SepProp) (pa_r sa_r : Nat)
    {post tailPost : List Val → SepProp}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab)
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0))
    (hpa_ok : optAllocPhysCost 112 + reserveStepPhys 286196 ≤ pa_r)
    (hsa_ok : optAllocSlotsCost 112 + 32 ≤ sa_r)
    (hpost : ∀ pa6 sa5,
      (RecvResultOwn mS.Block sretPtr .full
          (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0) synPqMsg) ∗
        mS.Heap pa6 sa5 ∗ ptsToUninit (ab 0) 0x1320 ∗ frameAll) ⊢ post []) :
    IRReaches spqrTopRecvIR (greaterCallees pl mS) ab post 78 [.i64 sretPtr]
      (frameAll ∗
        OptVnWordOwn mS.Block (ab 0) vnW0 (some (vnOf .a2b (keyToBytes32 pqr0))) ∗
        ptsToUninit (ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn mS.Block (ab 0 + 0x80#64) .full (greaterInitState pqr0).into_pb ∗
        ptsToUninit (ab 0 + 0x160#64) 0x160 ∗
        ChainOwn mS.Block (ab 0 + 0x2c0#64) .full (greaterChain0 pqr0) ∗
        ptsToUninit (ab 0 + 0x318#64) 0x838 ∗
        SpqrByteVecOwn mS.Block (ab 0 + 0xb50#64) .full [] ∗
        ptsToUninit (ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit sretPtr 0x30 ∗ mS.Heap pa_r sa_r) tailPost := by
  let vn := vnOf .a2b (keyToBytes32 pqr0)
  let pb := (greaterInitState pqr0).into_pb
  let ch0 := greaterChain0 pqr0
  let stBs := (pqxdhSpqrSession realPEParams).init .a2b pqr0
  let stOut : PqRatchetState :=
    { chain := some ch0.intoPb, versionNegotiation := some vn, inner := some (.v1 pb) }
  let hrel := recvRelocFacts_ok realCrypto.F mS.Block
  have hch_len1 : ch0.links.length = 1 := rfl
  have henc_phys_le : pqRatchetEncodePhysNeed stOut ≤ reserveStepPhys 286196 :=
    greater_enc_phys_le pqr0 htight
  have henc_slots_le : pqRatchetEncodeSlotsNeed stOut ≤ 32 :=
    pqRatchetEncodeSlotsNeed_le_32 stOut
  have henc_len62 : (encodeState stOut).length < 2 ^ 62 := by
    rw [greater_stOut_encode]
    exact Nat.lt_of_le_of_lt (synSpqrAfterState_len_le pqr0 htight) (by decide)
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78, List.reverse]
  ir_open_inv (spqrByteVec_split_16_8 mS.Block (ab 0 + 0xb50#64) [])
    as [rk16', rk8', H_rk', hrkPack']
  have ha_b60' : ptsToU64 ((ab 0 + 0xb50#64) + 16#64) .full rk8' =
      ptsToU64 (ab 0 + 0xb60#64) .full rk8' := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60']
  ir_sep_apply (uninit_split_off (ab 0) 0x318 0x58 0x7e0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x370 0x10 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x380 0x8 0x7c8 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x388 0x408 0x3c0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x790 0x30 0x390 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x7c0 0x50 0x340 (by decide))
  ir_steps
  ir_sep_apply (forget_q128 (ab 0 + 0xb50#64) rk16')
  ir_sep_apply (forget_u64 (ab 0 + 0xb60#64) rk8')
  ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_call (chainIntoPbCallSpec mS.Heap mS.Block (ab 0 + 0x2c0#64) (ab 0 + 0x7c0#64) ch0
    pa_r sa_r (optAllocPhysCost (112 * ch0.links.length))
    (optAllocSlotsCost (112 * ch0.links.length)) (352 + 4880 + 1680))
  swap
  · exact ⟨rfl, rfl, ab0_off_bnd hab 0x2c0 0x58 (by decide),
      ab0_off_al8 hab 0x2c0 (by decide) (by decide),
      ab0_off_bnd hab 0x7c0 0x50 (by decide),
      ab0_off_al8 hab 0x7c0 (by decide) (by decide),
      by rw [hch_len1]; unfold MAX_MALLOC_REQ; decide,
      by simp only [hch_len1, Nat.mul_one]; omega,
      by simp only [hch_len1, Nat.mul_one]; omega⟩
  ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
  ir_sep_apply (optVnWord_to_pb mS.Block (ab 0) vnW0 (some vn))
  ir_open_inv (hrel.reloc_vn (some vn) (ab 0) (by have := ab0_bnd hab; omega))
    as [vnBs, H_vn2, hvnLen, hvnRepack2]
  ir_open_inv (hrel.reloc_v1_pb pb (ab 0 + 0x80#64) (ab0_off_bnd hab 0x80 0xe0 (by decide)))
    as [v1Bs, H_v1, hv1Len, hv1Repack]
  have hvn_base : ptsTo (ab 0) .full vnBs = ptsTo (ab 0 + BitVec.ofNat 64 0) .full vnBs := by
    simp only [BitVec.add_zero]
  ir_sep_rw [hvn_base, ptsTo_48_split3_off (ab 0) 0 vnBs hvnLen]
  ir_sep_rw [ptsTo_224_split14_off (ab 0) 0x80 v1Bs hv1Len]
  ir_sep_apply (uninit_split_off (ab 0) 0x790 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x7a0 0x10 0x10 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x810 0xe0 0x260 (by decide))
  ir_sep_apply (uninit_split14_off (ab 0) 0x810)
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hrejoin_vn :
      (ptsTo (ab 0 + 0x790#64) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (ab 0 + 0x7a0#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      ptsTo (ab 0 + 0x790#64) .full vnBs := by
    rw [ptsTo_48_split3_off (ab 0) 0x790 vnBs hvnLen]; exact Entails.rfl
  have hforget_vn :
      (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      |==> ptsToUninit (ab 0) 48 := by
    have h0 := ptsTo_48_split3_off (ab 0) 0 vnBs hvnLen
    simp only [BitVec.add_zero] at h0
    rw [← h0]; exact forget_ptsTo hvnLen
  ir_sep_apply hrejoin_vn; ir_sep_apply hforget_vn
  ir_sep_apply (ptsTo_224_rejoin14_off (ab 0) 0x810 v1Bs hv1Len)
  ir_sep_apply (ptsTo_224_forget14_off (ab 0) 0x80 v1Bs hv1Len)
  ir_sep_apply (hvnRepack2 (ab 0 + 0x790#64) (ab0_off_bnd hab 0x790 48 (by decide)))
  ir_sep_apply (hv1Repack (ab 0 + 0x810#64) (ab0_off_bnd hab 0x810 0xe0 (by decide)))
  have hpack_pq :
      (OptVersionNegotiationPBOwn mS.Block (ab 0 + 0x790#64) .full (some vn) ∗
        ChainPBOwn mS.Block (ab 0 + 0x7c0#64) .full ch0.intoPb ∗
        V1StatePBOwn mS.Block (ab 0 + 0x810#64) .full pb) ⊢
      PqRatchetStatePBOwn mS.Block (ab 0 + 0x790#64) .full stOut := by
    refine Entails.trans ?_ (pqRatchetState_pack_3 mS.Block (ab 0 + 0x790#64) stOut
      (ab0_off_bnd hab 0x790 0x160 (by decide)))
    simp only [stOut, OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]; exact Entails.rfl
  ir_sep_apply hpack_pq
  ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb68 0x10 0x7a8 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb78 0x8 0x7a0 (by decide))
  ir_call (pqRatchetEncodeToVecSpec mS.Heap mS.Block (ab 0 + 0xb50#64) (ab 0 + 0x790#64)
    .full stOut pa4 sa4 (pqRatchetEncodePhysNeed stOut) (pqRatchetEncodeSlotsNeed stOut)
    (pqRatchetEncodeStackNeed 4880))
  swap
  · exact ⟨rfl, rfl, ab0_off_bnd hab 0xb50 24 (by decide),
      ab0_off_al8 hab 0xb50 (by decide) (by decide),
      ab0_off_bnd hab 0x790 0x160 (by decide),
      ab0_off_al8 hab 0x790 (by decide) (by decide),
      henc_len62,
      by simp only [hch_len1, Nat.mul_one] at hpa4; omega,
      by simp only [hch_len1, Nat.mul_one] at hsa4; omega⟩
  ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
  ir_open_inv (spqrByteVec_split_16_8 mS.Block (ab 0 + 0xb50#64) (encodeState stOut))
    as [st16, st8, H_st, hstPack]
  have ha_b60'' : ptsToU64 ((ab 0 + 0xb50#64) + 16#64) .full st8 =
      ptsToU64 (ab 0 + 0xb60#64) .full st8 := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60'']
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  let mid32 : List (BitVec 8) := leBytes64 st8 ++ leBytes128 rk16' ++ leBytes64 rk8'
  have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
  have hreslice_b60 :
      (ptsToU64 (ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (ab 0 + 0xb68#64) .full (leBytes128 rk16') ∗
        ptsToU64 (ab 0 + 0xb78#64) .full rk8') ⊢
      ptsTo (ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) := by
    have ha1 : (ab 0 + 0xb60#64) + BitVec.ofNat 64 8 = ab 0 + 0xb68#64 := by bv_solve
    have ha2 : (ab 0 + 0xb60#64) + BitVec.ofNat 64 24 = ab 0 + 0xb78#64 := by bv_solve
    have ha3 : (ab 0 + 0xb60#64) + BitVec.ofNat 64 16 = ab 0 + 0xb70#64 := by bv_solve
    have hj : (ptsToU64 (ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (ab 0 + 0xb68#64) .full (leBytes128 rk16') ∗
        ptsToU64 (ab 0 + 0xb78#64) .full rk8') = ptsTo (ab 0 + 0xb60#64) .full mid32 := by
      dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha1, ha2, sepConj_assoc]
    rw [hj, ptsTo_split_len 16 (by omega) (by omega), ha3,
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
    exact Entails.rfl
  ir_sep_apply hreslice_b60
  ir_sep_apply (uninit_split sretPtr 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off sretPtr 0x10 0x10 0x10 (by decide))
  ir_steps
  ir_call (dropGlueSpec mS.Heap (ab 0 + 0x790#64) 0x160
    (PqRatchetStatePBOwn mS.Block (ab 0 + 0x790#64) .full stOut) pa5 sa5 (96 + 1680))
  swap; exact ⟨rfl, ab0_off_bnd hab 0x790 0x160 (by decide)⟩
  ir_exists pa6; ir_pure_left hpa6
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hpack_sret :
      (ptsTo sretPtr .full (leBytes128 st16) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗
        H_st ∗ H_rk') ⊢
      RecvResultOwn mS.Block sretPtr .full
        (.ok { state := encodeState stOut, key := some [] }) := by
    have h16_mid :
        (ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
          ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) =
        (ptsToU64 (sretPtr + 0x10#64) .full st8 ∗
          ptsTo (sretPtr + 0x18#64) .full (leBytes128 rk16') ∗
          ptsToU64 (sretPtr + 0x28#64) .full rk8') := by
      have ha1 : (sretPtr + 0x10#64) + BitVec.ofNat 64 16 = sretPtr + 0x20#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha2 : (sretPtr + 0x10#64) + BitVec.ofNat 64 8 = sretPtr + 0x18#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : (sretPtr + 0x10#64) + BitVec.ofNat 64 24 = sretPtr + 0x28#64 := by
        rw [BitVec.add_assoc]; rfl
      have hl : ptsTo (sretPtr + 0x10#64) .full mid32 =
          (ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
            ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
        rw [ptsTo_split_len 16 (by omega) (by omega), ha1,
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
      rw [← hl]; dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha2, ha3, sepConj_assoc]
    have ha_28 : (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsbnd1 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have hsbnd2 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
      have h18 : (sretPtr + 0x18#64).toNat = sretPtr.toNat + 0x18 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    refine Entails.trans (by rw [ha_28, ← sepConj_assoc (ptsTo (sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
      (ptsTo sretPtr .full (leBytes128 st16) ∗ ptsToU64 (sretPtr + 16#64) .full st8 ∗ H_st) ∗
      (ptsTo (sretPtr + 0x18#64) .full (leBytes128 rk16') ∗
        ptsToU64 ((sretPtr + 0x18#64) + 16#64) .full rk8' ∗ H_rk')) ?_
    exact Entails.trans (sepConj_mono (hstPack sretPtr hsbnd1)
      (Entails.trans (hrkPack' (sretPtr + 0x18#64) hsbnd2) (Entails.rfl :
        SpqrByteVecOwn mS.Block (sretPtr + 0x18#64) .full [] ⊢
        SpqrOptByteVecOwn mS.Block (sretPtr + 0x18#64) .full (some []))))
      (pack_recvResult_ok_full mS.Block sretPtr (encodeState stOut) (some []) hsret_bnd)
  ir_sep_apply hpack_sret
  ir_sep_apply (forget_q128 (ab 0 + 0x370#64) rk16')
  ir_sep_apply (forget_u64 (ab 0 + 0x380#64) rk8')
  ir_sep_apply (forget_q128 (ab 0 + 0xb50#64) st16)
  ir_sep_apply (forget_q128 (ab 0 + 0xb60#64) (word128OfBytesLE (mid32.take 16) 0))
  ir_sep_apply (forget_q128 (ab 0 + 0xb70#64) (word128OfBytesLE (mid32.drop 16) 0))
  ir_sep_apply (uninit_merge (ab 0) 0x30 0x50 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0x80 0xe0 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0x160 0x160 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0x2c0 0x58 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0x370 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0x318 0x58 0x18 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0x318 0x70 0x408 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0x318 0x478 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x160 0x260 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0x790 0x3c0 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0xb60 0x10 0x10 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x30 0x7a0 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 0xb50 0x7d0 (by decide))
  have hrecv_eq : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      stBs synPqMsg = .ok { state := encodeState stOut, key := some [] } := by
    rw [greater_stOut_encode]; exact synSpqrRecv_greater_ok pqr0
  rw [← hrecv_eq]
  -- `B51`: return.
  ir_enter
  refine Entails.trans ?_ (hpost pa6 sa5)
  sep_frame

set_option maxHeartbeats 800000 in
private theorem spqr_recv_greater_sharedOnce_ok {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hwire : ctx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx pl)
    (hcalloc_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.callocAtom pl)
    (hallzerop_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.malloc_allzeropAtom pl)
    (hmemsetU : AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx VerifiedLibraries.MuslRust.memsetUninitSpec)
    (hmemset : ∀ oldBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hcomp : ∀ stPtr blkPtr dq st bs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extSha256CompressSym) ctx
        (sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208))
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (pqr0 : BitVec 256)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := greaterPoolEnv hfull i Q sp0 γ hrt hm
    let mS := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
    let stBs := (pqxdhSpqrSession realPEParams).init .a2b pqr0
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec realCrypto.F realPqxdhPrims.K mS.Heap mS.Block stPtr msgPtr sretPtr dqSt dqMsg
        stBs synPqMsg emp emp SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
        SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS greaterStackNeed) := by
  intro onExit env mS stBs
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hspqr (by extract_loaded_ctx)
  rw [hfull.spqrFull.topApi.sym_recv]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
    (greaterCallees pl mS) _ 2 0 greaterMcs
    hcode_recv spqrTopRecv_decompiled spqrTopRecv_all64
    rfl rfl rfl rfl {}
    (greaterCallees_ok hfull i Q sp0 γ hrt hspqr hro hwire hcalloc_c hallzerop_c
      hmemsetU hmemset hmemmove hcomp hm gid0 ma0 m0 paFloor saFloor) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
  intro ab args hab
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩
  · dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, Option.elim]
    ir_pure_left h; exact h.elim
  · cases v0 <;> (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
      VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 <;> cases v1 <;> (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
      VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 with
    | i64 sret =>
      cases v1 with
      | i64 stVec =>
        cases v2 with
        | i64 msgVec =>
          dsimp only [abiCallSpecSret, abiCallPreSret]
          rw [VDec.Lift.packArgsSret_2]
          dsimp only [Option.elim, spqrRecvSpec]
          ir_pure_left ⟨hx0, hx1, hx8, _hst_nz, hst_al, hst_bnd, _hmsg_nz, _hmsg_al, _hmsg_bnd,
            _hsret_nz, _hsret_al, hsret_bnd, hst_lt61, hmsg_lt61, _hnoP, _hpa, _hsa⟩
          subst stVec; subst msgVec; subst sret
          let ak := keyToBytes32 pqr0
          let vn := vnOf .a2b ak
          let pb := (greaterInitState pqr0).into_pb
          let pre : PqRatchetStatePB V1State := topPb (greaterInitState pqr0) (some vn) none
          let ch0 : Chain := greaterChain0 pqr0
          let hrel := recvRelocFacts_ok realCrypto.F mS.Block
          have hmp_ok : msgPreamble synPqMsg =
              .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
          have hdec_ok : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs = .ok pre :=
            greater_decodeState_initA pqr0 (Nat.lt_trans hst_lt61 (by decide))
          have hdec_phys : spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K stBs = 3500000 :=
            spqrDecodeStatePoolPhys_eq_of_tight realCrypto.F realPqxdhPrims.K htight
          have hdec_slots : spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K stBs = 512 := rfl
          have hrk_phys : chainRecvKeyPoolPhys ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS :=
            greater_chain0_recvKey_phys pqr0
          have hrk_slots : chainRecvKeyPoolSlots ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS :=
            greater_chain0_recvKey_slots pqr0
          have htot_p := greater_total_phys_le
          have htot_s := greater_total_slots_le
          let frameSt : SepProp :=
            ctx ∗ SpqrByteVecOwn mS.Block stPtr dqSt stBs ∗ emp
          let frameAll : SepProp :=
            ctx ∗ SpqrByteVecOwn mS.Block stPtr dqSt stBs ∗
            SpqrByteVecOwn mS.Block msgPtr dqMsg synPqMsg ∗ emp
          -- `B0..B16`: parse `msgPreamble synPqMsg = .ok { 2, 1, 0, [] }`.
          refine IRReaches.conseq (by dsimp only [frameSt, spqrTopRecvIR, allocasUninit]; sep_frame)
            (preamble_b0_gen (greaterCallees pl mS) ab _ _ mS.Block stPtr msgPtr sretPtr dqMsg
              synPqMsg hmsg_lt61
              (frameSt ∗ ptsToUninit sretPtr 0x30 ∗
                mS.Heap SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS)
              (fun hmp_err => by rw [hmp_ok] at hmp_err; cases hmp_err)
              (fun mp remPtr msgRest hmp _ _ hrepack_msg => ?_))
          rw [hmp_ok] at hmp; injection hmp with hmp'; subst hmp'
          have hrepack_all :
              (ptsTo remPtr dqMsg [] ∗ (frameSt ∗ msgRest)) ⊢ frameAll := by
            dsimp only [frameSt, frameAll]
            refine Entails.trans (by sep_perm : _ ⊢ (ptsTo remPtr dqMsg [] ∗ msgRest) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hrepack_msg) ?_
            sep_perm
          -- `B17`: call `decode_state`.
          have hunpack_st : frameSt ⊢ SpqrByteVecOwn mS.Block stPtr dqSt stBs ∗ (ctx ∗ emp) := by
            dsimp only [frameSt]; sep_frame
          have hrepack_st : (SpqrByteVecOwn mS.Block stPtr dqSt stBs ∗ (ctx ∗ emp)) ⊢ frameSt := by
            dsimp only [frameSt]; sep_frame
          ir_sep_apply hunpack_st
          apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17) rfl
          dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17, List.reverse]
          ir_sep_apply (uninit_split (ab 0) 0x790 0xb90 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x790 0x160 0xa30 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x8f0 0x260 0x7d0 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x10 0x7c0 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0xb60 0x8 0x7b8 (by decide))
          ir_steps
          ir_call (spqrDecodeStateSpec mS.Heap mS.Block stPtr (ab 0 + 0x790#64) dqSt stBs
            SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
            (spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K stBs)
            (spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K stBs)
            spqrDecodeStatePoolSN)
          swap
          · exact ⟨rfl, rfl, hst_bnd, hst_al, ab0_off_bnd hab 0x790 0x160 (by decide),
              ab0_off_al8 hab 0x790 (by decide) (by decide),
              Nat.lt_trans hst_lt61 (by decide),
              by rw [hdec_phys]; omega, by rw [hdec_slots]; omega⟩
          ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          ir_sep_apply hrepack_st
          rw [spqrDecodeState_eq_map realCrypto.F realPqxdhPrims.K stBs, hdec_ok]
          dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
          ir_sep_apply (pqRatchetState_split_3 mS.Block (ab 0 + 0x790#64) (pbToPqRatchetState pre))
          simp only [pbToPqRatchetState, pre, topPb, Option.map, BitVec.add_assoc]
          ir_open_inv (optVnPB_unpack_b17 mS.Block (ab 0 + 0x790#64) (some vn)
            (ab0_off_bnd hab 0x790 48 (by decide)))
            as [vnW0, vnW16, vnW8, vnTail16, H_vn, hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack]
          ir_open_inv (hrel.reloc_opt_chain_pb none (ab 0 + 0x7c0#64)
            (ab0_off_bnd hab 0x7c0 0x50 (by decide))) as [chBs, H_ch, hchLen, hchRepack]
          ir_open_inv (hrel.reloc_opt_inner_pb (some (PqRatchetState.Inner.v1 pb))
            (ab 0 + 0x810#64) (ab0_off_bnd hab 0x810 0xe0 (by decide)))
            as [inBs, H_in, hinLen, hinRepack]
          simp only [BitVec.add_assoc]
          ir_steps; ir_branch_bv hbr
          swap
          · exfalso
            have heq2 : vnW0 = nicheMinus2Word := by
              have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr)
              unfold nicheMinus2Word; bv_omega
            exact hvnW0_ne2 heq2
          -- `B19`: `memcpy` 320 B from `0x7b0` to `0x20`, store `vnW0/vnW16/vnW8` at `0x0..0x20`.
          let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
          have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
          have hjoin_src :
              (ptsTo (ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (ab 0 + 0x7c0#64) .full chBs ∗
                ptsTo (ab 0 + 0x810#64) .full inBs) = ptsTo (ab 0 + 0x7b0#64) .full tail320 := by
            have ha1 : (ab 0 + 0x7b0#64) + BitVec.ofNat 64 16 = ab 0 + 0x7c0#64 := by bv_solve
            have ha2 : (ab 0 + 0x7b0#64) + BitVec.ofNat 64 96 = ab 0 + 0x810#64 := by bv_solve
            dsimp only [tail320]
            rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
              ptsTo_append (by simp [hvnTail16, hchLen]),
              List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
          have hsplit_dst : ptsTo (ab 0 + 0x20#64) .full tail320 =
              (ptsTo (ab 0 + 0x20#64) .full vnTail16 ∗ ptsTo (ab 0 + 0x30#64) .full chBs ∗
                ptsTo (ab 0 + 0x80#64) .full inBs) := by
            have ha1 : (ab 0 + 0x20#64) + BitVec.ofNat 64 16 = ab 0 + 0x30#64 := by bv_solve
            have ha2 : (ab 0 + 0x20#64) + BitVec.ofNat 64 96 = ab 0 + 0x80#64 := by bv_solve
            dsimp only [tail320]
            rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
              ptsTo_append (by simp [hvnTail16, hchLen]),
              List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
          ir_sep_apply (show (ptsTo (ab 0 + 0x7b0#64) .full vnTail16 ∗
              ptsTo (ab 0 + 0x7c0#64) .full chBs ∗ ptsTo (ab 0 + 0x810#64) .full inBs) ⊢
              ptsTo (ab 0 + 0x7b0#64) .full tail320 by rw [hjoin_src]; exact Entails.rfl)
          apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19) rfl
          dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19, List.reverse]
          ir_sep_apply (uninit_split (ab 0) 0x20 0x770 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x20 0x140 0x630 (by decide))
          ir_steps
          ir_call (memcpyUninitSpec .full tail320)
          swap
          · exact ⟨by rw [htail320]; rfl, ab0_off_bnd hab 0x20 320 (by decide),
              ab0_off_bnd hab 0x7b0 320 (by decide)⟩
          ir_pure_left _
          ir_sep_rw [hsplit_dst]
          ir_sep_apply (hchRepack (ab 0 + 0x30#64) (ab0_off_bnd hab 0x30 0x50 (by decide)))
          ir_sep_apply (hinRepack (ab 0 + 0x80#64) (ab0_off_bnd hab 0x80 0xe0 (by decide)))
          ir_open_inv (optPqInner_unpack_word0 mS.Block (ab 0 + 0x80#64) (some (.v1 pb))
            (ab0_off_bnd hab 0x80 0xe0 (by decide)))
            as [innerW0, inTail216, H_in2, _, hinnerW, hinRepack2]
          ir_sep_apply (uninit_split (ab 0) 0x8 0x18 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x8 0x10 0x8 (by decide))
          ir_steps
          have hstVer_eq :
              (if ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = true then 0#32 else 0#32 + 1#32) = 1#32 := by
            have h1 : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = (innerW0 + 3#64 == 0#64) := by
              simp [ConditionHolds, AtomSep.addPState_z]
            have hne3 : (innerW0 + 3#64 == 0#64) = false := by
              cases h0 : (innerW0 + 3#64 == 0#64) with
              | false => rfl
              | true => exact nomatch (hinnerW.mp ((add3_beq_zero_iff innerW0).mp h0))
            rw [h1, hne3]; rfl
          ir_branch_bv hbr_vn
          · exfalso; exact nomatch (hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn))
          -- `B20`: `vn = some (vnOf .a2b ak)`, check `2 < 1` (false).
          simp only [word128OfBytesLE_leBytes128]
          ir_sep_apply (hvnRepack (ab 0) (by have := ab0_bnd hab; omega))
          ir_sep_apply (hinRepack2 (ab 0 + 0x80#64) (ab0_off_bnd hab 0x80 0xe0 (by decide)))
          ir_sep_apply (forget_u64 (ab 0 + 0x790#64) vnW0)
          ir_sep_apply (forget_q128 (ab 0 + 0x798#64) vnW16)
          ir_sep_apply (forget_u64 (ab 0 + 0x7a8#64) vnW8)
          ir_sep_apply (forget_ptsTo htail320 (p := ab 0 + 0x7b0#64))
          ir_sep_apply (forget_q128 (ab 0 + 0xb50#64) vnW16)
          ir_sep_apply (forget_u64 (ab 0 + 0xb60#64) vnW8)
          ir_sep_apply (uninit_merge_off (ab 0) 0x798 0x10 0x8 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x8 0x18 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x20 0x140 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x160 0x260 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x10 0x8 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x18 0x7b8 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x3c0 0x7d0 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x160 0x630 0xb90 (by decide))
          ir_sep_apply (mS.Heap_mono hpa1 hsa1)
          rw [hstVer_eq]
          ir_sep_apply (optVnSome_unpack_fields mS.Block (ab 0) vnW0 vn)
          ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
          ir_sep_rw [ptsToU32_split_b0 (ab 0 + 40#64) vn.minVersion]
          ir_enter; ir_steps; ir_branch_bv hbr_min
          · exfalso; simp [vn, vnOf, CryptoVerification.LibsignalSpqrV1.Version.toI32] at hbr_min
          -- `B21`: `inner = some (.v1 pb)` (non-null).
          ir_sep_rw [← ptsToU32_split_b0 (ab 0 + 40#64) vn.minVersion]
          ir_sep_apply (optVnSome_repack_fields mS.Block (ab 0) vnW0 vn cap buf pad hvn_p)
          ir_enter; ir_branch_bv hbr_in
          · exfalso; exact nomatch (hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in))
          -- `B22 → B23 → B24`: `2 > 1` -> `Ordering::Greater`.
          dsimp only [OptPqRatchetInnerPBOwn]
          ir_enter; ir_branch_bv hbr22
          · exfalso; exact absurd hbr22 (by decide)
          ir_enter; ir_branch_bv hbr23
          · exfalso; exact absurd hbr23 (by decide)
          ir_sep_apply hrepack_all
          -- `B24`: `pre.chain = none`, `vn.direction = 0#32`, `vn.chainParams = some {0, 0}`.
          ir_open_inv (optChainPB_unpack_word0 mS.Block (ab 0 + 0x30#64) none)
            as [chW0, H_och, hchW0, hrepack_och]
          ir_enter; ir_steps; ir_branch_bv hbr_ch
          swap
          · exfalso; exact absurd ((add1_beq_zero_iff chW0).mpr (hchW0.mpr rfl)) (by rw [hbr_ch]; decide)
          ir_sep_apply hrepack_och
          have hforget_none : OptChainPBOwn mS.Block (ab 0 + 0x30#64) .full none ⊢
              |==> ptsToUninit (ab 0 + 0x30#64) 0x50 := by
            unfold OptChainPBOwn; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
            have h2 : ptsTo (ab 0 + 0x30#64 + 8#64) .full t ⊢ |==> ptsToUninit (ab 0 + 0x38#64) 72 := by
              rw [BitVec.add_assoc]; exact forget_ptsTo ht
            exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
              (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (ab 0) 0x30 8 72 (by decide))))
          ir_sep_apply hforget_none
          ir_sep_apply (optVnSome_unpack_fields mS.Block (ab 0) vnW0 vn)
          ir_exists cap2; ir_exists buf2; ir_exists pad2; ir_pure_left hvn_p2
          ir_enter; ir_steps; ir_branch_bv hbr_dir
          · exfalso; simp [vn, vnOf, Direction.toI32] at hbr_dir
          let cp : ChainParamsPB := { maxJump := 0#32, maxOooKeys := 0#32 }
          have hvn_cp : vn.chainParams = some cp := rfl
          rw [hvn_cp]; dsimp only [OptChainParamsPBOwn]; ir_pure_left hcp_b
          ir_enter; ir_steps; ir_branch_bv hbr_cp
          swap
          · exfalso; exact absurd hbr_cp (by decide)
          -- `B102`: call `Chain::new`.
          apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102) rfl
          dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102, List.reverse]
          have hcp_join : (ptsToU32 (ab 0 + 24#64 + 4#64) .full 0#32 ∗
              ptsToU32 (ab 0 + 24#64 + 8#64) .full 0#32) =
              ptsToU64 (ab 0 + 0x1c#64) .full 0#64 := by
            have ha1 : ab 0 + 24#64 + 4#64 = ab 0 + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
            have ha2 : (ab 0 + 0x1c#64) + BitVec.ofNat 64 4 = ab 0 + 24#64 + 8#64 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
            rw [ha1]; unfold ptsToU32 ptsToU64
            rw [← ha2, ← AtomSep.Pure.leBytes32_length 0#32,
              ← ptsTo_append (by simp [AtomSep.Pure.leBytes32_length])]; rfl
          ir_sep_rw [hcp_join]
          ir_sep_apply (uninit_split_off (ab 0) 0x160 0x9f0 0x7d0 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x58 0x778 (by decide))
          let H_ak : SepProp := if cap2 = 0 then emp else ptsTo buf2 .full vn.authKey ∗
            ptsToUninit (buf2 + BitVec.ofNat 64 vn.authKey.length) (cap2 - vn.authKey.length) ∗
            mS.Block buf2 cap2
          have hbuf_split : H_ak ⊢
              ptsTo buf2 (.own Qp.half) vn.authKey ∗ (ptsTo buf2 (.own Qp.half) vn.authKey -∗ H_ak) := by
            dsimp only [H_ak]; by_cases hc0 : cap2 = 0
            · subst hc0
              have hnil : vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
              exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
                (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
            · simp only [hc0, ↓reduceIte]
              have hsp : ptsTo buf2 .full vn.authKey =
                  (ptsTo buf2 (.own Qp.half) vn.authKey ∗ ptsTo buf2 (.own Qp.half) vn.authKey) := by
                rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
                  AtomSep.ptsTo_split_own]
              rw [hsp]
              refine Entails.trans (by sep_perm : _ ⊢ ptsTo buf2 (.own Qp.half) vn.authKey ∗ _)
                (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
          ir_sep_apply hbuf_split
          ir_steps
          have hak_len32 : vn.authKey.length = 32 := by simp [vn, vnOf, ak, keyToBytes32]
          let pa_d := SPQR_SHARED_MARGINAL_PHYS - spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K stBs
          let sa_d := SPQR_SHARED_MARGINAL_SLOTS - spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K stBs
          ir_call (chainNewSpec realCrypto.F mS.Heap mS.Block (ab 0 + 0xb50#64) buf2 (.own Qp.half)
            vn.authKey .a2b cp pa_d sa_d chainNewPhysCost chainNewSlotsCost (368 + (1232 + 208) + 4880 + 4960))
          swap
          · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
              ab0_off_nz hab 0xb50 (by decide), ab0_off_al8 hab 0xb50 (by decide) (by decide),
              ab0_off_bnd hab 0xb50 0x58 (by decide),
              hvn_p2.2.2.2.2.2.1, by rw [hak_len32]; decide, by omega,
              by dsimp only [pa_d]; rw [hdec_phys]; omega,
              by dsimp only [sa_d]; rw [hdec_slots]; omega⟩
          ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
          ir_sep_apply (sepImp_mp_symm (ptsTo buf2 (.own Qp.half) vn.authKey) H_ak)
          dsimp only [H_ak]
          ir_sep_rw [← hcp_join]
          ir_sep_apply (show (ptsToU32 (ab 0 + 24#64) .full 1#32 ∗
              ptsToU32 (ab 0 + 24#64 + 4#64) .full 0#32 ∗
              ptsToU32 (ab 0 + 24#64 + 8#64) .full 0#32) ⊢
              OptChainParamsPBOwn (ab 0 + 24#64) .full vn.chainParams by
            rw [hvn_cp]; dsimp only [OptChainParamsPBOwn, cp]
            exact pure_sepConj_intro_left hcp_b Entails.rfl)
          ir_sep_apply (optVnSome_repack_fields mS.Block (ab 0) vnW0 vn cap2 buf2 pad2 hvn_p2)
          rw [show Chain.new (spqrHkdfWith realCrypto.F) vn.authKey .a2b cp = .ok ch0 from
            greater_chainNew_eq pqr0]
          dsimp only [ChainResultOwn]
          ir_open_inv (chainOwn_unpack_word0 mS.Block (ab 0 + 0xb50#64) ch0)
            as [cW0, cTail, H_ch0, _, hcW0_ne, hcTail, hcRepack]
          ir_steps; ir_branch_bv hbr_cn
          swap
          · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by simpa using hbr_cn))
          ir_sep_apply (forget_u64 (ab 0 + 0xb50#64) cW0)
          ir_sep_apply (uninit_merge_off (ab 0) 0x160 0x9f0 0x8 (by decide))
          simp only [BitVec.add_assoc]
          ir_sep_apply (mS.Heap_mono hpa2 hsa2)
          -- `B27`: copy `ChainOwn` to `0x2c0`, call `Chain::recv_key` (`0#64`, `0#32`).
          apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27) rfl
          dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27, List.reverse]
          ir_sep_rw [ptsTo_80_split5_off (ab 0) 0xb58 cTail hcTail]
          ir_sep_apply (uninit_split_off (ab 0) 0x160 0x160 0x898 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x2c0 0x8 0x890 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x2c8 0x10 0x880 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x2d8 0x8 0x878 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x2e0 0x10 0x868 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x2f0 0x10 0x858 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x300 0x10 0x848 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x310 0x8 0x840 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x318 0x478 0x3c8 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x790 0x20 0x3a8 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0xba8 0x748 0x30 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x12f0 0x10 0x20 (by decide))
          have h12f0 : ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = ab 0 + 0x12f0#64 := by bv_solve
          ir_steps
          simp only [word128OfBytesLE_leBytes128, h12f0]
          ir_sep_apply (ptsTo_80_rejoin5_off (ab 0) 0x2c8 cTail hcTail)
          ir_sep_apply (ptsTo_80_forget5_off (ab 0) 0xb58 cTail hcTail)
          ir_sep_apply (forget_q128 (ab 0 + 0x12f0#64) (word128OfBytesLE (cTail.take 16) 0))
          ir_sep_apply (uninit_merge_off (ab 0) 0x12f0 0x10 0x20 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0xba8 0x748 0x30 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0xb58 0x50 0x778 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0x7b0 0x3a0 0x8 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0xb50 0x8 0x7c8 (by decide))
          have ha2c8 : (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 := by bv_solve
          ir_sep_apply (show (ptsToU64 (ab 0 + 0x2c0#64) .full cW0 ∗
              ptsTo (ab 0 + 0x2c8#64) .full cTail ∗ H_ch0) ⊢
              ChainOwn mS.Block (ab 0 + 0x2c0#64) .full ch0 by
            rw [← ha2c8]; exact hcRepack (ab 0 + 0x2c0#64) (ab0_off_bnd hab 0x2c0 0x58 (by decide)))
          let pa_n := pa_d - chainNewPhysCost
          let sa_n := sa_d - chainNewSlotsCost
          ir_call (chainRecvKeySpec realCrypto.F mS.Heap mS.Block (ab 0 + 0x790#64) (ab 0 + 0x2c0#64)
            ch0 0#64 0#32 pa_n sa_n (chainRecvKeyPoolPhys ch0 0#64 0#32)
            (chainRecvKeyPoolSlots ch0 0#64 0#32) (chainRecvKeyPoolSN (1232 + 208)))
          swap
          · exact ⟨rfl, rfl, rfl, by decide,
              ab0_off_nz hab 0x790 (by decide), ab0_off_al8 hab 0x790 (by decide) (by decide),
              ab0_off_bnd hab 0x790 0x20 (by decide),
              ab0_off_nz hab 0x2c0 (by decide), ab0_off_al8 hab 0x2c0 (by decide) (by decide),
              ab0_off_bnd hab 0x2c0 0x58 (by decide),
              by rw [greater_chainRecvKey_eq pqr0]; rfl,
              by dsimp only [pa_n, pa_d]; rw [hdec_phys, hrk_phys]; omega,
              by dsimp only [sa_n, sa_d]; rw [hdec_slots, hrk_slots]; omega⟩
          ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
          ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x10 0x7c0 (by decide))
          ir_sep_apply (uninit_split_off (ab 0) 0xb60 0x8 0x7b8 (by decide))
          have hrk_eq : ch0.recvKey (spqrHkdfWith realCrypto.F) (0 : Epoch) 0#32 = .ok (ch0, []) :=
            greater_chainRecvKey_eq pqr0
          rw [hrk_eq]
          dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
            ChainRecvKeyPostOwn, LibsignalBinary.Proofs.Spqr.Defs.ByteVecResultOwn]
          ir_pure_left _
          ir_open_inv (spqrByteVec_split_16_8 mS.Block (ab 0 + 0x790#64 + 8#64) [])
            as [rk16, rk8, H_rk, hrkPack]
          simp only [BitVec.add_assoc]
          ir_steps; ir_branch_bv hbr_rk
          swap
          · exfalso; exact absurd hbr_rk (by decide)
          simp only [word128OfBytesLE_leBytes128]
          ir_sep_apply (forget_u64 (ab 0 + 0x790#64) 0#64)
          ir_sep_apply (forget_q128 (ab 0 + 0x798#64) rk16)
          ir_sep_apply (forget_u64 (ab 0 + 0x7a8#64) rk8)
          ir_sep_apply (uninit_merge_off (ab 0) 0x798 0x10 0x8 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x8 0x18 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x790 0x20 0x3a0 (by decide))
          ir_sep_apply (uninit_merge_off (ab 0) 0x318 0x478 0x3c0 (by decide))
          have ha_b60 : (ab 0 + 0xb50#64) + 16#64 = ab 0 + 0xb60#64 := by bv_solve
          ir_sep_apply (show (ptsTo (ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗
              ptsToU64 (ab 0 + 0xb60#64) .full rk8 ∗ H_rk) ⊢
              SpqrByteVecOwn mS.Block (ab 0 + 0xb50#64) .full [] by
            rw [← ha_b60]; exact hrkPack (ab 0 + 0xb50#64) (ab0_off_bnd hab 0xb50 24 (by decide)))
          ir_sep_apply (mS.Heap_mono hpa3 hsa3)
          let pa_r := pa_n - chainRecvKeyPoolPhys ch0 0#64 0#32
          let sa_r := sa_n - chainRecvKeyPoolSlots ch0 0#64 0#32
          refine IRReaches.conseq ?_
            (spqr_recv_greater_b78_ok mS ab sretPtr vnW0 pqr0 frameAll
              pa_r sa_r hab hsret_bnd htight
              (by dsimp only [pa_r, pa_n, pa_d]; rw [hdec_phys, hrk_phys]; omega)
              (by dsimp only [sa_r, sa_n, sa_d]; rw [hdec_slots, hrk_slots]; omega)
              (fun pa6 sa5 => ?_))
          · dsimp only [pa_r, sa_r]
            sep_cancel
          · dsimp only [abiCallPostSret, spqrRecvSpec, frameAll, spqrTopRecvIR, allocasUninit]
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa6))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa5))
            have hfin : SPQR_SHARED_MARGINAL_PHYS - SPQR_SHARED_MARGINAL_PHYS ≤ pa6 ∧
                SPQR_SHARED_MARGINAL_SLOTS - SPQR_SHARED_MARGINAL_SLOTS ≤ sa5 := ⟨by omega, by omega⟩
            sep_frame
        | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
            VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
      | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
          VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
    | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
  · cases v0 <;> cases v1 <;> cases v2 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)

/-- Zero-ML-KEM pooled `.gib2` `spqr::recv` contract restricted to `synSpqrRecvGreater`,
taking individual subsystem contexts directly (zero `LibsignalCliExtraLoaded` dependency). -/
theorem cli_spqr_recv_greater_of_parts {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hwire : ctx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx pl)
    (hcalloc_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.callocAtom pl)
    (hallzerop_c : ctx ⊢ CodeAtomLoaded VerifiedLibraries.Mallocng.malloc_allzeropAtom pl)
    (hmemsetU : AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx VerifiedLibraries.MuslRust.memsetUninitSpec)
    (hmemset : ∀ oldBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memset") ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hcomp : ∀ stPtr blkPtr dq st bs,
      AbiCallOk (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
        (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extSha256CompressSym) ctx
        (sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208))
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid synSpqrRecvGreater
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env := greaterPoolEnv hfull i Q sp0 γ hrt hm
  let shaInv := cliShaHwStorageInv pl
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = RecvResultOwn := rfl
  rw [hvec, hres]
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
    SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗ (SpqrOnceStorageInv pl ∗ shaInv)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        synSpqrRecvGreater stBs msgBs ∧
        SPQR_RECV_POOL_PHYS ≤ pa ∧ SPQR_RECV_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by
      have hmH : m.Heap pa sa = (MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗ shaInv) := rfl
      have hmB : m.Block = MallocngBlock γ := rfl
      rw [hmH, hmB]
      dsimp only [rest0, cliProtocolOps]
      sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, htight, hmsg2m, hnoP, hgt, hpa, hsa⟩ => ?_
  rcases hgt with ⟨pqr0, rfl, rfl⟩
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_RECV_POOL_PHYS) (saFloor := sa - SPQR_RECV_POOL_SLOTS)
    (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_RECV_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 (pa - SPQR_RECV_POOL_PHYS) (sa - SPQR_RECV_POOL_SLOTS)).Heap
          SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt ((pqxdhSpqrSession realPEParams).init .a2b pqr0) ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg synPqMsg ∗
        (SpqrOnceStorageInv pl ∗ shaInv)))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  have hcall := spqr_recv_greater_sharedOnce_ok hfull i Q sp0 γ hrt hspqr hro hwire
    hcalloc_c hallzerop_c hmemsetU hmemset hmemmove hcomp hm
    gid0 ma0 m0 paFloor saFloor stPtr msgPtr sretPtr dqSt dqMsg pqr0 htight
    rb cap hsp (Nat.le_trans greater_stackNeed_le hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · have hmH : ∀ p s, m.Heap p s = (MallocngHeapPAt .gib2 Gib2IfacePred γ pl p s ∗ shaInv) := fun _ _ => rfl
    have hmB : m.Block = MallocngBlock γ := rfl
    dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block, cliProtocolOps]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    rw [hmH, hmB, sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, Nat.le_refl _, Nat.le_refl _⟩
          Entails.rfl))))
    sep_perm

/-- Zero-ML-KEM pooled `.gib2` `spqr::recv` contract restricted to `synSpqrRecvGreater`
(no `SampleNttExcuseCtx`, no `CliRuntimeFmtCtx`, no `lseFlag`, no `SpqrMaxLogOffCtx`). -/
theorem cli_spqr_recv_greater_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid synSpqrRecvGreater
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) :=
  let hca := nonProtocol_to_calloc_allzerop hstat
  cli_spqr_recv_greater_of_parts hfull i Q sp0 γ (nonProtocol_to_runtime hstat)
    (nonProtocol_to_spqrFull hstat) (nonProtocol_to_spqrExtRo hstat) (nonProtocol_to_wire hstat)
    hca.1 hca.2 (cli_memset_uninit_of_nonProtocol hfull hstat)
    (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full)
    (LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok hfull i Q sp0 γ hstat hm)
    hm stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end BugInjection.Proofs.Computational.SynRatchet.SpqrRecvGreater
