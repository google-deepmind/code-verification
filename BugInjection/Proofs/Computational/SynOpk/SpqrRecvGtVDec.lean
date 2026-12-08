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
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import GeneratedLean.VDec.SpqrTopRecvDecomp
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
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
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall

/-!
# Zero-`SampleNTT` Pooled `spqr::recv` Contract on `spqrRecvGtDom` (`SynOpk.SpqrRecvGtVDec`)

Proves `cli_spqr_recv_gt_of_nonProtocol`: the `.gib2` pooled `spqr::recv` contract matching
`CliExtProtocol.spqr_recv_ok` at `spqrRecvTerminates := spqrRecvGtDom` with **zero**
`SampleNttExcuseCtx` and **zero** edits to `LibsignalBinary/`.

Because every input in `spqrRecvGtDom` (`stateBs = spqrV1Init dir k`, `msgBs = spqrGtMsg`)
takes the single `Ordering::Greater` (`2 > 1`) chain-only path
`B0..B16 → B17 → B19 → B20 → B21 → B22 → B23 → B24 → B102 → B27 → B78 → B51`, only 7 callees
are ever reached (`decode_state`, `memcpy`, `Chain::new`, `Chain::recv_key`, `Chain::into_pb`,
`PqRatchetState::encode_to_vec`, `drop_glue<PqRatchetState>`); all other entries (including
`States::recv` / `mlkem768::decapsulate`) are vacuous (`fun _ => False`) in `gtCallees`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Qp GName Entails Reaches StackBelow
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add bupd_sepConj bupd_mono sepImp_mp_symm
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface
  freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustReallocSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1 (
  Bytes Chain ChainParamsPB Direction Epoch MlKem MsgPreamble PqRatchetState
  PqRatchetStatePB SpqrApiResult V1State Version VersionNegotiationPB
  chainFrom chainFromVersionNegotiation decodeState msgPreamble pbToPqRatchetState
  recv spqrDeps spqrHkdfWith spqrV1 spqrV1Init spqrV1_eq stateVersion toSpqrModel
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk chainFromVN_ok dparams)
open CryptoVerification.SpqrV1Sync.TopSync (
  chainFromVN_fresh decodeState_topBytes topBytes topPb vnOf
)
open CryptoVerification.SpqrV1Sync.SendTotal (st_recvSmallVN_tight)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
  rust_no_alloc_shim_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  ByteVecResultOwn ChainOwn OptChainParamsPBOwn OptChainPBOwn OptVersionNegotiationPBOwn
  SpqrByteVecOwn SpqrOptByteVecOwn ChainPBOwn
  extMemcpySym extMemsetSym spqrChainIntoPbSym spqrDecodeStateSym spqrRecvSym
  vecNoneNicheWord
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainNewAtom chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps hkdf_to_slice_chain_ok slice_concat2_chain_ok
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  pqRatchetEncodeToVecAtom dropGluePqRatchetStatePbAtom
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  pqRatchetEncodeSlotsNeed_le_32
)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (mallocPhysCost_le_maxAllocPhysBound)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement chainNewSpec chainIntoPbCallSpec chainRecvKeySpec
  ChainRecvKeyPostOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnWord_to_pb RecvRelocFacts)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok optPqInner_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live
  uninit_split uninit_merge uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  add3_beq_zero_iff add1_beq_zero_iff forget_u64
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0_gen)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (
  spqrDecodeState_eq_map forget_ptsTo forget_q128
  ptsTo_80_split5_off ptsTo_80_rejoin5_off ptsTo_80_forget5_off
  pqRatchetState_split_3 pqRatchetState_pack_3
  optVnSome_repack_fields optVnPB_unpack_b17 optChainPB_unpack_word0
  optVnSome_unpack_fields ptsToU32_split_b0
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (chain_recv_key_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeySmallB chainRecvKeyPoolPhys chainRecvKeyPoolSlots chainRecvKeyPoolSN
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4 (
  spqrDecodeStatePoolSN spqrDecodeStatePoolPhys spqrDecodeStatePoolSlots
  spqrDecodeStatePoolPhys_le spqrDecodeStatePoolSlots_le spqr_decode_state_shared_sym_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  compress_mSharedSha_ok hkdf_to_slice_sha_chain_ok
  mSharedOnce mSharedOnce_block mSharedOnce_heap mSharedOnce_mallocStackNeed
  mSharedSha mSharedSha_freeStackNeed mSharedSha_heap mSharedSha_mallocStackNeed
  mSharedSha_reallocStackNeed rust_alloc_zeroed_callout_mShared_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (chain_into_pb_top_ok chain_new_top_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  alloc_once_ok chain_loaded_of_full dealloc_once_ok encode_to_vec_once_ok
  memcpy_ctx_ok realloc_once_ok shim_once_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  nonProtocol_to_calloc_allzerop nonProtocol_to_runtime
  nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
  cli_memmove_of_nonProtocol cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
  spqrTopRecv_decompiled spqrTopRecv_all64 spqrTopRecv_noVen_at
)
open VDec.IR (CalleeEnv IRReaches AllocaId AllocaBaseOk Val allocasUninit)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret abiCallPreSret abiCallPostSret packArgsSret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (
  spqrGtMsg msgPreamble_spqrGtMsg spqrRecv_gt_init spqrV1Session_recv_gt_init
)
open BugInjection.Proofs.Computational.SynOpk.Ops (spqrRecvGtDom)

/-! ## 1. Pure Byte-Splitting & `spqrV1Init` Unpacking Helpers -/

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
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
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

/-- Pure unpacking of `spqrV1Init` for the `Ordering::Greater` (`spqrGtMsg`) path, including
tight physical/slot cost bounds for all 5 allocating callees. -/
private theorem spqrV1Init_gt_facts (dir : SpqrDirection) (k : BitVec 256) :
    let F := realCrypto.F
    let K := realPqxdhPrims.K
    let stBs := spqrV1Init F K dir k
    let d := Direction.ofSpqrDirection dir
    let vn := vnOf d (keyToBytes32 k)
    ∃ (pb : V1State) (ch0 : Chain),
      let pre : PqRatchetStatePB V1State :=
        { versionNegotiation := some vn, chain := none, inner := some pb }
      let stOut : PqRatchetState :=
        { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) }
      decodeState (spqrDeps F K) stBs = .ok pre ∧
      Chain.new (spqrHkdfWith F) vn.authKey d dparams = .ok ch0 ∧
      ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) ∧
      recv (spqrDeps F K) (spqrHkdfWith F) stBs spqrGtMsg =
        .ok { key := some [], state := encodeState stOut } ∧
      ch0.links.length = 1 ∧
      spqrDecodeStatePoolPhys F K stBs ≤ 4000000 ∧
      spqrDecodeStatePoolSlots F K stBs ≤ 600 ∧
      chainRecvKeyPoolPhys ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS ∧
      chainRecvKeyPoolSlots ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS ∧
      pqRatchetEncodePhysNeed stOut ≤ 1081344 ∧
      pqRatchetEncodeSlotsNeed stOut ≤ 32 ∧
      (encodeState stOut).length ≤ 286196 := by
  intro F K stBs d vn
  have htight : TopStateTight F K stBs := topStateTight_init F K dir k
  have hlen : stBs.length ≤ 286196 := topStateTight_length_le F K htight
  have hdecP : spqrDecodeStatePoolPhys F K stBs ≤ 4000000 :=
    spqrDecodeStatePoolPhys_le F K stBs htight
  have hdecS : spqrDecodeStatePoolSlots F K stBs ≤ 600 :=
    spqrDecodeStatePoolSlots_le F K stBs htight
  obtain ⟨w, hw⟩ := htight
  have hbytes : stBs = topBytes F K w.st w.vn? w.ch? := hw.htop.hbytes
  -- Unpack `spqrV1Init` directly to get `w.vn? = some vn`, `w.ch? = none`, `pb = w.st.into_pb`.
  have hdec0 := decodeState_topBytes F K w.st w.vn? w.ch? (by rw [← hbytes]; omega)
  rw [← hbytes] at hdec0
  obtain ⟨ch0, hvn_ok, hok0⟩ := chainFromVN_ok F (keyToBytes32 k) d Version.v1.toI32
    (fun _ => []) (fun _ => 0) (fun _ => ∅) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hcur0, hsend0⟩ := chainFromVN_fresh F d (keyToBytes32 k) ch0 hvn_ok
  have hsmall0 := st_recvSmallVN_tight F hvn_ok
  have hlinks0 : ch0.links.length = 1 := by
    have hl := hok0.hlen
    rw [hcur0, hsend0] at hl
    simpa using hl
  have hcn0 : Chain.new (spqrHkdfWith F) vn.authKey d dparams = .ok ch0 := by
    have hvn' := hvn_ok
    unfold chainFromVersionNegotiation at hvn'
    cases dir <;> simpa [vn, vnOf, d, Direction.ofSpqrDirection, Direction.toI32,
      Direction.fromI32?, Bind.bind, Except.bind] using hvn'
  have hrk0 : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) := rfl
  have hsmallB : chainRecvKeySmallB ch0 = true := by
    unfold chainRecvKeySmallB
    rw [decide_eq_true_iff, hok0.hparams]
    exact ⟨by decide, by decide, hsmall0⟩
  have hrkP : chainRecvKeyPoolPhys ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS := by
    simp [chainRecvKeyPoolPhys, hsmallB]
  have hrkS : chainRecvKeyPoolSlots ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS := by
    simp [chainRecvKeyPoolSlots, hsmallB]
  -- Extract the exact `vn` and `none` chain from `spqrV1Init` directly.
  have hinit_top : ∃ st : CryptoVerification.SpqrV1Sync.InSync.St F,
      stBs = topBytes F K st (some vn) none := by
    cases dir with
    | a2b =>
      exact ⟨.keysUnsampled
        { uc := { epoch := 1#64,
                  auth := CryptoVerification.LibsignalSpqrV1.Authenticator.new F
                    (keyToBytes32 k) 1#64 } }, rfl⟩
    | b2a =>
      have hd96 : ∀ n, n = 96 →
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi.decoder_new n =
            .ok (.ok (CryptoVerification.SpqrV1Sync.InSync.freshDec 96)) := by
        rintro n rfl
        simp only [CryptoVerification.LibsignalSpqrV1.spqrPolyApi,
          CryptoVerification.SpqrV1Sync.InSync.decoderNew_eq 96 (by decide), Except.mapError]
      have hb : CryptoVerification.LibsignalSpqrV1.States.init_b
          CryptoVerification.LibsignalSpqrV1.spqrPolyApi
          (CryptoVerification.LibsignalSpqrV1.spqrAuthApi F) (keyToBytes32 k) =
          .ok (.noHeaderReceived
            { uc := { epoch := 1#64,
                      auth := CryptoVerification.LibsignalSpqrV1.Authenticator.new F
                        (keyToBytes32 k) 1#64 },
              receiving_hdr := CryptoVerification.SpqrV1Sync.InSync.freshDec 96 }) := by
        simp only [CryptoVerification.LibsignalSpqrV1.States.init_b,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new]
        rw [hd96]; all_goals rfl
      refine ⟨.noHeaderReceived
        { uc := { epoch := 1#64,
                  auth := CryptoVerification.LibsignalSpqrV1.Authenticator.new F
                    (keyToBytes32 k) 1#64 },
          receiving_hdr := CryptoVerification.SpqrV1Sync.InSync.freshDec 96 }, ?_⟩
      simp only [stBs, spqrV1Init, CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor,
        CryptoVerification.LibsignalSpqrV1.initialState,
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
        CryptoVerification.LibsignalSpqrV1.libsignalChainParams_false,
        CryptoVerification.LibsignalSpqrV1.initInner, spqrDeps, hb,
        SpqrApiResult.ofPanic, topBytes, topPb, vn, vnOf, d, dparams]
      rfl
  obtain ⟨st, hst_eq⟩ := hinit_top
  have hdec_st : decodeState (spqrDeps F K) stBs =
      .ok { versionNegotiation := some vn, chain := none, inner := some st.into_pb } := by
    have h := decodeState_topBytes F K st (some vn) none (by rw [← hst_eq]; omega)
    rw [← hst_eq] at h
    exact h
  let stOut : PqRatchetState :=
    { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 st.into_pb) }
  have hcf0 : chainFrom (spqrHkdfWith F) none (some vn) = .ok ch0 := hvn_ok
  have hrecv : recv (spqrDeps F K) (spqrHkdfWith F) stBs spqrGtMsg =
      .ok { key := some [], state := encodeState stOut } := by
    unfold recv
    simp only [msgPreamble_spqrGtMsg, hdec_st, SpqrApiResult.ofError, Bind.bind, Except.bind,
      stateVersion, Version.toU8]
    have hmin : vn.minVersion.truncate 8 = 1#8 := by
      change Version.v1.toI32.truncate 8 = 1#8; decide
    simp only [hmin, show ¬ ((2#8 : BitVec 8) < 1#8) by decide,
      show ((2#8 : BitVec 8) > 1#8) by decide, show (1#8 == (0#8 : BitVec 8)) = false from rfl,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcf0, hrk0]
    rfl
  have hspqr_recv : (spqrV1 F K).recv stBs spqrGtMsg = .ok (encodeState stOut, none) := by
    rw [spqrV1_eq]
    simp [toSpqrModel, CryptoVerification.LibsignalSpqrV1.recvPanicsB, hrecv,
      CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?]
  have htight_out : TopStateTight F K (encodeState stOut) :=
    topStateTight_recv F K (topStateTight_init F K dir k) hspqr_recv
  have hout_len : (encodeState stOut).length ≤ 286196 := topStateTight_length_le F K htight_out
  have hencP : pqRatchetEncodePhysNeed stOut ≤ 1081344 := by
    unfold pqRatchetEncodePhysNeed
    split
    · omega
    · exact Nat.le_trans (mallocPhysCost_le_maxAllocPhysBound (by omega : (encodeState stOut).length ≤ 365696))
        (by decide)
  exact ⟨st.into_pb, ch0, hdec_st, hcn0, hrk0, hrecv, hlinks0, hdecP, hdecS, hrkP, hrkS,
    hencP, pqRatchetEncodeSlotsNeed_le_32 stOut, hout_len⟩

/-! ## 2. Zero-`SampleNTT` Pooled Callee Table (`gtCallees`) & Callee Contracts -/

private def gtMcs : Nat :=
  Nat.max spqrDecodeStatePoolSN
    (Nat.max (352 + 4880 + 1680)
      (Nat.max 16
        (Nat.max (96 + 1680)
          (Nat.max (368 + (1232 + 208) + 4880 + 4960)
            (Nat.max (chainRecvKeyPoolSN (1232 + 208))
              (pqRatchetEncodeStackNeed 4880))))))

private def gtStackNeed : Nat := 0x1380 + gtMcs

private theorem gtMcs_pos : 0 < gtMcs := by
  dsimp only [gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN, pqRatchetEncodeStackNeed]
  decide

private theorem gtStackNeed_le_callStack : gtStackNeed ≤ cliProtocolOps.callStack := by
  dsimp only [gtStackNeed, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
    pqRatchetEncodeStackNeed, cliProtocolOps]
  decide

private theorem gtStackNeed_eq :
    gtStackNeed = spqrTopRecvHints.layout.frameSize + gtMcs := rfl

private def gtCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: ___rust_dealloc (unused)
    fun _ => False,
    -- 1: decode_state (sret 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K bs)
          (spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K bs)
          spqrDecodeStatePoolSN),
    -- 2..4: States::from_pb / States::into_pb / Chain::from_pb (unused)
    fun _ => False, fun _ => False, fun _ => False,
    -- 5: Chain::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
          (optAllocPhysCost (112 * ch.links.length))
          (optAllocSlotsCost (112 * ch.links.length))
          (352 + 4880 + 1680)),
    -- 6..7: Chain::add_epoch / format_inner (unused)
    fun _ => False, fun _ => False,
    -- 8: memcpy (3, 1)
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    -- 9..11: drop_glue<Option<Chain>>, drop_glue<Option<Inner>>, drop_glue<Chain> (unused)
    fun _ => False, fun _ => False, fun _ => False,
    -- 12: drop_glue<PqRatchetState> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st)
          pa sa (96 + 1680)),
    -- 13..19: drop_states, drop_slice, log_impl, chain_from, init_inner, States::recv, msg_deser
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

private def cliSpqrPoolEnvGt {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng
  muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2 _ hfull.cliAll
    hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
  randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
  secureByte := 0#8
  hplR := hfull.runtime
  hrt := nonProtocol_to_runtime hstat
  hm := hm

private theorem gtCallees_ok {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := cliSpqrPoolEnvGt hfull i Q sp0 γ hstat hm
    let m := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
    CalleeAbiEnv onExit spqrRecvAtom pl ctx gtMcs
      spqrTopRecvMachCFG.symSigs (gtCallees pl m) spqrTopRecvMachCFG.sretSyms := by
  intro onExit env m
  have hlive := topApi_noVen_live hfull.spqrFull.topApi
  have hspqr : ctx ⊢ SpqrFullLoadedCtx pl := nonProtocol_to_spqrFull hstat
  have hro : ctx ⊢ SpqrExtRoCtx pl := nonProtocol_to_spqrExtRo hstat
  have hchLoaded := chain_loaded_of_full hspqr
  have hdropCtx := spqrLoaded_to_protoDropCodeCtx hspqr
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr hro
  have ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  have hmemset := cli_memset_of_nonProtocol (onExit := onExit) hfull hstat
  have hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat
  have hmemmove := cli_memmove_of_nonProtocol (onExit := onExit) hfull hstat .full
  have hcomp := LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok
    hfull i Q sp0 γ hstat hm
  have hde := dealloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have hal := alloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have hre := realloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have hsh := shim_once_ok env
  have haz_shared := rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt
    hcalloc_c hallzerop_c hmemsetU gid0 ma0 m0 paFloor saFloor
  have haz_once : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) := fun pa sa =>
    abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl) (haz_shared pa sa)
      (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
  have hkdfOnce : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx m 4880 4928 1680 208 :=
    { shim_ok := hsh, alloc_ok := hal, alloc_zeroed_ok := haz_once, dealloc_ok := hde
      memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
      compress_ok := fun pa sa stP blkP dq st bs =>
        abiCallOk_frame_conseq
          ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗ SpqrOnceStorageInv pl)
          (hcomp stP blkP dq st bs) (Nat.le_refl _)
          (fun _ => by
            dsimp only [LibsignalBinary.Proofs.Spqr.KdfPure.sha256CompressSpec, m, mSharedOnce_heap]
            sep_perm)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Spqr.KdfPure.sha256CompressSpec, m, mSharedOnce_heap]
            sep_perm) }
  have hchainOnce : ChainExtDeps onExit pl ctx realCrypto.F m 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by omega) hfull.spqrFull.kdfAuth hkdfCtx hkdfOnce
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfOnce
      shim_ok := hsh, alloc_ok := hal, realloc_ok := hre, dealloc_ok := hde
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
  -- `Chain::recv_key` on `mSharedOnce` via `chain_recv_key_shared_ok` on `mSharedSha`
  have hrecvKeyOnce : ∀ sretPtr selfPtr ch ep idx pa sa,
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeySpec realCrypto.F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx)
          (chainRecvKeyPoolSN (1232 + 208))) := by
    intro sretPtr selfPtr ch ep idx pa sa
    let mSha := mSharedSha env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
    have hmSha : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
    have halS : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec mSha.Heap mSha.Block a s 4880) := fun a s => by
      have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmSha
      rw [mSharedSha_mallocStackNeed] at h; exact h
    have hdeS : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) := fun p r a s => by
      have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmSha
      rw [mSharedSha_freeStackNeed] at h; exact h
    have hreS : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) := fun p bs r a s => by
      have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hmSha
      rw [mSharedSha_reallocStackNeed] at h; exact h
    have hazS : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928) := fun a s =>
      abiCallOk_frame_conseq (cliShaHwStorageInv pl) (haz_shared a s) (Nat.le_refl _)
        (fun _ => by
          dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap,
            LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.mSharedSha_block]
          sep_perm)
        (fun _ _ => by
          dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap,
            LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.mSharedSha_block]
          sep_perm)
    have hkdfS : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
      { shim_ok := hsh, alloc_ok := halS, alloc_zeroed_ok := hazS, dealloc_ok := hdeS
        memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
        compress_ok := compress_mSharedSha_ok env (cliShaHwStorageInv pl) hcomp
          gid0 ma0 m0 paFloor saFloor }
    have hchS : ChainExtDeps onExit pl ctx realCrypto.F mSha 4976 (1232 + 208) 4880 4960 1680 :=
      { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
        ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
        slice_concat_ok := slice_concat2_chain_ok (by omega) hfull.spqrFull.kdfAuth hkdfCtx hkdfS
        hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfS
        shim_ok := hsh, alloc_ok := halS, realloc_ok := hreS, dealloc_ok := hdeS
        memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
    have hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + 208)
      (cliShaHwStorageInv pl) (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx
      (memcpy_ctx_ok env) hmemset hcomp
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
      (chain_recv_key_shared_ok realCrypto.F env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
        hfull.spqrFull.chain hfull.spqrFull.rawVec
        (Entails.trans hspqr (by extract_loaded_ctx))
        (Entails.trans hspqr (by extract_loaded_ctx))
        (Entails.trans hspqr (by extract_loaded_ctx))
        hfull.spqrFull.kdfAuth.ven_cat_shim hfull.spqrFull.kdfAuth.ven_cat_alloc
        hfull.spqrFull.kdfAuth.ven_cat_mc0 hfull.spqrFull.kdfAuth.ven_cat_mc1
        (memcpy_ctx_ok env) hchS hhkdf_sha sretPtr selfPtr ch ep idx pa sa)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · unfold chainRecvKeySpec
      dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm
    · unfold chainRecvKeySpec
      dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm
  -- `spqr::decode_state` on `mSharedOnce`
  have hdecOnce : ∀ vP srP dq bs pa sa,
      AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
        (spqrDecodeStateSpec m.Heap m.Block vP srP dq bs pa sa
          (spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K bs)
          (spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K bs)
          spqrDecodeStatePoolSN) := by
    intro vP srP dq bs pa sa
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)
      (spqr_decode_state_shared_sym_ok realCrypto.F realPqxdhPrims.K
        { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := hro
          hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
        gid0 ma0 m0 paFloor saFloor vP srP dq bs pa sa)
      (Nat.le_refl _)
      (fun _ => by unfold spqrDecodeStateSpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      (fun _ _ => by
        unfold spqrDecodeStateSpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
  apply calleeAbiEnv_ofList; intro idx sym hget
  match idx with
  | 0 | 2 | 3 | 4 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    cases hget; exact calleeEntryOk_data
  | 1 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [spqrDecodeStateSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          hdecOnce vp sp dq bs pa sa⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := spqrChainIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [chainIntoPbCallSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          chain_into_pb_top_ok m hfull.spqrFull hchLoaded 4880 1680 hsh hal hde sfp sp ch pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [memcpyUninitSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          memcpy_ctx_ok env dq src⟩
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := dropGluePqRatchetStatePbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [dropGlueSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          drop_glue_pq_ratchet_state_pb_ok m ptr st pa sa 1680 hfull.spqrFull.protoDrop
            hdropCtx hde⟩
  | 20 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 20) (calleeId := chainNewAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, akp, dqa, ak, dir, cp, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [chainNewSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          chain_new_top_ok m hfull.spqrFull hchLoaded hchainOnce sp akp dqa ak dir cp pa sa⟩
  | 21 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, sfp, ch, ep, idx, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [chainRecvKeySpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          hrecvKeyOnce sp sfp ch ep idx pa sa⟩
  | 22 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 22) (calleeId := pqRatchetEncodeToVecAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ovp, sfp, dq, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
          dsimp only [pqRatchetEncodeToVecSpec, gtMcs, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
            pqRatchetEncodeStackNeed]; decide,
          encode_to_vec_once_ok env (cliShaHwStorageInv pl) hfull.spqrFull hspqr
            gid0 ma0 m0 paFloor saFloor ovp sfp dq st pa sa⟩
  | _ + 32 => cases hget

/-! ## 3. Straight-Line VDec Proof of `Ordering::Greater` (`B17 → B19 → B20..B24 → B102 → B27 → B78 → B51`) -/

private theorem ab0_off_nz {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off : Nat) (h : off ≤ 4896) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := hab 0 4896 rfl
  dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < (ab 0).toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

private theorem ab0_off_al8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := hab 0 4896 rfl
  dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem ab0_off_bnd {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseOk spqrTopRecvIR.allocas ab) (off sz : Nat) (h : off + sz ≤ 4896) :
    (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := hab 0 4896 rfl
  dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

attribute [local irreducible] CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoVerification.LibsignalSpqrV1.spqrV1Init
  CryptoVerification.LibsignalSpqrV1.Chain.intoPb
  CryptoVerification.LibsignalSpqrV1.Chain.new CryptoVerification.LibsignalSpqrV1.Chain.recvKey
  CryptoVerification.LibsignalSpqrV1.recv

set_option maxHeartbeats 1600000 in
/-- Straight-line VDec proof of `spqrTopRecvIR` from `B78` to `B51` (`Chain::into_pb` →
`PqRatchetState::encode_to_vec` → `drop_glue<PqRatchetState>` → `.ret []`). -/
private theorem gt_b78_to_b51 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk spqrTopRecvIR.allocas ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr vnW0 : BitVec 64) (vn : VersionNegotiationPB) (pb : V1State) (ch0 : Chain)
    (pa3 sa3 : Nat) (frame : SepProp)
    (hrel : RecvRelocFacts realCrypto.F m.Block)
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hlinks0 : ch0.links.length = 1)
    (hpa3_ci : optAllocPhysCost (112 * ch0.links.length) ≤ pa3)
    (hsa3_ci : optAllocSlotsCost (112 * ch0.links.length) ≤ sa3)
    (henc_len : (encodeState
      { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) }).length < 2 ^ 62)
    (hencP_ok : pqRatchetEncodePhysNeed
      { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) } ≤
      pa3 - optAllocPhysCost (112 * ch0.links.length))
    (hencS_ok : pqRatchetEncodeSlotsNeed
      { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) } ≤
      sa3 - optAllocSlotsCost (112 * ch0.links.length))
    (hexit : ∀ pa' sa' : Nat,
      (frame ∗ ptsToUninit (ab 0) 4896 ∗
        RecvResultOwn m.Block sretPtr .full
          (.ok { key := some [],
                 state := encodeState
                   { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) } }) ∗
        m.Heap pa' sa') ⊢ retPost []) :
    IRReaches spqrTopRecvIR (gtCallees pl m) ab retPost 78 [.i64 sretPtr]
      (OptVnWordOwn m.Block (ab 0) vnW0 (some vn) ∗
        ptsToUninit (ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (ab 0 + 0x80#64) .full pb ∗
        ptsToUninit (ab 0 + 0x160#64) 0x160 ∗
        ChainOwn m.Block (ab 0 + 0x2c0#64) .full ch0 ∗
        ptsToUninit (ab 0 + 0x318#64) 0x838 ∗
        SpqrByteVecOwn m.Block (ab 0 + 0xb50#64) .full [] ∗
        ptsToUninit (ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit sretPtr 0x30 ∗ m.Heap pa3 sa3 ∗ frame)
      tailPost := by
  let stOut : PqRatchetState :=
    { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) }
  have hab0_bnd : (ab 0).toNat + 4896 ≤ 2 ^ 64 := by
    have h := (hab 0 4896 rfl).2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78, List.reverse]
  ir_open_inv (spqrByteVec_split_16_8 m.Block (ab 0 + 0xb50#64) [])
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
  ir_call (chainIntoPbCallSpec m.Heap m.Block (ab 0 + 0x2c0#64) (ab 0 + 0x7c0#64) ch0
    pa3 sa3 (optAllocPhysCost (112 * ch0.links.length))
    (optAllocSlotsCost (112 * ch0.links.length)) (352 + 4880 + 1680))
  swap
  · exact ⟨rfl, rfl, ab0_off_bnd hab 0x2c0 0x58 (by decide),
      ab0_off_al8 hab 0x2c0 (by decide) (by decide),
      ab0_off_bnd hab 0x7c0 0x50 (by decide), ab0_off_al8 hab 0x7c0 (by decide) (by decide),
      by rw [hlinks0]; unfold MAX_MALLOC_REQ; omega, hpa3_ci, hsa3_ci⟩
  ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
  ir_sep_apply (optVnWord_to_pb m.Block (ab 0) vnW0 (some vn))
  ir_open_inv (hrel.reloc_vn (some vn) (ab 0) (by omega)) as [vnBs, H_vn2, hvnLen, hvnRepack2]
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
        ptsTo (ab 0 + 0x7a0#64) .full
          (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      ptsTo (ab 0 + 0x790#64) .full vnBs := by
    rw [ptsTo_48_split3_off (ab 0) 0x790 vnBs hvnLen]; exact Entails.rfl
  have hforget_vn :
      (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (ab 0 + 0x10#64) .full
          (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      |==> ptsToUninit (ab 0) 48 := by
    have h0 := ptsTo_48_split3_off (ab 0) 0 vnBs hvnLen
    simp only [BitVec.add_zero] at h0; rw [← h0]; exact forget_ptsTo hvnLen
  have hrejoin_v1 :
      (ptsTo (ab 0 + 0x810#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (ab 0 + 0x820#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0x830#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (ab 0 + 0x840#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (ab 0 + 0x850#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (ab 0 + 0x860#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (ab 0 + 0x870#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (ab 0 + 0x880#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (ab 0 + 0x890#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (ab 0 + 0x8a0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (ab 0 + 0x8b0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (ab 0 + 0x8c0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (ab 0 + 0x8d0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (ab 0 + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      ptsTo (ab 0 + 0x810#64) .full v1Bs := by
    rw [ptsTo_224_split14_off (ab 0) 0x810 v1Bs hv1Len]; exact Entails.rfl
  have hforget_v1 :
      (ptsTo (ab 0 + 0x80#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (ab 0 + 0x90#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 0xa0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (ab 0 + 0xb0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (ab 0 + 0xc0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (ab 0 + 0xd0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (ab 0 + 0xe0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (ab 0 + 0xf0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (ab 0 + 0x100#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (ab 0 + 0x110#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (ab 0 + 0x120#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (ab 0 + 0x130#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (ab 0 + 0x140#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (ab 0 + 0x150#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      |==> ptsToUninit (ab 0 + 0x80#64) 0xe0 := by
    rw [← ptsTo_224_split14_off (ab 0) 0x80 v1Bs hv1Len]; exact forget_ptsTo hv1Len
  ir_sep_apply hrejoin_vn; ir_sep_apply hforget_vn
  ir_sep_apply hrejoin_v1; ir_sep_apply hforget_v1
  ir_sep_apply (hvnRepack2 (ab 0 + 0x790#64) (ab0_off_bnd hab 0x790 48 (by decide)))
  ir_sep_apply (hv1Repack (ab 0 + 0x810#64) (ab0_off_bnd hab 0x810 0xe0 (by decide)))
  have hpack_pq :
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x790#64) .full (some vn) ∗
        ChainPBOwn m.Block (ab 0 + 0x7c0#64) .full ch0.intoPb ∗
        V1StatePBOwn m.Block (ab 0 + 0x810#64) .full pb) ⊢
      PqRatchetStatePBOwn m.Block (ab 0 + 0x790#64) .full stOut := by
    refine Entails.trans ?_
      (pqRatchetState_pack_3 m.Block (ab 0 + 0x790#64) stOut (ab0_off_bnd hab 0x790 0x160 (by decide)))
    simp only [stOut, OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]; exact Entails.rfl
  ir_sep_apply hpack_pq
  ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb68 0x10 0x7a8 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb78 0x8 0x7a0 (by decide))
  ir_call (pqRatchetEncodeToVecSpec m.Heap m.Block (ab 0 + 0xb50#64) (ab 0 + 0x790#64) .full stOut
    pa4 sa4 (pqRatchetEncodePhysNeed stOut) (pqRatchetEncodeSlotsNeed stOut)
    (pqRatchetEncodeStackNeed 4880))
  swap
  · exact ⟨rfl, rfl, ab0_off_bnd hab 0xb50 24 (by decide),
      ab0_off_al8 hab 0xb50 (by decide) (by decide),
      ab0_off_bnd hab 0x790 0x160 (by decide), ab0_off_al8 hab 0x790 (by decide) (by decide),
      henc_len, by dsimp only [stOut]; omega, by dsimp only [stOut]; omega⟩
  ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
  ir_open_inv (spqrByteVec_split_16_8 m.Block (ab 0 + 0xb50#64) (encodeState stOut))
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
  ir_call (dropGlueSpec m.Heap (ab 0 + 0x790#64) 0x160
    (PqRatchetStatePBOwn m.Block (ab 0 + 0x790#64) .full stOut) pa5 sa5 (96 + 1680))
  swap; exact ⟨rfl, ab0_off_bnd hab 0x790 0x160 (by decide)⟩
  ir_exists pa6; ir_pure_left hpa6
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hpack_sret :
      (ptsTo sretPtr .full (leBytes128 st16) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗
        H_st ∗ H_rk') ⊢
      RecvResultOwn m.Block sretPtr .full (.ok { state := encodeState stOut, key := some [] }) := by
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
    have ha_28 : (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hsbnd1 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have hsbnd2 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
      have h18 : (sretPtr + 0x18#64).toNat = sretPtr.toNat + 0x18 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    refine Entails.trans
      (by rw [ha_28, ← sepConj_assoc (ptsTo (sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
        (ptsTo sretPtr .full (leBytes128 st16) ∗ ptsToU64 (sretPtr + 16#64) .full st8 ∗ H_st) ∗
        (ptsTo (sretPtr + 0x18#64) .full (leBytes128 rk16') ∗
          ptsToU64 ((sretPtr + 0x18#64) + 16#64) .full rk8' ∗ H_rk')) ?_
    exact Entails.trans (sepConj_mono (hstPack sretPtr hsbnd1)
      (Entails.trans (hrkPack' (sretPtr + 0x18#64) hsbnd2) Entails.rfl))
      (pack_recvResult_ok_full m.Block sretPtr (encodeState stOut) (some []) hsret_bnd)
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
  -- `B51`: `.ret []`
  ir_enter
  exact Entails.trans (by sep_perm) (hexit pa6 sa5)

set_option maxHeartbeats 1600000 in
/-- Straight-line VDec proof of `spqrTopRecvIR` from `B17` to `B51` on `spqrV1Init dir k` and
`spqrGtMsg`. -/
private theorem gt_b17_to_b51 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk spqrTopRecvIR.allocas ab)
    (retPost tailPost : List Val → SepProp)
    (stateVecPtr msgVecPtr sretPtr remPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (dir : SpqrDirection) (k : BitVec 256) (msgRest : SepProp)
    (hst_al : stateVecPtr.toNat % 8 = 0) (hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hrepack_msg : (ptsTo remPtr dqMsg [] ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block msgVecPtr dqMsg spqrGtMsg)
    (hexit : ∀ pa' sa' : Nat,
      (ctx ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt
          (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
        SpqrByteVecOwn m.Block msgVecPtr dqMsg spqrGtMsg ∗
        ptsToUninit (ab 0) 4896 ∗
        RecvResultOwn m.Block sretPtr .full
          (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
            (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) spqrGtMsg) ∗
        m.Heap pa' sa') ⊢ retPost []) :
    IRReaches spqrTopRecvIR (gtCallees pl m) ab retPost 17
      [.i64 stateVecPtr, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 2#8),
       .i64 1#64, .i64 remPtr, .i64 0#64, .i64 (BitVec.zeroExtend 64 0#32)]
      (ptsToUninit (ab 0) 4896 ∗ ptsTo remPtr dqMsg [] ∗ msgRest ∗
        (ctx ∗ ptsToUninit sretPtr 0x30 ∗
          SpqrByteVecOwn m.Block stateVecPtr dqSt
            (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
          m.Heap SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS))
      tailPost := by
  let F := realCrypto.F
  let K := realPqxdhPrims.K
  let stBs := spqrV1Init F K dir k
  let d := Direction.ofSpqrDirection dir
  let vn := vnOf d (keyToBytes32 k)
  let frame : SepProp :=
    ctx ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt stBs ∗
    SpqrByteVecOwn m.Block msgVecPtr dqMsg spqrGtMsg
  have hrel : RecvRelocFacts F m.Block := recvRelocFacts_ok F m.Block
  obtain ⟨pb, ch0, hdec, hcn, hrk, hrecv, hlinks0, hdecP, hdecS, hrkP, hrkS, hencP, hencS,
    hout_len⟩ := spqrV1Init_gt_facts dir k
  let pre : PqRatchetStatePB V1State :=
    { versionNegotiation := some vn, chain := none, inner := some pb }
  let stOut : PqRatchetState :=
    { versionNegotiation := some vn, chain := some ch0.intoPb, inner := some (.v1 pb) }
  have hst_len : stBs.length ≤ 286196 := topStateTight_length_le F K (topStateTight_init F K dir k)
  have hab0_bnd : (ab 0).toNat + 4896 ≤ 2 ^ 64 := by
    have h := (hab 0 4896 rfl).2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega
  -- Repack `msgVecPtr` up front (unused on `Ordering::Greater`)
  ir_sep_apply hrepack_msg
  -- `B17`: `decode_state`
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17, List.reverse]
  ir_sep_apply (uninit_split (ab 0) 0x790 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x790 0x160 0xa30 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x8f0 0x260 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb60 0x8 0x7b8 (by decide))
  ir_steps
  ir_call (spqrDecodeStateSpec m.Heap m.Block stateVecPtr (ab 0 + 0x790#64) dqSt stBs
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    (spqrDecodeStatePoolPhys F K stBs) (spqrDecodeStatePoolSlots F K stBs) spqrDecodeStatePoolSN)
  swap
  · exact ⟨rfl, rfl, hst_bnd, hst_al, ab0_off_bnd hab 0x790 0x160 (by decide),
      ab0_off_al8 hab 0x790 (by decide) (by decide), by omega,
      by dsimp only [F, K, stBs]; unfold SPQR_SHARED_MARGINAL_PHYS; omega,
      by dsimp only [F, K, stBs]; unfold SPQR_SHARED_MARGINAL_SLOTS; omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  rw [spqrDecodeState_eq_map F K stBs, hdec]
  dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  ir_sep_apply (pqRatchetState_split_3 m.Block (ab 0 + 0x790#64) (pbToPqRatchetState pre))
  simp only [pre, pbToPqRatchetState, Option.map_some, BitVec.add_assoc]
  ir_open_inv (optVnPB_unpack_b17 m.Block (ab 0 + 0x790#64) (some vn)
    (ab0_off_bnd hab 0x790 48 (by decide)))
    as [vnW0, vnW16, vnW8, vnTail16, H_vn, hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack]
  ir_open_inv (hrel.reloc_opt_chain_pb none (ab 0 + 0x7c0#64)
    (ab0_off_bnd hab 0x7c0 0x50 (by decide))) as [chBs, H_ch, hchLen, hchRepack]
  ir_open_inv (hrel.reloc_opt_inner_pb (some (.v1 pb)) (ab 0 + 0x810#64)
    (ab0_off_bnd hab 0x810 0xe0 (by decide))) as [inBs, H_in, hinLen, hinRepack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr17
  swap
  · exfalso
    have heq2 : vnW0 = nicheMinus2Word := by
      have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr17)
      unfold nicheMinus2Word; bv_omega
    exact hvnW0_ne2 heq2
  -- `B19`: `memcpy` 320 B from `0x7b0` to `0x20`
  let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
  have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
  have hjoin_src : (ptsTo (ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (ab 0 + 0x7c0#64) .full chBs ∗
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
  ir_sep_apply (show (ptsTo (ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (ab 0 + 0x7c0#64) .full chBs ∗
      ptsTo (ab 0 + 0x810#64) .full inBs) ⊢ ptsTo (ab 0 + 0x7b0#64) .full tail320 by
    rw [hjoin_src]; exact Entails.rfl)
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
  ir_open_inv (optPqInner_unpack_word0 m.Block (ab 0 + 0x80#64) (some (.v1 pb))
    (ab0_off_bnd hab 0x80 0xe0 (by decide)))
    as [innerW0, inTail216, H_in2, _, hinnerW, hinRepack2]
  ir_sep_apply (uninit_split (ab 0) 0x8 0x18 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0x8 0x10 0x8 (by decide))
  ir_steps
  have hstVer_1 : (if ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = true
      then 0#32 else 0#32 + 1#32) = 1#32 := by
    have hcond : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = false := by
      have h1 : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = (innerW0 + 3#64 == 0#64) := by
        simp [ConditionHolds, AtomSep.addPState_z]
      rw [h1]
      cases hc : (innerW0 + 3#64 == 0#64) with
      | false => rfl
      | true => cases hinnerW.mp ((add3_beq_zero_iff innerW0).mp hc)
    simp [hcond]
  ir_branch_bv hbr_vn
  · exfalso; cases hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn)
  -- `B20`: `vn = some vn`, `vn.minVersion.truncate 8 = 1#8`, `2 < 1` is false
  simp only [word128OfBytesLE_leBytes128]
  ir_sep_apply (hvnRepack (ab 0) (by omega))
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
  rw [hstVer_1]
  ir_sep_apply (optVnSome_unpack_fields m.Block (ab 0) vnW0 vn)
  ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
  ir_sep_rw [ptsToU32_split_b0 (ab 0 + 40#64) vn.minVersion]
  have hmin1 : vn.minVersion.truncate 8 = 1#8 := by
    change Version.v1.toI32.truncate 8 = 1#8; decide
  rw [hmin1]
  ir_enter; ir_steps; ir_branch_bv hbr_min
  · exfalso; exact absurd hbr_min (by decide)
  rw [← hmin1]
  ir_sep_rw [← ptsToU32_split_b0 (ab 0 + 40#64) vn.minVersion]
  ir_sep_apply (optVnSome_repack_fields m.Block (ab 0) vnW0 vn cap buf pad hvn_p)
  -- `B21`: `inner = some pb` (`innerW0 ≠ nicheMinus3Word`)
  ir_enter; ir_branch_bv hbr_in
  · exfalso; cases hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in)
  -- `B22 → B23 → B24`: `2#8 ≠ 1#32`, `2#8 > 1#32`
  ir_enter; ir_branch_bv hbr22
  · exfalso; exact absurd hbr22 (by decide)
  ir_enter; ir_branch_bv hbr23
  · exfalso; exact absurd hbr23 (by decide)
  -- `B24`: `pre.chain = none`
  ir_open_inv (optChainPB_unpack_word0 m.Block (ab 0 + 0x30#64) none)
    as [chW0, H_och, hchW0, hrepack_och]
  have hchW0_eq : chW0 = vecNoneNicheWord := hchW0.mpr rfl
  subst hchW0_eq
  ir_enter; ir_steps; ir_branch_bv hbr24
  swap; · exfalso; exact absurd hbr24 (by decide)
  ir_sep_apply hrepack_och
  have hforget_none : OptChainPBOwn m.Block (ab 0 + 0x30#64) .full none ⊢
      |==> ptsToUninit (ab 0 + 0x30#64) 0x50 := by
    unfold OptChainPBOwn; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h2 : ptsTo (ab 0 + 0x30#64 + 8#64) .full t ⊢ |==> ptsToUninit (ab 0 + 0x38#64) 72 := by
      rw [BitVec.add_assoc]; exact forget_ptsTo ht
    exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
      (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (ab 0) 0x30 8 72 (by decide))))
  ir_sep_apply hforget_none
  ir_sep_apply (optVnSome_unpack_fields m.Block (ab 0) vnW0 vn)
  ir_exists cap2; ir_exists buf2; ir_exists pad2; ir_pure_left hvn_p2
  have hdir_val : vn.direction = d.toI32 := rfl
  have hdir_not_hi : decide ((1#32).toNat < vn.direction.toNat) = false := by
    rw [hdir_val]; cases d <;> decide
  ir_enter; ir_steps; ir_branch_bv hbr_dir
  · exfalso; rw [hdir_not_hi] at hbr_dir; exact absurd hbr_dir (by decide)
  have hcp_eq : vn.chainParams = some dparams := rfl
  rw [hcp_eq]; dsimp only [OptChainParamsPBOwn]; ir_pure_left hcp_b
  ir_enter; ir_steps; ir_branch_bv hbr_cp
  swap; · exfalso; exact absurd hbr_cp (by decide)
  -- `B102`: `Chain::new`
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102, List.reverse]
  let cpW64 : BitVec 64 := dparams.maxOooKeys ++ dparams.maxJump
  have hcp_join : (ptsToU32 (ab 0 + 24#64 + 4#64) .full dparams.maxJump ∗
      ptsToU32 (ab 0 + 24#64 + 8#64) .full dparams.maxOooKeys) =
      ptsToU64 (ab 0 + 0x1c#64) .full cpW64 := by
    have ha1 : ab 0 + 24#64 + 4#64 = ab 0 + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : (ab 0 + 0x1c#64) + BitVec.ofNat 64 4 = ab 0 + 24#64 + 8#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha1]; unfold ptsToU32 ptsToU64
    rw [← ha2, ← AtomSep.Pure.leBytes32_length dparams.maxJump,
      ← ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
      AtomSep.leBytes64_eq_append32,
      show BitVec.extractLsb' 0 32 cpW64 = dparams.maxJump by decide,
      show BitVec.extractLsb' 32 32 cpW64 = dparams.maxOooKeys by decide]
  ir_sep_rw [hcp_join]
  ir_sep_apply (uninit_split_off (ab 0) 0x160 0x9f0 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x58 0x778 (by decide))
  let H_ak : SepProp := if cap2 = 0 then emp else ptsTo buf2 .full vn.authKey ∗
    ptsToUninit (buf2 + BitVec.ofNat 64 vn.authKey.length) (cap2 - vn.authKey.length) ∗
    m.Block buf2 cap2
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
  have hak32 : vn.authKey.length = 32 := by simp [vn, vnOf, keyToBytes32]
  have hcnP : chainNewPhysCost = 819456 := by decide
  have hcnS : chainNewSlotsCost = 192 := by decide
  ir_call (chainNewSpec F m.Heap m.Block (ab 0 + 0xb50#64) buf2 (.own Qp.half) vn.authKey d dparams
    pa1 sa1 chainNewPhysCost chainNewSlotsCost (368 + (1232 + 208) + 4880 + 4960))
  swap
  · exact ⟨rfl, rfl, rfl,
      by rw [hdir_val]; cases d <;> decide,
      by decide, by decide,
      ab0_off_nz hab 0xb50 (by decide), ab0_off_al8 hab 0xb50 (by decide) (by decide),
      ab0_off_bnd hab 0xb50 0x58 (by decide), hvn_p2.2.2.2.2.2.1, by omega,
      by omega,
      by dsimp only [F, K, stBs] at hpa1; unfold SPQR_SHARED_MARGINAL_PHYS at hpa1; omega,
      by dsimp only [F, K, stBs] at hsa1; unfold SPQR_SHARED_MARGINAL_SLOTS at hsa1; omega⟩
  ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
  ir_sep_apply (sepImp_mp_symm (ptsTo buf2 (.own Qp.half) vn.authKey) H_ak)
  dsimp only [H_ak]
  ir_sep_rw [← hcp_join]
  ir_sep_apply (show (ptsToU32 (ab 0 + 24#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 24#64 + 4#64) .full dparams.maxJump ∗
      ptsToU32 (ab 0 + 24#64 + 8#64) .full dparams.maxOooKeys) ⊢
      OptChainParamsPBOwn (ab 0 + 24#64) .full vn.chainParams by
    rw [hcp_eq]; dsimp only [OptChainParamsPBOwn]
    exact pure_sepConj_intro_left hcp_b Entails.rfl)
  ir_sep_apply (optVnSome_repack_fields m.Block (ab 0) vnW0 vn cap2 buf2 pad2 hvn_p2)
  rw [hcn]
  dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ChainResultOwn]
  ir_open_inv (chainOwn_unpack_word0 m.Block (ab 0 + 0xb50#64) ch0)
    as [cW0, cTail, H_ch0, _, hcW0_ne, hcTail, hcRepack]
  ir_steps; ir_branch_bv hbr_cn
  swap; · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by simpa using hbr_cn))
  ir_sep_apply (forget_u64 (ab 0 + 0xb50#64) cW0)
  ir_sep_apply (uninit_merge_off (ab 0) 0x160 0x9f0 0x8 (by decide))
  simp only [BitVec.add_assoc]
  -- `B27`: `Chain::recv_key(ch0, 0, 0)`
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
      ChainOwn m.Block (ab 0 + 0x2c0#64) .full ch0 by
    rw [← ha2c8]; exact hcRepack (ab 0 + 0x2c0#64) (ab0_off_bnd hab 0x2c0 0x58 (by decide)))
  ir_call (chainRecvKeySpec F m.Heap m.Block (ab 0 + 0x790#64) (ab 0 + 0x2c0#64) ch0 0#64 0#32
    pa2 sa2 (chainRecvKeyPoolPhys ch0 0#64 0#32) (chainRecvKeyPoolSlots ch0 0#64 0#32)
    (chainRecvKeyPoolSN (1232 + 208)))
  swap
  · exact ⟨rfl, rfl, rfl, by decide,
      ab0_off_nz hab 0x790 (by decide), ab0_off_al8 hab 0x790 (by decide) (by decide),
      ab0_off_bnd hab 0x790 0x20 (by decide),
      ab0_off_nz hab 0x2c0 (by decide), ab0_off_al8 hab 0x2c0 (by decide) (by decide),
      ab0_off_bnd hab 0x2c0 0x58 (by decide),
      by rw [hrk]; rfl,
      by dsimp only [F, K, stBs] at hpa1; rw [hrkP]; unfold CHAIN_RECV_KEY_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega,
      by dsimp only [F, K, stBs] at hsa1; rw [hrkS]; unfold CHAIN_RECV_KEY_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega⟩
  ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
  ir_sep_apply (uninit_split_off (ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (ab 0) 0xb60 0x8 0x7b8 (by decide))
  have hrk_f : ch0.recvKey (spqrHkdfWith F) 0 0#32 = .ok (ch0, []) := hrk
  rw [hrk_f]
  dsimp only [SpqrApiResult.ofChainResult, ChainRecvKeyPostOwn, ByteVecResultOwn]
  ir_pure_left _
  ir_open_inv (spqrByteVec_split_16_8 m.Block (ab 0 + 0x790#64 + 8#64) [])
    as [rk16, rk8, H_rk, hrkPack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr27
  swap; · exfalso; exact absurd hbr27 (by decide)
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
      SpqrByteVecOwn m.Block (ab 0 + 0xb50#64) .full [] by
    rw [← ha_b60]; exact hrkPack (ab 0 + 0xb50#64) (ab0_off_bnd hab 0xb50 24 (by decide)))
  -- `B78`: `Chain::into_pb` → `encode_to_vec` → `drop_glue<PqRatchetState>` → `B51`
  have hciP : optAllocPhysCost (112 * ch0.links.length) ≤ 1081344 := by rw [hlinks0]; decide
  have hciS : optAllocSlotsCost (112 * ch0.links.length) = 32 := by rw [hlinks0]; decide
  exact IRReaches.conseq (by dsimp only [frame, OptPqRatchetInnerPBOwn]; sep_perm)
    (gt_b78_to_b51 m ab hab retPost tailPost sretPtr vnW0 vn pb ch0 pa3 sa3 frame hrel
      hsret_bnd hlinks0
      (by dsimp only [F, K, stBs] at hpa1; rw [hrkP] at *; unfold CHAIN_RECV_KEY_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
      (by dsimp only [F, K, stBs] at hsa1; rw [hciS, hrkS] at *; unfold CHAIN_RECV_KEY_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
      (by dsimp only [vn, d]; omega)
      (by dsimp only [F, K, stBs] at hpa1; dsimp only [vn, d]; rw [hrkP] at *; unfold CHAIN_RECV_KEY_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
      (by dsimp only [F, K, stBs] at hsa1; dsimp only [vn, d]; rw [hciS, hrkS] at *; unfold CHAIN_RECV_KEY_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
      (fun pa' sa' => by dsimp only [vn, d]; rw [← hrecv]; exact Entails.trans (by dsimp only [frame]; sep_perm) (hexit pa' sa')))

/-! ## 4. Public Pooled `.gib2` Entrypoint (`cli_spqr_recv_gt_of_nonProtocol`) -/

/-- Zero-`SampleNTT` pooled `.gib2` `spqr::recv` contract matching `CliExtProtocol.spqr_recv_ok`
at `spqrRecvTerminates := spqrRecvGtDom` (no `SampleNttExcuseCtx`, no `LibsignalBinary/` edits). -/
theorem cli_spqr_recv_gt_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid spqrRecvGtDom
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa
        cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = RecvResultOwn := rfl
  rw [hvec, hres]
  let env := cliSpqrPoolEnvGt hfull i Q sp0 γ hstat hm
  have hmB : m.Block = MallocngBlock γ := LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SpqrPoolEnv.mGib2_block env
  have hmH : ∀ a s, m.Heap a s = (MallocngHeapPAt .gib2 Gib2IfacePred γ pl a s ∗ cliShaHwStorageInv pl) :=
    fun a s => congrArg (· ∗ cliShaHwStorageInv pl)
      (congrFun (congrFun (LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SpqrPoolEnv.mGib2_heap env) a) s)
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
    SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
    (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)
  have hspec_pre : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
          stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
          msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
          stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
          !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
          spqrRecvGtDom stBs msgBs ∧
          cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
        ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn m.Block stPtr dqSt stBs ∗
        SpqrByteVecOwn m.Block msgPtr dqMsg msgBs ∗ m.Heap pa sa ∗ SpqrOnceStorageInv pl)) ⊢
      ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        spqrRecvGtDom stBs msgBs ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0) := by
    rw [hmB, hmH]; dsimp only [rest0]; sep_perm
  refine Reaches.mono_pre hspec_pre ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, _, _, _, _, ⟨⟨dir, k, hst_eq⟩, hmsg_eq⟩, hpa, hsa⟩ => ?_
  subst hst_eq; subst hmsg_eq
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - cliProtocolOps.spqrRecvPhys) (saFloor := sa - cliProtocolOps.spqrRecvSlots)
    (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by
      dsimp only [cliProtocolOps, SPQR_RECV_POOL_PHYS, DESER_WARMUP_PHYS,
        SPQR_SHARED_MARGINAL_PHYS] at hpa ⊢; omega)
    (by
      dsimp only [cliProtocolOps, SPQR_RECV_POOL_SLOTS, SPQR_SHARED_MARGINAL_SLOTS] at hsa ⊢; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0
          (pa - cliProtocolOps.spqrRecvPhys) (sa - cliProtocolOps.spqrRecvSlots)).Heap
          SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt
          (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg spqrGtMsg ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - cliProtocolOps.spqrRecvPhys
  let saFloor := sa - cliProtocolOps.spqrRecvSlots
  let mOnce := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  let innerSpec : AbiSpec :=
    { stackNeed := gtStackNeed
      pre := fun rb0 =>
        ⌜rb0.x0 = stPtr ∧ rb0.x1 = msgPtr ∧ rb0.x8 = sretPtr⌝ ∗
        ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn mOnce.Block stPtr dqSt (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
        SpqrByteVecOwn mOnce.Block msgPtr dqMsg spqrGtMsg ∗
        mOnce.Heap SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
      post := fun _ _ =>
        ∃ₛ pa0 sa0 : Nat,
          RecvResultOwn mOnce.Block sretPtr .full
            (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
              (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) spqrGtMsg) ∗
          SpqrByteVecOwn mOnce.Block stPtr dqSt (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
          SpqrByteVecOwn mOnce.Block msgPtr dqMsg spqrGtMsg ∗
          mOnce.Heap pa0 sa0 }
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans (nonProtocol_to_spqrFull hstat) (by extract_loaded_ctx)
  have hcall_abi : AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx innerSpec := by
    rw [hfull.spqrFull.topApi.sym_recv]
    refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
      spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
      (gtCallees pl mOnce) innerSpec 2 0 gtMcs
      hcode_recv spqrTopRecv_decompiled spqrTopRecv_all64
      rfl rfl rfl gtStackNeed_eq {}
      (gtCallees_ok hfull i Q sp0 γ hstat hm gid0 ma0 m0 paFloor saFloor) ?_
      (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ gtMcs_pos)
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
            dsimp only [Option.elim, innerSpec]
            ir_pure_left ⟨hx0', hx1', hx8'⟩
            subst stVec; subst msgVec; subst sret
            let tp := abiCallPostSret innerSpec [.i64 sretPtr, .i64 stPtr, .i64 msgPtr] 0
            let rp := fun rv => tp rv ∗ allocasUninit ab spqrTopRecvIR.allocas 0
            exact IRReaches.conseq (by dsimp only [spqrTopRecvIR, allocasUninit]; sep_frame)
              (preamble_b0_gen (gtCallees pl mOnce) ab rp tp mOnce.Block
                stPtr msgPtr sretPtr dqMsg spqrGtMsg (by decide)
                (ctx ∗ ptsToUninit sretPtr 0x30 ∗
                  SpqrByteVecOwn mOnce.Block stPtr dqSt
                    (spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∗
                  mOnce.Heap SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS)
                (fun herr => by rw [msgPreamble_spqrGtMsg] at herr; cases herr)
                (fun mp remPtr msgRest hmp' _ _ hrepack => by
                  rw [msgPreamble_spqrGtMsg] at hmp'; injection hmp' with hEq; subst hEq
                  simp only [List.length_nil] at hrepack ⊢
                  exact gt_b17_to_b51 mOnce ab hab rp tp stPtr msgPtr sretPtr remPtr dqSt dqMsg
                    dir k msgRest hst_al hst24 hsr48 hrepack
                    (fun pa' sa' => by
                      dsimp only [rp, tp, abiCallPostSret, innerSpec, spqrTopRecvIR, allocasUninit]
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
                      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
                      sep_frame)))
          | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
              VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
        | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
            VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
      | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
          VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
    · cases v0 <;> cases v1 <;> cases v2 <;>
        (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret,
          VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  have hcall := hcall_abi rb cap hsp (Nat.le_trans gtStackNeed_le_callStack hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [innerSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]
    rw [hmB]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    rw [hmH]
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    sep_rw [hexit]; sep_perm
  · dsimp only [innerSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8⟩ Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec
