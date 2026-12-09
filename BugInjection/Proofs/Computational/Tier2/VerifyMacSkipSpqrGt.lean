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
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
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
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# Zero-Excuse `spqr::recv` Machine-Code Proof on `forgedPqRatchet` (`VerifyMacSkipSpqrGt`)

Proves `cli_spqr_recv_forged_no_excuse_of_nonProtocol`: a completely `SampleNttExcuseCtx`-free
pooled `.gib2` contract for `spqr::recv` restricted to freshly initialized `.a2b` SPQR states
(`spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey`) and `forgedPqRatchet = [2#8, 1#8, 0#8]`.

On that input, `spqrTopRecvIR` takes the `Ordering::Greater` chain-only fast path
(`B0..B17 → B19 → B20 → B21 → B22 → B23 → B24 → B102 → B27 → B78 → B51`), invoking only
7 ML-KEM-free callees (`decode_state`, `memcpy`, `Chain::new`, `Chain::recv_key`,
`Chain::into_pb`, `encode_to_vec`, `drop_glue<PqRatchetState>`) and never touching `States::recv`
or `SampleNTT`. This powers the unconditional (`0`-excuse) Tier 1a binary refinement refutation
`BinaryRefinementRefuted mutantCliElfBytes`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Qp GName Entails Reaches StackBelow
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pers_dup sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full bupd_sepConj bupd_mono sepImp_mp_symm
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngBlock Gib2IfacePred MallocngHeapPAt
  CALLOC_ALLZEROP_ZERO_MAX freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec rustAllocSym rustAllocZeroedSym
  rustDeallocSym rustNoAllocShimSym rustReallocSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.E2E (pqxdhSpqrSession)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto
  realPEParams realPqxdhPrims)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch ChainParamsPB ChainPB Chain
  VersionNegotiationPB PqRatchetState PqRatchetStatePB V1State MsgPreamble
  SpqrApiResult spqrDeps spqrHkdfWith msgPreamble decodeState initialState
  libsignalSpqrParams libsignalChainParams chainFrom recv pbToPqRatchetState
  spqrV1 spqrV1Init
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
  rust_no_alloc_shim_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn OptChainParamsPBOwn
  ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ChainOwn ChainResultOwn ByteVecResultOwn
  spqrDecodeStateSym spqrChainIntoPbSym spqrRecvSym extMemcpySym extMemsetSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps hkdf_to_slice_chain_ok slice_concat2_chain_ok
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainRecvKeyAtom
)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
  pqRatchetEncodePhysNeed_le_reserveStepPhys pqRatchetEncodeSlotsNeed_le_32
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (reserveStepPhys)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom spqrRecvSpec RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  pqRatchetEncodeToVecAtom dropGluePqRatchetStatePbAtom
  optAllocPhysCost optAllocSlotsCost
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement SpqrTopApiCodeCtx
  ChainRecvKeyPostOwn chainNewSpec chainIntoPbCallSpec chainRecvKeySpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (recv_encode_len_lt opt_req_le_max_of_phys_avail)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnWord_to_pb RecvRelocFacts)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok optPqInner_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live
  uninit_split uninit_merge uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  add1_beq_zero_iff add3_beq_zero_iff forget_u64
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0_gen)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (
  spqrDecodeState_eq_map forget_ptsTo forget_q128
  ptsTo_80_split5_off ptsTo_80_rejoin5_off ptsTo_80_forget5_off
  pqRatchetState_split_3 pqRatchetState_pack_3
  optVnSome_unpack_fields optVnSome_repack_fields optVnPB_unpack_b17
  optChainPB_unpack_word0 ptsToU32_split_b0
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
  spqrDecodeStatePoolPhys_eq_of_tight spqr_decode_state_shared_sym_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  abiCallOk_frame_conseq compress_mSharedSha_ok hkdf_to_slice_sha_chain_ok
  rust_alloc_zeroed_callout_mShared_ok
  mSharedOnce mSharedOnce_block mSharedOnce_heap
  mSharedSha mSharedSha_block mSharedSha_heap
  mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed mSharedSha_freeStackNeed
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (chain_into_pb_top_ok chain_new_top_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  shim_once_ok alloc_once_ok dealloc_once_ok realloc_once_ok memcpy_ctx_ok
  encode_to_vec_once_ok chain_loaded_of_full
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_calloc_allzerop
  nonProtocol_to_runtime nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
  cli_memcpy_uninit_of_nonProtocol cli_memmove_of_nonProtocol
  cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol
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
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (forgedPqRatchet)

/-! ## 1. Termination Predicate & Pure Unpacking on `spqrV1Init` + `forgedPqRatchet` -/

/-- Exact `spqrRecvTerminates` predicate for the zero-excuse Tier 1a witness: freshly initialized
`.a2b` SPQR V1 states paired with `forgedPqRatchet = [2#8, 1#8, 0#8]`. -/
@[expose] public def spqrRecvTermForged (stBs msgBs : List (BitVec 8)) : Prop :=
  (∃ pqrKey : BitVec 256, stBs = (pqxdhSpqrSession realPEParams).init .a2b pqrKey) ∧
  msgBs = forgedPqRatchet

structure ForgedSpqrWitness (F : ShaCompress) (K : MlKem) (pqrKey : BitVec 256) where
  v1pb : V1State
  ch0 : Chain
  vn : VersionNegotiationPB
  pb0 : PqRatchetStatePB (spqrDeps F K).V1StatePB
  stOut : PqRatchetState
  hvn_eq : vn = { authKey := keyToBytes32 pqrKey
                  direction := Direction.a2b.toI32
                  minVersion := Version.v1.toI32
                  chainParams := some (libsignalChainParams false).intoPb }
  hpb0_eq : pb0 = { inner := some v1pb, chain := none, versionNegotiation := some vn }
  hstOut_eq : stOut = { chain := some ch0.intoPb, versionNegotiation := some vn, inner := some (.v1 v1pb) }
  hdec : decodeState (spqrDeps F K) (spqrV1Init F K .a2b pqrKey) = .ok pb0
  hch0 : Chain.new (spqrHkdfWith F) vn.authKey .a2b (libsignalChainParams false).intoPb = .ok ch0
  hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, [])
  hrecv : recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .a2b pqrKey) forgedPqRatchet =
    .ok { state := encodeState stOut, key := some [] }
  hlinks_len : ch0.links.length = 1
  hsmall : chainRecvKeySmallB ch0 = true
  htight_out : TopStateTight F K (encodeState stOut)

theorem mkForgedSpqrWitness (F : ShaCompress) (K : MlKem) (pqrKey : BitVec 256) :
    Nonempty (ForgedSpqrWitness F K pqrKey) := by
  obtain ⟨stInit, hinit_eq, hst0, _⟩ := CryptoVerification.LibsignalSpqrV1.spqrV1Init_eq F K .a2b pqrKey
  have hinit_v1 : ∃ v1pb : V1State,
      (spqrDeps F K).initV1Inner .a2b (keyToBytes32 pqrKey) = .ok v1pb := by
    unfold spqrDeps CryptoVerification.LibsignalSpqrV1.States.init_a
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.new
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.new
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi
    exact ⟨_, rfl⟩
  obtain ⟨v1pb, hv1⟩ := hinit_v1
  let vn : VersionNegotiationPB :=
    { authKey := keyToBytes32 pqrKey
      direction := Direction.a2b.toI32
      minVersion := Version.v1.toI32
      chainParams := some (libsignalChainParams false).intoPb }
  let pb0 : PqRatchetStatePB (spqrDeps F K).V1StatePB :=
    { inner := some v1pb, chain := none, versionNegotiation := some vn }
  have hst_enc : stInit = (spqrDeps F K).encodeState pb0 := by
    unfold initialState libsignalSpqrParams
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      CryptoVerification.LibsignalSpqrV1.initInner
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic at hinit_eq
    dsimp only at hinit_eq
    rw [hv1] at hinit_eq
    exact (Except.ok.inj hinit_eq).symm
  have htight := topStateTight_init F K .a2b pqrKey
  have hlen_lt : stInit.length < 2 ^ 64 := by
    have hlt := topStateTight_length_le F K htight
    rw [hst0] at hlt; omega
  have hdec : decodeState (spqrDeps F K) (spqrV1Init F K .a2b pqrKey) = .ok pb0 := by
    rw [hst0, hst_enc]
    exact CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState
      F K pb0 (hst_enc ▸ hlen_lt)
  have hmp : msgPreamble forgedPqRatchet =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  have hch_new : ∃ ch0 : Chain,
      Chain.new (spqrHkdfWith F) vn.authKey .a2b (libsignalChainParams false).intoPb = .ok ch0 ∧
      ch0.links.length = 1 ∧ chainRecvKeySmallB ch0 = true := by
    unfold Chain.new
    refine ⟨_, rfl, rfl, ?_⟩
    unfold chainRecvKeySmallB
    simp only [decide_eq_true_eq, List.mem_singleton, forall_eq,
      CryptoVerification.LibsignalSpqrV1.Chain.cedForDirection,
      CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new,
      CryptoVerification.LibsignalSpqrV1.KeyHistory.new, List.length_nil]
    exact ⟨by decide, by decide, by decide⟩
  obtain ⟨ch0, hch0, hlinks_len, hsmall⟩ := hch_new
  have hcf : chainFrom (spqrHkdfWith F) none (some vn) = .ok ch0 := by
    unfold chainFrom CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
      CryptoVerification.LibsignalSpqrV1.Direction.fromI32?
    dsimp only [vn]
    exact hch0
  have hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) := by
    unfold Chain.recvKey; rfl
  let stOut : PqRatchetState :=
    { chain := some ch0.intoPb, versionNegotiation := some vn, inner := some (.v1 v1pb) }
  have hrecv : recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .a2b pqrKey) forgedPqRatchet =
      .ok { state := encodeState stOut, key := some [] } := by
    unfold recv
    rw [hmp, hdec]
    dsimp only [pb0, vn, CryptoVerification.LibsignalSpqrV1.stateVersion, Option.isSome,
      Bind.bind, Except.bind, Pure.pure, Except.pure,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult]
    have hlt_min : ¬ ((2#8 : BitVec 8) < Version.v1.toI32.truncate 8) := by decide
    have hne_0 : (Version.v1.toU8 == 0#8) = false := by decide
    have hne_eq : ((2#8 : BitVec 8) == Version.v1.toU8) = false := by decide
    simp only [hlt_min, hne_0, hne_eq, ↓reduceIte, Bool.false_eq_true]
    rw [hcf]
    dsimp only [Bind.bind, Except.bind]
    rw [hrk]
    rfl
  have hrecv_v1 : (spqrV1 F K).recv (spqrV1Init F K .a2b pqrKey) forgedPqRatchet = .ok (encodeState stOut, none) := by
    unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
      CryptoVerification.LibsignalSpqrV1.toSpqrModel
    dsimp only
    rw [hrecv]
    rfl
  have htight_out : TopStateTight F K (encodeState stOut) :=
    topStateTight_recv F K htight hrecv_v1
  exact ⟨{ v1pb, ch0, vn, pb0, stOut, hvn_eq := rfl, hpb0_eq := rfl, hstOut_eq := rfl,
           hdec, hch0, hrk, hrecv, hlinks_len, hsmall, htight_out }⟩

/-- `spqr::recv` never panics on `spqrRecvTermForged` inputs (so `spqr_recv_panic` is vacuous). -/
public theorem spqr_recv_forged_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : spqrRecvTermForged stBs msgBs) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = false := by
  rcases hterm with ⟨⟨pqrKey, rfl⟩, rfl⟩
  obtain ⟨w⟩ := mkForgedSpqrWitness realCrypto.F realPqxdhPrims.K pqrKey
  change (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
    (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) forgedPqRatchet).isPanic = false
  rw [w.hrecv]; rfl

/-- Model-level SPQR result on `spqrV1Init` + `forgedPqRatchet`: never panics and yields `salt = none`. -/
public theorem pqxdhSpqrSession_recv_forged_ok (W : CryptoVerification.E2E.PEParams) (pqrKey : BitVec 256) :
    (pqxdhSpqrSession W).recvPanics
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet = false ∧
    ∃ st',
      recv (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet =
        .ok { state := st', key := some [] } ∧
      (pqxdhSpqrSession W).recv
        ((pqxdhSpqrSession W).init .a2b pqrKey) forgedPqRatchet = .ok (st', none) := by
  obtain ⟨w⟩ := mkForgedSpqrWitness W.C.F W.Q.K pqrKey
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
    CryptoVerification.LibsignalSpqrV1.toSpqrModel
    CryptoVerification.LibsignalSpqrV1.recvPanicsB
  dsimp only
  refine ⟨?_, encodeState w.stOut, w.hrecv, ?_⟩
  · rw [w.hrecv]
  · rw [w.hrecv]; rfl

/-! ## 2. Minimal 7-Callee `SpqrGtDeps` & `gtCallees` (Zero `States::recv`, Zero ML-KEM) -/

structure SpqrGtDeps (F : ShaCompress) (K : MlKem)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  decodeSN : Nat
  chainNewSN : Nat
  chainRecvKeySN : Nat
  chainIntoPbSN : Nat
  encSN : Nat
  dropPqSN : Nat
  decodePhys : List (BitVec 8) → Nat
  decodeSlots : List (BitVec 8) → Nat
  chainNewPhys : List (BitVec 8) → Direction → ChainParamsPB → Nat
  chainNewSlots : List (BitVec 8) → Direction → ChainParamsPB → Nat
  chainRecvKeyPhys : Chain → Epoch → BitVec 32 → Nat
  chainRecvKeySlots : Chain → Epoch → BitVec 32 → Nat
  chainIntoPbPhys : Chain → Nat
  chainIntoPbSlots : Chain → Nat
  encPhys : PqRatchetState → Nat
  encSlots : PqRatchetState → Nat
  chainIntoPb_phys_ge : ∀ ch : Chain, optAllocPhysCost (112 * ch.links.length) ≤ chainIntoPbPhys ch
  memcpy_ok : ∀ (dq : Dfrac) (src : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  decode_state_ok : ∀ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs
        pa sa (decodePhys bs) (decodeSlots bs) decodeSN)
  chain_new_ok : ∀ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
      (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp
        pa sa (chainNewPhys ak dir cp) (chainNewSlots ak dir cp) chainNewSN)
  chain_recv_key_ok : ∀ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
      (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx
        pa sa (chainRecvKeyPhys ch ep idx) (chainRecvKeySlots ch ep idx) chainRecvKeySN)
  chain_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch
        pa sa (chainIntoPbPhys ch) (chainIntoPbSlots ch) chainIntoPbSN)
  encode_to_vec_ok : ∀ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        pa sa (encPhys st) (encSlots st) encSN)
  drop_pq_state_ok : ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa dropPqSN)

def gtMcs {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGtDeps F K onExit pl ctx m) : Nat :=
  Nat.max 16 (Nat.max d.decodeSN (Nat.max d.chainNewSN
    (Nat.max d.chainRecvKeySN (Nat.max d.chainIntoPbSN (Nat.max d.encSN d.dropPqSN)))))

def gtStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGtDeps F K onExit pl ctx m) : Nat :=
  0x1380 + gtMcs d

private theorem gtMcs_pos {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGtDeps F K onExit pl ctx m) : 0 < gtMcs d :=
  Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_max_left 16 _)

private theorem gtStackNeed_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGtDeps F K onExit pl ctx m) :
    gtStackNeed d = spqrTopRecvHints.layout.frameSize + gtMcs d := rfl

def gtCallees (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrGtDeps F K onExit pl ctx m) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: ___rust_dealloc (unused)
    fun _ => False,
    -- 1: decode_state (sret 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN),
    -- 2..4: unused
    fun _ => False, fun _ => False, fun _ => False,
    -- 5: Chain::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
          (d.chainIntoPbPhys ch) (d.chainIntoPbSlots ch) d.chainIntoPbSN),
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
        (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa d.dropPqSN),
    -- 13..19: unused (including 18: States::recv!)
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False,
    -- 20: Chain::new (6, 1)
    fun s => ∃ (sretPtr akPtr : BitVec 64) (dqAk : Dfrac) (ak : List (BitVec 8))
        (dir : Direction) (cp : ChainParamsPB) (pa sa : Nat),
      s = abiCallSpec 6 1
        (chainNewSpec F m.Heap m.Block sretPtr akPtr dqAk ak dir cp pa sa
          (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN),
    -- 21: Chain::recv_key (4, 0)
    fun s => ∃ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
        (pa sa : Nat),
      s = abiCallSpec 4 0
        (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (d.chainRecvKeyPhys ch ep idx) (d.chainRecvKeySlots ch ep idx) d.chainRecvKeySN),
    -- 22: encode_to_vec (2, 0)
    fun s => ∃ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 2 0
        (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
          (d.encPhys st) (d.encSlots st) d.encSN),
    -- 23..31: .rodata / data symbols
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem gtCallees_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrGtDeps F K onExit pl ctx m)
    (hpl : SpqrTopApiPlacement pl) :
    CalleeAbiEnv onExit spqrRecvAtom pl ctx (gtMcs d)
      spqrTopRecvMachCFG.symSigs (gtCallees F K pl m d) spqrTopRecvMachCFG.sretSyms := by
  have hlive := topApi_noVen_live hpl
  have hmcs : ∀ x : Nat,
      (x ≤ 16 ∨ x ≤ d.decodeSN ∨ x ≤ d.chainNewSN ∨ x ≤ d.chainRecvKeySN ∨
        x ≤ d.chainIntoPbSN ∨ x ≤ d.encSN ∨ x ≤ d.dropPqSN) →
      x ≤ gtMcs d := by
    intro x hx; dsimp only [gtMcs]
    have hstep : ∀ {a b : Nat}, (x ≤ a ∨ x ≤ b) → x ≤ Nat.max a b := fun h =>
      h.elim (fun ha => Nat.le_trans ha (Nat.le_max_left _ _))
        (fun hb => Nat.le_trans hb (Nat.le_max_right _ _))
    repeat (first | exact hstep (hx.imp_right fun h => h) | refine hstep (hx.imp_right fun hx => ?_))
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 1 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [spqrDecodeStateSpec]), d.decode_state_ok vp sp dq bs pa sa⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := spqrChainIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainIntoPbCallSpec]), d.chain_into_pb_ok sfp sp ch pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [memcpyUninitSpec]), d.memcpy_ok dq src⟩
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := dropGluePqRatchetStatePbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [dropGlueSpec]), d.drop_pq_state_ok ptr st pa sa⟩
  | 20 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 20) (calleeId := chainNewAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, akp, dqa, ak, dir, cp, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainNewSpec]), d.chain_new_ok sp akp dqa ak dir cp pa sa⟩
  | 21 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, sfp, ch, ep, idx, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [chainRecvKeySpec]), d.chain_recv_key_ok sp sfp ch ep idx pa sa⟩
  | 22 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 22) (calleeId := pqRatchetEncodeToVecAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ovp, sfp, dq, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hmcs _ (by simp [pqRatchetEncodeToVecSpec]), d.encode_to_vec_ok ovp sfp dq st pa sa⟩
  | 0 | 2 | 3 | 4 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => cases hget; exact calleeEntryOk_data
  | _ + 32 => cases hget

/-! ## 3. Local Pure Byte-Splitting Helpers -/

private theorem ptsTo_split_len {p : BitVec 64} {bs : List (BitVec 8)} (k : Nat) (hk : k ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) :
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
        ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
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
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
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
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full bs := by
  rw [ptsTo_224_split14_off base off bs hlen]; exact Entails.rfl

private theorem ptsTo_224_forget14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 := by
  rw [← ptsTo_224_split14_off base off bs hlen]; exact forget_ptsTo hlen

private theorem uninit_split14_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := by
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

private theorem spqrByteVec_to_opt_some (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢ SpqrOptByteVecOwn block ptr .full (some bs) :=
  Entails.rfl

/-! ## 4. Straight-Line VDec Proof of `spqr::recv` on `spqrV1Init` + `forgedPqRatchet` -/

structure GtEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrGtDeps F K onExit pl ctx m) (pqrKey : BitVec 256) where
  ab : AllocaId → BitVec 64
  hab : AllocaBaseOk spqrTopRecvIR.allocas ab
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  extraPre : SepProp
  physAvail : Nat
  slotsAvail : Nat
  physNeed : Nat
  slotsNeed : Nat
  hst_nz : stateVecPtr ≠ 0#64
  hst_al : stateVecPtr.toNat % 8 = 0
  hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64
  hmsg_nz : msgVecPtr ≠ 0#64
  hmsg_al : msgVecPtr.toNat % 8 = 0
  hmsg_bnd : msgVecPtr.toNat + 24 ≤ 2 ^ 64
  hsret_nz : sretPtr ≠ 0#64
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64
  hstate_lt32 : (spqrV1Init F K .a2b pqrKey).length < 2 ^ 32
  hphys : physNeed ≤ physAvail
  hslots : slotsNeed ≤ slotsAvail
  hmax : physAvail ≤ MAX_MALLOC_REQ
  hrel : RecvRelocFacts F m.Block

section GtVDec

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrGtDeps F K onExit pl ctx m} {pqrKey : BitVec 256}

abbrev GtEnv.ab0 (e : GtEnv F K m d pqrKey) : BitVec 64 := e.ab 0

def GtEnv.spec (e : GtEnv F K m d pqrKey) : AbiSpec :=
  spqrRecvSpec F K m.Heap m.Block e.stateVecPtr e.msgVecPtr e.sretPtr e.dqSt e.dqMsg
    (spqrV1Init F K .a2b pqrKey) forgedPqRatchet e.extraPre e.extraPre
    e.physAvail e.slotsAvail e.physNeed e.slotsNeed (gtStackNeed d)

def GtEnv.tailPost (e : GtEnv F K m d pqrKey) : List Val → SepProp :=
  abiCallPostSret e.spec [.i64 e.sretPtr, .i64 e.stateVecPtr, .i64 e.msgVecPtr] 0

def GtEnv.retPost (e : GtEnv F K m d pqrKey) : List Val → SepProp :=
  fun rv => e.tailPost rv ∗ allocasUninit e.ab spqrTopRecvIR.allocas 0

def GtEnv.frame (e : GtEnv F K m d pqrKey) : SepProp :=
  ctx ∗
  SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrV1Init F K .a2b pqrKey) ∗
  SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg forgedPqRatchet ∗
  e.extraPre

def GtEnv.frameNoMsg (e : GtEnv F K m d pqrKey) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrV1Init F K .a2b pqrKey) ∗ e.extraPre

abbrev GtReaches (e : GtEnv F K m d pqrKey) (b : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR (gtCallees F K pl m d) e.ab e.retPost b args P e.tailPost

theorem GtEnv.ab0_ok (e : GtEnv F K m d pqrKey) :
    e.ab0 ≠ 0#64 ∧ e.ab0.toNat % 8 = 0 ∧ e.ab0.toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  e.hab 0 4896 rfl

theorem GtEnv.ab0_bnd (e : GtEnv F K m d pqrKey) : e.ab0.toNat + 4896 ≤ 2 ^ 64 := by
  have h := e.ab0_ok.2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega

theorem GtEnv.ab0_off_nz (e : GtEnv F K m d pqrKey) (off : Nat) (h : off ≤ 4896) :
    e.ab0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (e.ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < e.ab0.toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

theorem GtEnv.ab0_off_al8 (e : GtEnv F K m d pqrKey) (off : Nat)
    (hal : off % 8 = 0) (h : off ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

theorem GtEnv.ab0_off_bnd (e : GtEnv F K m d pqrKey) (off sz : Nat)
    (h : off + sz ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem gt_exit_b51 (e : GtEnv F K m d pqrKey) {pa' sa' : Nat}
    (hpa : e.physAvail - e.physNeed ≤ pa') (hsa : e.slotsAvail - e.slotsNeed ≤ sa') :
    GtReaches e 51 []
      (e.frame ∗ ptsToUninit e.ab0 4896 ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K .a2b pqrKey) forgedPqRatchet) ∗
        m.Heap pa' sa') := by
  ir_enter
  dsimp only [GtEnv.retPost, GtEnv.tailPost, GtEnv.spec, GtEnv.frame,
    abiCallPostSret, spqrRecvSpec, spqrTopRecvIR, allocasUninit]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
  have hp : e.physAvail - e.physNeed ≤ pa' ∧ e.slotsAvail - e.slotsNeed ≤ sa' := ⟨hpa, hsa⟩
  sep_frame

set_option maxHeartbeats 600000 in
private theorem gt_b78 (e : GtEnv F K m d pqrKey) (w : ForgedSpqrWitness F K pqrKey)
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_ci : d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ pa)
    (hsa_ci : d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ sa)
    (hpa_fin : e.physAvail - e.physNeed ≤ pa - d.chainIntoPbPhys w.ch0 - d.encPhys w.stOut)
    (hsa_fin : e.slotsAvail - e.slotsNeed ≤ sa - d.chainIntoPbSlots w.ch0 - d.encSlots w.stOut)
    (hpa_le : pa ≤ e.physAvail) :
    GtReaches e 78 [.i64 e.sretPtr]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x160 ∗
        ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full w.ch0 ∗
        ptsToUninit (e.ab 0 + 0x318#64) 0x838 ∗
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full [] ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78, List.reverse]
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) []) as [rk16, rk8, H_rk, hrkPack]
  have ha_b60 : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full rk8 = ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 := by
    rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x318 0x58 0x7e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0x7c8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x388 0x408 0x3c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x30 0x390 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7c0 0x50 0x340 (by decide))
  ir_steps
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) rk16)
  ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) rk8)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  have hch_max : 112 * w.ch0.links.length ≤ MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := e.physAvail)
      (le_trans (d.chainIntoPb_phys_ge w.ch0) (by omega)) e.hmax
  ir_call (chainIntoPbCallSpec m.Heap m.Block (e.ab 0 + 0x2c0#64) (e.ab 0 + 0x7c0#64) w.ch0
    pa sa (d.chainIntoPbPhys w.ch0) (d.chainIntoPbSlots w.ch0) d.chainIntoPbSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x2c0 0x58 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide),
      e.ab0_off_bnd 0x7c0 0x50 (by decide), e.ab0_off_al8 0x7c0 (by decide) (by decide),
      hch_max, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord (some w.vn))
  ir_open_inv (e.hrel.reloc_vn (some w.vn) (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GtEnv.ab0] at h; omega)) as [vnBs, H_vn, hvnLen, hvnRepack]
  ir_open_inv (e.hrel.reloc_v1_pb w.v1pb (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    as [v1Bs, H_v1, hv1Len, hv1Repack]
  have hvn_base : ptsTo (e.ab 0) .full vnBs = ptsTo (e.ab 0 + BitVec.ofNat 64 0) .full vnBs := by
    simp only [BitVec.add_zero]
  ir_sep_rw [hvn_base, ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen]
  ir_sep_rw [ptsTo_224_split14_off (e.ab 0) 0x80 v1Bs hv1Len]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7a0 0x10 0x10 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x810 0xe0 0x260 (by decide))
  ir_sep_apply (uninit_split14_off (e.ab 0) 0x810)
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hrejoin_vn :
      (ptsTo (e.ab 0 + 0x790#64) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      ptsTo (e.ab 0 + 0x790#64) .full vnBs := by
    rw [ptsTo_48_split3_off (e.ab 0) 0x790 vnBs hvnLen]; exact Entails.rfl
  have hforget_vn :
      (ptsTo (e.ab 0) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      |==> ptsToUninit (e.ab 0) 48 := by
    have h0 := ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen
    simp only [BitVec.add_zero] at h0
    rw [← h0]; exact forget_ptsTo hvnLen
  ir_sep_apply hrejoin_vn; ir_sep_apply hforget_vn
  ir_sep_apply (ptsTo_224_rejoin14_off (e.ab 0) 0x810 v1Bs hv1Len)
  ir_sep_apply (ptsTo_224_forget14_off (e.ab 0) 0x80 v1Bs hv1Len)
  ir_sep_apply (hvnRepack (e.ab 0 + 0x790#64) (e.ab0_off_bnd 0x790 48 (by decide)))
  ir_sep_apply (hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
  have hpack_pq :
      (OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full (some w.vn) ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full w.ch0.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full w.v1pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full w.stOut := by
    refine Entails.trans ?_ (pqRatchetState_pack_3 m.Block (e.ab 0 + 0x790#64) w.stOut (e.ab0_off_bnd 0x790 0x160 (by decide)))
    rw [w.hstOut_eq]; simp only [OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]; exact Entails.rfl
  ir_sep_apply hpack_pq
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb68 0x10 0x7a8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb78 0x8 0x7a0 (by decide))
  have henc_len : (encodeState w.stOut).length < 2 ^ 62 :=
    recv_encode_len_lt F K e.hstate_lt32 w.hrecv
  ir_call (pqRatchetEncodeToVecSpec m.Heap m.Block (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full w.stOut
    pa1 sa1 (d.encPhys w.stOut) (d.encSlots w.stOut) d.encSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
      e.ab0_off_bnd 0x790 0x160 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
      henc_len, by omega, by omega⟩
  ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) (encodeState w.stOut)) as [st16, st8, H_st, hstPack]
  have ha_b60' : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full st8 = ptsToU64 (e.ab 0 + 0xb60#64) .full st8 := by
    rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60']
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  let mid32 : List (BitVec 8) := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
  have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
  have hreslice_b60 :
      (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) ⊢
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) := by
    have ha1 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 8 = e.ab 0 + 0xb68#64 := by bv_solve
    have ha2 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 24 = e.ab 0 + 0xb78#64 := by bv_solve
    have ha3 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 16 = e.ab 0 + 0xb70#64 := by bv_solve
    have hj : (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) = ptsTo (e.ab 0 + 0xb60#64) .full mid32 := by
      dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha1, ha2, sepConj_assoc]
    rw [hj, ptsTo_split_len 16 (by omega) (by omega), ha3,
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
    exact Entails.rfl
  ir_sep_apply hreslice_b60
  ir_sep_apply (uninit_split e.sretPtr 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off e.sretPtr 0x10 0x10 0x10 (by decide))
  ir_steps
  ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x790#64) 0x160
    (PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full w.stOut) pa2 sa2 d.dropPqSN)
  swap; exact ⟨rfl, e.ab0_off_bnd 0x790 0x160 (by decide)⟩
  ir_exists pa3; ir_pure_left hpa3
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hpack_sret :
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗
        H_st ∗ H_rk) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (.ok { state := encodeState w.stOut, key := some [] }) := by
    have h16_mid :
        (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
          ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) =
        (ptsToU64 (e.sretPtr + 0x10#64) .full st8 ∗
          ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗
          ptsToU64 (e.sretPtr + 0x28#64) .full rk8) := by
      have ha1 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 16 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 8 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 24 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hl : ptsTo (e.sretPtr + 0x10#64) .full mid32 =
          (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
            ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
        rw [ptsTo_split_len 16 (by omega) (by omega), ha1,
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
      rw [← hl]; dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha2, ha3, sepConj_assoc]
    have ha_28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hsbnd1 : e.sretPtr.toNat + 24 ≤ 2 ^ 64 := by have := e.hsret_bnd; omega
    have hsbnd2 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
      have h := e.hsret_bnd
      have h18 : (e.sretPtr + 0x18#64).toNat = e.sretPtr.toNat + 0x18 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    refine Entails.trans (by rw [ha_28, ← sepConj_assoc (ptsTo (e.sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗ ptsToU64 (e.sretPtr + 16#64) .full st8 ∗ H_st) ∗
      (ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗ ptsToU64 ((e.sretPtr + 0x18#64) + 16#64) .full rk8 ∗ H_rk)) ?_
    exact Entails.trans (sepConj_mono (hstPack e.sretPtr hsbnd1)
      (Entails.trans (hrkPack (e.sretPtr + 0x18#64) hsbnd2) (spqrByteVec_to_opt_some _ _ _)))
      (pack_recvResult_ok_full m.Block e.sretPtr (encodeState w.stOut) (some []) e.hsret_bnd)
  ir_sep_apply hpack_sret
  ir_sep_apply (forget_q128 (e.ab 0 + 0x370#64) rk16)
  ir_sep_apply (forget_u64 (e.ab 0 + 0x380#64) rk8)
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) st16)
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb60#64) (word128OfBytesLE (mid32.take 16) 0))
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb70#64) (word128OfBytesLE (mid32.drop 16) 0))
  ir_sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x80 0xe0 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x160 0x160 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x2c0 0x58 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x58 0x18 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x70 0x408 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x318 0x478 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x790 0x3c0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb60 0x10 0x10 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x30 0x7a0 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0xb50 0x7d0 (by decide))
  rw [← w.hrecv]
  exact IRReaches.conseq (by sep_frame) (gt_exit_b51 e (pa' := pa3) (sa' := sa2) (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem gt_b27 (e : GtEnv F K m d pqrKey) (w : ForgedSpqrWitness F K pqrKey)
    {chW0 preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_rk : d.chainRecvKeyPhys w.ch0 0#64 0#32 + d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ pa)
    (hsa_rk : d.chainRecvKeySlots w.ch0 0#64 0#32 + d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ sa)
    (hpa_fin : e.physAvail - e.physNeed ≤
      pa - d.chainRecvKeyPhys w.ch0 0#64 0#32 - d.chainIntoPbPhys w.ch0 - d.encPhys w.stOut)
    (hsa_fin : e.slotsAvail - e.slotsNeed ≤
      sa - d.chainRecvKeySlots w.ch0 0#64 0#32 - d.chainIntoPbSlots w.ch0 - d.encSlots w.stOut)
    (hpa_le : pa ≤ e.physAvail)
    {chTail : List (BitVec 8)} {H_ch : SepProp}
    (hchTail : chTail.length = 80)
    (hchRepack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chTail ∗ H_ch) ⊢ ChainOwn m.Block dst .full w.ch0) :
    GtReaches e 27 [.i64 (BitVec.zeroExtend 64 0#32), .i64 chW0, .i64 e.sretPtr, .i64 preVnWord]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        ptsTo (e.ab 0 + 0xb58#64) .full chTail ∗ H_ch ∗
        ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27, List.reverse]
  ir_sep_rw [ptsTo_80_split5_off (e.ab 0) 0xb58 chTail hchTail]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x160 0x160 0x898 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x8 0x890 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c8 0x10 0x880 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2d8 0x8 0x878 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2e0 0x10 0x868 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2f0 0x10 0x858 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x300 0x10 0x848 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x310 0x8 0x840 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x318 0x478 0x3c8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x20 0x3a8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  have h12f0 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 := by bv_solve
  ir_steps
  simp only [word128OfBytesLE_leBytes128, h12f0]
  ir_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x2c8 chTail hchTail)
  ir_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0xb58 chTail hchTail)
  ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (chTail.take 16) 0))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x50 0x778 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7b0 0x3a0 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x7c8 (by decide))
  have ha2c8 : (e.ab 0 + 0x2c0#64) + 8#64 = e.ab 0 + 0x2c8#64 := by bv_solve
  ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x2c0#64) .full chW0 ∗ ptsTo (e.ab 0 + 0x2c8#64) .full chTail ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full w.ch0 by
    rw [← ha2c8]; exact hchRepack (e.ab 0 + 0x2c0#64) (e.ab0_off_bnd 0x2c0 0x58 (by decide)))
  have hnp_rk : !(SpqrApiResult.ofChainResult (w.ch0.recvKey (spqrHkdfWith F) 0#64 0#32)).isPanic = true := by
    rw [w.hrk]; rfl
  ir_call (chainRecvKeySpec F m.Heap m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x2c0#64) w.ch0 0#64 0#32
    pa sa (d.chainRecvKeyPhys w.ch0 0#64 0#32) (d.chainRecvKeySlots w.ch0 0#64 0#32) d.chainRecvKeySN)
  swap
  · exact ⟨rfl, rfl, rfl, by bv_solve,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
      e.ab0_off_nz 0x2c0 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide), e.ab0_off_bnd 0x2c0 0x58 (by decide),
      hnp_rk, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  have hrk0 : w.ch0.recvKey (spqrHkdfWith F) (OfNat.ofNat 0) 0#32 = .ok (w.ch0, []) := w.hrk
  rw [hrk0]
  dsimp only [SpqrApiResult.ofChainResult, ChainRecvKeyPostOwn, ByteVecResultOwn]
  ir_pure_left _
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0x790#64 + 8#64) []) as [rk16, rk8, H_rk, hrkPack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr
  · simp only [word128OfBytesLE_leBytes128]
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 0#64)
    ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) rk16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) rk8)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x3a0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x478 0x3c0 (by decide))
    have ha_b60 : (e.ab 0 + 0xb50#64) + 16#64 = e.ab 0 + 0xb60#64 := by bv_solve
    ir_sep_apply (show (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 ∗ H_rk) ⊢
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full [] by
      rw [← ha_b60]; exact hrkPack (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 24 (by decide)))
    ir_sep_apply (m.Heap_mono hpa1 hsa1)
    exact IRReaches.conseq (by sep_frame)
      (gt_b78 e w (pa := pa - d.chainRecvKeyPhys w.ch0 0#64 0#32)
        (sa := sa - d.chainRecvKeySlots w.ch0 0#64 0#32)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · exfalso; exact absurd hbr (by decide)

set_option maxHeartbeats 600000 in
private theorem gt_b24 (e : GtEnv F K m d pqrKey) (w : ForgedSpqrWitness F K pqrKey)
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_all : d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb +
      d.chainRecvKeyPhys w.ch0 0#64 0#32 + d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ pa)
    (hsa_all : d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb +
      d.chainRecvKeySlots w.ch0 0#64 0#32 + d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ sa)
    (hpa_fin : e.physAvail - e.physNeed ≤
      pa - d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb -
        d.chainRecvKeyPhys w.ch0 0#64 0#32 - d.chainIntoPbPhys w.ch0 - d.encPhys w.stOut)
    (hsa_fin : e.slotsAvail - e.slotsNeed ≤
      sa - d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb -
        d.chainRecvKeySlots w.ch0 0#64 0#32 - d.chainIntoPbSlots w.ch0 - d.encSlots w.stOut)
    (hpa_le : pa ≤ e.physAvail) :
    GtReaches e 24 [.i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 preVnWord]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some w.vn) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.v1pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_open_inv (optChainPB_unpack_word0 m.Block (e.ab 0 + 0x30#64) none) as [chW0, H_och, hchW0, hrepack_och]
  ir_enter; ir_steps; ir_branch_bv hbr
  swap
  · exfalso; exact absurd ((add1_beq_zero_iff chW0).mpr (hchW0.mpr rfl)) (by rw [hbr]; decide)
  ir_sep_apply hrepack_och
  have hforget_none : OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ⊢ |==> ptsToUninit (e.ab 0 + 0x30#64) 0x50 := by
    unfold OptChainPBOwn; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h2 : ptsTo (e.ab 0 + 0x30#64 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 0x38#64) 72 := by
      rw [BitVec.add_assoc]; exact forget_ptsTo ht
    exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
      (Entails.trans (bupd_sepConj _ _) (bupd_mono (uninit_merge_off (e.ab 0) 0x30 8 72 (by decide))))
  ir_sep_apply hforget_none
  ir_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) preVnWord w.vn)
  ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
  have hdir0 : w.vn.direction = 0#32 := by rw [w.hvn_eq]; rfl
  have hcp_eq : w.vn.chainParams = some (libsignalChainParams false).intoPb := by rw [w.hvn_eq]
  let cp := (libsignalChainParams false).intoPb
  ir_enter; ir_steps; ir_branch_bv hbr_dir
  · exfalso; rw [hdir0] at hbr_dir; exact absurd hbr_dir (by decide)
  · rw [hcp_eq]
    dsimp only [OptChainParamsPBOwn]; ir_pure_left hcp_b
    ir_enter; ir_steps; ir_branch_bv hbr_cp
    · apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_102, List.reverse]
      let cpW64 : BitVec 64 := cp.maxOooKeys ++ cp.maxJump
      have hlo : cpW64.extractLsb' 0 32 = cp.maxJump := by decide
      have hhi : cpW64.extractLsb' 32 32 = cp.maxOooKeys := by decide
      have hcp_join : (ptsToU32 (e.ab 0 + 24#64 + 4#64) .full cp.maxJump ∗
          ptsToU32 (e.ab 0 + 24#64 + 8#64) .full cp.maxOooKeys) =
          ptsToU64 (e.ab 0 + 0x1c#64) .full cpW64 := by
        have ha1 : e.ab 0 + 24#64 + 4#64 = e.ab 0 + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
        have ha2 : (e.ab 0 + 0x1c#64) + BitVec.ofNat 64 4 = e.ab 0 + 24#64 + 8#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [ha1]; unfold ptsToU32 ptsToU64
        rw [← ha2, ← AtomSep.Pure.leBytes32_length cp.maxJump,
          ← ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
          AtomSep.leBytes64_eq_append32, hlo, hhi]
      ir_sep_rw [hcp_join]
      ir_sep_apply (uninit_split_off (e.ab 0) 0x160 0x9f0 0x7d0 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x58 0x778 (by decide))
      let H_ak : SepProp := if cap = 0 then emp else ptsTo buf .full w.vn.authKey ∗
        ptsToUninit (buf + BitVec.ofNat 64 w.vn.authKey.length) (cap - w.vn.authKey.length) ∗ m.Block buf cap
      have hbuf_split : H_ak ⊢
          ptsTo buf (.own Qp.half) w.vn.authKey ∗ (ptsTo buf (.own Qp.half) w.vn.authKey -∗ H_ak) := by
        dsimp only [H_ak]; by_cases hc0 : cap = 0
        · subst hc0
          have hnil : w.vn.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
          exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
            (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
        · simp only [hc0, ↓reduceIte]
          have hsp : ptsTo buf .full w.vn.authKey =
              (ptsTo buf (.own Qp.half) w.vn.authKey ∗ ptsTo buf (.own Qp.half) w.vn.authKey) := by
            rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
              AtomSep.ptsTo_split_own]
          rw [hsp]
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo buf (.own Qp.half) w.vn.authKey ∗ _)
            (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
      ir_sep_apply hbuf_split
      ir_steps
      have hdir_t : BitVec.truncate 32 (BitVec.zeroExtend 64 w.vn.direction) = Direction.a2b.toI32 := by
        rw [hdir0]; rfl
      have hak_lt : w.vn.authKey.length < 2 ^ 63 := by
        rw [w.hvn_eq]; simp [keyToBytes32]
      ir_call (chainNewSpec F m.Heap m.Block (e.ab 0 + 0xb50#64) buf (.own Qp.half) w.vn.authKey .a2b cp
        pa sa (d.chainNewPhys w.vn.authKey .a2b cp) (d.chainNewSlots w.vn.authKey .a2b cp) d.chainNewSN)
      swap
      · exact ⟨rfl, rfl, rfl, hdir_t, by decide, by decide,
          e.ab0_off_nz 0xb50 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
          e.ab0_off_bnd 0xb50 0x58 (by decide),
          hvn_p.2.2.2.2.2.1, hak_lt, by omega, by dsimp only [cp]; omega, by dsimp only [cp]; omega⟩
      ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_sep_apply (sepImp_mp_symm (ptsTo buf (.own Qp.half) w.vn.authKey) H_ak)
      dsimp only [H_ak]
      ir_sep_rw [← hcp_join]
      ir_sep_apply (show (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
          ptsToU32 (e.ab 0 + 24#64 + 4#64) .full cp.maxJump ∗
          ptsToU32 (e.ab 0 + 24#64 + 8#64) .full cp.maxOooKeys) ⊢
          OptChainParamsPBOwn (e.ab 0 + 24#64) .full w.vn.chainParams by
        rw [hcp_eq]; dsimp only [OptChainParamsPBOwn]
        exact pure_sepConj_intro_left hcp_b Entails.rfl)
      ir_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) preVnWord w.vn cap buf pad hvn_p)
      rw [w.hch0]
      dsimp only [ChainResultOwn]
      ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) w.ch0)
        as [cW0, cTail, H_ch, _, hcW0_ne, hcTail, hcRepack]
      ir_steps; ir_branch_bv hbr_cn
      · ir_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) cW0)
        ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x9f0 0x8 (by decide))
        simp only [BitVec.add_assoc]
        ir_sep_apply (m.Heap_mono hpa1 hsa1)
        exact IRReaches.conseq (by sep_frame)
          (gt_b27 e w (pa := pa - d.chainNewPhys w.vn.authKey .a2b cp)
            (sa := sa - d.chainNewSlots w.vn.authKey .a2b cp)
            (by dsimp only [cp]; omega) (by dsimp only [cp]; omega)
            (by dsimp only [cp]; omega) (by dsimp only [cp]; omega) (by omega) hcTail hcRepack)
      · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by simpa using hbr_cn))
    · exfalso; exact absurd hbr_cp (by decide)

set_option maxHeartbeats 600000 in
private theorem gt_b17 (e : GtEnv F K m d pqrKey) (w : ForgedSpqrWitness F K pqrKey)
    {remPtr : BitVec 64} {msgRest : SepProp}
    (hrepack_msg : (ptsTo remPtr e.dqMsg [] ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg forgedPqRatchet)
    (hpa_tot : d.decodePhys (spqrV1Init F K .a2b pqrKey) +
      d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb +
      d.chainRecvKeyPhys w.ch0 0#64 0#32 + d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ e.physNeed)
    (hsa_tot : d.decodeSlots (spqrV1Init F K .a2b pqrKey) +
      d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb +
      d.chainRecvKeySlots w.ch0 0#64 0#32 + d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ e.slotsNeed) :
    GtReaches e 17
      [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 2#8),
       .i64 1#64, .i64 remPtr, .i64 0#64, .i64 (BitVec.zeroExtend 64 0#32)]
      (e.frameNoMsg ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        ptsTo remPtr e.dqMsg [] ∗ msgRest ∗ m.Heap e.physAvail e.slotsAvail) := by
  have hrepack_frame : (ptsTo remPtr e.dqMsg [] ∗ (e.frameNoMsg ∗ msgRest)) ⊢ e.frame := by
    unfold GtEnv.frameNoMsg GtEnv.frame
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo remPtr e.dqMsg [] ∗ msgRest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hrepack_msg) ?_
    sep_perm
  have hunpack_st : e.frameNoMsg ⊢
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrV1Init F K .a2b pqrKey) ∗ (ctx ∗ e.extraPre) := by
    unfold GtEnv.frameNoMsg; sep_frame
  have hrepack_st : (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt (spqrV1Init F K .a2b pqrKey) ∗ (ctx ∗ e.extraPre)) ⊢
      e.frameNoMsg := by
    unfold GtEnv.frameNoMsg; sep_frame
  ir_sep_apply hunpack_st
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17, List.reverse]
  ir_sep_apply (uninit_split (e.ab 0) 0x790 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x160 0xa30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  ir_steps
  have hpa_dec : d.decodePhys (spqrV1Init F K .a2b pqrKey) ≤ e.physAvail := by
    have := e.hphys; omega
  have hsa_dec : d.decodeSlots (spqrV1Init F K .a2b pqrKey) ≤ e.slotsAvail := by
    have := e.hslots; omega
  ir_call (spqrDecodeStateSpec m.Heap m.Block e.stateVecPtr (e.ab 0 + 0x790#64) e.dqSt
    (spqrV1Init F K .a2b pqrKey) e.physAvail e.slotsAvail
    (d.decodePhys (spqrV1Init F K .a2b pqrKey)) (d.decodeSlots (spqrV1Init F K .a2b pqrKey)) d.decodeSN)
  swap
  · exact ⟨rfl, rfl, e.hst_bnd, e.hst_al, e.ab0_off_bnd 0x790 0x160 (by decide),
      e.ab0_off_al8 0x790 (by decide) (by decide), Nat.lt_trans e.hstate_lt32 (by decide), hpa_dec, hsa_dec⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply hrepack_st
  rw [spqrDecodeState_eq_map F K (spqrV1Init F K .a2b pqrKey), w.hdec]
  dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  let stPb : PqRatchetState := pbToPqRatchetState w.pb0
  ir_sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x790#64) stPb)
  simp only [stPb, pbToPqRatchetState, BitVec.add_assoc]
  ir_open_inv (optVnPB_unpack_b17 m.Block (e.ab 0 + 0x790#64) w.pb0.versionNegotiation (e.ab0_off_bnd 0x790 48 (by decide)))
    as [vnW0, vnW16, vnW8, vnTail16, H_vn, hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack]
  ir_open_inv (e.hrel.reloc_opt_chain_pb w.pb0.chain (e.ab 0 + 0x7c0#64) (e.ab0_off_bnd 0x7c0 0x50 (by decide)))
    as [chBs, H_ch, hchLen, hchRepack]
  ir_open_inv (e.hrel.reloc_opt_inner_pb (w.pb0.inner.map PqRatchetState.Inner.v1)
    (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
    as [inBs, H_in, hinLen, hinRepack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr
  swap
  · exfalso
    have heq2 : vnW0 = nicheMinus2Word := by
      have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr)
      unfold nicheMinus2Word; bv_omega
    exact hvnW0_ne2 heq2
  let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
  have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
  have hjoin_src : (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
      ptsTo (e.ab 0 + 0x810#64) .full inBs) = ptsTo (e.ab 0 + 0x7b0#64) .full tail320 := by
    have ha1 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x7c0#64 := by bv_solve
    have ha2 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x810#64 := by bv_solve
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
      ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
  have hsplit_dst : ptsTo (e.ab 0 + 0x20#64) .full tail320 =
      (ptsTo (e.ab 0 + 0x20#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x30#64) .full chBs ∗
        ptsTo (e.ab 0 + 0x80#64) .full inBs) := by
    have ha1 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x30#64 := by bv_solve
    have ha2 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x80#64 := by bv_solve
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
      ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
  ir_sep_apply (show (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
      ptsTo (e.ab 0 + 0x810#64) .full inBs) ⊢ ptsTo (e.ab 0 + 0x7b0#64) .full tail320 by rw [hjoin_src]; exact Entails.rfl)
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19, List.reverse]
  ir_sep_apply (uninit_split (e.ab 0) 0x20 0x770 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x20 0x140 0x630 (by decide))
  ir_steps
  ir_call (memcpyUninitSpec .full tail320)
  swap
  · exact ⟨by rw [htail320]; rfl, e.ab0_off_bnd 0x20 320 (by decide), e.ab0_off_bnd 0x7b0 320 (by decide)⟩
  ir_pure_left _
  ir_sep_rw [hsplit_dst]
  ir_sep_apply (hchRepack (e.ab 0 + 0x30#64) (e.ab0_off_bnd 0x30 0x50 (by decide)))
  ir_sep_apply (hinRepack (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
  ir_open_inv (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x80#64) (w.pb0.inner.map PqRatchetState.Inner.v1)
    (e.ab0_off_bnd 0x80 0xe0 (by decide))) as [innerW0, inTail216, H_in2, _, hinnerW, hinRepack2]
  ir_sep_apply (uninit_split (e.ab 0) 0x8 0x18 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x8 0x10 0x8 (by decide))
  ir_steps
  have hvn_some : w.pb0.versionNegotiation = some w.vn := by rw [w.hpb0_eq]
  have hch_none : w.pb0.chain = none := by rw [w.hpb0_eq]
  have hin_some : w.pb0.inner = some w.v1pb := by rw [w.hpb0_eq]; rfl
  have hstVer_eq : (if ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = true then 0#32 else 0#32 + 1#32) = 1#32 := by
    have hcond : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = false := by
      have h1 : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = (innerW0 + 3#64 == 0#64) := by
        simp [ConditionHolds, AtomSep.addPState_z]
      rw [h1]
      cases hc : (innerW0 + 3#64 == 0#64) with
      | false => rfl
      | true =>
        have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hc)
        rw [hin_some] at h; cases h
    simp [hcond]
  ir_branch_bv hbr_vn
  · exfalso
    have h := hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn)
    rw [hvn_some] at h; cases h
  · simp only [word128OfBytesLE_leBytes128]
    ir_sep_apply (hvnRepack (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GtEnv.ab0] at h; omega))
    ir_sep_apply (hinRepack2 (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vnW0)
    ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) vnW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) vnW8)
    ir_sep_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x140 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
    ir_sep_apply (m.Heap_mono hpa1 hsa1)
    rw [hstVer_eq, hvn_some, hch_none, hin_some]
    dsimp only [Option.map, OptPqRatchetInnerPBOwn]
    ir_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) vnW0 w.vn)
    ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
    ir_sep_rw [ptsToU32_split_b0 (e.ab 0 + 40#64) w.vn.minVersion]
    have hmin1 : w.vn.minVersion.truncate 8 = 1#8 := by rw [w.hvn_eq]; rfl
    ir_enter; ir_steps; ir_branch_bv hbr_min
    · exfalso; rw [hmin1] at hbr_min; exact absurd hbr_min (by decide)
    · ir_sep_rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) w.vn.minVersion]
      ir_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 w.vn cap buf pad hvn_p)
      ir_enter; ir_branch_bv hbr_in
      · exfalso
        have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in)
        rw [hin_some] at h; cases h
      · ir_enter; ir_branch_bv hbr22
        · exfalso; exact absurd hbr22 (by decide)
        · ir_enter; ir_branch_bv hbr23
          · exfalso; exact absurd hbr23 (by decide)
          · ir_sep_apply (show (ptsTo remPtr e.dqMsg [] ∗ (e.frameNoMsg ∗ msgRest)) ⊢ e.frame from hrepack_frame)
            have hpa_e := e.hphys
            have hsa_e := e.hslots
            exact IRReaches.conseq (by sep_frame)
              (gt_b24 e w (pa := e.physAvail - d.decodePhys (spqrV1Init F K .a2b pqrKey))
                (sa := e.slotsAvail - d.decodeSlots (spqrV1Init F K .a2b pqrKey))
                (by omega) (by omega) (by omega) (by omega) (Nat.sub_le _ _))

private theorem spqr_recv_forged_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrGtDeps F K onExit pl ctx m)
    (pqrKey : BitVec 256)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (extraPre : SepProp) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hpl : SpqrTopApiPlacement pl)
    (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hmax : physAvail ≤ MAX_MALLOC_REQ)
    (hbudget : ∀ w : ForgedSpqrWitness F K pqrKey,
      d.decodePhys (spqrV1Init F K .a2b pqrKey) +
        d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb +
        d.chainRecvKeyPhys w.ch0 0#64 0#32 + d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ physNeed ∧
      d.decodeSlots (spqrV1Init F K .a2b pqrKey) +
        d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb +
        d.chainRecvKeySlots w.ch0 0#64 0#32 + d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ slotsNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        (spqrV1Init F K .a2b pqrKey) forgedPqRatchet
        extraPre extraPre physAvail slotsAvail physNeed slotsNeed (gtStackNeed d)) := by
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (AtomSep.sepConj_elim_left _ _)
  rw [hpl.sym_recv]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
    (gtCallees F K pl m d) _ 2 0 (gtMcs d)
    hcode_recv spqrTopRecv_decompiled spqrTopRecv_all64
    rfl rfl rfl (gtStackNeed_eq d) {}
    (gtCallees_ok F K m d hpl) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (gtMcs_pos d))
  intro ab args hab
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩
  · dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, Option.elim]; ir_pure_left h; exact h.elim
  · cases v0 <;> (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 <;> cases v1 <;> (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 with
    | i64 sret =>
      cases v1 with
      | i64 stVec =>
        cases v2 with
        | i64 msgVec =>
          dsimp only [abiCallSpecSret, abiCallPreSret]
          rw [VDec.Lift.packArgsSret_2]
          dsimp only [Option.elim, spqrRecvSpec]
          ir_pure_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd,
            hsret_nz, hsret_al, hsret_bnd, _, hmsg_lt61, _, hphys, hslots⟩
          subst stVec; subst msgVec; subst sret
          obtain ⟨w⟩ := mkForgedSpqrWitness F K pqrKey
          have hst32 : (spqrV1Init F K .a2b pqrKey).length < 2 ^ 32 := by
            have hlt := topStateTight_length_le F K (topStateTight_init F K .a2b pqrKey)
            omega
          let e : GtEnv F K m d pqrKey :=
            { ab, hab, stateVecPtr, msgVecPtr, sretPtr, dqSt, dqMsg, extraPre,
              physAvail, slotsAvail, physNeed, slotsNeed,
              hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd, hsret_nz, hsret_al, hsret_bnd,
              hstate_lt32 := hst32, hphys, hslots, hmax, hrel := recvRelocFacts_ok F m.Block }
          have hmp0 : msgPreamble forgedPqRatchet =
              .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
          have ⟨hbudP, hbudS⟩ := hbudget w
          refine IRReaches.conseq
            (by dsimp only [e, GtEnv.frameNoMsg, spqrTopRecvIR, allocasUninit]; sep_frame)
            (preamble_b0_gen (gtCallees F K pl m d) e.ab e.retPost e.tailPost m.Block
              e.stateVecPtr e.msgVecPtr e.sretPtr e.dqMsg forgedPqRatchet hmsg_lt61
              (e.frameNoMsg ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap e.physAvail e.slotsAvail)
              (fun hmp_err => by rw [hmp0] at hmp_err; cases hmp_err)
              (fun mp remPtr msgRest hmp _ _ hrepack => by
                rw [hmp0] at hmp; injection hmp with hEq; subst hEq
                exact IRReaches.conseq (by sep_frame) (gt_b17 e w hrepack hbudP hbudS)))
        | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
      | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
    | _ => dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
  · cases v0 <;> cases v1 <;> cases v2 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)

end GtVDec

/-! ## 5. Pooled `.gib2` Zero-Excuse CLI Wrapper (`cli_spqr_recv_forged_no_excuse_of_nonProtocol`) -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

private theorem to_topApi {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) : ctx ⊢ SpqrTopApiCodeCtx pl :=
  Entails.trans (dup_ctx hctx hro) (by extract_loaded_ctx)

private theorem reserveStepPhys_mono {a b : Nat} (h : a ≤ b) :
    reserveStepPhys a ≤ reserveStepPhys b := by
  unfold reserveStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))) _)
      (Nat.le_max_right _ _)⟩

set_option maxHeartbeats 600000 in
/-- Zero-excuse (`0` `SampleNttExcuseCtx`, `0` ML-KEM) pooled `.gib2` `spqr::recv` contract
restricted to `spqrRecvTermForged`, matching `CliExtProtocol.spqr_recv_ok`. -/
public theorem cli_spqr_recv_forged_no_excuse_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid spqrRecvTermForged
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env : SpqrPoolEnv onExit pl ctx γ :=
    { hplM := hfull.mallocng
      muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2 _ hfull.cliAll hfull.extra.sym_errno
      auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
      pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
        (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
      randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
        (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
      rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
      secureByte := 0#8
      hplR := hfull.runtime
      hrt := nonProtocol_to_runtime hstat
      hm := hm }
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = RecvResultOwn := rfl
  rw [hvec, hres]
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
    SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
    (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        spqrRecvTermForged stBs msgBs ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0, m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
          VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, _, hmsg2m, hnoP, ⟨⟨pqrKey, hst_eq⟩, hmsg_eq⟩, hpa, hsa⟩ => ?_
  subst hst_eq; subst hmsg_eq
  change (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey).length ≤ 300000 at hst300k
  change Reaches onExit (pl.symAddr spqrRecvSym) _ _
  have hpa_pool : SPQR_RECV_POOL_PHYS ≤ pa := hpa
  have hsa_pool : SPQR_RECV_POOL_SLOTS ≤ sa := hsa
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
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg forgedPqRatchet ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let mOnce := mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  let mSha := mSharedSha env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have hspqr := nonProtocol_to_spqrFull hstat
  have hro := nonProtocol_to_spqrExtRo hstat
  have hchLoaded := chain_loaded_of_full hspqr
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr hro
  have dropCtx := spqrLoaded_to_protoDropCodeCtx hspqr
  have ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  have hmemset := cli_memset_of_nonProtocol (onExit := onExit) hfull hstat
  have hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat
  have hmemmove := cli_memmove_of_nonProtocol (onExit := onExit) hfull hstat .full
  have hcomp := LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok
    hfull i Q sp0 γ hstat hm
  have hde := dealloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
  have haz_shared := rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt
    hcalloc_c hallzerop_c hmemsetU gid0 ma0 m0 paFloor saFloor
  have haz_once : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec mOnce.Heap mOnce.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928) := fun a s =>
    abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl) (haz_shared a s) (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
  let hkdfOnce : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mOnce 4880 4928 1680 208 :=
    { shim_ok := shim_once_ok env
      alloc_ok := alloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
      alloc_zeroed_ok := haz_once
      dealloc_ok := hde
      memcpy_ok := memcpy_ctx_ok env
      memset_ok := hmemset
      compress_ok := fun pa' sa' stP blkP dq st bs =>
        abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa' sa' ∗ SpqrOnceStorageInv pl)
          (hcomp stP blkP dq st bs) (Nat.le_refl _)
          (fun _ => by dsimp only [sha256CompressSpec, mOnce, mSharedOnce_heap]; sep_perm)
          (fun _ _ => by dsimp only [sha256CompressSpec, mOnce, mSharedOnce_heap]; sep_perm) }
  let chainDepsOnce : ChainExtDeps onExit pl ctx realCrypto.F mOnce 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by decide) hfull.spqrFull.kdfAuth hkdfCtx hkdfOnce
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfOnce
      shim_ok := shim_once_ok env
      alloc_ok := alloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
      realloc_ok := realloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
      dealloc_ok := hde
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs
      memmove_ok := hmemmove }
  have hmSha : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
  have halSha : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec mSha.Heap mSha.Block a s 4880) :=
    fun a s => by
      have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmSha
      rw [mSharedSha_mallocStackNeed] at h; exact h
  have hdeSha : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) :=
    fun p r a s => by
      have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmSha
      rw [mSharedSha_freeStackNeed] at h; exact h
  have hreSha : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) :=
    fun p bs r a s => by
      have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hmSha
      rw [mSharedSha_reallocStackNeed] at h; exact h
  have hazSha : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928) := fun a s =>
    abiCallOk_frame_conseq (cliShaHwStorageInv pl) (haz_shared a s) (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
  let hkdfSha : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
    { shim_ok := shim_once_ok env, alloc_ok := halSha, alloc_zeroed_ok := hazSha
      dealloc_ok := hdeSha, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
      compress_ok := compress_mSharedSha_ok env (cliShaHwStorageInv pl) hcomp gid0 ma0 m0 paFloor saFloor }
  let chainDepsSha : ChainExtDeps onExit pl ctx realCrypto.F mSha 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by decide) hfull.spqrFull.kdfAuth hkdfCtx hkdfSha
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfSha
      shim_ok := shim_once_ok env, alloc_ok := halSha, realloc_ok := hreSha, dealloc_ok := hdeSha
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
  have hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + 208)
    (cliShaHwStorageInv pl) (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx (memcpy_ctx_ok env) hmemset hcomp
  let hdec_shared := spqr_decode_state_shared_sym_ok realCrypto.F realPqxdhPrims.K
    { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := hro,
      hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
    gid0 ma0 m0 paFloor saFloor
  let d : SpqrGtDeps realCrypto.F realPqxdhPrims.K onExit pl ctx mOnce :=
    { decodeSN := spqrDecodeStatePoolSN
      chainNewSN := 368 + (1232 + 208) + 4880 + 4960
      chainRecvKeySN := chainRecvKeyPoolSN (1232 + 208)
      chainIntoPbSN := 352 + 4880 + 1680
      encSN := pqRatchetEncodeStackNeed 4880
      dropPqSN := 96 + 1680
      decodePhys := spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K
      decodeSlots := spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K
      chainNewPhys := fun _ _ _ => chainNewPhysCost
      chainNewSlots := fun _ _ _ => chainNewSlotsCost
      chainRecvKeyPhys := chainRecvKeyPoolPhys
      chainRecvKeySlots := chainRecvKeyPoolSlots
      chainIntoPbPhys := fun ch => optAllocPhysCost (112 * ch.links.length)
      chainIntoPbSlots := fun ch => optAllocSlotsCost (112 * ch.links.length)
      encPhys := pqRatchetEncodePhysNeed
      encSlots := pqRatchetEncodeSlotsNeed
      chainIntoPb_phys_ge := fun _ => Nat.le_refl _
      memcpy_ok := memcpy_ctx_ok env
      decode_state_ok := fun vP srP dq bs pa' sa' => by
        refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)
          (hdec_shared vP srP dq bs pa' sa') (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
        · unfold spqrDecodeStateSpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block]; sep_perm
        · unfold spqrDecodeStateSpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa'' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa'' => ?_
          refine Entails.trans ?_ (sepExists_intro _ pa'')
          refine Entails.trans ?_ (sepExists_intro _ sa''); sep_perm
      chain_new_ok := chain_new_top_ok mOnce hfull.spqrFull hchLoaded chainDepsOnce
      chain_recv_key_ok := fun srP selfP ch ep idx pa' sa' => by
        refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
          (chain_recv_key_shared_ok realCrypto.F env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor
            hfull.spqrFull.chain hfull.spqrFull.rawVec
            (Entails.trans hspqr (by extract_loaded_ctx))
            (Entails.trans hspqr (by extract_loaded_ctx))
            (Entails.trans hspqr (by extract_loaded_ctx))
            hfull.spqrFull.kdfAuth.ven_cat_shim hfull.spqrFull.kdfAuth.ven_cat_alloc
            hfull.spqrFull.kdfAuth.ven_cat_mc0 hfull.spqrFull.kdfAuth.ven_cat_mc1
            (memcpy_ctx_ok env) chainDepsSha hhkdf_sha srP selfP ch ep idx pa' sa')
          (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
        · unfold chainRecvKeySpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm
        · unfold chainRecvKeySpec; dsimp only [mOnce, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa'' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa'' => ?_
          refine Entails.trans ?_ (sepExists_intro _ pa'')
          refine Entails.trans ?_ (sepExists_intro _ sa''); sep_perm
      chain_into_pb_ok := chain_into_pb_top_ok mOnce hfull.spqrFull hchLoaded 4880 1680
        (shim_once_ok env) (alloc_once_ok env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) hde
      encode_to_vec_ok := encode_to_vec_once_ok env (cliShaHwStorageInv pl) hfull.spqrFull hspqr gid0 ma0 m0 paFloor saFloor
      drop_pq_state_ok := fun p st pa' sa' =>
        drop_glue_pq_ratchet_state_pb_ok mOnce p st pa' sa' 1680 hfull.spqrFull.protoDrop dropCtx hde }
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by
    unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have hstk : gtStackNeed d ≤ cliProtocolOps.callStack := by
    dsimp only [gtStackNeed, gtMcs, d, spqrDecodeStatePoolSN, chainRecvKeyPoolSN,
      pqRatchetEncodeStackNeed, cliProtocolOps]
    decide
  have hbud : ∀ w : ForgedSpqrWitness realCrypto.F realPqxdhPrims.K pqrKey,
      d.decodePhys (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) +
        d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb +
        d.chainRecvKeyPhys w.ch0 0#64 0#32 + d.chainIntoPbPhys w.ch0 + d.encPhys w.stOut ≤ SPQR_SHARED_MARGINAL_PHYS ∧
      d.decodeSlots (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) +
        d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb +
        d.chainRecvKeySlots w.ch0 0#64 0#32 + d.chainIntoPbSlots w.ch0 + d.encSlots w.stOut ≤ SPQR_SHARED_MARGINAL_SLOTS := by
    intro w
    have hdecP : d.decodePhys (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) = 3500000 :=
      spqrDecodeStatePoolPhys_eq_of_tight _ _ (topStateTight_init _ _ .a2b pqrKey)
    have hdecS : d.decodeSlots (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqrKey) = 512 := rfl
    have hrkP : d.chainRecvKeyPhys w.ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_PHYS := by
      dsimp only [d, chainRecvKeyPoolPhys]; rw [w.hsmall]; rfl
    have hrkS : d.chainRecvKeySlots w.ch0 0#64 0#32 = CHAIN_RECV_KEY_POOL_SLOTS := by
      dsimp only [d, chainRecvKeyPoolSlots]; rw [w.hsmall]; rfl
    have hciP : d.chainIntoPbPhys w.ch0 = optAllocPhysCost 112 := by
      dsimp only [d]; rw [w.hlinks_len]
    have hciS : d.chainIntoPbSlots w.ch0 = optAllocSlotsCost 112 := by
      dsimp only [d]; rw [w.hlinks_len]
    have hout_len : (encodeState w.stOut).length ≤ 300000 :=
      Nat.le_trans (topStateTight_length_le _ _ w.htight_out) (by decide)
    have hencP : d.encPhys w.stOut ≤ reserveStepPhys 300000 :=
      Nat.le_trans (pqRatchetEncodePhysNeed_le_reserveStepPhys w.stOut) (reserveStepPhys_mono hout_len)
    have hencS : d.encSlots w.stOut ≤ 32 := pqRatchetEncodeSlotsNeed_le_32 w.stOut
    have hcnP : d.chainNewPhys w.vn.authKey .a2b (libsignalChainParams false).intoPb = chainNewPhysCost := rfl
    have hcnS : d.chainNewSlots w.vn.authKey .a2b (libsignalChainParams false).intoPb = chainNewSlotsCost := rfl
    have hboundP : 3500000 + chainNewPhysCost + CHAIN_RECV_KEY_POOL_PHYS +
        optAllocPhysCost 112 + reserveStepPhys 300000 ≤ SPQR_SHARED_MARGINAL_PHYS := by
      unfold chainNewPhysCost CHAIN_RECV_KEY_POOL_PHYS optAllocPhysCost
        reserveStepPhys SPQR_SHARED_MARGINAL_PHYS mallocPhysCost
        VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
        Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      decide
    have hboundS : 512 + chainNewSlotsCost + CHAIN_RECV_KEY_POOL_SLOTS +
        optAllocSlotsCost 112 + 32 ≤ SPQR_SHARED_MARGINAL_SLOTS := by
      unfold chainNewSlotsCost CHAIN_RECV_KEY_POOL_SLOTS optAllocSlotsCost
        SPQR_SHARED_MARGINAL_SLOTS mallocSlotsCost
        VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
      decide
    rw [hdecP, hcnP, hrkP, hciP, hdecS, hcnS, hrkS, hciS]
    exact ⟨by omega, by omega⟩
  have hcall := spqr_recv_forged_sym_ok realCrypto.F realPqxdhPrims.K mOnce d pqrKey
    stPtr msgPtr sretPtr dqSt dqMsg emp SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    hfull.spqrFull.topApi (to_topApi hspqr hro) hmax hbud
    rb cap hsp (Nat.le_trans hstk hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mOnce, mSharedOnce_heap, mSharedOnce_block,
      m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mOnce, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpqrGt
