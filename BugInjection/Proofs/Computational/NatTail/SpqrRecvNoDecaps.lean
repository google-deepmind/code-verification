/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import GeneratedLean.SpqrAtoms
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.KdfPure
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfAuth
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.ChainNew
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.MsgDeserialize
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoDropStates
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.InitApiInner
import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApi
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc2
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c
import LibsignalBinary.Proofs.Spqr.PoolAlloc3d
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f
import LibsignalBinary.Proofs.Spqr.PoolAlloc3g
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a

/-!
# Zero-Excuse Pooled `spqr::recv` on Initial `.a2b` `KeysUnsampled` States (`NatTail.SpqrRecvNoDecaps`)

Proves `cli_spqr_recv_noDecaps_of_nonProtocol`: a pooled `.gib2` `spqr::recv` contract matching
`Cli.ExtDepsProtocol3.spqrRecvSpec` on `SpqrRecvNoDecapsDom` (`initPbA` state + `[1, 1, 0, 0]`
message) with **zero `SampleNttExcuseCtx`** and **zero `mlkem768_decapsulate` dependency**.

On `SpqrRecvNoDecapsDom`, `States::recv` executes only the 0-allocation, 1-callee (`memcpy`)
`KeysUnsampled` (`msg.epoch ≤ s.uc.epoch`) arm (`blk 0 → 1 → 68 → 163 → 166`). Every other
`(st, msg)` branch is given `statesRecvPhys := MAX_MALLOC_REQ + 1`, discharged vacuously via
`mSharedOnce_heap_le_max`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp StackBelow emp
  pers_dup ptsTo ptsToU8 ptsToU64 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn bupd_intro emp_sepConj sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef RelocSite)
open VDec.IR (IRFn CalleeEnv IRCallSpec IRReaches AllocaId AllocaBaseOk Val Ty allocasUninit)
open VDec.Lift (
  FnMachCFG FnHints FnBlockInHint FrameLayout FnAbiBridge
  CalleeAbiEnvTail calleeEnvOfList calleeAbiEnvTail_ofList calleeEntryOkTail_data
  calleeEntryOk_abi abiCallSpec checkFnDecompiled_withMaxCalleeStack
  allBlockIn64_withMaxCalleeStack liftFnAtom_sound_alloca_tail valsMatchEntryLocs
)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface
  freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec rustAllocSym rustAllocZeroedSym
  rustDeallocSym rustReallocSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain Direction Epoch EpochSecret Message MlKem PqRatchetState States V1State
  Version pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (spqrDecodeState)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full panicHookExtraPlacement_of_full
  nonProtocol_to_runtime nonProtocol_to_wire nonProtocol_to_panicHook nonProtocol_to_spqrFull
  nonProtocol_to_spqrExtRo nonProtocol_to_calloc_allzerop
  cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol cli_memmove_of_nonProtocol
  cli_memmove_in_buf_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt (
  fmtInnerU8Phys fmtInnerU8Slots alloc_fmt_format_inner_u8_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (allocCliWriteStrStack)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_sha256_compress_spqr_ok)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn MessageOwn extFormatInnerSym extMemcpySym
  extMemsetSym spqrRecvSym spqrStatesIntoPbSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement spqrLoaded_to_kdfAuthCodeCtx
  spqrLoaded_to_protoDropCodeCtx spqrLoaded_to_recvCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps authNewPhysNeed authNewSlotsNeed auth_from_pb_call_ok
  hkdf_to_slice_chain_ok slice_concat2_chain_ok
)
open LibsignalBinary.Proofs.Spqr.KdfAuth (auth_new_for_init_deps_ok)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps drop_opt_chain_pb_ok)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainNew (chainFromPhysCost chainFromSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (drop_slice_epoch_pb_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  allocFmtFormatInnerU8Spec messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.MsgDeserialize (spqr_message_deserialize_atom_ct1AckByte_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoDropStates (
  drop_glue_poly16_ok drop_glue_poly_encoder_ok drop_glue_unchunked_ct1_sent_ok
  drop_glue_unchunked_ek_sent_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (
  drop_glue_pb_unchunked_ct1_sent_ek_received_ok drop_glue_proto_poly_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok drop_glue_states_ok)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn StatesOwn polyDecoderFromPbCallSpec polyEncoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps inlineAuthPhysCost inlineAuthSlotsCost
  optAllocPhysCost optAllocSlotsCost polyDecoderFromPbAtom polyEncoderFromPbAtom
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (
  statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrInitApiDeps SpqrMaxLogOffCtx initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed
)
open LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn spqrRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvSymSigsPrefix statesRecvEntryLocs
  ByteVecTail spqrByteVecOwn_unpack spqrByteVecOwn_pack
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  EpilogueOut epilogue_optEs_none epilogue_tail864
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiCodeCtx chainRecvKeySpec msgDeserializeAtom)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvPhysNeed recvSlotsNeed recvStackNeed
)
open LibsignalBinary.Proofs.Spqr.TopApi (spqr_recv_sym_ok)
open LibsignalBinary.Proofs.Spqr.Top (states_from_pb_heapMax_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  chainRecvKeyPoolPhys chainRecvKeyPoolSN chainRecvKeyPoolSlots
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (chain_recv_key_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  SpqrPooledSiblingDeps abiCallOk_frame_conseq compress_mSharedSha_ok
  drop_glue_opt_pq_inner_pb_once_ok hkdf_to_slice_sha_chain_ok
  mSharedOnce mSharedOnce_block mSharedOnce_freeStackNeed mSharedOnce_heap
  mSharedOnce_heap_le_init mSharedOnce_heap_le_max mSharedOnce_mallocStackNeed
  mSharedOnce_reallocStackNeed mSharedSha mSharedSha_block mSharedSha_freeStackNeed
  mSharedSha_heap mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed
  calloc_mShared_ok rust_alloc_zeroed_callout_mShared_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (
  chain_add_epoch_top_ok chain_from_pb_top_ok chain_from_top_ok chain_into_pb_top_ok
  chain_new_top_ok drop_chain_top_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  init_inner_code_of_full chain_loaded_of_full chain_code_of_full
  shim_once_ok alloc_once_ok dealloc_once_ok realloc_once_ok memcpy_ctx_ok
  decode_state_once_ok encode_to_vec_once_ok states_into_pb_once_ok
  poly_enc_from_pb_once_ok poly_dec_from_pb_once_ok
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (initPbA)

/-! ## 1. Domain Predicate (`SpqrRecvNoDecapsDom`) -/

/-- Valid zero-decaps `spqr::recv` input domain: an initial `.a2b` `initPbA` state paired with
the 4-byte `version = 1, epoch = 1, index = 0, payload = .none` SPQR message. -/
@[expose] def SpqrRecvNoDecapsDom (stBs msgBs : List (BitVec 8)) : Prop :=
  ∃ ak rk mk : List (BitVec 8),
    ak.length = 32 ∧ rk.length = 32 ∧ mk.length = 32 ∧
    stBs.isEmpty = false ∧
    spqrDecodeState stBs = .ok (pbToPqRatchetState (initPbA ak rk mk)) ∧
    msgBs = [1#8, 1#8, 0#8, 0#8]

/-! ## 2. Minimal 1-Callee (`memcpy`) `States::recv` Contract for `KeysUnsampled` (`msg.epoch ≤ s.uc.epoch`) -/

private def kuCalleeSpecs : List (IRCallSpec → Prop) :=
  [ fun _ => False, fun _ => False, fun _ => False,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False ]

private def kuCalleeEnv (pl : LinkPlacement) (symSigs : List (TargetRef × Nat × Nat)) : CalleeEnv :=
  calleeEnvOfList pl symSigs kuCalleeSpecs

private theorem kuCalleeEnv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq bs))
    (symSigs : List (TargetRef × Nat × Nat))
    (hsigs : symSigs.take 23 = statesRecvSymSigsPrefix)
    (hnoVen : ∀ (sym : TargetRef) (r : RelocSite),
      r ∈ statesRecvAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt statesRecvAtom.id r.offset = none) :
    CalleeAbiEnvTail onExit statesRecvAtom pl ctx 16 (0x10a0 + 16)
      symSigs (kuCalleeEnv pl symSigs) [1] := by
  have hsig3 : symSigs[3]? = statesRecvSymSigsPrefix[3]? := by
    have h1 := congrArg (fun l => l[3]?) hsigs
    simpa [List.getElem?_take_of_lt (by decide : 3 < 23)] using h1
  refine calleeAbiEnvTail_ofList fun i P hP => ?_
  dsimp only [kuCalleeSpecs] at hP
  match i with
  | 3 =>
    cases hP
    exact (calleeEntryOk_abi (symSigs := symSigs) (symId := 3) (symName := extMemcpySym)
      (argCount := 3) (retCount := 1) (sretSyms := [1])
      (hsig := hsig3) (hnoVen := hnoVen _)
      (hok := fun _ ⟨dq, bs, heq⟩ =>
        ⟨_, heq, {}, by dsimp only [memcpyUninitSpec]; exact Nat.zero_le _, hmcpy dq bs⟩)).toTail
      (Nat.le_add_left _ _)
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 =>
    cases hP
    exact calleeEntryOkTail_data
  | _ + 23 => cases hP

private theorem ku_lift_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq bs))
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + 16)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab →
      IRReaches spqrStatesRecvIR (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel))
      (Entails.trans (LibsignalBinary.Proofs.Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds
        (atom := statesRecvJtAtom)) (AtomSep.sepConj_elim_right _ _))
  let hints' : FnHints :=
    { spqrStatesRecvHints with layout := { spqrStatesRecvHints.layout with maxCalleeStack := 16 } }
  let abiSpecJt : AbiSpec :=
    { stackNeed := abiSpec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗ abiSpec.pre rb
      post := abiSpec.post }
  let irSpec : IRCallSpec :=
    { pre := fun args =>
        match args with
        | [.i64 x0, .i64 x1, .i64 x2, .v128 _, .v128 _] =>
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 }
        | _ => ⌜False⌝
      post := fun _ _ => abiSpec.post {} {} }
  have hcallees : CalleeAbiEnvTail onExit statesRecvAtom pl ctx 16 (hints'.layout.frameSize + 16)
      spqrStatesRecvMachCFG.symSigs (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs)
      spqrStatesRecvMachCFG.sretSyms :=
    kuCalleeEnv_ok hmcpy spqrStatesRecvMachCFG.symSigs (by decide)
      (fun _ r hr hk ht => spqrStatesRecv_noVen pl hpl.ven_states_recv r hr hk ht)
  have hbridge : FnAbiBridge hints'
      (spqrStatesRecvHints.blockIns[spqrStatesRecvMachCFG.entry]?.get (by decide))
      irSpec abiSpecJt :=
    { stackEq := hstack
      pre_ok := fun rb0 => by
        let args : List Val :=
          [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .v128 rb0.simd.v2, .v128 rb0.simd.v3]
        refine Entails.trans ?_ (sepExists_intro _ args)
        have hmatch : valsMatchEntryLocs rb0
            (spqrStatesRecvHints.blockIns[spqrStatesRecvMachCFG.entry]?.get (by decide)).ssaLocs
            args := by
          change valsMatchEntryLocs rb0 statesRecvEntryLocs args
          exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
        refine pure_sepConj_intro_left hmatch ?_
        dsimp only [abiSpecJt, irSpec, args]; rw [hpre_args rb0]; exact Entails.rfl
      post_ok := fun rb0 rb' _ _ _ _ _ => by
        dsimp only [abiSpecJt, irSpec]; rw [hpost_indep rb0 rb']; exact Entails.rfl }
  have hir : VDec.IR.IRFnOkAlloca spqrStatesRecvIR
      (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs) irSpec := by
    intro ab args hab
    have hallocas : spqrStatesRecvIR.allocas = [4064] := rfl
    rw [hallocas] at hab ⊢
    dsimp only [allocasUninit]
    have hfalse : ∀ {vs : List Val}, irSpec.pre vs = ⌜False⌝ →
        IRReaches spqrStatesRecvIR (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs) ab
          (fun retVals => irSpec.post vs retVals ∗ ptsToUninit (ab 0) 4064 ∗ emp) 0 vs
          (irSpec.pre vs ∗ ptsToUninit (ab 0) 4064 ∗ emp) (tailPost := irSpec.post vs) := by
      intro vs hEq; rw [hEq]; exact VDec.IR.IRReaches.pure_left False.elim
    match args with
    | [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3] =>
      exact VDec.IR.IRReaches.conseq (by dsimp only [irSpec]; sep_perm) (hok ab x0 x1 x2 v2 v3 hab)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact hfalse (by simp [irSpec])
    | [.i32 _, _, _, _, _] | [.v128 _, _, _, _, _] | [.flags _, _, _, _, _]
    | [.i64 _, .i32 _, _, _, _] | [.i64 _, .v128 _, _, _, _] | [.i64 _, .flags _, _, _, _]
    | [.i64 _, .i64 _, .i32 _, _, _] | [.i64 _, .i64 _, .v128 _, _, _] | [.i64 _, .i64 _, .flags _, _, _]
    | [.i64 _, .i64 _, .i64 _, .i32 _, _] | [.i64 _, .i64 _, .i64 _, .i64 _, _] | [.i64 _, .i64 _, .i64 _, .flags _, _]
    | [.i64 _, .i64 _, .i64 _, .v128 _, .i32 _] | [.i64 _, .i64 _, .i64 _, .v128 _, .i64 _] | [.i64 _, .i64 _, .i64 _, .v128 _, .flags _] =>
      exact hfalse (by simp [irSpec])
  have hcall := liftFnAtom_sound_alloca_tail statesRecvAtom spqrStatesRecvMachCFG hints'
    spqrStatesRecvIR (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs)
    irSpec abiSpecJt (spqrStatesRecvHints.blockIns[spqrStatesRecvMachCFG.entry]?.get (by decide))
    hcode
    (checkFnDecompiled_withMaxCalleeStack 16 spqrStatesRecv_decompiled)
    (allBlockIn64_withMaxCalleeStack 16 spqrStatesRecv_all64)
    (by decide) hcallees hbridge hir
    (halign := by decide)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  intro rb cap hsp hneed
  refine Reaches.mono_pre ?_ (hcall rb cap hsp hneed)
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono_right _ hjt_pts
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  dsimp only [abiSpecJt]; sep_perm

set_option maxHeartbeats 1200000 in
private theorem ku_epilogue_163_ok {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpost :
      (EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
        p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
        p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
        w400 w408 w416 w424 w480 b432 b448 b496 b880 ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs) ab
      post 163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗ ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗ frame)
      (tailPost := tailPost) := by
  have ⟨_, _, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  ir_sep_rw [ptsToUninit_split2 (outPtr + 512#64) 376 72 (by decide)]
  have h1 : (outPtr + 512#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := outPtr) (n1 := 512) (n2 := 376) (by omega)
  have h2 : (ab 0 + 496#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega)
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full b496)) with rvMc
  rotate_left 1
  · exact ⟨.full, b496, rfl⟩
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 3168]
  refine VDec.IR.IRReaches.bupd (Entails.trans ?_ hpost) ?_
  · simp only [EpilogueOut, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd,
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b880.length),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b432.length),
      List.drop_zero, List.take_of_length_le (by omega : b880.length ≤ 16),
      List.take_of_length_le (by omega : b432.length ≤ 16)]
    sep_cancel
  · ir_enter; ir_ret

private theorem ku_epilogueOut_collapse864 (block : BitVec 64 → Nat → SepProp)
    {outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64} {b432 b448 b496 b880 : List (BitVec 8)}
    (hbnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16) :
    EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 vecNoneNicheWord
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 ⊢
      (∃ₛ t864 : List (BitVec 8), ⌜t864.length = 864⌝ ∗
        ptsToU64 outPtr .full p3 ∗ ptsToU64 (outPtr + 8#64) .full p4 ∗
        ptsToU64 (outPtr + 0x10#64) .full w424 ∗ ptsToU64 (outPtr + 0x18#64) .full p2 ∗
        ptsToU64 (outPtr + 0x20#64) .full p5 ∗ ptsTo (outPtr + 0x28#64) .full (leBytes128 p6) ∗
        ptsToU64 (outPtr + 0x38#64) .full p7 ∗ ptsTo (outPtr + 0x40#64) .full t864 ∗
        OptEpochSecretOwn block (outPtr + 0x3a0#64) .full none) := by
  unfold EpilogueOut
  have hopt := epilogue_optEs_none block outPtr p35 b432 hbnd h432
  have ht := epilogue_tail864 outPtr w408 p10 p12 w416 w400 p34 p35 p1 w480
    p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
    b880 b496 b448 h880 h496 h448
  refine Entails.trans (sepConj_mono
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ht))))))) hopt) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun t864 => Entails.trans ?_ (sepExists_intro _ t864)
  sep_cancel

set_option maxHeartbeats 1200000 in
private theorem states_recv_keysUnsampled_le_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hmcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq bs))
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (pa sa : Nat)
    (hle_ep : msg.epoch ≤ s.uc.epoch) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        (.keysUnsampled s) msg emp emp pa sa 0 0 (0x10a0 + 16)) := by
  refine AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.StatesRecvDefs.statesRecvSpec F K m.Heap m.Block
      outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg emp emp pa sa 0 0 (0x10a0 + 16))
    (Nat.le_refl _) (fun _ => by
      dsimp only [statesRecvCt1AckByteSpec, LibsignalBinary.Proofs.Spqr.StatesRecvDefs.statesRecvSpec]
      sep_rw [LibsignalBinary.Proofs.Spqr.MsgCodecDefs.messageOwnCt1AckByte_to_MessageOwn msgPtr dqMsg msg]
      sep_perm)
    (fun _ _ => Entails.rfl) ?_
  refine ku_lift_abi hmcpy hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvDefs.statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, _, _, hout_bnd, _, _, _, _, _, hmsg_bnd, _, _, _⟩
  subst x0 x1 x2
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
  have hmsg_open : MessageOwn msgPtr dqMsg msg =
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
        (match msg.payload with
        | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
        | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
        | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)) := rfl
  ir_sep_rw [hmsg_open]
  ir_exists tail864; ir_pure_left ⟨_, htail864⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64) s.uc.auth.rootKey)
    as [rkCap, rkPtr, hrk_bnd, hrk_le, hrk_cap, hrk_nn, hrk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 24#64) s.uc.auth.macKey)
    as [mkCap, mkPtr, hmk_bnd, hmk_le, hmk_cap, hmk_nn, hmk_buf]
  have hjt : (kuCalleeEnv pl spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter; ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 0, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 0 (by omega)]
  ir_switch (0#64); ir_enter; ir_steps
  ir_branch_bv hle
  · have hrecv : States.recv K (.keysUnsampled s) msg = .ok { key := none, state := .keysUnsampled s } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt; simp only [decide_eq_true_eq] at hle; omega
    rw [hrecv]
    have hmk16 :
        (ptsToU64 (selfPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
          ptsToU64 (selfPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length)) =
          ptsTo (selfPtr + 0x28#64) .full
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      have h1 : (8#64 : BitVec 64) + (24#64 + 8#64) = 0x28#64 := by decide
      have h2 : (8#64 : BitVec 64) + (24#64 + 16#64) = 0x30#64 := by decide
      rw [h1, h2]
      exact LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_join_u64 selfPtr mkPtr (by decide) (by simp)
    ir_sep_rw [hmk16]; ir_enter; ir_steps; ir_undefs
    ir_alloca_split (ab 0) [400, 8, 8, 8]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 3168]
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 408#64) b408 hb408
    ir_materialize_uninit (ab 0 + 416#64) b416 hb416
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    have h8eq : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 8 →
        ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := fun p bs hbs => by
      change _ = ptsTo _ _ (leBytes64 _)
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    ir_sep_rw [h8eq (ab 0 + 400#64) b400 hb400, h8eq (ab 0 + 408#64) b408 hb408,
      h8eq (ab 0 + 416#64) b416 hb416, h8eq (ab 0 + 480#64) b480 hb480]
    ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 16, 8, 864]
    refine VDec.IR.IRReaches.conseq ?_
      (ku_epilogue_163_ok ab hab _ _
        (ptsToUninit selfPtr 928 ∗
          ptsTo rkPtr .full s.uc.auth.rootKey ∗
          ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length ∗
          ptsTo mkPtr .full s.uc.auth.macKey ∗
          ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗
          (match msg.payload with
          | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap pa sa ∗ emp)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b400 0) (word64OfBytesLE b408 0) (word64OfBytesLE b416 0) rkPtr (word64OfBytesLE b480 0)
        b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      sep_cancel
    · refine Entails.trans (sepConj_mono_left _
        (ku_epilogueOut_collapse864 m.Block hout_bnd hb432 hb448 hb496 hb880)) ?_
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun t864 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜t864.length = 864⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ht864_len => ?_
      dsimp only [StatesRecvResultOwn, StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
      have hmk_split :
          ptsTo (outPtr + 0x28#64) .full
            (leBytes128 (word128OfBytesLE (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0)) =
            (ptsToU64 (outPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
              ptsToU64 (outPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
          List.take_of_length_le (by simp)]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
        have h1 : (8#64 : BitVec 64) + (24#64 + 8#64) = 0x28#64 := by decide
        have h2 : (8#64 : BitVec 64) + (24#64 + 16#64) = 0x30#64 := by decide
        rw [h1, h2]
        exact (LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_join_u64 outPtr mkPtr (by decide) (by simp)).symm
      have hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗
            (match msg.payload with
            | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
            | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
            | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)) ⊢
            MessageOwn msgPtr dqMsg msg := by
        rw [hmsg_open]; exact pure_sepConj_intro_left hmsg_bnd Entails.rfl
      have hrk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)) hrk_le hrk_cap hrk_nn hrk_buf
      have hmk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap s.uc.auth.macKey
        (by rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
            exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
        hmk_le hmk_cap hmk_nn hmk_buf
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      rw [hmk_split]
      have hro_drop : ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢ emp := by
        rw [← emp_sepConj (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)]
        exact AtomSep.sepConj_elim_left _ _
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceZeroExtend] at hmk_pack hrk_pack ⊢
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (sepExists_intro _ t864))))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨by omega, ht864_len⟩ Entails.rfl))))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (sepConj_mono_right _ (sepConj_mono_left _
          (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))
            (sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) Entails.rfl))))))))
      sep_rw [hmsg_close, hro_drop, hrk_pack, hmk_pack]; sep_cancel
  · exfalso
    simp only [decide_eq_false_iff_not, BitVec.le_def] at hle hle_ep
    omega

private def noDecapsStatesRecvPhys (F : ShaCompress) :
    States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  | .keysUnsampled s, msg => if msg.epoch ≤ s.uc.epoch then 0 else MAX_MALLOC_REQ + 1
  | _, _ => MAX_MALLOC_REQ + 1

private theorem states_recv_noDecaps_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hmcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq bs))
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (hheapMax : ∀ pa sa, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat)
    (_hwf : StatesWf st) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        pa sa (noDecapsStatesRecvPhys F st msg) 0 (0x10a0 + 16)) := by
  have hfalse : noDecapsStatesRecvPhys F st msg = MAX_MALLOC_REQ + 1 →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
          pa sa (noDecapsStatesRecvPhys F st msg) 0 (0x10a0 + 16)) := by
    intro hmax rb cap _ _
    dsimp only [statesRecvCt1AckByteSpec]; rw [hmax]
    refine Reaches.mono_pre (P' := ⌜MAX_MALLOC_REQ + 1 ≤ pa⌝ ∗ ⌜pa ≤ MAX_MALLOC_REQ⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit outPtr 0x3c0 ∗
        StatesOwn m.Block selfPtr .full st ∗
        LibsignalBinary.Proofs.Spqr.MsgCodecDefs.MessageOwnCt1AckByte msgPtr dqMsg msg ∗ emp)) ?_
      (Reaches.pure_left fun h1 => Reaches.pure_left fun h2 => absurd (Nat.le_trans h1 h2) (by omega))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Entails.rfl)))) ?_
    sep_rw [hheapMax pa sa]; sep_perm
  cases st with
  | keysUnsampled s =>
    by_cases hle : msg.epoch ≤ s.uc.epoch
    · have h0 : noDecapsStatesRecvPhys F (.keysUnsampled s) msg = 0 := by
        simp [noDecapsStatesRecvPhys, hle]
      rw [h0]
      exact states_recv_keysUnsampled_le_ok hmcpy hctx hpl outPtr selfPtr msgPtr dqMsg s msg pa sa hle
    · exact hfalse (by simp [noDecapsStatesRecvPhys, hle])
  | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | noHeaderReceived _
  | headerReceived _ | ct1Sampled _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
    exact hfalse rfl

/-! ## 3. Zero-Excuse `SpqrTopApiDeps` & Pooled `spqr::recv` Contract -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) :
    ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

private def noDecapsPoolEnv {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng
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
  hm := hm

private noncomputable def noDecapsSiblingDeps {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    SpqrPooledSiblingDeps (noDecapsPoolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let env := noDecapsPoolEnv hfull i Q sp0 γ hstat hm
  let hspqr := nonProtocol_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol hfull hstat
  let hmemmoveB := cli_memmove_in_buf_of_nonProtocol hfull hstat
  { decodeSN := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSN
    decodePhys := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K
    decodeSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K
    encodeBytesSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN
    encodeBytesPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys
    encodeBytesSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots
    addChunkSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSN
    addChunkPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolPhys
    addChunkSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSlots
    decodedMsgSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32
    decodedMsgPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys
    decodedMsgSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots
    encFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN
    encFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys
    encFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots
    decFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN
    decFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys
    decFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots
    encIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSN
    encIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys
    encIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots
    decIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSN
    decIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys
    decIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots
    decode_state_shared_ok := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqr_decode_state_shared_sym_ok
      realCrypto.F realPqxdhPrims.K
      { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := nonProtocol_to_spqrExtRo hstat,
        hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
    poly_encode_bytes_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3b.poly_encode_bytes_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr
    poly_add_chunk_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3c.poly_add_chunk_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemmoveB
    poly_decoded_msg_once_ok := fun g m1 m2 pf sf selfP srP dqD dec optMsg pa sa =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.poly_decoded_msg_mSharedOnce_sha_ok env (cliShaHwStorageInv pl)
        g m1 m2 pf sf selfP srP dqD dec optMsg pa sa _ _ _
        (LibsignalBinary.Proofs.Spqr.PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok env g m1 m2 pf sf
          hfull.spqrFull hspqr hmemsetU hmemmoveB (pl.symAddr "__aarch64_have_lse_atomics") lseFlag 32 hlse
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes.cli_spqrCpuInitDeps_of_nonProtocol hfull i Q sp0 γ .discarded lseFlag hstat hm)
          selfP srP dqD dec optMsg pa sa)
    poly_enc_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e.poly_encoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_dec_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f.poly_decoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_enc_into_pb_shared_ok := fun g m1 m2 pf sf oP sP enc pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_encoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP enc pa sa
    poly_dec_into_pb_shared_ok := fun g m1 m2 pf sf oP sP dec pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_decoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP dec pa sa }

private noncomputable def mkTopApiDepsNoDecaps
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrTopApiDeps realCrypto.F realPqxdhPrims.K (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)
      pl ctx (mSharedOnce (noDecapsPoolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let env := noDecapsPoolEnv hfull i Q sp0 γ hstat hm
  let sib := noDecapsSiblingDeps hfull i Q sp0 γ lseFlag hstat hlse hm
  let shaInv := cliShaHwStorageInv pl
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let mSha := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
  let hpl := hfull.spqrFull
  let hctx := nonProtocol_to_spqrFull hstat
  let hro := nonProtocol_to_spqrExtRo hstat
  let ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  let hmemset := cli_memset_of_nonProtocol hfull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat
  let hmemmove := cli_memmove_of_nonProtocol hfull hstat .full
  let hcomp := cli_sha256_compress_spqr_ok hfull i Q sp0 γ hstat hm
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let hheapMax := mSharedOnce_heap_le_max env shaInv gid0 ma0 m0 paFloor saFloor
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hchLoaded := chain_loaded_of_full hctx
  let hchCode := chain_code_of_full hctx
  let halZeroedShared : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) :=
    rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c hmemsetU gid0 ma0 m0 paFloor saFloor
  let halZeroedOnce : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928) := fun pa sa =>
    abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) (halZeroedShared pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
  let kdfDeps : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx m 4880 4928 1680 208 :=
    { shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
      alloc_zeroed_ok := halZeroedOnce, dealloc_ok := hde, memcpy_ok := memcpy_ctx_ok env
      memset_ok := hmemset
      compress_ok := fun pa sa stPtr blkPtr dq st bs =>
        abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗ SpqrOnceStorageInv pl)
          (hcomp stPtr blkPtr dq st bs) (Nat.le_refl _)
          (fun _ => by dsimp only [sha256CompressSpec, m, mSharedOnce_heap]; sep_perm)
          (fun _ _ => by dsimp only [sha256CompressSpec, m, mSharedOnce_heap]; sep_perm) }
  let fromPbDeps : SpqrStatesFromPbDeps realCrypto.F onExit pl ctx m :=
    { allocSN := 4880, deallocSN := 1680
      authPhysNeed := inlineAuthPhysCost, authSlotsNeed := inlineAuthSlotsCost
      authStackNeed := 64 + 4880, auth_phys_ge := fun _ => Nat.le_refl _
      encPhysNeed := sib.encFromPbPhys, encSlotsNeed := sib.encFromPbSlots, encStackNeed := sib.encFromPbSN
      decPhysNeed := sib.decFromPbPhys, decSlotsNeed := sib.decFromPbSlots, decStackNeed := sib.decFromPbSN
      dropPoly16SN := 32 + 1680, dropPolyEncSN := 32 + 1680, dropProtoEncSN := 48 + 1680
      dropCt1SentSN := 32 + 1680, dropEkSentSN := 32 + 1680, dropPbCt1EkSN := 32 + 1680
      shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
      dealloc_ok := hde, memcpy_ok := memcpy_ctx_ok env
      auth_from_pb_ok := fun oP pP dq a pa sa hrk hmk =>
        auth_from_pb_call_ok hpl.kdfAuth kdfCtx kdfDeps oP pP dq a pa sa hrk hmk (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      poly_enc_from_pb_ok := poly_enc_from_pb_once_ok env sib gid0 ma0 m0 paFloor saFloor
      poly_dec_from_pb_ok := poly_dec_from_pb_once_ok env sib gid0 ma0 m0 paFloor saFloor
      drop_poly16_polys_ok := fun p ps pa sa h => drop_glue_poly16_ok m p ps pa sa 1680 h hpl.protoDrop dropCtx hde
      drop_poly_enc_ok := fun p e pa sa => drop_glue_poly_encoder_ok m p e pa sa 1680 hpl.protoDrop dropCtx hde
      drop_proto_poly_enc_ok := fun p e pa sa => drop_glue_proto_poly_encoder_ok m p e pa sa 1680 hpl.protoDrop dropCtx hde
      drop_ct1_sent_ok := fun p u pa sa => drop_glue_unchunked_ct1_sent_ok m p u pa sa 1680 hpl.protoDrop dropCtx hde
      drop_ek_sent_ok := fun p u pa sa => drop_glue_unchunked_ek_sent_ok m p u pa sa 1680 hpl.protoDrop dropCtx hde
      drop_pb_ct1_ek_ok := fun p u pa sa => drop_glue_pb_unchunked_ct1_sent_ek_received_ok m p u pa sa 1680 hpl.protoDrop dropCtx hde }
  let initDeps : SpqrInitApiDeps realCrypto.F onExit pl ctx m :=
    { allocSN := 4880, authNewSN := 96 + Nat.max 4928 (Nat.max (1392 + 4880 + 4928 + 208 + 1680) 1680)
      intoPbSN := statesIntoPbStackNeed sib.encIntoPbSN sib.decIntoPbSN 4880 1680
      encSN := pqRatchetEncodeStackNeed 4880, dropPqSN := 96 + 1680
      authNewPhys := authNewPhysNeed, authNewSlots := authNewSlotsNeed
      intoPbPhys := statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys
      intoPbSlots := statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots
      encPhys := pqRatchetEncodePhysNeed, encSlots := pqRatchetEncodeSlotsNeed
      shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
      memcpy_ok := memcpy_ctx_ok env
      auth_new_ok := auth_new_for_init_deps_ok hpl.kdfAuth kdfCtx kdfDeps
        (mSharedOnce_heap_le_init env shaInv gid0 ma0 m0 paFloor saFloor) (Nat.le_refl _) (Nat.le_refl _)
      states_into_pb_ok := fun sP srP st pa sa _ _ _ _ => states_into_pb_once_ok env hpl hctx sib gid0 ma0 m0 paFloor saFloor sP srP st pa sa
      encode_to_vec_ok := fun oP sP dq st pa sa _ _ _ _ => encode_to_vec_once_ok env shaInv hpl hctx gid0 ma0 m0 paFloor saFloor oP sP dq st pa sa
      drop_pq_state_ok := fun p st pa sa _ _ => drop_glue_pq_ratchet_state_pb_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde }
  let chainDeps : ChainExtDeps onExit pl ctx realCrypto.F m 4976 (1232 + 208) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by decide) hpl.kdfAuth kdfCtx kdfDeps
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hpl.kdfAuth kdfCtx kdfDeps
      shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
      realloc_ok := realloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
      dealloc_ok := hde, memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
  let fmtOnce : ∀ argsPtr valPtr sretFmtPtr val pa sa,
      AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
        (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id)
          argsPtr valPtr sretFmtPtr .full val pa sa fmtInnerU8Phys fmtInnerU8Slots 16384) :=
    fun argsPtr valPtr sretFmtPtr val pa sa => by
      have hms := SpqrPoolEnv.mShared_mallocStackNeed env gid0 ma0 m0 paFloor saFloor
      have hrs := SpqrPoolEnv.mShared_reallocStackNeed env gid0 ma0 m0 paFloor saFloor
      have hfmt := alloc_fmt_format_inner_u8_ok (env.mShared gid0 ma0 m0 paFloor saFloor)
        argsPtr valPtr sretFmtPtr .full val pa sa 16384
        (by dsimp only [LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Stack, allocCliWriteStrStack]; rw [hms, hrs]; decide)
        ⟨by rw [hrs]; decide, by rw [hms, hrs]; decide⟩ hplRtFmt hrt hfull.panicHook
        (panicHookExtraPlacement_of_full hfull) env.hrt hctxRtFmt (nonProtocol_to_panicHook hstat)
        (Entails.trans hctx (by extract_loaded_ctx)) (env.hmShared gid0 ma0 m0 paFloor saFloor)
      refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) hfmt (Nat.le_refl _)
        (fun _ => by dsimp only [allocFmtFormatInnerU8Spec, m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
        (fun _ _ => by
          dsimp only [allocFmtFormatInnerU8Spec, m, mSharedOnce_heap, mSharedOnce_block]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun fb => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          refine Entails.trans ?_ (sepExists_intro _ fb)
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
  let chainRecvKeyOk : ∀ sretPtr selfPtr ch ep idx pa sa,
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeySpec realCrypto.F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx)
          (chainRecvKeyPoolSN (1232 + 208))) :=
    fun sretPtr selfPtr ch ep idx pa sa => by
      have hmS : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
      have hal : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec mSha.Heap mSha.Block a s 4880) :=
        fun a s => by have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmS; rw [mSharedSha_mallocStackNeed] at h; exact h
      have hdeS : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) :=
        fun p r a s => by have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmS; rw [mSharedSha_freeStackNeed] at h; exact h
      have hreS : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) :=
        fun p bs r a s => by have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hmS; rw [mSharedSha_reallocStackNeed] at h; exact h
      have hazS : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928) :=
        fun a s => abiCallOk_frame_conseq shaInv (halZeroedShared a s) (Nat.le_refl _)
          (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
          (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
      have hkdfSha : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
        { shim_ok := shim_once_ok env, alloc_ok := hal, alloc_zeroed_ok := hazS
          dealloc_ok := hdeS, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
          compress_ok := compress_mSharedSha_ok env shaInv hcomp gid0 ma0 m0 paFloor saFloor }
      have hchSha : ChainExtDeps onExit pl ctx realCrypto.F mSha 4976 (1232 + 208) 4880 4960 1680 :=
        { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
          ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
          slice_concat_ok := slice_concat2_chain_ok (by decide) hpl.kdfAuth kdfCtx hkdfSha
          hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hpl.kdfAuth kdfCtx hkdfSha
          shim_ok := shim_once_ok env, alloc_ok := hal, realloc_ok := hreS, dealloc_ok := hdeS
          memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
      have hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + 208)
        shaInv (Nat.le_refl _) hpl.kdfAuth kdfCtx (memcpy_ctx_ok env) hmemset hcomp
      refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
        (chain_recv_key_shared_ok realCrypto.F env shaInv gid0 ma0 m0 paFloor saFloor
          hpl.chain hpl.rawVec (Entails.trans hctx (by extract_loaded_ctx))
          (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
          hpl.kdfAuth.ven_cat_shim hpl.kdfAuth.ven_cat_alloc hpl.kdfAuth.ven_cat_mc0 hpl.kdfAuth.ven_cat_mc1
          (memcpy_ctx_ok env) hchSha hhkdf_sha sretPtr selfPtr ch ep idx pa sa)
        (Nat.le_refl _) (fun _ => by unfold chainRecvKeySpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm)
        (fun _ _ => by
          unfold chainRecvKeySpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
  { deallocSN := 1680, decodeSN := sib.decodeSN, encSN := pqRatchetEncodeStackNeed 4880
    initInnerSN := initInnerStackNeed 4880 initDeps.authNewSN initDeps.intoPbSN
    msgDeserSN := 144 + Nat.max 16384 1680, statesFromPbSN := statesFromPbStackNeed fromPbDeps
    statesRecvSN := 0x10a0 + 16
    statesIntoPbSN := statesIntoPbStackNeed sib.encIntoPbSN sib.decIntoPbSN 4880 1680
    chainFromPbSN := 256 + 1680, chainNewSN := 368 + (1232 + 208) + 4880 + 4960
    chainFromSN := 400 + (1232 + 208) + 4880 + 4960 + 1680, chainIntoPbSN := 352 + 4880 + 1680
    chainAddEpochSN := 256 + (1232 + 208) + 4880 + 4960 + 1680
    chainRecvKeySN := chainRecvKeyPoolSN (1232 + 208)
    dropChainSN := 80 + 1680, dropPbInnerSN := 96 + 1680, dropStatesSN := 64 + 1680, dropPqSN := 96 + 1680
    decodePhys := sib.decodePhys, decodeSlots := sib.decodeSlots
    encPhys := pqRatchetEncodePhysNeed, encSlots := pqRatchetEncodeSlotsNeed
    initInnerPhys := initInnerPhysNeed realCrypto.F authNewPhysNeed (statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys)
    initInnerSlots := initInnerSlotsNeed realCrypto.F authNewSlotsNeed (statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots)
    msgDeserPhys := fun _ _ => fmtInnerU8Phys, msgDeserSlots := fun _ _ => fmtInnerU8Slots
    statesFromPbPhys := statesFromPbPhysNeed fromPbDeps, statesFromPbSlots := statesFromPbSlotsNeed fromPbDeps
    statesRecvPhys := noDecapsStatesRecvPhys realCrypto.F, statesRecvSlots := fun _ _ => 0
    statesIntoPbPhys := statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys
    statesIntoPbSlots := statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots
    chainFromPbPhys := fun _ => 0, chainFromPbSlots := fun _ => 0
    chainNewPhys := fun _ _ _ => chainNewPhysCost, chainNewSlots := fun _ _ _ => chainNewSlotsCost
    chainFromPhys := chainFromPhysCost, chainFromSlots := chainFromSlotsCost
    chainIntoPbPhys := fun ch => optAllocPhysCost (112 * ch.links.length)
    chainIntoPbSlots := fun ch => optAllocSlotsCost (112 * ch.links.length)
    chainAddEpochPhys := fun ch _ => chainAddEpochPhysCost ch.links.length
    chainAddEpochSlots := fun ch _ => chainAddEpochSlotsCost ch.links.length
    chainRecvKeyPhys := chainRecvKeyPoolPhys, chainRecvKeySlots := chainRecvKeyPoolSlots
    memcpy_ok := memcpy_ctx_ok env, dealloc_ok := hde
    decode_state_ok := decode_state_once_ok env sib gid0 ma0 m0 paFloor saFloor
    encode_to_vec_ok := encode_to_vec_once_ok env shaInv hpl hctx gid0 ma0 m0 paFloor saFloor
    init_inner_ok := fun oP aP dqK v d ak pa sa hmax =>
      spqr_init_inner_atom_ok realCrypto.F realPqxdhPrims.K m initDeps oP aP dqK v d ak emp pa sa
        hpl.initApi (init_inner_code_of_full hctx) hmax
    msg_deserialize_ok := fun oP rP dqR ep rem pa sa =>
      spqr_message_deserialize_atom_ct1AckByte_ok m hpl.msgFmt oP rP dqR ep rem pa sa
        fmtInnerU8Phys fmtInnerU8Slots 16384 1680 (Entails.trans hctx (by extract_loaded_ctx))
        (fmtOnce) hde
    states_from_pb_ok := states_from_pb_heapMax_ok hpl fromPbDeps hctx hheapMax
    states_recv_ok := states_recv_noDecaps_ok (memcpy_ctx_ok env) (spqrLoaded_to_recvCodeCtx hctx hro) hpl.recv hheapMax
    states_into_pb_ok := states_into_pb_once_ok env hpl hctx sib gid0 ma0 m0 paFloor saFloor
    chain_from_pb_ok := chain_from_pb_top_ok m hpl hchLoaded 1680 hde
    chain_new_ok := chain_new_top_ok m hpl hchLoaded chainDeps
    chain_from_ok := chain_from_top_ok m hpl hchLoaded chainDeps
    chainIntoPb_phys_ge := fun _ => Nat.le_refl _
    chain_into_pb_ok := chain_into_pb_top_ok m hpl hchLoaded 4880 1680 (shim_once_ok env)
      (alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor) hde
    chain_add_epoch_ok := chain_add_epoch_top_ok m hpl hchLoaded chainDeps
      (Nat.le_trans (by decide : 80 ≤ 1680) (Nat.le_add_left 1680 (1232 + 208))) hheapMax
    chain_recv_key_ok := chainRecvKeyOk
    drop_chain_ok := drop_chain_top_ok m hpl hchCode 1680 hde
    drop_opt_chain_pb_ok := fun p opt pa sa => drop_opt_chain_pb_ok m p opt pa sa 1680 hpl.chain hchLoaded hde
    drop_slice_epoch_pb_ok := fun bp es pa sa => drop_slice_epoch_pb_atom_ok m bp es pa sa 1680 hpl.chain hchCode hde
    drop_pb_inner_ok := fun p pb pa sa => drop_glue_opt_pq_inner_pb_once_ok env shaInv gid0 ma0 m0 paFloor saFloor p pb pa sa hpl hctx hde
    drop_states_ok := fun p st pa sa => drop_glue_states_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde
    drop_pq_state_ok := fun p st pa sa => drop_glue_pq_ratchet_state_pb_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde }

private theorem noDecaps_budget_ok
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat) (stBs msgBs : List (BitVec 8))
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K stBs)
    (hdom : SpqrRecvNoDecapsDom stBs msgBs) :
    let d := mkTopApiDepsNoDecaps hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hm gid0 ma0 m0 paFloor saFloor
    recvPhysNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS ∧
    recvSlotsNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS ∧
    recvStackNeed d ≤ cliProtocolOps.callStack := by
  intro d
  obtain ⟨ak, rk, mk, hak, hrk, hmk, hne, hdec, rfl⟩ := hdom
  have hdecP := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolPhys_le realCrypto.F realPqxdhPrims.K stBs htight
  have hdecS := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSlots_le realCrypto.F realPqxdhPrims.K stBs htight
  have hds : CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs =
      .ok (initPbA ak rk mk) := by
    have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.decodeState stBs =
        .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
      dsimp only [spqrDecodeState] at hdec; rw [hne] at hdec
      simp only [Bool.false_eq_true, ↓reduceIte] at hdec
      dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.decodeState]
      cases hd : CryptoVerification.LibsignalSpqrV1.PqRatchetState.decode stBs with
      | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
      | error e => rw [hd] at hdec; cases hdec
    unfold CryptoVerification.LibsignalSpqrV1.decodeState; rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec',
      CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb, pbToPqRatchetState, initPbA, Option.map]
  have hstk : recvStackNeed d ≤ cliProtocolOps.callStack := by
    dsimp only [recvStackNeed, d, mkTopApiDepsNoDecaps, noDecapsSiblingDeps, cliProtocolOps,
      LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSN,
      pqRatchetEncodeStackNeed, initInnerStackNeed, statesFromPbStackNeed, statesIntoPbStackNeed,
      LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.statesSubStackNeed,
      LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail.polyEncoderFromPbStackNeed,
      LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit.polyDecoderFromPbStackNeed,
      chainRecvKeyPoolSN,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSN,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSN]
    simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]
    omega
  have hmcP := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear
  have hmcS := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const
  have hmc32P : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32 ≤ 1081376 := hmcP 32
  have hmc72P : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ 1081416 := hmcP 72
  have hmc112P : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 112 ≤ 1081456 := hmcP 112
  have hmc448P : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 448 ≤ 1081792 := hmcP 448
  have hmc32S : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32 ≤ 64 := hmcS 32
  have hmc72S : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72 ≤ 64 := hmcS 72
  have hmc112S : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 112 ≤ 64 := hmcS 112
  have hmc448S : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 448 ≤ 64 := hmcS 448
  let ch1 : CryptoVerification.LibsignalSpqrV1.Chain :=
    { dir := Direction.a2b, currentEpoch := 0#64, sendEpoch := 0#64,
      links := [{
        send := Chain.cedForDirection
          (spqrHkdfWith realCrypto.F (List.replicate 32 0#8) ak
            CryptoVerification.LibsignalSpqrV1.chainStartInfo 96) Direction.a2b,
        recv := Chain.cedForDirection
          (spqrHkdfWith realCrypto.F (List.replicate 32 0#8) ak
            CryptoVerification.LibsignalSpqrV1.chainStartInfo 96) Direction.a2b.switch }],
      nextRoot := List.take 32 (spqrHkdfWith realCrypto.F (List.replicate 32 0#8) ak
        CryptoVerification.LibsignalSpqrV1.chainStartInfo 96),
      params := { } }
  have hsmCh : LibsignalBinary.Proofs.Spqr.PoolAlloc2c.chainRecvKeySmallB ch1 = true := by
    unfold LibsignalBinary.Proofs.Spqr.PoolAlloc2c.chainRecvKeySmallB
    rw [decide_eq_true_eq]
    dsimp only [ch1]
    refine ⟨by decide, by decide, ?_⟩
    intro l hl
    rw [List.mem_singleton] at hl; subst hl
    simp [Chain.cedForDirection, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new,
      CryptoVerification.LibsignalSpqrV1.KeyHistory.new]
  dsimp only [ch1] at hsmCh
  let authOut := (spqrAuthApi realCrypto.F).from_pb { rootKey := rk, macKey := mk }
  let stOut : CryptoVerification.LibsignalSpqrV1.PqRatchetState :=
    pbToPqRatchetState {
      inner := some (CryptoVerification.LibsignalSpqrV1.States.into_pb
        (CryptoVerification.LibsignalSpqrV1.States.keysUnsampled
          (P := CryptoVerification.LibsignalSpqrV1.spqrPolyApi)
          (Au := spqrAuthApi realCrypto.F)
          { uc := { epoch := 1#64, auth := authOut } })),
      chain := some ch1.intoPb }
  have hstOut_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length ≤ 2048 := by
    have hle := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState stOut
    have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState stOut ≤ 1024 := by
      dsimp only [stOut, authOut, ch1, pbToPqRatchetState, Option.map,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqState,
        CryptoVerification.SpqrV1.Top.StateSize.optRaw,
        CryptoVerification.SpqrV1.Top.StateSize.rawVN,
        CryptoVerification.SpqrV1.Top.StateSize.rawChain,
        CryptoVerification.SpqrV1.Top.StateSize.rawChainEpoch,
        CryptoVerification.SpqrV1.Top.StateSize.rawEpochDir,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqInner,
        CryptoVerification.SpqrV1.Top.StateSize.rawV1State,
        CryptoVerification.SpqrV1.Top.StateSize.rawInnerState,
        CryptoVerification.SpqrV1.Top.StateSize.rawChKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawUcKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawAuth,
        CryptoVerification.LibsignalSpqrV1.Chain.intoPb,
        CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.intoPb,
        Chain.cedForDirection, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.new,
        CryptoVerification.LibsignalSpqrV1.KeyHistory.new,
        CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Authenticator.fromPb,
        CryptoVerification.LibsignalSpqrV1.Authenticator.intoPb,
        spqrAuthApi, CryptoVerification.LibsignalSpqrV1.Direction.switch]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_take, List.length_drop, List.length_nil,
        LibsignalBinary.Proofs.Spqr.ChainDefs.spqrHkdfWith_length, hrk, hmk]
      omega
    omega
  have hmcOutP : VerifiedLibraries.Mallocng.Pure.mallocPhysCost
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length ≤ 1083392 :=
    Nat.le_trans (hmcP _) (by omega)
  have hmcOutS : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length ≤ 64 := hmcS _
  have hstOut_iteP :
      (if (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length = 0 then 0
       else VerifiedLibraries.Mallocng.Pure.mallocPhysCost
         (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length) ≤ 1083392 := by
    split <;> omega
  have hstOut_iteS :
      (if (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length = 0 then 0
       else VerifiedLibraries.Mallocng.Pure.mallocSlotsCost
         (CryptoVerification.LibsignalSpqrV1.Proto.encodeState stOut).length) ≤ 64 := by
    split <;> omega
  dsimp only [stOut, authOut, ch1] at hstOut_iteP hstOut_iteS
  refine ⟨?_, ?_, hstk⟩
  · dsimp only [recvPhysNeed, LibsignalBinary.Proofs.Spqr.TopApiDefs.recvBranchCost,
      LibsignalBinary.Proofs.Spqr.TopApiDefs.recvV1CoreCost]
    have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble [1#8, 1#8, 0#8, 0#8] =
        .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
    rw [hpre, hds]
    simp only [d, mkTopApiDepsNoDecaps, noDecapsSiblingDeps,
      CryptoVerification.LibsignalSpqrV1.stateVersion, initPbA,
      CryptoVerification.LibsignalSpqrV1.Version.toU8, spqrDeps,
      CryptoVerification.LibsignalSpqrV1.Message.deserialize,
      CryptoVerification.LibsignalSpqrV1.MessageType.tryFromU8,
      CryptoVerification.LibsignalSpqrV1.States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch,
      CryptoVerification.LibsignalSpqrV1.States.recv,
      CryptoVerification.LibsignalSpqrV1.chainFrom,
      CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
      CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
      CryptoVerification.LibsignalSpqrV1.Chain.new,
      CryptoVerification.LibsignalSpqrV1.Chain.recvKey,
      noDecapsStatesRecvPhys, Bind.bind, Except.bind, Functor.map, Except.map,
      show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
      show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
      show ¬ ((1#64 : BitVec 64) > 1#64) by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      show ((1#64 : BitVec 64) ≤ 1#64) by decide,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
    dsimp only [fmtInnerU8Phys, statesFromPbPhysNeed, statesIntoPbPhysNeed,
      LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.optInlineAuthPhys,
      LibsignalBinary.Proofs.Spqr.ChainFromVn.chainFromVnPhysCost,
      LibsignalBinary.Proofs.Spqr.PoolAlloc2c.CHAIN_RECV_KEY_POOL_PHYS,
      inlineAuthPhysCost, chainFromPhysCost, chainNewPhysCost, chainRecvKeyPoolPhys,
      optAllocPhysCost, pqRatchetEncodePhysNeed, SPQR_SHARED_MARGINAL_PHYS,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys]
    simp only [show (32 : Nat) = 0 ↔ False by decide,
      show (112 * (0 + 1) : Nat) = 112 by decide,
      show (112 : Nat) = 0 ↔ False by decide,
      hsmCh, hrk, hmk, CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
      Option.isSome_some, Bool.and_self, List.length_cons, List.length_nil, ↓reduceIte]
    simp only [Nat.zero_add, ← Nat.add_assoc]
    omega
  · dsimp only [recvSlotsNeed, LibsignalBinary.Proofs.Spqr.TopApiDefs.recvBranchCost,
      LibsignalBinary.Proofs.Spqr.TopApiDefs.recvV1CoreCost]
    have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble [1#8, 1#8, 0#8, 0#8] =
        .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
    rw [hpre, hds]
    simp only [d, mkTopApiDepsNoDecaps, noDecapsSiblingDeps,
      CryptoVerification.LibsignalSpqrV1.stateVersion, initPbA,
      CryptoVerification.LibsignalSpqrV1.Version.toU8, spqrDeps,
      CryptoVerification.LibsignalSpqrV1.Message.deserialize,
      CryptoVerification.LibsignalSpqrV1.MessageType.tryFromU8,
      CryptoVerification.LibsignalSpqrV1.States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch,
      CryptoVerification.LibsignalSpqrV1.States.recv,
      CryptoVerification.LibsignalSpqrV1.chainFrom,
      CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
      CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
      CryptoVerification.LibsignalSpqrV1.Chain.new,
      CryptoVerification.LibsignalSpqrV1.Chain.recvKey,
      Bind.bind, Except.bind, Functor.map, Except.map,
      show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
      show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
      show ¬ ((1#64 : BitVec 64) > 1#64) by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
    dsimp only [fmtInnerU8Slots, statesFromPbSlotsNeed, statesIntoPbSlotsNeed,
      LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.optInlineAuthSlots,
      LibsignalBinary.Proofs.Spqr.ChainFromVn.chainFromVnSlotsCost,
      LibsignalBinary.Proofs.Spqr.PoolAlloc2c.CHAIN_RECV_KEY_POOL_SLOTS,
      inlineAuthSlotsCost, chainFromSlotsCost, chainNewSlotsCost, chainRecvKeyPoolSlots,
      optAllocSlotsCost, pqRatchetEncodeSlotsNeed, SPQR_SHARED_MARGINAL_SLOTS,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots,
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots]
    simp only [show (32 : Nat) = 0 ↔ False by decide,
      show (112 * (0 + 1) : Nat) = 112 by decide,
      show (112 : Nat) = 0 ↔ False by decide,
      hsmCh, hrk, hmk, CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
      Option.isSome_some, Bool.and_self, List.length_cons, List.length_nil, ↓reduceIte]
    simp only [Nat.zero_add, ← Nat.add_assoc]
    omega

/-- Zero-excuse pooled `.gib2` `spqr::recv` contract on `SpqrRecvNoDecapsDom`
(`CliNonProtocolLoaded`, no `SampleNttExcuseCtx`, no `mlkem768_decapsulate`). -/
theorem cli_spqr_recv_noDecaps_of_nonProtocol
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec realCrypto.F realPqxdhPrims.K
        cliProtocolOps.trPqrValid SpqrRecvNoDecapsDom
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env := noDecapsPoolEnv hfull i Q sp0 γ hstat hm
  let shaInv := cliShaHwStorageInv pl
  have hphys_ge : SPQR_RECV_POOL_PHYS ≤ cliProtocolOps.spqrRecvPhys := by
    dsimp only [SPQR_RECV_POOL_PHYS, cliProtocolOps]; decide
  have hslots_ge : SPQR_RECV_POOL_SLOTS ≤ cliProtocolOps.spqrRecvSlots := by
    dsimp only [SPQR_RECV_POOL_SLOTS, cliProtocolOps]; decide
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec,
    m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
    VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
  have htr_val : cliProtocolOps.trPqrValid = TopStateTight realCrypto.F realPqxdhPrims.K := rfl
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = LibsignalBinary.Proofs.Spqr.StatesRecvDefs.RecvResultOwn := rfl
  rw [htr_val, hvec, hres]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ TopStateTight realCrypto.F realPqxdhPrims.K stBs ∧
        msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        SpqrRecvNoDecapsDom stBs msgBs ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗ (SpqrOnceStorageInv pl ∗ shaInv)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, htight, hmsg2m, hnoP, hdom, hpa, hsa⟩ => ?_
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
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗ (SpqrOnceStorageInv pl ∗ shaInv)))
    (by sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let d := mkTopApiDepsNoDecaps hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hm gid0 ma0 m0 paFloor saFloor
  have ⟨hp_need, hs_need, hstk_need⟩ := noDecaps_budget_ok hfull hrt hplRtFmt i Q sp0 γ lseFlag
    hstat hctxRtFmt hlse hm gid0 ma0 m0 paFloor saFloor stBs msgBs htight hdom
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by
    unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have htopCtx : ctx ⊢ SpqrTopApiCodeCtx pl :=
    Entails.trans (dup_ctx (nonProtocol_to_spqrFull hstat) (nonProtocol_to_spqrExtRo hstat))
      (by extract_loaded_ctx)
  have hcall := spqr_recv_sym_ok realCrypto.F realPqxdhPrims.K
    (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) d
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs emp
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    hfull.spqrFull.topApi htopCtx hlog (by omega) hmax rb cap hsp (Nat.le_trans hstk_need hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvDefs.spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvDefs.spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.NatTail.SpqrRecvNoDecaps
