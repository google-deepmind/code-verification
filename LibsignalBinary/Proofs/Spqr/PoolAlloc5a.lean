/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiInner -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuth -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgDeserialize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNew -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApi
import LibsignalBinary.Proofs.Spqr.PoolAlloc2
import GeneratedLean.SpqrAtoms

/-!
# `SpqrTopApiDeps` Assembly & Pooled `spqr::recv` Entrypoint (`Spqr.PoolAlloc5a`)

Assembles `mkSpqrRecvDepsOnce`, `mkSpqrStatesFromPbDepsOnce`, `mkSpqrInitApiDepsOnce`, and
`mkSpqrTopApiDepsOnce` on `mSharedOnce env` (importing callee adapters from `PoolAlloc5a2`), and
proves the pooled `.gib2` entrypoints `spqr_recv_sharedOnce_ok` and `spqr_recv_cli_sharedOnce_ok`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc5a

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp StackBelow emp pers_dup
  ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_emp sepConj_mono
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec rustAllocSym
  rustAllocZeroedSym rustDeallocSym rustNoAllocShimSpec rustNoAllocShimSym rustReallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Chain Epoch MlKem PolyDecoder
  PqRatchetState ProtoPolynomialDecoder ProtoPolynomialEncoder States
  recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (hmacPhysCost hmacSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx rust_realloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn extFormatInnerSym extLibcruxHmacSym
  extMemcpySym extMemsetSym extSha256CompressSym spqrAuthUpdateSym spqrDecodeStateSym
  spqrPolyDecoderAddChunkSym spqrPolyEncoderEncodeBytesSym spqrRecvSym spqrStatesIntoPbSym)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx spqrLoaded_to_recvCodeCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.ChainDefs (SpqrChainCodeCtx chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps ChainLoadedCtx drop_opt_chain_pb_ok)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainNew (chainFromPhysCost chainFromSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (drop_slice_epoch_pb_atom_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (allocFmtFormatInnerU8Spec messageDeserializeCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.MsgDeserialize (spqr_message_deserialize_atom_ct1AckByte_ok)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed)
open LibsignalBinary.Proofs.Spqr.ProtoDropStates (drop_glue_point16_ok drop_glue_poly16_ok
  drop_glue_poly_encoder_ok drop_glue_sorted_set16_ok drop_glue_unchunked_ct1_sent_ok drop_glue_unchunked_ek_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (drop_glue_pb_unchunked_ct1_sent_ek_received_ok drop_glue_proto_poly_encoder_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_chunked_ct1_received_ok drop_glue_chunked_ct2_sampled_ok
  drop_glue_chunked_ek_received_ct1_sampled_ok drop_glue_chunked_ek_sent_ct1_received_ok
  drop_glue_chunked_header_sent_ok drop_glue_pq_ratchet_state_pb_ok drop_glue_states_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyDecoderFromPbCallSpec polyDecoderIntoPbCallSpec
  polyEncoderFromPbCallSpec polyEncoderIntoPbCallSpec statesIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbDeps inlineAuthPhysCost
  inlineAuthSlotsCost optAllocPhysCost optAllocSlotsCost polyDecoderFromPbAtom polyEncoderFromPbAtom)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (statesIntoPbPhysNeed statesIntoPbSlotsNeed statesIntoPbStackNeed)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (SpqrKdfAuthExtDeps authNewPhysNeed authNewSlotsNeed
  auth_from_pb_call_ok hkdf_to_slice_chain_ok hkdf_to_slice_recv_ok is_non_zero_recv_ok
  slice_concat2_chain_ok slice_concat2_recv_ok slice_concat3_recv_ok)
open LibsignalBinary.Proofs.Spqr.KdfAuth (auth_new_for_init_deps_ok)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrInitApiDeps SpqrMaxLogOffCtx initInnerPhysNeed
  initInnerSlotsNeed initInnerStackNeed pqRatchetEncodeToVecAtom)
open LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps authUpdateCallSpec
  libcruxHmacSha256CallSpec polyDecoderAddChunkCallSpec polyEncoderEncodeBytesCallSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn spqrInitInnerAtom spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecv (spqrStatesRecvPhysNeed spqrStatesRecvSlotsNeed spqrStatesRecvStackNeed)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiCodeCtx chainRecvKeySpec msgDeserializeAtom)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvPhysNeed recvSlotsNeed recvStackNeed)
open LibsignalBinary.Proofs.Spqr.TopApi (spqr_recv_sym_ok)
open LibsignalBinary.Proofs.Spqr.Top (pq_ratchet_encode_to_vec_heapMax_ok states_from_pb_heapMax_ok states_recv_ct1AckByte_heapMax_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (chainRecvKeyPoolPhys chainRecvKeyPoolSN chainRecvKeyPoolSlots)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (chain_recv_key_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (SpqrPoolExtDeps SpqrPooledSiblingDeps
  abiCallOk_frame_conseq compress_mSharedSha_ok drop_glue_opt_pq_inner_pb_once_ok
  hkdf_to_slice_sha_chain_ok mSharedOnce mSharedOnce_block mSharedOnce_freeStackNeed
  mSharedOnce_heap mSharedOnce_heap_le_init mSharedOnce_heap_le_max
  mSharedOnce_mallocStackNeed mSharedOnce_reallocStackNeed
  mSharedSha mSharedSha_block mSharedSha_freeStackNeed mSharedSha_heap
  mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (chain_add_epoch_top_ok chain_from_pb_top_ok
  chain_from_top_ok chain_into_pb_top_ok chain_new_top_ok drop_chain_top_ok states_into_pb_heapMax_ok)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)

/-! ## 1. Runtime & Framing Helpers on `mSharedOnce env shaInv` -/

set_option hygiene false in
local macro "frame_once2" specDef:ident "," h:term : tactic =>
  `(tactic| (
    refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv) $h (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · unfold $specDef; dsimp only [mSharedOnce_heap, mSharedOnce_block]; sep_perm
    · unfold $specDef; dsimp only [mSharedOnce_heap, mSharedOnce_block]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm))

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

theorem init_inner_code_of_full {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ SpqrFullLoadedCtx pl) :
    ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded spqrInitInnerAtom pl := Entails.trans hctx (by extract_loaded_ctx)

theorem chain_loaded_of_full {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ SpqrFullLoadedCtx pl) :
    ctx ⊢ ChainLoadedCtx pl := Entails.trans hctx (by extract_loaded_ctx)

theorem chain_code_of_full {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ SpqrFullLoadedCtx pl) :
    ctx ⊢ SpqrChainCodeCtx pl := Entails.trans hctx (by extract_loaded_ctx)

section Helpers

variable {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}

theorem shim_once_ok (env : SpqrPoolEnv onExit pl ctx γ) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt

theorem alloc_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 pf sf pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block pa sa 4880) := by
  have h := rust_alloc_in_runtime_ctx (mSharedOnce env shaInv gid0 ma0 m0 pf sf) pa sa env.hplR env.hrt (env.hmShared gid0 ma0 m0 pf sf)
  rw [mSharedOnce_mallocStackNeed] at h; exact h

theorem dealloc_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 pf sf : Nat)
    (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block ptr req pa sa 1680) := by
  have h := rust_dealloc_block_in_runtime_ctx (mSharedOnce env shaInv gid0 ma0 m0 pf sf) ptr req pa sa env.hplR env.hrt (env.hmShared gid0 ma0 m0 pf sf)
  rw [mSharedOnce_freeStackNeed] at h; exact h

theorem realloc_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 pf sf : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block ptr bs oldReq pa sa 4960) := by
  have h := rust_realloc_in_runtime_ctx (mSharedOnce env shaInv gid0 ma0 m0 pf sf) ptr bs oldReq pa sa env.hplR env.hrt (env.hmShared gid0 ma0 m0 pf sf)
  rw [mSharedOnce_reallocStackNeed] at h; exact h

theorem memcpy_ctx_ok (env : SpqrPoolEnv onExit pl ctx γ) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs env.hplR.sym_memcpy)

theorem alloc_zeroed_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (ext : SpqrPoolExtDeps F K env shaInv)
    (gid0 ma0 m0 pf sf pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block CALLOC_ALLZEROP_ZERO_MAX pa sa ext.allocZeroedSN) := by
  refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv)
    (ext.alloc_zeroed_shared_ok gid0 ma0 m0 pf sf pa sa) (Nat.le_refl _)
    (fun _ => by dsimp only [rdlAllocZeroedSpec, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
    (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSharedOnce_heap, mSharedOnce_block]; sep_perm)

theorem fmt_u8_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (ext : SpqrPoolExtDeps F K env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (argsPtr valPtr sretFmtPtr : BitVec 64) (val : BitVec 8) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa ext.fmtPhys ext.fmtSlots ext.fmtSN) := by
  refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv)
    (ext.fmt_u8_shared_ok gid0 ma0 m0 pf sf argsPtr valPtr sretFmtPtr val pa sa) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [allocFmtFormatInnerU8Spec, mSharedOnce_heap, mSharedOnce_block]; sep_perm
  · dsimp only [allocFmtFormatInnerU8Spec, mSharedOnce_heap, mSharedOnce_block]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun fmtBytes => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ fmtBytes)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm

theorem auth_update_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (ext : SpqrPoolExtDeps F K env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (sP kP : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa : Nat) (hk : k.length ≤ 32) :
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (authUpdateCallSpec F (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        sP kP dqK auth ep k pa sa (ext.authUpdatePhys auth) (ext.authUpdateSlots auth) ext.authUpdateSN) := by
  refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
    (ext.auth_update_shared_ok gid0 ma0 m0 pf sf sP kP dqK auth ep k pa sa hk) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · unfold authUpdateCallSpec; dsimp only [mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm
  · unfold authUpdateCallSpec; dsimp only [mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm

theorem hmac_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (ext : SpqrPoolExtDeps F K env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (srP kP dP : BitVec 64) (dqK dqD : Dfrac) (key data : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
      (libcruxHmacSha256CallSpec F (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        srP kP dP dqK dqD key data pa sa hmacPhysCost hmacSlotsCost ext.hmacSN) := by
  frame_once2 libcruxHmacSha256CallSpec, (ext.hmac_shared_ok gid0 ma0 m0 pf sf srP kP dP dqK dqD key data pa sa)

theorem poly_encode_bytes_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (srP mP : BitVec 64) (dqM : Dfrac) (msg : List (BitVec 8)) (res : _) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        srP mP dqM msg res pa sa (sib.encodeBytesPhys msg.length) (sib.encodeBytesSlots msg.length) sib.encodeBytesSN) := by
  frame_once2 polyEncoderEncodeBytesCallSpec, (sib.poly_encode_bytes_shared_ok gid0 ma0 m0 pf sf srP mP dqM msg res pa sa)

theorem poly_add_chunk_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (sP cP : BitVec 64) (dqC : Dfrac) (dec dec' : PolyDecoder) (ch : _) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx
      (polyDecoderAddChunkCallSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        sP cP dqC dec dec' ch pa sa sib.addChunkPhys sib.addChunkSlots sib.addChunkSN) := by
  frame_once2 polyDecoderAddChunkCallSpec, (sib.poly_add_chunk_shared_ok gid0 ma0 m0 pf sf sP cP dqC dec dec' ch pa sa)

theorem poly_enc_from_pb_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (oP pP : BitVec 64) (epb : ProtoPolynomialEncoder) (res : _) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbCallSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        oP pP epb res pa sa (sib.encFromPbPhys epb) (sib.encFromPbSlots epb) sib.encFromPbSN) := by
  frame_once2 polyEncoderFromPbCallSpec, (sib.poly_enc_from_pb_shared_ok gid0 ma0 m0 pf sf oP pP epb res pa sa)

theorem poly_dec_from_pb_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (oP pP : BitVec 64) (dpb : ProtoPolynomialDecoder) (res : _) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbCallSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        oP pP dpb res pa sa (sib.decFromPbPhys dpb) (sib.decFromPbSlots dpb) sib.decFromPbSN) := by
  frame_once2 polyDecoderFromPbCallSpec, (sib.poly_dec_from_pb_shared_ok gid0 ma0 m0 pf sf oP pP dpb res pa sa)

theorem decode_state_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (vP srP : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        vP srP dq bs pa sa (sib.decodePhys bs) (sib.decodeSlots bs) sib.decodeSN) := by
  frame_once2 spqrDecodeStateSpec, (sib.decode_state_shared_ok gid0 ma0 m0 pf sf vP srP dq bs pa sa)

theorem mkKdfAuthExtDepsOnce (F : ShaCompress) (K : MlKem)
    (env : SpqrPoolEnv onExit pl ctx γ) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs)) (gid0 ma0 m0 pf sf : Nat) :
    SpqrKdfAuthExtDeps F onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 pf sf) 4880 ext.allocZeroedSN 1680 ext.compressSN :=
  { shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 pf sf
    alloc_zeroed_ok := alloc_zeroed_once_ok env ext gid0 ma0 m0 pf sf
    dealloc_ok := dealloc_once_ok env shaInv gid0 ma0 m0 pf sf, memcpy_ok := memcpy_ctx_ok env
    memset_ok := hmemset
    compress_ok := fun pa sa stPtr blkPtr dq st bs =>
      abiCallOk_frame_conseq ((env.mShared gid0 ma0 m0 pf sf).Heap pa sa ∗ SpqrOnceStorageInv pl)
        (ext.compress_ok stPtr blkPtr dq st bs) (Nat.le_refl _)
        (fun _ => by dsimp only [sha256CompressSpec, mSharedOnce_heap]; sep_perm)
        (fun _ _ => by dsimp only [sha256CompressSpec, mSharedOnce_heap]; sep_perm) }

theorem mkChainExtDepsOnce (F : ShaCompress) (K : MlKem)
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (gid0 ma0 m0 pf sf : Nat) :
    ChainExtDeps onExit pl ctx F (mSharedOnce env shaInv gid0 ma0 m0 pf sf) 4976 (1232 + ext.compressSN) 4880 4960 1680 :=
  let hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let hkdfDeps := mkKdfAuthExtDepsOnce F K env ext hmemset gid0 ma0 m0 pf sf
  { ro_cst32 := Entails.trans hro (by extract_loaded_ctx), ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
    slice_concat_ok := slice_concat2_chain_ok (by omega) hpl.kdfAuth hkdfCtx hkdfDeps
    hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hpl.kdfAuth hkdfCtx hkdfDeps
    shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 pf sf
    realloc_ok := realloc_once_ok env shaInv gid0 ma0 m0 pf sf, dealloc_ok := dealloc_once_ok env shaInv gid0 ma0 m0 pf sf
    memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }

theorem chain_recv_key_once_ok (F : ShaCompress) (K : MlKem)
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (gid0 ma0 m0 pf sf : Nat) (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        sretPtr selfPtr ch ep idx pa sa (chainRecvKeyPoolPhys ch ep idx) (chainRecvKeyPoolSlots ch ep idx)
        (chainRecvKeyPoolSN (1232 + ext.compressSN))) := by
  let mSha := mSharedSha env shaInv gid0 ma0 m0 pf sf
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  have hm : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 pf sf
  have hal : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec mSha.Heap mSha.Block a s 4880) :=
    fun a s => by have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hm; rw [mSharedSha_mallocStackNeed] at h; exact h
  have hde : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) :=
    fun p r a s => by have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hm; rw [mSharedSha_freeStackNeed] at h; exact h
  have hre : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) :=
    fun p bs r a s => by have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hm; rw [mSharedSha_reallocStackNeed] at h; exact h
  have haz : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s ext.allocZeroedSN) :=
    fun a s => abiCallOk_frame_conseq shaInv (ext.alloc_zeroed_shared_ok gid0 ma0 m0 pf sf a s) (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
  have hkdfDeps : SpqrKdfAuthExtDeps F onExit pl ctx mSha 4880 ext.allocZeroedSN 1680 ext.compressSN :=
    { shim_ok := shim_once_ok env, alloc_ok := hal, alloc_zeroed_ok := haz
      dealloc_ok := hde, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
      compress_ok := compress_mSharedSha_ok env shaInv ext.compress_ok gid0 ma0 m0 pf sf }
  have hchainDeps : ChainExtDeps onExit pl ctx F mSha 4976 (1232 + ext.compressSN) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx), ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by omega) hpl.kdfAuth hkdfCtx hkdfDeps
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hpl.kdfAuth hkdfCtx hkdfDeps
      shim_ok := shim_once_ok env, alloc_ok := hal, realloc_ok := hre, dealloc_ok := hde
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
  have hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + ext.compressSN)
    shaInv (Nat.le_refl _) hpl.kdfAuth hkdfCtx (memcpy_ctx_ok env) hmemset ext.compress_ok
  refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
    (chain_recv_key_shared_ok F env shaInv gid0 ma0 m0 pf sf
      hpl.chain hpl.rawVec (Entails.trans hctx (by extract_loaded_ctx))
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.kdfAuth.ven_cat_shim hpl.kdfAuth.ven_cat_alloc hpl.kdfAuth.ven_cat_mc0 hpl.kdfAuth.ven_cat_mc1
      (memcpy_ctx_ok env) hchainDeps hhkdf_sha sretPtr selfPtr ch ep idx pa sa)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · unfold chainRecvKeySpec; dsimp only [mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]; sep_perm
  · unfold chainRecvKeySpec; dsimp only [mSharedOnce_heap, mSharedOnce_block, mSharedSha_heap]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm

theorem encode_to_vec_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (hpl : SpqrFullPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (gid0 ma0 m0 pf sf : Nat)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block
        outVecPtr selfPtr dq st pa sa (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st) (pqRatchetEncodeStackNeed 4880)) :=
  pq_ratchet_encode_to_vec_heapMax_ok (mSharedOnce env shaInv gid0 ma0 m0 pf sf) hpl 4880 hctx
    (Entails.trans env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (shim_once_ok env)
    (alloc_once_ok env shaInv gid0 ma0 m0 pf sf) (mSharedOnce_heap_le_max env shaInv gid0 ma0 m0 pf sf) outVecPtr selfPtr dq st pa sa

theorem states_into_pb_once_ok (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (sib : SpqrPooledSiblingDeps env shaInv)
    (gid0 ma0 m0 pf sf : Nat) (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Block selfPtr sretPtr st pa sa
        (statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys st) (statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots st)
        (statesIntoPbStackNeed sib.encIntoPbSN sib.decIntoPbSN 4880 1680)) :=
  states_into_pb_heapMax_ok (mSharedOnce env shaInv gid0 ma0 m0 pf sf)
    hpl hctx sib.encIntoPbPhys sib.encIntoPbSlots sib.decIntoPbPhys sib.decIntoPbSlots
    sib.encIntoPbSN sib.decIntoPbSN 4880 1680 (fun bs => memcpy_ctx_ok env .full bs)
    (shim_once_ok env) (alloc_once_ok env shaInv gid0 ma0 m0 pf sf) (dealloc_once_ok env shaInv gid0 ma0 m0 pf sf)
    (fun oP sP enc a s h1 h2 h3 h4 => by frame_once2 polyEncoderIntoPbCallSpec, (sib.poly_enc_into_pb_shared_ok gid0 ma0 m0 pf sf oP sP enc a s h1 h2 h3 h4))
    (fun oP sP dec a s h1 h2 h3 h4 => by frame_once2 polyDecoderIntoPbCallSpec, (sib.poly_dec_into_pb_shared_ok gid0 ma0 m0 pf sf oP sP dec a s h1 h2 h3 h4))
    (mSharedOnce_heap_le_max env shaInv gid0 ma0 m0 pf sf) selfPtr sretPtr st pa sa

theorem msg_deserialize_once_ok (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (ext : SpqrPoolExtDeps F K env shaInv) (gid0 ma0 m0 pf sf : Nat)
    (oP rP : BitVec 64) (dqR : Dfrac) (ep : Epoch) (rem : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr msgDeserializeAtom.id) ctx
      (messageDeserializeCt1AckByteSpec (mSharedOnce env shaInv gid0 ma0 m0 pf sf).Heap
        oP rP dqR ep rem pa sa ext.fmtPhys ext.fmtSlots (144 + Nat.max ext.fmtSN 1680)) :=
  spqr_message_deserialize_atom_ct1AckByte_ok (mSharedOnce env shaInv gid0 ma0 m0 pf sf)
    hpl.msgFmt oP rP dqR ep rem pa sa ext.fmtPhys ext.fmtSlots ext.fmtSN 1680
    (Entails.trans hctx (by extract_loaded_ctx))
    (fmt_u8_once_ok env ext gid0 ma0 m0 pf sf) (dealloc_once_ok env shaInv gid0 ma0 m0 pf sf)

end Helpers

/-! ## 2. Complete `SpqrTopApiDeps` Construction on `mSharedOnce env shaInv` -/

/-- Pooled `SpqrRecvDeps` bundle instantiated on `mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor`. -/
@[expose] noncomputable def mkSpqrRecvDepsOnce (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrRecvDeps F K onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) :=
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let kdfDeps := mkKdfAuthExtDepsOnce F K env ext hmemset gid0 ma0 m0 paFloor saFloor
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  { allocSN := 4880, allocZeroedSN := ext.allocZeroedSN, deallocSN := 1680, reallocSN := 4960
    concat2SN := 96 + 4880, concat3SN := 96 + 4880, hkdfSN := 1232 + ext.compressSN
    authUpdateSN := ext.authUpdateSN, authUpdatePhysNeed := ext.authUpdatePhys
    authUpdateSlotsNeed := ext.authUpdateSlots, auth_update_phys_ge := ext.auth_update_phys_ge
    encodeBytesSN := sib.encodeBytesSN, encodeBytesPhysNeed := sib.encodeBytesPhys
    encodeBytesSlotsNeed := sib.encodeBytesSlots, addChunkSN := sib.addChunkSN
    addChunkPhysNeed := sib.addChunkPhys, addChunkSlotsNeed := sib.addChunkSlots
    decodedMsgSN := sib.decodedMsgSN, decodedMsgPhysNeed := sib.decodedMsgPhys
    decodedMsgSlotsNeed := sib.decodedMsgSlots, validatePkSN := ext.validatePkSN
    encaps2SN := ext.encaps2SN, decapsSN := ext.decapsSN, hmacSN := ext.hmacSN
    hmacPhysNeed := hmacPhysCost, hmacSlotsNeed := hmacSlotsCost
    dropPoly16SN := 32 + 1680, dropSortedSet16SN := 32 + 1680, dropCt2SampledSN := 32 + 1680
    dropEkRecvCt1SampledSN := 32 + 1680, dropHeaderSentSN := 64 + 1680
    dropCt1RecvSN := 32 + 1680, dropEkSentCt1RecvSN := 32 + 1680
    shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
    alloc_zeroed_ok := alloc_zeroed_once_ok env ext gid0 ma0 m0 paFloor saFloor
    dealloc_ok := hde, realloc_ok := realloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
    memcpy_ok := memcpy_ctx_ok env, is_non_zero_ok := is_non_zero_recv_ok kdfCtx
    slice_concat2_ok := slice_concat2_recv_ok (Nat.le_refl _) hpl.kdfAuth kdfCtx kdfDeps
    slice_concat3_ok := slice_concat3_recv_ok (Nat.le_refl _) hpl.kdfAuth kdfCtx kdfDeps
    hkdf_to_slice_ok := hkdf_to_slice_recv_ok (Nat.le_refl _) hpl.kdfAuth kdfCtx kdfDeps
    auth_update_ok := auth_update_once_ok env ext gid0 ma0 m0 paFloor saFloor
    poly_encode_bytes_ok := poly_encode_bytes_once_ok env sib gid0 ma0 m0 paFloor saFloor
    poly_add_chunk_ok := poly_add_chunk_once_ok env sib gid0 ma0 m0 paFloor saFloor
    poly_decoded_msg_ok := sib.poly_decoded_msg_once_ok gid0 ma0 m0 paFloor saFloor
    validate_pk_ok := ext.validate_pk_ok, encaps2_ok := ext.encaps2_ok, decaps_ok := ext.decaps_ok
    hmac_ok := hmac_once_ok env ext gid0 ma0 m0 paFloor saFloor
    drop_poly16_pts_ok := fun p pts pa sa h => drop_glue_point16_ok m p pts pa sa 1680 h hpl.protoDrop dropCtx hde
    drop_poly16_polys_ok := fun p ps pa sa h => drop_glue_poly16_ok m p ps pa sa 1680 h hpl.protoDrop dropCtx hde
    drop_sorted_set16_ok := fun p ss pa sa h => drop_glue_sorted_set16_ok m p ss pa sa 1680 h hpl.protoDrop dropCtx hde
    drop_chunked_ct2_sampled_ok := fun p s pa sa => drop_glue_chunked_ct2_sampled_ok m p s pa sa 1680 hpl.protoDrop dropCtx hde
    drop_chunked_ek_recv_ct1_sampled_ok := fun p s pa sa => drop_glue_chunked_ek_received_ct1_sampled_ok m p s pa sa 1680 hpl.protoDrop dropCtx hde
    drop_chunked_header_sent_ok := fun p s pa sa => drop_glue_chunked_header_sent_ok m p s pa sa 1680 hpl.protoDrop dropCtx hde
    drop_chunked_ct1_recv_ok := fun p s pa sa => drop_glue_chunked_ct1_received_ok m p s pa sa 1680 hpl.protoDrop dropCtx hde
    drop_chunked_ek_sent_ct1_recv_ok := fun p s pa sa => drop_glue_chunked_ek_sent_ct1_received_ok m p s pa sa 1680 hpl.protoDrop dropCtx hde }

/-- Pooled `SpqrStatesFromPbDeps` bundle instantiated on `mSharedOnce env shaInv`. -/
@[expose] def mkSpqrStatesFromPbDepsOnce (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrStatesFromPbDeps F onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) :=
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let kdfDeps := mkKdfAuthExtDepsOnce F K env ext hmemset gid0 ma0 m0 paFloor saFloor
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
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

/-- Pooled `SpqrInitApiDeps` bundle instantiated on `mSharedOnce env shaInv`. -/
@[expose] def mkSpqrInitApiDepsOnce (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrInitApiDeps F onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) :=
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let kdfDeps := mkKdfAuthExtDepsOnce F K env ext hmemset gid0 ma0 m0 paFloor saFloor
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let authUpdSN := Nat.max ext.authUpdateSN (1392 + 4880 + ext.allocZeroedSN + ext.compressSN + 1680)
  { allocSN := 4880, authNewSN := 96 + Nat.max ext.allocZeroedSN (Nat.max authUpdSN 1680)
    intoPbSN := statesIntoPbStackNeed sib.encIntoPbSN sib.decIntoPbSN 4880 1680
    encSN := pqRatchetEncodeStackNeed 4880, dropPqSN := 96 + 1680
    authNewPhys := authNewPhysNeed, authNewSlots := authNewSlotsNeed
    intoPbPhys := statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys
    intoPbSlots := statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots
    encPhys := pqRatchetEncodePhysNeed, encSlots := pqRatchetEncodeSlotsNeed
    shim_ok := shim_once_ok env, alloc_ok := alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor, memcpy_ok := memcpy_ctx_ok env
    auth_new_ok := auth_new_for_init_deps_ok hpl.kdfAuth kdfCtx kdfDeps
      (mSharedOnce_heap_le_init env shaInv gid0 ma0 m0 paFloor saFloor) (Nat.le_max_right _ _) (Nat.le_refl _)
    states_into_pb_ok := fun sP srP st pa sa _ _ _ _ => states_into_pb_once_ok env hpl hctx sib gid0 ma0 m0 paFloor saFloor sP srP st pa sa
    encode_to_vec_ok := fun oP sP dq st pa sa _ _ _ _ => encode_to_vec_once_ok env shaInv hpl hctx gid0 ma0 m0 paFloor saFloor oP sP dq st pa sa
    drop_pq_state_ok := fun p st pa sa _ _ => drop_glue_pq_ratchet_state_pb_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde }

/-- Complete `SpqrTopApiDeps` bundle instantiated on `mSharedOnce env shaInv`. -/
@[expose] noncomputable def mkSpqrTopApiDepsOnce (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrTopApiDeps F K onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) :=
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let recvDeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
  let fromPbDeps := mkSpqrStatesFromPbDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
  let initDeps := mkSpqrInitApiDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
  let hs := 1232 + ext.compressSN
  let chainDeps := mkChainExtDepsOnce F K env hpl hctx hro ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
  let hchLoaded := chain_loaded_of_full hctx
  let hchCode := chain_code_of_full hctx
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let hheapMax := mSharedOnce_heap_le_max env shaInv gid0 ma0 m0 paFloor saFloor
  { deallocSN := 1680, decodeSN := sib.decodeSN, encSN := pqRatchetEncodeStackNeed 4880
    initInnerSN := initInnerStackNeed 4880 initDeps.authNewSN initDeps.intoPbSN
    msgDeserSN := 144 + Nat.max ext.fmtSN 1680, statesFromPbSN := statesFromPbStackNeed fromPbDeps
    statesRecvSN := spqrStatesRecvStackNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) recvDeps
    statesIntoPbSN := statesIntoPbStackNeed sib.encIntoPbSN sib.decIntoPbSN 4880 1680
    chainFromPbSN := 256 + 1680, chainNewSN := 368 + hs + 4880 + 4960
    chainFromSN := 400 + hs + 4880 + 4960 + 1680, chainIntoPbSN := 352 + 4880 + 1680
    chainAddEpochSN := 256 + hs + 4880 + 4960 + 1680, chainRecvKeySN := chainRecvKeyPoolSN hs
    dropChainSN := 80 + 1680, dropPbInnerSN := 96 + 1680, dropStatesSN := 64 + 1680, dropPqSN := 96 + 1680
    decodePhys := sib.decodePhys, decodeSlots := sib.decodeSlots
    encPhys := pqRatchetEncodePhysNeed, encSlots := pqRatchetEncodeSlotsNeed
    initInnerPhys := initInnerPhysNeed F authNewPhysNeed (statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys)
    initInnerSlots := initInnerSlotsNeed F authNewSlotsNeed (statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots)
    msgDeserPhys := fun _ _ => ext.fmtPhys, msgDeserSlots := fun _ _ => ext.fmtSlots
    statesFromPbPhys := statesFromPbPhysNeed fromPbDeps, statesFromPbSlots := statesFromPbSlotsNeed fromPbDeps
    statesRecvPhys := fun st _ => spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) recvDeps st
    statesRecvSlots := fun st _ => spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) recvDeps st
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
      spqr_init_inner_atom_ok F K m initDeps oP aP dqK v d ak emp pa sa hpl.initApi (init_inner_code_of_full hctx) hmax
    msg_deserialize_ok := msg_deserialize_once_ok env hpl hctx ext gid0 ma0 m0 paFloor saFloor
    states_from_pb_ok := states_from_pb_heapMax_ok hpl fromPbDeps hctx hheapMax
    states_recv_ok := states_recv_ct1AckByte_heapMax_ok hpl recvDeps hctx hro hlog hheapMax
    states_into_pb_ok := states_into_pb_once_ok env hpl hctx sib gid0 ma0 m0 paFloor saFloor
    chain_from_pb_ok := chain_from_pb_top_ok m hpl hchLoaded 1680 hde
    chain_new_ok := chain_new_top_ok m hpl hchLoaded chainDeps
    chain_from_ok := chain_from_top_ok m hpl hchLoaded chainDeps
    chainIntoPb_phys_ge := fun _ => Nat.le_refl _
    chain_into_pb_ok := chain_into_pb_top_ok m hpl hchLoaded 4880 1680 (shim_once_ok env) (alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor) hde
    chain_add_epoch_ok := chain_add_epoch_top_ok m hpl hchLoaded chainDeps
      (Nat.le_trans (by decide : 80 ≤ 1680) (Nat.le_add_left 1680 hs)) hheapMax
    chain_recv_key_ok := chain_recv_key_once_ok F K env hpl hctx hro ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
    drop_chain_ok := drop_chain_top_ok m hpl hchCode 1680 hde
    drop_opt_chain_pb_ok := fun p opt pa sa => drop_opt_chain_pb_ok m p opt pa sa 1680 hpl.chain hchLoaded hde
    drop_slice_epoch_pb_ok := fun bp es pa sa => drop_slice_epoch_pb_atom_ok m bp es pa sa 1680 hpl.chain hchCode hde
    drop_pb_inner_ok := fun p pb pa sa => drop_glue_opt_pq_inner_pb_once_ok env shaInv gid0 ma0 m0 paFloor saFloor p pb pa sa hpl hctx hde
    drop_states_ok := fun p st pa sa => drop_glue_states_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde
    drop_pq_state_ok := fun p st pa sa => drop_glue_pq_ratchet_state_pb_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde }

/-! ## 3. Pooled `.gib2` Entrypoints (`spqr_recv_sharedOnce_ok` & `spqr_recv_cli_sharedOnce_ok`) -/

private theorem to_topApi {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) : ctx ⊢ SpqrTopApiCodeCtx pl :=
  Entails.trans (dup_ctx hctx hro) (by extract_loaded_ctx)

/-- Pooled `.gib2` `spqr::recv` contract (`64 MiB` / `16,384` slots) entering `mSharedOnce` with
floor `(pa - SPQR_RECV_POOL_PHYS, sa - SPQR_RECV_POOL_SLOTS)` and marginal window
`(SPQR_SHARED_MARGINAL_PHYS, SPQR_SHARED_MARGINAL_SLOTS)`. -/
theorem spqr_recv_sharedOnce_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat) (hstate_lt : stateBs.length < 2 ^ 32)
    (hbudget : ∀ gid0 ma0 m0 paFloor saFloor : Nat,
      let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
      !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic →
      recvPhysNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS ∧
        recvSlotsNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS ∧ recvStackNeed d ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        stateBs msgBs (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvSpec, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn (MallocngBlock γ) stateVecPtr dqSt stateBs ∗
    SpqrByteVecOwn (MallocngBlock γ) msgVecPtr dqMsg msgBs ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
    (SpqrOnceStorageInv pl ∗ shaInv)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
        stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stateBs.length < 2 ^ 61 ∧ msgBs.length < 2 ^ 61 ∧
        !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic ∧
        SPQR_RECV_POOL_PHYS ≤ pa ∧ SPQR_RECV_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst61, hmsg61, hnoP, hpa, hsa⟩ => ?_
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
        SpqrByteVecOwn (MallocngBlock γ) stateVecPtr dqSt stateBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgVecPtr dqMsg msgBs ∗
        (SpqrOnceStorageInv pl ∗ shaInv)))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
  have ⟨hp_need, hs_need, hstk_need⟩ := hbudget gid0 ma0 m0 paFloor saFloor hnoP
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have hcall := spqr_recv_sym_ok F K (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) d
    stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs emp
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    hpl.topApi (to_topApi hctx hro) hlog hstate_lt hmax rb cap hsp (Nat.le_trans hstk_need hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, hst61, hmsg61, hnoP, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

/-- Pooled `.gib2` `Cli.ExtDepsProtocol3.spqrRecvSpec` contract (`64 MiB` / `16,384` slots),
`rfl`-aligned on `RustVecU8Own = SpqrByteVecOwn` and `SpqrRecvResultOwn = RecvResultOwn`. -/
theorem spqr_recv_cli_sharedOnce_ok (F : ShaCompress) (K : MlKem)
    (stateValid : List (BitVec 8) → Prop) (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hbudget : ∀ gid0 ma0 m0 paFloor saFloor : Nat,
      let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
      stateValid stateBs → stateBs.length ≤ 300000 → msgBs.length ≤ 2097152 →
      !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic → recvTerminates stateBs msgBs →
      recvPhysNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS ∧
        recvSlotsNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS ∧ recvStackNeed d ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (Cli.ExtDepsProtocol3.spqrRecvSpec F K stateValid recvTerminates
        env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [Cli.ExtDepsProtocol3.spqrRecvSpec]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = RecvResultOwn := rfl
  rw [hvec, hres]
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn env.mGib2.Block stateVecPtr dqSt stateBs ∗
    SpqrByteVecOwn env.mGib2.Block msgVecPtr dqMsg msgBs ∗ env.mGib2.Heap pa sa ∗
    (SpqrOnceStorageInv pl ∗ shaInv)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
        stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ stateValid stateBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic ∧
        recvTerminates stateBs msgBs ∧ SPQR_RECV_POOL_PHYS ≤ pa ∧ SPQR_RECV_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, hval, hmsg2m, hnoP, hterm, hpa, hsa⟩ => ?_
  have hcall := spqr_recv_sharedOnce_ok F K env hpl hctx hro hlog sib ext hmemset hmemmove
    stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs pa sa stackNeed
    (by omega) (fun g m1 m2 pf sf hnp => hbudget g m1 m2 pf sf hval hst300k hmsg2m hnp hterm)
    rb cap hsp hcap
  refine Reaches.mono_pre ?_ hcall
  dsimp only [spqrRecvSpec, rest0]
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
        hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, hpa, hsa⟩ Entails.rfl))))
  sep_perm

end LibsignalBinary.Proofs.Spqr.PoolAlloc5a
