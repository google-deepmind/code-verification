/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbWf -- proof-setup: allow-public-import
import ProofLib.Arm64
import VerifiedLibraries.Mallocng
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.CpuCheck
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Spqr.ErrorFmt
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.MsgSerialize
import LibsignalBinary.Proofs.Spqr.MsgDeserialize
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.ChunkedSend
import LibsignalBinary.Proofs.Spqr.KdfAuth
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.ProtoDropInner
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkip
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge
import LibsignalBinary.Proofs.Spqr.ProtoEncodeState
import LibsignalBinary.Proofs.Spqr.ProtoDecodeState
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPb
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.StatesIntoPb
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.InitApiInner
import LibsignalBinary.Proofs.Spqr.InitApi
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApi
import GeneratedLean.SpqrAtoms

/-!
# `libsignal-cli` SPQR v1.6.0 Subsystem Top Proof (`LibsignalBinary.Proofs.Spqr.Top`)

Closes `spqr_satisfies` (`SpqrSatisfiesModule`) and `spqr_full_satisfies` (`SpqrFullContracts`)
with `0` `sorry`s across all 32 `SpqrAtoms` exports in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Top

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp VaGranularity emp
  sepAnd_intro sepExists_elim pure_intro pers_and_eq_sepConj
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (
  Gib2IfacePred MallocngHeapPAt MallocngIface MallocngPlacement mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyAtom)
open VerifiedLibraries.RustStd (rdlAllocSpec rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Message MlKem PqRatchetState States V1State spqrAuthApi spqrPolyApi
)
open LibsignalBinary.Proofs.Wire.Prost (ProstCodeCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrPlacement SpqrSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx spqrLoaded_to_recvCodeCtx
)
open LibsignalBinary.Proofs.Spqr.BundleSpec (SpqrFullContracts)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (
  growOneChainEpochAtom growOneGf16Atom growOnePolyAtom growOnePtAtom growOnePtSliceAtom
  grow_one_chain_epoch_fresh_sym_ok grow_one_chain_epoch_grow_sym_ok
  grow_one_gf16_fresh_sym_ok grow_one_gf16_grow_sym_ok
  grow_one_poly_fresh_sym_ok grow_one_poly_grow_sym_ok
  grow_one_pt_fresh_sym_ok grow_one_pt_grow_sym_ok
  grow_one_ptslice_fresh_sym_ok grow_one_ptslice_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuCodeCtx use_accelerated_once_call_sym_ok)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (spqr_once_call_unpacked_sym_ok)
open LibsignalBinary.Proofs.Spqr.Varint (
  decodeVarintSlowAtom decode_varint_slow_some_sym_ok decode_varint_slow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (SpqrErrorFmtCodeCtx spqr_error_fmt_sym_ok)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (SpqrMsgFmtCodeCtx spqrMessageDeserializeAtom)
open LibsignalBinary.Proofs.Spqr.MsgSerialize (spqr_message_serialize_sym_ok)
open LibsignalBinary.Proofs.Spqr.MsgDeserialize (
  spqr_message_deserialize_atom_ct1AckByte_ok spqr_message_deserialize_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Poly (
  PolyLoadedCtx spqr_poly_add_chunk_call_ok spqr_poly_add_chunk_ok spqr_poly_decoded_msg_ok
  spqr_poly_decoded_msg_ready_ok spqr_poly_decoder_from_pb_ok spqr_poly_decoder_into_pb_ok
  spqr_poly_encode_bytes_call_ok spqr_poly_encode_bytes_ok spqr_poly_encoder_from_pb_ok
  spqr_poly_encoder_from_pb_tag64_ok spqr_poly_encoder_into_pb_ok
  spqr_poly_next_chunk_chunked_ok spqr_poly_next_chunk_ok spqr_poly_next_chunk_tag64_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (
  ct1RecvSendEkChunkAtom ct1SampledSendCt1ChunkAtom ct2SampledSendCt2ChunkAtom
  ekRecvCt1SampledSendCt1ChunkAtom headerSentSendEkChunkAtom
  ct1Recv_send_ek_chunk_sym_ok ct1Sampled_send_ct1_chunk_sym_ok
  ct2Sampled_send_ct2_chunk_sym_ok ekRecvCt1Sampled_send_ct1_chunk_sym_ok
  headerSent_send_ek_chunk_sym_ok keysSampled_send_hdr_chunk_sym_ok
)
open LibsignalBinary.Proofs.Spqr.KdfAuth (
  auth_new_for_init_deps_ok spqr_auth_mac_hdr_sym_ok spqr_auth_update_sym_ok
  spqr_auth_update_uniform_sym_ok spqr_hkdf_to_vec_sym_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vec_deque_chain_epoch_grow_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainDefs (SpqrChainCodeCtx)
open LibsignalBinary.Proofs.Spqr.Chain (
  ChainLoadedCtx chain_add_epoch_ok chain_from_ok chain_from_pb_ok chain_from_vn_ok
  chain_into_pb_ok chain_new_ok chain_recv_key_ok chain_send_key_nopanic_ok chain_send_key_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (drop_chain_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  drop_opt_chain_pb_atom_ok drop_slice_epoch_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (
  drop_glue_pq_ratchet_state_pb_ok drop_glue_states_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDropInner (
  drop_glue_pb_chunked_ct1_received_ok drop_glue_pb_chunked_ek_sent_ct1_received_ok
  drop_glue_pb_chunked_header_received_ok drop_glue_pb_chunked_header_sent_ok
  drop_glue_pb_chunked_no_header_received_ok drop_glue_v1_state_pb_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (
  drop_glue_pb_unchunked_ct1_sent_ek_received_ok drop_glue_poly_encoder_pb_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodeCodeCtx ProtoVarintCodeCtx)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintSkip (prost_skip_field_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge (prost_bytes_merge_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeState (pq_ratchet_state_encode_to_vec_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (
  ProtoDecodeCodeCtx ProtoDecodeCrossROData ProtoDecodeDropDeps ProtoDecodeLeafDeps
  spqr_decode_state_sym_ok
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPb (spqr_states_from_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (SpqrStatesIntoPbCodeCtx)
open LibsignalBinary.Proofs.Spqr.StatesIntoPb (states_into_pb_sym_ok)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrInitApiCodeCtx SpqrMaxLogOffCtx pqRatchetEncodeToVecAtom
)
open LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok)
open LibsignalBinary.Proofs.Spqr.InitApi (spqr_initial_state_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.Defs (spqrStatesFromPbSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrInitInnerAtom statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecv (
  spqrStatesRecvPhysNeed spqrStatesRecvSlotsNeed spqrStatesRecvStackNeed
  statesRecvCt1AckByteSpec states_recv_atom_ct1AckByte_ok states_recv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiCodeCtx)
open LibsignalBinary.Proofs.Spqr.TopApi (spqr_recv_sym_ok)

export LibsignalBinary.Proofs.Spqr.StatesFromPbWf (decoderFromPbStateDecode_wf states_from_pb_wf)

/-! ## 1. `Link.lean` Subsystem Compatibility Entrypoint -/

/-- `Spqr` subsystem compatibility theorem consumed by `LibsignalBinary.Proofs.Link`. -/
theorem spqr_satisfies {pl : LinkPlacement} (hpl : SpqrPlacement pl) :
    SpqrSatisfiesModule pl where
  placement := hpl
  decode_varint_slow_ok oP sP dP dqO dqD bs eSN ePre ePost hsym hctx hven herr :=
    decode_varint_slow_sym_ok oP sP dP dqO dqD bs eSN ePre ePost hsym hctx hven herr
  decode_varint_slow_some_ok oP sP dP dqO dqD bs val k hsym hctx :=
    decode_varint_slow_some_sym_ok oP sP dP dqO dqD bs val k hsym hctx

/-! ## 2. Context Projections & `spqr::decode_state` Drop-Glue Wiring -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono ha hb)

private theorem to_poly {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ PolyLoadedCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_errFmt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrErrorFmtCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_cpu {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrCpuCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_chainCode {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrChainCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_chainLoaded {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ ChainLoadedCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_msgFmt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrMsgFmtCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_varint {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ ProtoVarintCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_protoEnc {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ ProtoEncodeCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_statesFromPb {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrStatesFromPbCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_statesIntoPb {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrStatesIntoPbCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_initApi {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ SpqrInitApiCodeCtx pl :=
  Entails.trans h (by extract_loaded_ctx)

private theorem to_topApi {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) :
    ctx ⊢ SpqrTopApiCodeCtx pl :=
  Entails.trans (dup_ctx hctx hro) (by extract_loaded_ctx)

private theorem to_protoDecCode {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hp : ctx ⊢ ProstCodeCtx pl)
    (hm : ctx ⊢ CodeAtomLoaded memcpyAtom pl) : ctx ⊢ ProtoDecodeCodeCtx pl :=
  Entails.trans (dup_ctx hctx (dup_ctx hp hm)) (by extract_loaded_ctx)

private theorem to_protoDecRo {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ SpqrExtRoCtx pl) : ProtoDecodeCrossROData pl ctx :=
  ⟨Entails.trans hro (by extract_loaded_ctx),
    ⟨Entails.trans hro (by extract_loaded_ctx), Entails.trans hro (by extract_loaded_ctx),
     Entails.trans hro (by extract_loaded_ctx), Entails.trans hro (by extract_loaded_ctx),
     Entails.trans hro (by extract_loaded_ctx), Entails.trans hro (by extract_loaded_ctx),
     Entails.trans hro (by extract_loaded_ctx), Entails.trans hro (by extract_loaded_ctx),
     Entails.trans hro (by extract_loaded_ctx)⟩⟩

private theorem dropGlue_mono_stack {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {ptr : BitVec 64} {sz : Nat} {own : SepProp}
    {pa sa sn1 sn2 : Nat} (hle : sn1 ≤ sn2)
    (hok : AbiCallOk onExit entry ctx (dropGlueSpec heap ptr sz own pa sa sn1)) :
    AbiCallOk onExit entry ctx (dropGlueSpec heap ptr sz own pa sa sn2) :=
  AbiCallOk.conseq (spec := dropGlueSpec heap ptr sz own pa sa sn1)
    hle (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

private theorem mk_protoDecDrops {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (l : ProtoDecodeLeafDeps onExit pl ctx m) :
    ProtoDecodeDropDeps onExit pl ctx m
      (96 + l.freeStack) (96 + l.freeStack) (48 + l.freeStack) (96 + l.freeStack) := by
  have hd := spqrLoaded_to_protoDropCodeCtx hctx
  exact
    { drop_pq_ok := fun p st pa sa =>
        drop_glue_pq_ratchet_state_pb_ok m p st pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok
      v1 :=
        { drop_opt_inner_ok := fun p v pa sa =>
            drop_glue_v1_state_pb_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok
          drop_poly_enc_ok := fun p e pa sa =>
            drop_glue_poly_encoder_pb_ok m p e pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok
          drop_chunked_hs_ok := fun p v pa sa =>
            drop_glue_pb_chunked_header_sent_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok
          drop_chunked_cr_ok := fun p v pa sa =>
            dropGlue_mono_stack (by omega)
              (drop_glue_pb_chunked_ct1_received_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok)
          drop_chunked_hr_ok := fun p v pa sa =>
            dropGlue_mono_stack (by omega)
              (drop_glue_pb_chunked_header_received_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok)
          drop_chunked_nhr_ok := fun p v pa sa =>
            dropGlue_mono_stack (by omega)
              (drop_glue_pb_chunked_no_header_received_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok)
          drop_chunked_escr_ok := fun p v pa sa =>
            dropGlue_mono_stack (by omega)
              (drop_glue_pb_chunked_ek_sent_ct1_received_ok m p v pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok)
          drop_unchunked_cser_ok := fun p u pa sa =>
            dropGlue_mono_stack (by omega)
              (drop_glue_pb_unchunked_ct1_sent_ek_received_ok m p u pa sa l.freeStack hpl.protoDrop hd l.dealloc_ok) } }

/-! ## 3. Complete `spqr_full_satisfies` Proof Across All 32 `SpqrAtoms` Exports -/

/-- Complete `0-sorry` proof of `SpqrFullContracts pl` for any placement satisfying
`SpqrFullPlacement pl`. -/
theorem spqr_full_satisfies {pl : LinkPlacement} (hpl : SpqrFullPlacement pl) :
    SpqrFullContracts pl where
  placement := hpl
  decode_varint_slow_ok oP sP dP dqO dqD bs eSN ePre ePost hctx herr :=
    decode_varint_slow_sym_ok oP sP dP dqO dqD bs eSN ePre ePost hpl.sym_decode_varint_slow
      (Entails.trans hctx (by extract_loaded_ctx)) hpl.ven_decode_varint_slow herr
  decode_varint_slow_some_ok oP sP dP dqO dqD bs val k hctx :=
    decode_varint_slow_some_sym_ok oP sP dP dqO dqD bs val k hpl.sym_decode_varint_slow
      (Entails.trans hctx (by extract_loaded_ctx))
  grow_one_gf16_fresh_ok m sP oP pa sa aSN hctx hsh hal :=
    grow_one_gf16_fresh_sym_ok m sP oP pa sa aSN hpl.rawVec.sym_grow_gf16
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_gf16_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hsh hal
  grow_one_gf16_grow_ok m sP oP oc bs pa sa rSN hctx hr :=
    grow_one_gf16_grow_sym_ok m sP oP oc bs pa sa rSN hpl.rawVec.sym_grow_gf16
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_gf16_fg hpl.rawVec.ven_fg_realloc hr
  grow_one_pt_fresh_ok m sP oP pa sa aSN hctx hsh hal :=
    grow_one_pt_fresh_sym_ok m sP oP pa sa aSN hpl.rawVec.sym_grow_pt
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_pt_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hsh hal
  grow_one_pt_grow_ok m sP oP oc bs pa sa rSN hctx hr :=
    grow_one_pt_grow_sym_ok m sP oP oc bs pa sa rSN hpl.rawVec.sym_grow_pt
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_pt_fg hpl.rawVec.ven_fg_realloc hr
  grow_one_ptslice_fresh_ok m sP oP pa sa aSN hctx hsh hal :=
    grow_one_ptslice_fresh_sym_ok m sP oP pa sa aSN hpl.rawVec.sym_grow_ptslice
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_ptslice_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hsh hal
  grow_one_ptslice_grow_ok m sP oP oc bs pa sa rSN hctx hr :=
    grow_one_ptslice_grow_sym_ok m sP oP oc bs pa sa rSN hpl.rawVec.sym_grow_ptslice
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_ptslice_fg hpl.rawVec.ven_fg_realloc hr
  grow_one_poly_fresh_ok m sP oP pa sa aSN hctx hsh hal :=
    grow_one_poly_fresh_sym_ok m sP oP pa sa aSN hpl.rawVec.sym_grow_poly
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_poly_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hsh hal
  grow_one_poly_grow_ok m sP oP oc bs pa sa rSN hctx hr :=
    grow_one_poly_grow_sym_ok m sP oP oc bs pa sa rSN hpl.rawVec.sym_grow_poly
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_poly_fg hpl.rawVec.ven_fg_realloc hr
  grow_one_chain_epoch_fresh_ok m sP oP pa sa aSN hctx hsh hal :=
    grow_one_chain_epoch_fresh_sym_ok m sP oP pa sa aSN hpl.rawVec.sym_grow_epoch
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hsh hal
  grow_one_chain_epoch_grow_ok m sP oP oc bs pa sa rSN hctx hr :=
    grow_one_chain_epoch_grow_sym_ok m sP oP oc bs pa sa rSN hpl.rawVec.sym_grow_epoch
      (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
      hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_realloc hr
  vec_deque_chain_epoch_grow_ok m hdrP oc links pa sa aSN rSN hctx hsh hal hre hmc hmm :=
    vec_deque_chain_epoch_grow_sym_ok m hdrP oc links pa sa aSN rSN hpl.chain
      (to_chainCode hctx) hsh hal hre hmc hmm
  mk_cpu_init_deps _ _ _ _ _ _ _ hctx honce hcas hswp hhw hpmull :=
    { storage_align := hpl.gf16.storage_align, sym_once := hpl.sym_once_call, code_once := honce
      code_cpu := to_cpu hctx, ven_cas1 := hpl.ven_once_cas1, ven_cas2 := hpl.ven_once_cas2
      ven_swp := hpl.ven_once_swp, ven_init := hpl.ven_cpu_init
      cas_ok := hcas, swp_ok := hswp, hwcap_ok := hhw, pmull_ok := hpmull }
  use_accelerated_once_call_ok clP optP lse dqL fl hwV hwSN hwPr hwPo hdeps :=
    use_accelerated_once_call_sym_ok clP optP lse dqL fl hwV hwSN hwPr hwPo hdeps
  once_call_unpacked_ok clP optP lse dqL fl hwV hwSN hwPr hwPo hdeps :=
    spqr_once_call_unpacked_sym_ok clP optP lse dqL fl hwV hwSN hwPr hwPo hdeps
  hkdf_to_vec_ok sP iP nP srP dqS dqI dqN s i n l pa sa pn sln sn hctx hro hd hp hs hsn :=
    spqr_hkdf_to_vec_sym_ok hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hd
      sP iP nP srP dqS dqI dqN s i n l pa sa pn sln sn hp hs hsn
  auth_update_ok sP kP dqK auth ep k pa sa pn sln sn hctx hro hd hp hs hsn :=
    spqr_auth_update_sym_ok hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hd
      sP kP dqK auth ep k pa sa pn sln sn hp hs hsn
  auth_update_uniform_ok sP kP dqK auth ep k pa sa hctx hro hd hsn :=
    spqr_auth_update_uniform_sym_ok hsn hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hd
      sP kP dqK auth ep k pa sa
  auth_mac_hdr_ok sP hP srP dqS dqH auth ep hdr mac pa sa pn sln sn hctx hro hd hp hs hsn hh :=
    spqr_auth_mac_hdr_sym_ok hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hd
      sP hP srP dqS dqH auth ep hdr mac pa sa pn sln sn hp hs hsn hh
  auth_new_for_init_ok oP vP rk pa sa hctx hro hd hm hu hn h1 h2 h3 h4 h5 h6 :=
    auth_new_for_init_deps_ok hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) hd hm hu hn
      oP vP rk pa sa h1 h2 h3 h4 h5 h6
  poly_encode_bytes_ok m srP mP dqM msg pa sa a d r hctx hd :=
    spqr_poly_encode_bytes_ok m srP mP dqM msg pa sa a d r hpl.poly (to_poly hctx) hd
  poly_encode_bytes_call_ok m srP mP dqM msg res pa sa pn sln sn a d r hctx hd hp hs hsn :=
    spqr_poly_encode_bytes_call_ok m srP mP dqM msg res pa sa pn sln sn a d r
      hpl.poly (to_poly hctx) hd hp hs hsn
  poly_next_chunk_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI hctx hd hcpu hb :=
    spqr_poly_next_chunk_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI
      hpl.poly (to_poly hctx) hd hcpu hb
  poly_next_chunk_chunked_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI hctx hd hcpu :=
    spqr_poly_next_chunk_chunked_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI
      hpl.poly (to_poly hctx) hd hcpu
  poly_next_chunk_tag64_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI hctx hd hcpu :=
    spqr_poly_next_chunk_tag64_ok m sP srP enc pa sa a d r lse dqL fl hwSN hwI
      hpl.poly (to_poly hctx) hd hcpu
  poly_add_chunk_ok m sP cP dqC dec ch pa sa a d r hctx hd :=
    spqr_poly_add_chunk_ok m sP cP dqC dec ch pa sa a d r hpl.poly (to_poly hctx) hd
  poly_add_chunk_call_ok m sP cP dqC dec dec' ch pa sa pn sln sn a d r hctx hd hp hs hsn :=
    spqr_poly_add_chunk_call_ok m sP cP dqC dec dec' ch pa sa pn sln sn a d r
      hpl.poly (to_poly hctx) hd hp hs hsn
  poly_decoded_msg_ready_ok m sP srP dqD dec optM pa sa a d r hctx hd :=
    spqr_poly_decoded_msg_ready_ok m sP srP dqD dec optM pa sa a d r hpl.poly (to_poly hctx) hd
  poly_decoded_msg_ok m sP srP dqD dec optM pa sa a d r lse dqL fl hwSN hwI hctx hd hcpu :=
    spqr_poly_decoded_msg_ok m sP srP dqD dec optM pa sa a d r lse dqL fl hwSN hwI
      hpl.poly (to_poly hctx) hd hcpu
  poly_encoder_into_pb_ok m oP sP enc pa sa a d r hctx hd :=
    spqr_poly_encoder_into_pb_ok m oP sP enc pa sa a d r hpl.poly (to_poly hctx) hd
  poly_decoder_into_pb_ok m oP sP dec pa sa a d r hctx hd :=
    spqr_poly_decoder_into_pb_ok m oP sP dec pa sa a d r hpl.poly (to_poly hctx) hd
  poly_encoder_from_pb_tag64_ok m srP pbP pb res pa sa a d r hctx hd :=
    spqr_poly_encoder_from_pb_tag64_ok m srP pbP pb res pa sa a d r hpl.poly (to_poly hctx) hd
  poly_encoder_from_pb_ok m srP pbP pb res pa sa a d r hctx hd :=
    spqr_poly_encoder_from_pb_ok m srP pbP pb res pa sa a d r hpl.poly (to_poly hctx) hd
  poly_decoder_from_pb_ok m srP pbP pb res pa sa a d r hctx hd :=
    spqr_poly_decoder_from_pb_ok m srP pbP pb res pa sa a d r hpl.poly (to_poly hctx) hd
  keys_sampled_send_hdr_chunk_ok blk T sP srP e e' ch pr po sn hctx hT hmc hn :=
    keysSampled_send_hdr_chunk_sym_ok blk T sP srP e e' ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hT hmc hn
  ct1_recv_send_ek_chunk_ok blk T sP srP e e' ch pr po sn hctx hT hmc hn :=
    ct1Recv_send_ek_chunk_sym_ok blk T sP srP e e' ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hT hmc hn
  header_sent_send_ek_chunk_ok blk U sP srP e e' d ch pr po sn hctx hU hmc hn :=
    headerSent_send_ek_chunk_sym_ok blk U sP srP e e' d ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hU hmc hn
  ct1_sampled_send_ct1_chunk_ok blk U sP srP e e' d ch pr po sn hctx hU hmc hn :=
    ct1Sampled_send_ct1_chunk_sym_ok blk U sP srP e e' d ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hU hmc hn
  ek_recv_ct1_sampled_send_ct1_chunk_ok blk T sP srP e e' ch pr po sn hctx hT hmc hn :=
    ekRecvCt1Sampled_send_ct1_chunk_sym_ok blk T sP srP e e' ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hT hmc hn
  ct2_sampled_send_ct2_chunk_ok blk T sP srP e e' ch pr po sn hctx hT hmc hn :=
    ct2Sampled_send_ct2_chunk_sym_ok blk T sP srP e e' ch pr po sn hpl.chunkedSend
      (Entails.trans hctx (by extract_loaded_ctx)) hT hmc hn
  chain_from_pb_ok m pbP srP pb pa sa fs hctx hd :=
    chain_from_pb_ok m pbP srP pb pa sa fs hpl.chain (to_chainLoaded hctx) hd
  chain_into_pb_ok m sP srP ch pa sa as_ fs hctx hsh hal hd :=
    chain_into_pb_ok m sP srP ch pa sa as_ fs hpl.chain (to_chainLoaded hctx) hsh hal hd
  chain_from_vn_ok F m dqV vnP srP vn pa sa hctx hd :=
    chain_from_vn_ok F m dqV vnP srP vn pa sa hpl.chain (to_chainLoaded hctx) hd
  chain_add_epoch_ok F m sP esP ch es pa sa hctx hd hpad :=
    chain_add_epoch_ok F m sP esP ch es pa sa hpl.chain (to_chainLoaded hctx) hd hpad
  chain_send_key_ok F m sP srP ch ep pa sa hctx hd :=
    chain_send_key_ok F m sP srP ch ep pa sa hpl.chain (to_chainLoaded hctx) hd
  chain_send_key_nopanic_ok F m sP srP ch ep pa sa hctx hd :=
    chain_send_key_nopanic_ok F m sP srP ch ep pa sa hpl.chain (to_chainLoaded hctx) hd
  chain_new_ok F m dqI srP ikP ikm dir cp pa sa hctx hd :=
    chain_new_ok F m dqI srP ikP ikm dir cp pa sa hpl.chain (to_chainLoaded hctx) hd
  chain_from_ok F m dqV srP opP vnP optPb optVn pa sa hctx hd :=
    chain_from_ok F m dqV srP opP vnP optPb optVn pa sa hpl.chain (to_chainLoaded hctx) hd
  chain_recv_key_ok F m srP sP ch ep idx pa sa hctx hd :=
    chain_recv_key_ok F m srP sP ch ep idx pa sa hpl.chain (to_chainLoaded hctx) hd
  drop_chain_ok m p ch pa sa fs hctx hd :=
    drop_chain_atom_ok m p ch pa sa fs hpl.chain (to_chainCode hctx) hd
  drop_opt_chain_pb_ok m p opt pa sa fs hctx hd :=
    drop_opt_chain_pb_atom_ok m p opt pa sa fs hpl.chain (to_chainCode hctx) hd
  drop_slice_epoch_pb_ok m bp es pa sa fs hctx hd :=
    drop_slice_epoch_pb_atom_ok m bp es pa sa fs hpl.chain (to_chainCode hctx) hd
  message_serialize_ok m mP srP dqM msg idx pa sa aSN rSN hctx hsh hal hre :=
    spqr_message_serialize_sym_ok m mP srP dqM msg idx pa sa aSN rSN
      hpl.msgFmt (to_msgFmt hctx) hsh hal hre
  message_deserialize_ok m oP rP dqR ep rem pa sa fP fS fSt dSN hctx hfmt hd :=
    spqr_message_deserialize_atom_ok m hpl.msgFmt oP rP dqR ep rem pa sa fP fS fSt dSN
      (Entails.trans hctx (by extract_loaded_ctx)) hfmt hd
  message_deserialize_ct1AckByte_ok m oP rP dqR ep rem pa sa fP fS fSt dSN hctx hfmt hd :=
    spqr_message_deserialize_atom_ct1AckByte_ok m hpl.msgFmt oP rP dqR ep rem pa sa fP fS fSt dSN
      (Entails.trans hctx (by extract_loaded_ctx)) hfmt hd
  error_fmt_ok vt deps sP dq err fP dP fdq fl pr s hctx :=
    spqr_error_fmt_sym_ok vt deps sP dq err fP dP fdq fl pr s hpl.errorFmt (to_errFmt hctx)
  prost_decode_varint_ok hp blk bPP sP dP dq bs pa sa aSN hlt hctx herr :=
    prost_decode_varint_atom_ok hp blk bPP sP dP dq bs pa sa aSN hlt hpl.protoEncode
      (to_varint hctx) herr
  prost_skip_field_ok hp blk wt tag dp bPP sP dP dq bs pa sa aSN hlt hctx herr :=
    prost_skip_field_atom_ok hp blk wt tag dp bPP sP dP dq bs pa sa aSN hlt hpl.protoEncode
      (to_varint hctx) herr
  prost_bytes_merge_ok m vtE fnE vtEv fnEv fSN dSN aSN deps wt vP bPP sP dP dq ob bs pa sa
      hm hctx hsh hal hre hmc herr :=
    prost_bytes_merge_atom_ok m vtE fnE vtEv fnEv fSN dSN aSN deps wt vP bPP sP dP dq ob bs pa sa
      hm hpl.protoEncode (to_varint hctx) hsh hal hre hmc herr
  decode_state_ok l vP srP dq bs pa sa pn sln sn hctx hro hp hmc hlen hpn hsln hsn :=
    spqr_decode_state_sym_ok l (96 + l.freeStack) (96 + l.freeStack) (48 + l.freeStack)
      (96 + l.freeStack) vP srP dq bs pa sa pn sln sn hpl.protoDecode
      (to_protoDecCode hctx hp hmc) (to_protoDecRo hro) (mk_protoDecDrops hpl hctx l)
      hlen hpn hsln hsn
  pq_ratchet_encode_to_vec_ok m oP sP dq st pa sa aSN pn sln sn hctx hmc hsh hal hm hp hs hsn :=
    pq_ratchet_state_encode_to_vec_atom_ok m oP sP dq st pa sa aSN pn sln sn
      hpl.protoEncode hpl.protoDecode.sym_memcpy (to_protoEnc hctx) hmc hsh hal hm hp hs hsn
  drop_states_ok m p st pa sa dSN hctx hd :=
    drop_glue_states_ok m p st pa sa dSN hpl.protoDrop (spqrLoaded_to_protoDropCodeCtx hctx) hd
  drop_pq_ratchet_state_pb_ok m p st pa sa dSN hctx hd :=
    drop_glue_pq_ratchet_state_pb_ok m p st pa sa dSN hpl.protoDrop
      (spqrLoaded_to_protoDropCodeCtx hctx) hd
  drop_v1_state_pb_ok m p pb pa sa dSN hctx hd :=
    drop_glue_v1_state_pb_ok m p pb pa sa dSN hpl.protoDrop
      (spqrLoaded_to_protoDropCodeCtx hctx) hd
  states_from_pb_ok m deps pbP srP pb pa sa pn sln sn hctx hm hp hs hsn :=
    spqr_states_from_pb_sym_ok m deps hpl.statesFromPb pbP srP pb pa sa pn sln sn
      hm hp hs hsn (to_statesFromPb hctx)
  states_into_pb_ok m eP eS dP dS eSN dSN aSN fSN sP srP st pa sa pn sln sn
      hctx hct hp hs hsn hmc hsh hal hd henc hdec :=
    states_into_pb_sym_ok m hpl.statesIntoPb eP eS dP dS eSN dSN aSN fSN sP srP st pa sa pn sln sn
      hct hp hs hsn
      (Entails.trans (to_statesIntoPb hctx) (by extract_loaded_ctx))
      (Entails.trans (to_statesIntoPb hctx) (by extract_loaded_ctx))
      hmc hsh hal hd henc hdec
  initial_state_ok F K m deps pP aP srP dqP dqK params ex pa sa hctx hlog hm :=
    spqr_initial_state_sym_ok F K m deps pP aP srP dqP dqK params ex pa sa
      hpl.initApi (to_initApi hctx) hlog hm
  init_inner_ok F K m deps oP aP dqK v d ak ex pa sa hctx hm :=
    spqr_init_inner_atom_ok F K m deps oP aP dqK v d ak ex pa sa
      hpl.initApi (Entails.trans hctx (by extract_loaded_ctx)) hm
  states_recv_ok deps oP sP mP dqM st msg pa sa hctx hro hlog hwf hrk hna :=
    states_recv_atom_ok deps oP sP mP dqM st msg pa sa
      (spqrLoaded_to_recvCodeCtx hctx hro) hpl.recv hlog hwf hrk hna
  states_recv_ct1AckByte_ok deps oP sP mP dqM st msg pa sa hctx hro hlog hwf hrk :=
    states_recv_atom_ct1AckByte_ok deps oP sP mP dqM st msg pa sa
      (spqrLoaded_to_recvCodeCtx hctx hro) hpl.recv hlog hwf hrk
  recv_ok F K m d stP msgP srP dqS dqM stBs msgBs ex pa sa hctx hro hlog hlt hmax :=
    spqr_recv_sym_ok F K m d stP msgP srP dqS dqM stBs msgBs ex pa sa
      hpl.topApi (to_topApi hctx hro) hlog hlt hmax

/-! ## 4. `SpqrTopApiDeps` `.gib2` Heap-Bound & `StatesWf` Callee Wiring Helpers -/

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro h Entails.rfl

/-- Every `.gib2` `mkMallocngIfaceGib2` heap witness bounds `physAvail ≤ MAX_MALLOC_REQ`
(`2 GiB ≤ 20 GiB`), discharging `MAX_MALLOC_REQ` side conditions inside `SpqrTopApiDeps`. -/
theorem mkMallocngIfaceGib2_heap_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (pa sa : Nat) :
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Heap pa sa ⊢
      ⌜pa ≤ MAX_MALLOC_REQ⌝ := by
  dsimp only [mkMallocngIfaceGib2]
  unfold MallocngHeapPAt
  refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun _ => ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hgib⟩ => ?_
  unfold Gib2IfacePred VaGranularity.slotBytes at hgib
  dsimp only at hgib
  unfold MAX_MALLOC_REQ
  exact pure_intro (by omega)

/-- Ready-to-use `SpqrTopApiDeps.states_recv_ok` adapter for any allocator whose `Heap pa sa`
entails `⌜pa ≤ MAX_MALLOC_REQ⌝` (such as `mkMallocngIfaceGib2_heap_le_max`). -/
theorem states_recv_ct1AckByte_heapMax_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrFullPlacement pl) (deps : SpqrRecvDeps F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hheap : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (pa sa : Nat)
    (hwf : StatesWf st) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        pa sa
        (spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps st)
        (spqrStatesRecvStackNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) deps)) := by
  intro rb cap hsp hneed
  refine Reaches.mono_pre
    (keep_pure (Entails.trans (by dsimp only [statesRecvCt1AckByteSpec]; sep_cancel) (hheap pa sa)))
    (Reaches.pure_left fun hpa =>
      states_recv_atom_ct1AckByte_ok deps outPtr selfPtr msgPtr dqMsg st msg pa sa
        (spqrLoaded_to_recvCodeCtx hctx hro) hpl.recv hlog hwf (Or.inr hpa) rb cap hsp hneed)

/-- Ready-to-use `SpqrTopApiDeps.states_from_pb_ok` adapter under `m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝`. -/
theorem states_from_pb_heapMax_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrFullPlacement pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hheap : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
        (statesFromPbPhysNeed deps pb)
        (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  intro rb cap hsp hneed
  refine Reaches.mono_pre
    (keep_pure (Entails.trans (by dsimp only [statesFromPbSpec]; sep_cancel) (hheap pa sa)))
    (Reaches.pure_left fun hpa =>
      spqr_states_from_pb_sym_ok m deps hpl.statesFromPb pbPtr sretPtr pb pa sa
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesFromPbStackNeed deps)
        (Or.inr hpa) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (to_statesFromPb hctx) rb cap hsp hneed)

/-- Ready-to-use `SpqrTopApiDeps.encode_to_vec_ok` adapter under `m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝`. -/
theorem pq_ratchet_encode_to_vec_heapMax_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : SpqrFullPlacement pl) (aSN : Nat)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hmc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsh : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hal : ∀ a s : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block a s aSN))
    (hheap : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
        (pqRatchetEncodePhysNeed st)
        (pqRatchetEncodeSlotsNeed st)
        (pqRatchetEncodeStackNeed aSN)) := by
  intro rb cap hsp hneed
  refine Reaches.mono_pre
    (keep_pure (Entails.trans (by dsimp only [pqRatchetEncodeToVecSpec]; sep_cancel) (hheap pa sa)))
    (Reaches.pure_left fun hpa =>
      pq_ratchet_state_encode_to_vec_atom_ok m outVecPtr selfPtr dq st pa sa aSN
        (pqRatchetEncodePhysNeed st) (pqRatchetEncodeSlotsNeed st) (pqRatchetEncodeStackNeed aSN)
        hpl.protoEncode hpl.protoDecode.sym_memcpy (to_protoEnc hctx)
        hmc hsh (hal pa sa) (Or.inr hpa) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        rb cap hsp hneed)

end LibsignalBinary.Proofs.Spqr.Top
