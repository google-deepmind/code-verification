/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5PksmTryFromDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Protocol.CodecsPksm2
import LibsignalBinary.Proofs.Protocol.CodecsPksm3a
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a

/-!
# `P028` (`PreKeySignalMessage::try_from`) ProofLib V5 Core Proof (`Protocol.CodecsPksm3b`)

Verifies all 163 blocks of `PreKeySignalMessage::try_from` (`pksmTryFromAtom`) directly against
`GeneratedLean.VDec.ProtoV5PksmTryFromDecomp` via ProofLib V5 (`MidProg` / `wpProgCall`)
and exports the polymorphic whole-function seam `pksm_try_from_v5_core_ok`
(parameterized over `ProtoDeser4LoopIface` and `signalMessageTryFromSym`) for
`CodecsPksm3` and `PoolAlloc4i5` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  bupd_intro bupd_mono bupd_trans sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepImp_mp
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup affine_elim
  realizeRODataBytes roDataAtomLoaded_realizes_bytes)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val BlockId AllocaId SymId CallConvTable wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv arm64CallConvTableOf
  FrameChunksAbLayout frameChunksAb Arm64AbiLowerSoundTermNoTpidrWith
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg midAllocaRes progArch wpBlockTerm_bupd_of_absorbs blockAbsorbsBupd)
open ProofLib.Arm64.V5 (mkV4SretSpec Arm64ExtSound arm64ExtSound_empty
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  Arm64ProgLinked arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret bupd_pair)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym
  rdlAllocSpec rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage SignalProtocolError
  preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey
  mergeUint32 mergeBytes skipField recursionLimit protoSignalCodec)
open CryptoVerification.RecordCodecs (decodeIdentityKey)
open CryptoVerification.SignalSession (kyberOk)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  emptyProto mergeProtoField decodeProtoLoop decodeProto kyberPayloadOf pksmParse)
open LibsignalBinary.Generated.Protocol (cst8_offc8Atom cst16_off560Atom cst16_off570Atom
  cst16_off580Atom cst16_off590Atom cst16_off5a0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
  ro_alias_cst8_offc8 ro_alias_cst16_off560 ro_alias_cst16_off580 ro_alias_cst16_off590 ro_alias_cst16_off5a0)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  RustBoxSliceOwn RustVecU8Own OptVecU8Own PublicKeyAt IdentityKeyAt ResultNeg2Own
  SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn rustBoxSliceOwn_of_ret
  vecIntoBoxedSliceAtom boxSliceTryCloneAtom boxSliceTryCloneSpec box_slice_try_clone_ratchet_ok)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn publicKeyDeserializeSym
  publicKeyDeserializeSpec public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (identityKeyTryFromSym identityKeyDecodeSpec
  identity_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec
  drop_glue_decode_error_box_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (dropGlueSpeAtom dropGlueSpeCopySpec
  drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostSkipFieldAtom decodeVarintSliceAtom
  prostInt32MergeAtom prostBytesMergeVecAtom ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk
  freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost vecIntoBoxedSliceBudgetSpec vec_into_boxed_slice_budget_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smSubStackNeed prostKindNonOwning_of_word
  prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0 prostDecodeErrorInner_peek_nz
  skipField_some_suffix mergeUint32_some_suffix mergeBytes_some_suffix)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (sm_subStack_bounds)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (page_add_lo12 lsr32_eq_zero_iff and7_toNat
  wireType_of_lt6 wireType_none_of_ge6 lsr3_w32_eq_div8 decodeKey_of_valid decodeKey_none_of_ge32
  decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 fast1_cursor_advance slice_varint_cursor_advance
  bit7_false_of_sext64 bit7_false_of_sext32 gt10_to_ge11 cleanup_cond_of_pos_cap deserialize_err_cases
  vecIntoBoxed_cost_bounds list_len32_ex ptsTo_split_last_byte cursor_unpack cursor_repack cursor_to_uninit
  sliceRef_to_uninit
  optU32_to_u32_pair ptsToU32_pair_eq_u64 ptsToU64_split_u32 optVec_to_some pack_optU32_some_at
  ro16_as_u128 pk32_0_6_overlap pk32_split bupd_u bupd_u8 bupd_u16 bupd_u32 bupd_u64
  bupd_join_u uninit_split2 sm_pk_overlap_bupd)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (ro16SpeTag)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom signalMessageTryFromSym
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn PreKeySignalMessageOptOwn
  signalMessageTryFromSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmFieldsBounded pksmFieldsBounded_empty
  pksm_mergeField_suffix_only pksm_mergeField_bounded pksm_decodeLoop_fuel_irrel
  pksmPostPhys pksmPostSlots pksmSubStackNeed pksmTryFromStackNeed PksmProtoFieldsOwn speOwn_unpack48)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (PksmProtoFieldsL pksmProtoFieldsL_to_own)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (OptVecHeapOwn CleanupVecOwn SomeCleanupVecOwn
  OptBoxSliceRegOwn add_off_bd pksm_post_subStack_bounds pksm_post_heap_bounds
  optVecU8_to_words optVecHeapOwn_some_to_cleanup someCleanup_to_cleanup optVecHeapOwn_to_cleanup
  optVecHeapOwn_info optVecHeapOwn_borrow optVecHeapOwn_close_borrow repack_rustVecU8_from_heapOwn
  boxSliceRetOwn_ptr_ne_zero pksmParse_none_of_missing pksmParse_none_of_deser_err
  pksmParse_none_of_kyber_false pksmParse_none_of_ik_err pksmParse_none_of_sm_err pksmParse_some_of_ok
  bv64_ne_zero_of_pos and1_optU32Tag_32 reconstruct_32_from_16_16 reconstruct_48_spe_ik
  reconstruct_48_q3 reconstruct_112_q7 unpack_signalMessage_8_112 pack_sret_none_wand
  pack_optKyber_at_90)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (pack_optPreKeyId)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2 (bv64_sub1_eq lsr4_trunc8_eq
  decodeKey_none_of_varint_none pksmParse_none_of_decode_none
  vb_ge30_of_not_lt vb_lt30_of_lt vb_le4f_of_not_gt vb_gt4f_of_gt vb_ge40_iff
  slt1_true_of_zero_or_niche slt1_false_of_pos add2_ne0_of_opt add1_eq0_of_lt63
  w64_lo_u32_pair w64_hi_u32_pair pack_u32_pair_le64 pksm_select_optU32
  elim_pksmCleanup elim_pksmSomeCleanup curve_err_tag_peek slice_split_first
  pack_pksm_empty_proto_fields sret248_split_err0 sret248_split_err1 sret248_split_err16
  sret248_split_err_str sret248_split_deser_err sret248_split_ik_err sret248_split_sm_err
  sret248_split_ok pack_sret248_copy_q0 pack_sret248_copy2_tail232 pack_sret248_str24
  pksm_b148_overlap54_bupd pksm_b143_pack_baseKey ab0_split_b6 ab0_reclaim_b83_tail
  ab0_reclaim_b97_tail ab0_reclaim_80_88 ab0_reclaim_80 ab0_reclaim_88
  ab0_split_b98_head ab0_reclaim_b98_head ab0_split_b117_bk ab0_reclaim_b117_bk
  ab0_reclaim_b143_head ab0_reclaim_b143_tail ab0_cur_err_reclaim)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface
  deserSubDecodeVarintSliceSpec deserSubDecodeVarintSlowSpec
  deserSubSkipFieldSpec deserSubInt32MergeSpec deserSubBytesMergeVecSpec)
open GeneratedLean.VDec.ProtoV5PksmTryFromDecomp (pksmTryFrom_hints pksmTryFrom_l1
  pksmTryFrom_cert1)

/-! ## 1. ProofLib V5 `MidProg` & External Callee Linking -/

attribute [local irreducible] pksmSubStackNeed pksmTryFromStackNeed PreKeySignalMessageOptOwn

private def pksmCallConvs : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [(0, aapcs64CallConv 2 0 0 0 true), (1, aapcs64CallConv 3 1 0 0 false),
     (2, aapcs64CallConv 3 0 0 0 false), (3, aapcs64CallConv 4 1 0 0 false),
     (4, aapcs64CallConv 1 2 0 0 false), (5, aapcs64CallConv 1 1 0 0 false),
     (6, aapcs64CallConv 5 0 0 0 false), (7, aapcs64CallConv 1 0 0 0 false),
     (8, aapcs64CallConv 2 0 0 0 true), (9, aapcs64CallConv 0 0 0 0 false),
     (10, aapcs64CallConv 2 1 0 0 false), (11, aapcs64CallConv 2 2 0 0 false)]

private def pksmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off590Atom.id | 1 => pl.atomAddr cst16_off5a0Atom.id
  | 2 => pl.atomAddr cst16_off580Atom.id | 3 => pl.atomAddr cst8_offc8Atom.id
  | 4 => pl.atomAddr prostInt32MergeAtom.id | 5 => pl.atomAddr decodeVarintSliceAtom.id
  | 6 => pl.atomAddr prostBytesMergeVecAtom.id | 7 => pl.atomAddr prostSkipFieldAtom.id
  | 8 => pl.symAddr decodeVarintSlowSym | 9 => pl.symAddr decodeErrorFromKindSym
  | 10 => pl.atomAddr { unit := "libsignal_protocol", idx := 610 }
  | 11 => pl.atomAddr { unit := "libsignal_protocol", idx := 577 }
  | 12 => pl.atomAddr { unit := "libsignal_protocol", idx := 1271 }
  | 13 => pl.atomAddr { unit := "libsignal_protocol", idx := 593 }
  | 14 => pl.atomAddr { unit := "libsignal_protocol", idx := 1157 }
  | 15 => pl.atomAddr { unit := "libsignal_protocol", idx := 1270 }
  | 16 => pl.atomAddr { unit := "libsignal_protocol", idx := 592 }
  | 17 => pl.atomAddr { unit := "libsignal_protocol", idx := 612 }
  | 18 => pl.atomAddr { unit := "libsignal_protocol", idx := 611 }
  | 19 => pl.symAddr decodeErrorPushSym | 20 => pl.symAddr rustDeallocSym
  | 21 => pl.atomAddr dropGlueDecodeErrorAtom.id | 22 => pl.atomAddr cst16_off560Atom.id
  | 23 => pl.atomAddr dropGlueSpeAtom.id | 24 => pl.symAddr publicKeyDeserializeSym
  | 25 => pl.atomAddr vecIntoBoxedSliceAtom.id | 26 => pl.symAddr rustNoAllocShimSym
  | 27 => pl.symAddr rustAllocSym | 28 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id
  | 29 => pl.atomAddr cst16_off570Atom.id | 30 => pl.symAddr identityKeyTryFromSym
  | 31 => pl.symAddr signalMessageTryFromSym | 32 => pl.atomAddr boxSliceTryCloneAtom.id
  | 33 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id
  | _ => pl.atomAddr pksmTryFromAtom.id

private def pksmStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (smStack : Nat) : SymId → Nat
  | 99 => pksmTryFromStackNeed m smStack
  | _ => pksmSubStackNeed m smStack

private abbrev pksmL2 : ProofLib.V4.V4Fn := pksmTryFrom_l1

private def pksmProg : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := pksmL2, cc := 0, abPred := FrameChunksAbLayout 608 pksmTryFrom_hints.chunks }

private theorem pksmTryFrom_noTls : fnUsesTlsBase pksmTryFrom_l1 = false := by decide +kernel

private theorem pksm_stack_99_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (smStack : Nat) :
    pksmStackOf m smStack 99 = pksmTryFrom_hints.frameSize + pksmSubStackNeed m smStack := by
  simp only [pksmStackOf, pksmTryFrom_hints]; unfold pksmTryFromStackNeed; rfl

private theorem pksm_ab1_eq {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout 608 pksmTryFrom_hints.chunks ab) :
    ab 1 = ab 0 + 504#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  dsimp only [frameChunksAb]
  have h1 : ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-((608 : Nat) : Int)) 1 pksmTryFrom_hints.chunks).getD (-((608 : Nat) : Int))) =
      0xffffffffffffff98#64 := by decide +kernel
  have h0 : ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-((608 : Nat) : Int)) 0 pksmTryFrom_hints.chunks).getD (-((608 : Nat) : Int))) =
      0xfffffffffffffda0#64 := by decide +kernel
  rw [h1, h0]; bv_omega

private theorem pksm_ab0_al {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout 608 pksmTryFrom_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hab with ⟨sp0, hsp0, rfl⟩
  dsimp only [frameChunksAb]
  have h0 : ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-((608 : Nat) : Int)) 0 pksmTryFrom_hints.chunks).getD (-((608 : Nat) : Int))) =
      0xfffffffffffffda0#64 := by decide +kernel
  rw [h0]; bv_omega

private theorem midAllocaRes_pksm (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pksmL2.allocas ab =
      (⌜(ab 0).toNat + 496 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 496 ∗
       ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl

private theorem allocaPksm_intro (ab : AllocaId → BitVec 64)
    (h0 : (ab 0).toNat + 496 ≤ 2 ^ 64) (h1 : (ab 1).toNat + 8 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8) ⊢
      midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pksmL2.allocas ab := by
  rw [midAllocaRes_pksm]
  exact pure_sepConj_intro_left h0 (sepConj_mono_right _ (pure_sepConj_intro_left h1 (by sep_perm)))

private theorem pksmLinked_of_ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (m : MallocngIface onExit pl) (smStack : Nat) (ext : Arm64EnvCtx)
    (hSym : ext.symAddr = pksmSymAddr pl) (hCc : ext.callConvs = pksmCallConvs)
    (hExt : Arm64ExtSound onExit ctx ext (pksmStackOf m smStack) .sysv)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    Arm64ProgLinked onExit ctx pksmProg ext (pksmStackOf m smStack) .sysv := by
  have hCode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded pksmTryFromAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers pksmTryFromAtom.id))
  refine (arm64ProgLinked_empty hExt).add (by rw [hCc]; rfl) ?_
  intro envCtx hEnvSym _ hEnvCc hEnvCalls
  rw [hSym] at hEnvCalls ⊢; rw [pksm_stack_99_eq m smStack]
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit pksmTryFromAtom pl ctx
    pksmCallConvs (aapcs64CallConv 2 0 0 0 true) pksmTryFrom_hints pksmTryFrom_l1 envCtx
    (pksmSubStackNeed m smStack) (fun desc => pksmStackOf m smStack desc.sym)
    rfl (fun _ h => h) pksmTryFrom_noTls hCode hVen pksmTryFrom_cert1
    (fun desc hmem => by
      simp only [pksmTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [pksmTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hLk hSig hCall ⊢; refine ⟨rfl, ?_⟩
         first | rw [LinkPlacement.resolveTarget_atom_zero] | rw [LinkPlacement.resolveTarget_sym_zero]
         exact hEnvCalls _ _ calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall))
    (fun desc hmem => by
      simp only [pksmTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hEnvSym, hSym]
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, LinkPlacement.resolveTarget_atom_zero]; rfl))
  exact hL1

private def abiGprPre (s : AbiSpec) : List (BitVec 64) → SepProp
  | [] => s.pre {}
  | [x0] => s.pre { x0 := x0 }
  | [x0, x1] => s.pre { x0 := x0, x1 := x1 }
  | [x0, x1, x2] => s.pre { x0 := x0, x1 := x1, x2 := x2 }
  | [x0, x1, x2, x3] => s.pre { x0 := x0, x1 := x1, x2 := x2, x3 := x3 }
  | [x0, x1, x2, x3, x4] => s.pre { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4 }
  | _ => ⌜False⌝

private def abiGprPost (s : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [] => s.post {} {}
  | _, [r0] => s.post {} { x0 := r0 }
  | _, [r0, r1] => s.post {} { x0 := r0, x1 := r1 }
  | _, _ => ⌜False⌝

private def abiGprAllocPost (s : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1], [r0] => s.post { x0 := x0, x1 := x1 } { x0 := r0 }
  | _, _ => ⌜False⌝

private def abiSret2Pre (s : AbiSpec) (x8 : BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1] => s.pre { x8 := x8, x0 := x0, x1 := x1 }
  | _ => ⌜False⌝

private def abiSret2Post (s : AbiSpec) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp := s.post {} {}

section PksmExtDef
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen smStack okP okS errP errS : Nat}

private def pkInt32S (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac)
    (p : WireType × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubInt32MergeSpec L.ops (pksmSubStackNeed m smStack) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2

private def pkVSliceS (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × L.ops.State) : AbiSpec :=
  deserSubDecodeVarintSliceSpec L.ops (pksmSubStackNeed m smStack) errP errS p.1 p.2.1 dq p.2.2.1 p.2.2.2.1 p.2.2.2.2

private def pkBytesS (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac)
    (p : Fin 4 × WireType × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubBytesMergeVecSpec L.ops bsLen (pksmSubStackNeed m smStack) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 dq p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2

private def pkSkipS (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac)
    (p : WireType × Nat × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubSkipFieldSpec L.ops (pksmSubStackNeed m smStack) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2

private def pkSlowS (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × L.ops.State) : AbiSpec :=
  deserSubDecodeVarintSlowSpec L.ops (pksmSubStackNeed m smStack) errP errS p.1 p.2.1 p.2.2.1 dq p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

private def pkErrFromS (m : MallocngIface onExit pl) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  prostDecodeErrorFromCallSpec m.Heap m.Block p.1 .full p.2.1 p.2.2.1 p.2.2.2 (32 + m.mallocStackNeed)

private def pkErrPushS (m : MallocngIface onExit pl)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × List ProstStackEntry × ProstStackEntry × Nat × Nat) : AbiSpec :=
  prostDecodeErrorPushCallSpec m.Heap m.Block p.1 .full p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)

private def pkDeallocS (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : AbiSpec :=
  freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed

private def pkDropDecErrS (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : AbiSpec :=
  dropGlueDecodeErrorBoxSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed

private def pkDropSpeS (p : BitVec 64 × Nat × List (BitVec 8)) : AbiSpec :=
  dropGlueSpeCopySpec p.1 p.2.1 p.2.2

private def pkDeserS (p : BitVec 64 × BitVec 64 × List (BitVec 8)) : AbiSpec :=
  publicKeyDeserializeSpec p.1 p.2.1 .full p.2.2

private def pkVecBoxS (m : MallocngIface onExit pl) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  vecIntoBoxedSliceBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed))

private def pkNoAllocS (_ : Unit) : AbiSpec := rustNoAllocShimSpec

private def pkAllocS (m : MallocngIface onExit pl) (p : Nat × Nat) : AbiSpec :=
  rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed

private def pkIkTryS (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × List (BitVec 8)) : AbiSpec :=
  identityKeyDecodeSpec m.Block p.1 p.2.1 .full p.2.2

private def pkSmTryS (m : MallocngIface onExit pl) (bsLen smPhys smSlots smStack : Nat)
    (p : { q : BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat // q.2.2.1.length ≤ bsLen }) : AbiSpec :=
  signalMessageTryFromSpec m.Heap m.Block p.1.1 p.1.2.1 .full p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 smPhys smSlots smStack

private def pkBoxCloneS (m : MallocngIface onExit pl) (dq : Dfrac) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  boxSliceTryCloneSpec m.Heap m.Block p.1 dq p.2.1 p.2.2.1 p.2.2.2 m.mallocStackNeed

private def pksmExt (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (dq : Dfrac) (smPhys smSlots : Nat) : Arm64EnvCtx :=
  ((((((((((((((((((Arm64EnvCtx.empty (pksmSymAddr pl) pksmCallConvs)
    |>.withCallFam 4 1 (fun p => mkV4GprSpec 1 3 1 (abiGprPre (pkInt32S L dq p)) (abiGprPost (pkInt32S L dq p))))
    |>.withCallFam 5 2 (fun p => mkV4GprSpec 2 3 0 (abiGprPre (pkVSliceS L dq p)) (abiGprPost (pkVSliceS L dq p))))
    |>.withCallFam 6 1 (fun p => mkV4GprSpec 1 3 1 (abiGprPre (pkBytesS L dq p)) (abiGprPost (pkBytesS L dq p))))
    |>.withCallFam 7 3 (fun p => mkV4GprSpec 3 4 1 (abiGprPre (pkSkipS L dq p)) (abiGprPost (pkSkipS L dq p))))
    |>.withCallFam 8 4 (fun p => mkV4GprSpec 4 1 2 (abiGprPre (pkSlowS L dq p)) (abiGprPost (pkSlowS L dq p))))
    |>.withCallFam 9 5 (fun p => mkV4GprSpec 5 1 1 (abiGprPre (pkErrFromS m p)) (abiGprPost (pkErrFromS m p))))
    |>.withCallFam 19 6 (fun p => mkV4GprSpec 6 5 0 (abiGprPre (pkErrPushS m p)) (abiGprPost (pkErrPushS m p))))
    |>.withCallFam 20 2 (fun p => mkV4GprSpec 2 3 0 (abiGprPre (pkDeallocS m p)) (abiGprPost (pkDeallocS m p))))
    |>.withCallFam 21 7 (fun p => mkV4GprSpec 7 1 0 (abiGprPre (pkDropDecErrS m p)) (abiGprPost (pkDropDecErrS m p))))
    |>.withCallFam 23 5 (fun p => mkV4GprSpec 5 1 1 (abiGprPre (pkDropSpeS p)) (abiGprPost (pkDropSpeS p))))
    |>.withCallFam 24 8 (fun p => mkV4SretSpec 8 2 (abiSret2Pre (pkDeserS p)) (abiSret2Post (pkDeserS p))))
    |>.withCallFam 25 4 (fun p => mkV4GprSpec 4 1 2 (abiGprPre (pkVecBoxS m p)) (abiGprPost (pkVecBoxS m p))))
    |>.withCallFam 26 9 (fun p => mkV4GprSpec 9 0 0 (abiGprPre (pkNoAllocS p)) (abiGprPost (pkNoAllocS p))))
    |>.withCallFam 27 10 (fun p => mkV4GprSpec 10 2 1 (abiGprPre (pkAllocS m p)) (abiGprAllocPost (pkAllocS m p))))
    |>.withCallFam 30 8 (fun p => mkV4SretSpec 8 2 (abiSret2Pre (pkIkTryS m p)) (abiSret2Post (pkIkTryS m p))))
    |>.withCallFam 31 8 (fun p => mkV4SretSpec 8 2 (abiSret2Pre (pkSmTryS m bsLen smPhys smSlots smStack p)) (abiSret2Post (pkSmTryS m bsLen smPhys smSlots smStack p))))
    |>.withCallFam 32 11 (fun p => mkV4GprSpec 11 2 2 (abiGprPre (pkBoxCloneS m dq p)) (abiGprPost (pkBoxCloneS m dq p))))

private theorem pkExt_boxClone (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 32 11 (mkV4GprSpec 11 2 2 (abiGprPre (pkBoxCloneS m dq p)) (abiGprPost (pkBoxCloneS m dq p))) := Or.inl ⟨rfl, rfl, p, rfl⟩
private theorem pkExt_smTry (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 31 8 (mkV4SretSpec 8 2 (abiSret2Pre (pkSmTryS m bsLen smPhys smSlots smStack p)) (abiSret2Post (pkSmTryS m bsLen smPhys smSlots smStack p))) := Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)
private theorem pkExt_ikTry (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 30 8 (mkV4SretSpec 8 2 (abiSret2Pre (pkIkTryS m p)) (abiSret2Post (pkIkTryS m p))) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))
private theorem pkExt_alloc (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 27 10 (mkV4GprSpec 10 2 1 (abiGprPre (pkAllocS m p)) (abiGprAllocPost (pkAllocS m p))) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))
private theorem pkExt_noAlloc (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) :
    (pksmExt L dq smPhys smSlots).calls 26 9 (mkV4GprSpec 9 0 0 (abiGprPre (pkNoAllocS ())) (abiGprPost (pkNoAllocS ()))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (), rfl⟩))))
private theorem pkExt_vecBox (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 25 4 (mkV4GprSpec 4 1 2 (abiGprPre (pkVecBoxS m p)) (abiGprPost (pkVecBoxS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))
private theorem pkExt_pkDeser (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 24 8 (mkV4SretSpec 8 2 (abiSret2Pre (pkDeserS p)) (abiSret2Post (pkDeserS p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))
private theorem pkExt_dropSpe (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 23 5 (mkV4GprSpec 5 1 1 (abiGprPre (pkDropSpeS p)) (abiGprPost (pkDropSpeS p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))
private theorem pkExt_dropDecErr (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 21 7 (mkV4GprSpec 7 1 0 (abiGprPre (pkDropDecErrS m p)) (abiGprPost (pkDropDecErrS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))
private theorem pkExt_dealloc (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 20 2 (mkV4GprSpec 2 3 0 (abiGprPre (pkDeallocS m p)) (abiGprPost (pkDeallocS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))
private theorem pkExt_errPush (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 19 6 (mkV4GprSpec 6 5 0 (abiGprPre (pkErrPushS m p)) (abiGprPost (pkErrPushS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))
private theorem pkExt_errFrom (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 9 5 (mkV4GprSpec 5 1 1 (abiGprPre (pkErrFromS m p)) (abiGprPost (pkErrFromS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))))
private theorem pkExt_slow (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 8 4 (mkV4GprSpec 4 1 2 (abiGprPre (pkSlowS L dq p)) (abiGprPost (pkSlowS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))
private theorem pkExt_skip (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 7 3 (mkV4GprSpec 3 4 1 (abiGprPre (pkSkipS L dq p)) (abiGprPost (pkSkipS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))))))
private theorem pkExt_bytes (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 6 1 (mkV4GprSpec 1 3 1 (abiGprPre (pkBytesS L dq p)) (abiGprPost (pkBytesS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))))
private theorem pkExt_vslice (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 5 2 (mkV4GprSpec 2 3 0 (abiGprPre (pkVSliceS L dq p)) (abiGprPost (pkVSliceS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))))))))
private theorem pkExt_int32 (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS) (dq : Dfrac) (smPhys smSlots : Nat) (p) :
    (pksmExt L dq smPhys smSlots).calls 4 1 (mkV4GprSpec 1 3 1 (abiGprPre (pkInt32S L dq p)) (abiGprPost (pkInt32S L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))))))

private theorem pksmExt_sound
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (dq : Dfrac) (smPhys smSlots : Nat)
    (wire : ProtocolExtWire onExit pl ctx m) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bsLen →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    Arm64ExtSound onExit ctx (pksmExt L dq smPhys smSlots) (pksmStackOf m smStack) .sysv := by
  have hsm_le : smSubStackNeed m ≤ pksmSubStackNeed m smStack := by
    unfold pksmSubStackNeed; exact Nat.le_max_left _ _
  have hsub := sm_subStack_bounds m
  have hpost := pksm_post_subStack_bounds m (Nat.le_refl (pksmSubStackNeed m smStack))
  unfold pksmExt
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (pksmSymAddr pl) pksmCallConvs (pksmStackOf m smStack)
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 1) (nArgs := 3) (nRets := 1)
    (preFn := fun p => abiGprPre (pkInt32S L dq p)) (postFn := fun p => abiGprPost (pkInt32S L dq p)) (abiSpec := pkInt32S L dq)
    h0 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.empty, pksmSymAddr, pkInt32S] using L.int32_merge_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 5) (ccId := 2) (nArgs := 3) (nRets := 0)
    (preFn := fun p => abiGprPre (pkVSliceS L dq p)) (postFn := fun p => abiGprPost (pkVSliceS L dq p)) (abiSpec := pkVSliceS L dq)
    h1 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkVSliceS] using L.decode_varint_slice_ok p.1 p.2.1 dq p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 6) (ccId := 1) (nArgs := 3) (nRets := 1)
    (preFn := fun p => abiGprPre (pkBytesS L dq p)) (postFn := fun p => abiGprPost (pkBytesS L dq p)) (abiSpec := pkBytesS L dq)
    h2 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkBytesS] using L.bytes_merge_vec_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 dq p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 7) (ccId := 3) (nArgs := 4) (nRets := 1)
    (preFn := fun p => abiGprPre (pkSkipS L dq p)) (postFn := fun p => abiGprPost (pkSkipS L dq p)) (abiSpec := pkSkipS L dq)
    h3 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkSkipS] using L.skip_field_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 8) (ccId := 4) (nArgs := 1) (nRets := 2)
    (preFn := fun p => abiGprPre (pkSlowS L dq p)) (postFn := fun p => abiGprPost (pkSlowS L dq p)) (abiSpec := pkSlowS L dq)
    h4 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkSlowS] using L.decode_varint_slow_ok p.1 p.2.1 p.2.2.1 dq p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 9) (ccId := 5) (nArgs := 1) (nRets := 1)
    (preFn := fun p => abiGprPre (pkErrFromS m p)) (postFn := fun p => abiGprPost (pkErrFromS m p)) (abiSpec := pkErrFromS m)
    h5 rfl (fun _ => Nat.le_trans hsub.1 hsm_le) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkErrFromS] using wire.prost_err_from_ok p.1 .full p.2.1 p.2.2.1 p.2.2.2)
  have h7 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 19) (ccId := 6) (nArgs := 5) (nRets := 0)
    (preFn := fun p => abiGprPre (pkErrPushS m p)) (postFn := fun p => abiGprPost (pkErrPushS m p)) (abiSpec := pkErrPushS m)
    h6 rfl (fun _ => Nat.le_trans hsub.2.2.2.1 hsm_le) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkErrPushS] using wire.prost_err_push_ok p.1 .full p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  have h8 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 20) (ccId := 2) (nArgs := 3) (nRets := 0)
    (preFn := fun p => abiGprPre (pkDeallocS m p)) (postFn := fun p => abiGprPost (pkDeallocS m p)) (abiSpec := pkDeallocS m)
    h7 rfl (fun _ => hpost.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkDeallocS] using dealloc_no_refund_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  have h9 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 21) (ccId := 7) (nArgs := 1) (nRets := 0)
    (preFn := fun p => abiGprPre (pkDropDecErrS m p)) (postFn := fun p => abiGprPost (pkDropDecErrS m p)) (abiSpec := pkDropDecErrS m)
    h8 rfl (fun _ => hpost.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkDropDecErrS] using drop_glue_decode_error_box_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl halloc hrt hm)
  have h10 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 23) (ccId := 5) (nArgs := 1) (nRets := 1)
    (preFn := fun p => abiGprPre (pkDropSpeS p)) (postFn := fun p => abiGprPost (pkDropSpeS p)) (abiSpec := pkDropSpeS)
    h9 rfl (fun _ => hpost.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkDropSpeS] using drop_glue_spe_copy_le27_atom_ok p.1 p.2.1 p.2.2 halloc)
  have h11 := arm64ExtSound_withCallFam_sret (sym := 24) (ccId := 8) (nArgs := 2)
    (preFn := fun p => abiSret2Pre (pkDeserS p)) (postFn := fun p => abiSret2Post (pkDeserS p)) (abiSpec := pkDeserS)
    h10 rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkDeserS] using public_key_deserialize_sym_ok p.1 p.2.1 .full p.2.2 hpl hcore hlog hlog_align hlog_bnd)
  have h12 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 25) (ccId := 4) (nArgs := 1) (nRets := 2)
    (preFn := fun p => abiGprPre (pkVecBoxS m p)) (postFn := fun p => abiGprPost (pkVecBoxS m p)) (abiSpec := pkVecBoxS m)
    h11 rfl (fun _ => hpost.2.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkVecBoxS] using vec_into_boxed_slice_budget_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl halloc hrt hm hshrink)
  have h13 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 26) (ccId := 9) (nArgs := 0) (nRets := 0)
    (preFn := fun p => abiGprPre (pkNoAllocS p)) (postFn := fun p => abiGprPost (pkNoAllocS p)) (abiSpec := pkNoAllocS)
    h12 rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun _ => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkNoAllocS] using rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have h14 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 27) (ccId := 10) (nArgs := 2) (nRets := 1)
    (preFn := fun p => abiGprPre (pkAllocS m p)) (postFn := fun p => abiGprAllocPost (pkAllocS m p)) (abiSpec := pkAllocS m)
    h13 rfl (fun _ => hpost.2.2.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkAllocS] using rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  have h15 := arm64ExtSound_withCallFam_sret (sym := 30) (ccId := 8) (nArgs := 2)
    (preFn := fun p => abiSret2Pre (pkIkTryS m p)) (postFn := fun p => abiSret2Post (pkIkTryS m p)) (abiSpec := pkIkTryS m)
    h14 rfl (fun _ => hpost.2.2.2.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkIkTryS] using identity_key_try_from_sym_ok m.Block p.1 p.2.1 .full p.2.2 hpl hcore hlog hlog_align hlog_bnd)
  have h16 := arm64ExtSound_withCallFam_sret (sym := 31) (ccId := 8) (nArgs := 2)
    (preFn := fun p => abiSret2Pre (pkSmTryS m bsLen smPhys smSlots smStack p))
    (postFn := fun p => abiSret2Post (pkSmTryS m bsLen smPhys smSlots smStack p))
    (abiSpec := pkSmTryS m bsLen smPhys smSlots smStack)
    h15 rfl (fun _ => hpost.2.2.2.2.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkSmTryS] using hsm_ok p.1.1 p.1.2.1 .full p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 32) (ccId := 11) (nArgs := 2) (nRets := 2)
    (preFn := fun p => abiGprPre (pkBoxCloneS m dq p)) (postFn := fun p => abiGprPost (pkBoxCloneS m dq p)) (abiSpec := pkBoxCloneS m dq)
    h16 rfl (fun _ => hpost.2.2.2.2.2.2.2) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pksmSymAddr, pkBoxCloneS] using box_slice_try_clone_ratchet_ok m p.1 dq p.2.1 p.2.2.1 p.2.2.2 hpl hratchet hrt hm)

end PksmExtDef

/-! ## 2. Shared V5 Block Helpers, `.rodata` Bundles, & Cleanup Ladders (`B96..B84`) -/

private theorem bv64_canon_bnd {a r : BitVec 64} {n off m : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : off + m ≤ n) : a.toNat + m ≤ 2 ^ 64 := by
  subst ha; have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_canon_al {a r : BitVec 64} {n off d d' : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hal : r.toNat % d' = 0)
    (hr : r.toNat + n ≤ 2 ^ 64)
    (hd : 0 < d ∧ d' % d = 0 ∧ off % d = 0 ∧ off ≤ n) : a.toNat % d = 0 := by
  subst ha; have := r.isLt; rcases hd with ⟨hd0, hdd, hoff, hle⟩
  have h1 : r.toNat % d = 0 := by
    have hq : r.toNat = d' * (r.toNat / d') := by have := Nat.div_add_mod r.toNat d'; omega
    have hq2 : d' = d * (d' / d) := by have := Nat.div_add_mod d' d; omega
    rw [hq, hq2, Nat.mul_assoc]; exact Nat.mul_mod_right d _
  by_cases hoff_lt : off < 2 ^ 64
  · by_cases hsum : r.toNat + off < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum,
          Nat.add_mod, h1, hoff]; simp
    · have heq : r.toNat + off = 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, heq, Nat.mod_self, Nat.zero_mod]
  · have hEq : off = 2 ^ 64 := by omega
    have hr0 : r.toNat = 0 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEq, hr0]; simp

private theorem bv64_canon_nz {a r : BitVec 64} {n off : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : 0 < off ∧ off < n) : a ≠ 0#64 := by
  subst ha; intro h
  have ht : (r + BitVec.ofNat 64 off).toNat = 0 := by rw [h]; rfl
  have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

private theorem bv64_canon_nz_of_ne {a r : BitVec 64}
    (ha : a = r + BitVec.ofNat 64 0) (hr : r ≠ 0#64) : a ≠ 0#64 := by
  rw [ha, BitVec.add_zero]; exact hr

private theorem sep_pull_here_r {x a : SepProp} : x ∗ a = a ∗ x :=
  AtomSep.sepConj_comm x a

private theorem sep_pull_right {x Q a R : SepProp} (h : Q = a ∗ R) : x ∗ Q = a ∗ (x ∗ R) := by
  rw [h, ← sepConj_assoc, AtomSep.sepConj_comm x a, sepConj_assoc]

private theorem sep_pull_left {Q y a R : SepProp} (h : Q = a ∗ R) : Q ∗ y = a ∗ (R ∗ y) := by
  rw [h, sepConj_assoc]

private theorem sep_congr_r {a P Q : SepProp} (h : P = Q) : a ∗ P = a ∗ Q :=
  congrArg (AtomSep.sepConj a) h

private inductive FastSepTree where
  | emp
  | leaf (p : SepProp)
  | node (l r : FastSepTree)

private def FastSepTree.eval : FastSepTree → SepProp
  | .emp => AtomSep.emp
  | .leaf p => p
  | .node l r => l.eval ∗ r.eval

private def FastSepTree.flatAcc : FastSepTree → List SepProp → List SepProp
  | .emp, acc => acc
  | .leaf p, acc => p :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

private def fastSepListEval : List SepProp → SepProp
  | [] => emp
  | [p] => p
  | p :: ps => p ∗ fastSepListEval ps

private theorem fastSepListEval_cons (p : SepProp) (ps : List SepProp) :
    fastSepListEval (p :: ps) = p ∗ fastSepListEval ps := by
  cases ps with
  | nil => exact (AtomSep.sepConj_emp p).symm
  | cons _ _ => rfl

private theorem fastSepTree_eval_flatAcc (t : FastSepTree) (acc : List SepProp) :
    fastSepListEval (t.flatAcc acc) = t.eval ∗ fastSepListEval acc := by
  induction t generalizing acc with
  | emp => exact (AtomSep.emp_sepConj _).symm
  | leaf p => exact fastSepListEval_cons p acc
  | node l r ihl ihr =>
    dsimp only [FastSepTree.flatAcc, FastSepTree.eval]
    rw [ihl, ihr, sepConj_assoc]

private theorem fastSepTree_reassoc {t1 t2 : FastSepTree}
    (h : t1.flatAcc [] = t2.flatAcc []) : t1.eval = t2.eval := by
  have h1 := fastSepTree_eval_flatAcc t1 []
  have h2 := fastSepTree_eval_flatAcc t2 []
  rw [h] at h1
  have h3 : t1.eval ∗ emp = t2.eval ∗ emp := h1.symm.trans h2
  rwa [AtomSep.sepConj_emp, AtomSep.sepConj_emp] at h3

private theorem fast_rw_frame {P A B R B_ra G : SepProp}
    (hPerm : P = A ∗ R) (hEnt : A ⊢ B) (hRA : B ∗ R = B_ra) (hNext : B_ra ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.of_eq hPerm)
    (Entails.trans (sepConj_mono_left R hEnt) (Entails.trans (Entails.of_eq hRA) hNext))

private theorem fast_rw_exact {P A B G : SepProp}
    (hPerm : P = A) (hEnt : A ⊢ B) (hNext : B ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.of_eq hPerm) (Entails.trans hEnt hNext)

private theorem fast_cancel_frame {P Q R : SepProp} (hPerm : P = Q ∗ R) : P ⊢ Q :=
  Entails.trans (Entails.of_eq hPerm) (AtomSep.sepConj_elim_left Q R)

section FastLocalTactics
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkBv64OfNat (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    else if e.isAppOfArity ``Nat.succ 1 then return (← getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else if e.isAppOfArity ``HAdd.hAdd 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.add 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``HSub.hSub 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.sub 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``HMul.hMul 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a * b)
      | _, _ => return none
    else if e.isAppOfArity ``HPow.hPow 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => if b ≤ 64 then return some (a ^ b) else return none
      | _, _ => return none
    else return none

private meta def getBv64Lit? (e : Expr) : MetaM (Option UInt64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    return (← getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then return (← getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then return (← getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else return none
  else return none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k ← getBv64Lit? rhs then
      let (root, k0, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 then return (root, k0, hVal)
  return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def matchToNatBound? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``LE.le 4 then return none
  let lhs := (ty.getArg! 2).cleanupAnnotations
  let rhs := (ty.getArg! 3).cleanupAnnotations
  let some rVal ← getNatLit? rhs | return none
  if rVal != (2 ^ 64 : Nat) then return none
  if !lhs.isAppOfArity ``HAdd.hAdd 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let mE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some m ← getNatLit? mE | return none
  return some (a.getArg! 1, m)

private meta def matchToNatMod0? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``Eq 3 then return none
  let lhs := (ty.getArg! 1).cleanupAnnotations
  let rhs := (ty.getArg! 2).cleanupAnnotations
  let some 0 ← getNatLit? rhs | return none
  if !lhs.isAppOfArity ``HMod.hMod 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let dE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some d ← getNatLit? dE | return none
  return some (a.getArg! 1, d)

private meta def matchBv64Ne0? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.cleanupAnnotations
  if ty.isAppOfArity ``Ne 3 then
    let a := ty.getArg! 1; let b := ty.getArg! 2
    if let some 0 ← getBv64Lit? b then return some a
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      let a := inner.getArg! 1; let b := inner.getArg! 2
      if let some 0 ← getBv64Lit? b then return some a
  return none

private meta def fastBvCore : TacticM Bool := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.hasFVar then
    if let some prf ← try some <$> mkDecideProof ty catch _ => pure none then
      mvarId.assign prf; setGoals []; return true
  if ty.isAppOfArity ``Eq 3 then
    let eqTy := (ty.getArg! 0).cleanupAnnotations
    let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
    if ← withReducible (isDefEq eqTy bv64Ty) then
      if lhs == rhs then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
      let (rL, oL, hL) ← canonBv64 lhs
      let (rR, oR, hR) ← canonBv64 rhs
      if oL == oR then
        if ← withReducible (isDefEq rL rR) then
          mvarId.assign (mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
            lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL))
          setGoals []; return true
      if ← withReducible (isDefEq lhs rhs) then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
  if let some (addr, m) ← matchToNatBound? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
        if off + m ≤ n then
          if ← withReducible (isDefEq rHyp root) then
            let hk ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit off, mkNatLit m], mkNatLit n])
            mvarId.assign (mkAppN (mkConst ``bv64_canon_bnd)
              #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit m, hCanon, ldecl.toExpr, hk])
            setGoals []; return true
  if let some (addr, d) ← matchToNatMod0? ty then
    if d > 0 then
      let (root, offBv, hCanon) ← canonBv64 addr
      let off := offBv.toNat
      if off % d == 0 then
        let mut hal? : Option (Expr × Nat × Expr) := none
        let mut hbnd? : Option (Expr × Nat × Expr) := none
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let lty ← instantiateMVars ldecl.type
          if hal?.isNone then
            if let some (rHyp, d') ← matchToNatMod0? lty then
              if d' % d == 0 then
                if ← withReducible (isDefEq rHyp root) then
                  hal? := some (rHyp, d', ldecl.toExpr)
          if hbnd?.isNone then
            if let some (rHyp, n) ← matchToNatBound? lty then
              if off ≤ n then
                if ← withReducible (isDefEq rHyp root) then
                  hbnd? := some (rHyp, n, ldecl.toExpr)
        if let (some (rHyp, d', halE), some (_, n, hbndE)) := (hal?, hbnd?) then
          let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d]
          let p2 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit d', mkNatLit d]) (mkNatLit 0)
          let p3 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit off, mkNatLit d]) (mkNatLit 0)
          let p4 ← mkAppM ``LE.le #[mkNatLit off, mkNatLit n]
          let hdProp ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, ← mkAppM ``And #[p3, p4]]]
          let hdPrf ← mkDecideProof hdProp
          mvarId.assign (mkAppN (mkConst ``bv64_canon_al)
            #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit d, mkNatLit d', hCanon, halE, hbndE, hdPrf])
          setGoals []; return true
  if let some addr ← matchBv64Ne0? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    if off > 0 then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
          if off < n then
            if ← withReducible (isDefEq rHyp root) then
              let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit off]
              let p2 ← mkAppM ``LT.lt #[mkNatLit off, mkNatLit n]
              let hkPrf ← mkDecideProof (← mkAppM ``And #[p1, p2])
              mvarId.assign (mkAppN (mkConst ``bv64_canon_nz)
                #[addr, rHyp, mkNatLit n, mkNatLit off, hCanon, ldecl.toExpr, hkPrf])
              setGoals []; return true
    else
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some rHyp ← matchBv64Ne0? (← instantiateMVars ldecl.type) then
          if ← withReducible (isDefEq rHyp root) then
            mvarId.assign (mkAppN (mkConst ``bv64_canon_nz_of_ne) #[addr, rHyp, hCanon, ldecl.toExpr])
            setGoals []; return true
  return false

private meta def fastBvTac : TacticM Unit := do
  if ← fastBvCore then return
  evalTactic (← `(tactic| bv_omega))

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then acc
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def sepDepth (e : Expr) : Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    1 + Nat.max (sepDepth (e.getArg! 0)) (sepDepth (e.getArg! 1))
  else 0

private meta partial def rawFastSepTree (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``FastSepTree.node) (rawFastSepTree (e.getArg! 0)) (rawFastSepTree (e.getArg! 1))
  else mkApp (mkConst ``FastSepTree.leaf) e

private meta partial def hasEmpLeaf (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then true
  else if e.isAppOfArity ``AtomSep.sepConj 2 then hasEmpLeaf (e.getArg! 0) || hasEmpLeaf (e.getArg! 1)
  else false

private meta partial def balFastSepTree (atoms : Array Expr) (lo hi : Nat) : Expr × Expr :=
  if hi ≤ lo then (mkConst ``FastSepTree.emp, mkConst ``AtomSep.emp)
  else if lo + 1 ≥ hi then
    let a := atoms[lo]!
    (mkApp (mkConst ``FastSepTree.leaf) a, a)
  else
    let mid := (lo + hi) / 2
    let (tl, el) := balFastSepTree atoms lo mid
    let (tr, er) := balFastSepTree atoms mid hi
    (mkApp2 (mkConst ``FastSepTree.node) tl tr, mkSepConj el er)

private meta def mkSepListExpr (atoms : Array Expr) : Expr :=
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) sepPropTy a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy)

private meta def balanceSepTree (P : Expr) : Expr × Expr :=
  let atoms := collectSepAtoms P
  if atoms.size == 0 then
    if P == mkConst ``AtomSep.emp then (P, mkEqRefl sepPropTy P)
    else
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (mkConst ``FastSepTree.emp)
        (mkEqRefl listSepTy (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy))
      (mkConst ``AtomSep.emp, hEq)
  else
    let t1 := rawFastSepTree P
    let (t2, Pbal) := balFastSepTree atoms 0 atoms.size
    let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
    let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr atoms))
    (Pbal, hEq)

private meta partial def pullSingleAtomEqAux (useDefEq : Bool) (P target : Expr) :
    MetaM (Option (Option Expr × Expr)) := do
  let P := P.cleanupAnnotations
  if P == target then
    return some (none, mkEqRefl sepPropTy P)
  if P.isAppOfArity ``AtomSep.sepConj 2 then
    let l := P.getArg! 0; let r := P.getArg! 1
    match ← pullSingleAtomEqAux useDefEq l target with
    | some (none, _) => return some (some r, mkEqRefl sepPropTy P)
    | some (some lRem, hL) =>
      return some (some (mkSepConj lRem r),
        mkApp5 (mkConst ``sep_pull_left) l r target lRem hL)
    | none =>
      match ← pullSingleAtomEqAux useDefEq r target with
      | some (none, _) => return some (some l, mkApp2 (mkConst ``sep_pull_here_r) l r)
      | some (some rRem, hR) =>
        return some (some (mkSepConj l rRem),
          mkApp5 (mkConst ``sep_pull_right) l r target rRem hR)
      | none => return none
  else if useDefEq then
    if ← withReducible (isDefEq P target) then
      return some (none, mkEqRefl sepPropTy P)
    else return none
  else return none

private meta def pullSingleAtomEq (P target : Expr) : MetaM (Option (Option Expr × Expr)) := do
  if let some res ← pullSingleAtomEqAux false P target then return some res
  pullSingleAtomEqAux true P target

private meta def eqTransOpt (a b c : Expr) (hab? : Option Expr) (hbc : Expr) : Expr :=
  match hab? with
  | none => hbc
  | some hab =>
    if hbc.isAppOfArity ``Eq.refl 2 then hab
    else mkEqTrans sepPropTy a b c hab hbc

private meta partial def collectQTargets (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr × Option Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then return some (acc, none)
  if e.isMVar then return some (acc, some e)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let l := e.getArg! 0; let r := e.getArg! 1
    let some (acc1, mvL) ← collectQTargets l acc | return none
    if mvL.isSome then return none
    collectQTargets r acc1
  else return some (acc.push e, none)

private meta partial def rawFastSepTreeWithStop (e : Expr) (stopLeaf? : Option Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else match stopLeaf? with
  | some s =>
    if e == s then mkApp (mkConst ``FastSepTree.leaf) e
    else if e.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``FastSepTree.node)
        (rawFastSepTreeWithStop (e.getArg! 0) stopLeaf?)
        (rawFastSepTreeWithStop (e.getArg! 1) stopLeaf?)
    else mkApp (mkConst ``FastSepTree.leaf) e
  | none => rawFastSepTree e

private meta partial def pullSeqEq (cur : Expr) (targets : List Expr) (tailMv? : Option Expr) :
    MetaM (Option (Expr × Expr × Option Expr)) := do
  match targets with
  | [] =>
    match tailMv? with
    | some mv =>
      if ← isDefEq mv cur then return some (cur, mkEqRefl sepPropTy cur, some cur)
      else return none
    | none => return none
  | [t] =>
    match tailMv? with
    | none =>
      let some (none, hEq) ← pullSingleAtomEq cur t | return none
      return some (t, hEq, none)
    | some mv =>
      let some (some rem, hEq) ← pullSingleAtomEq cur t | return none
      if ← isDefEq mv rem then return some (mkSepConj t rem, hEq, some rem)
      else return none
  | t :: rest =>
    let some (some rem, h1) ← pullSingleAtomEq cur t | return none
    let some (rhsRest, h2, remLeaf?) ← pullSeqEq rem rest tailMv? | return none
    let rhs := mkSepConj t rhsRest
    let hFull := if h2.isAppOfArity ``Eq.refl 2 then h1
      else mkEqTrans sepPropTy cur (mkSepConj t rem) rhs h1
        (mkApp4 (mkConst ``sep_congr_r) t rem rhsRest h2)
    return some (rhs, hFull, remLeaf?)

private meta def proveFastSepPermEq? (P Q : Expr) : MetaM (Option Expr) := do
  let P := (← instantiateMVars P).cleanupAnnotations
  let Q := (← instantiateMVars Q).cleanupAnnotations
  if P == Q then return some (mkEqRefl sepPropTy P)
  let some (qTargets, tailMv?) ← collectQTargets Q | return none
  if tailMv?.isNone then
    let pAtoms := collectSepAtoms P
    if pAtoms == qTargets && pAtoms.size > 0 then
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      return some (mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (rawFastSepTree Q)
        (mkEqRefl listSepTy (mkSepListExpr pAtoms)))
  let (P0, hBal?) := if hasEmpLeaf P || (sepDepth P > 10 && qTargets.size ≥ 2) then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  let some (rhsRA, hSeq, remLeaf?) ← pullSeqEq P0 qTargets.toList tailMv? | return none
  let h1 := eqTransOpt P P0 rhsRA hBal? hSeq
  let Q' := (← instantiateMVars Q).cleanupAnnotations
  if rhsRA == Q' then return some h1
  let flatArr := match remLeaf? with | some r => qTargets.push r | none => qTargets
  let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
  let t1 := rawFastSepTreeWithStop rhsRA remLeaf?
  let t2 := rawFastSepTreeWithStop Q' remLeaf?
  let hRe := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr flatArr))
  return some (mkEqTrans sepPropTy P rhsRA Q' h1 hRe)

private meta def fastSepPermTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  else if ty.isAppOfArity ``Eq 3 then
    let P := ty.getArg! 1; let Q := ty.getArg! 2
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign hEq
      setGoals []
      return
  evalTactic (← `(tactic| first | (sep_frame; exact Entails.rfl) | sep_perm))

private meta def fastSepCancelTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q hEq)
      setGoals []
      return
    let mvR ← mkFreshExprMVar (some sepPropTy)
    if let some hEq ← proveFastSepPermEq? P (mkSepConj Q mvR) then
      let R ← instantiateMVars mvR
      mvarId.assign (mkApp4 (mkConst ``fast_cancel_frame) P Q R hEq)
      setGoals []
      return
  evalTactic (← `(tactic| sep_cancel))

private meta partial def rightAssocSepWith (B R : Expr) : Expr × Expr :=
  let B := B.cleanupAnnotations
  if B.isAppOfArity ``AtomSep.sepConj 2 then
    let b1 := B.getArg! 0; let b2 := B.getArg! 1
    let (b2R, h2) := rightAssocSepWith b2 R
    let (full, h1) := rightAssocSepWith b1 b2R
    let mid1 := mkSepConj b1 (mkSepConj b2 R)
    let mid2 := mkSepConj b1 b2R
    let hAssoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) b1 b2 R
    let hStep := if h2.isAppOfArity ``Eq.refl 2 then hAssoc
      else mkEqTrans sepPropTy (mkSepConj B R) mid1 mid2 hAssoc
        (mkApp4 (mkConst ``sep_congr_r) b1 (mkSepConj b2 R) b2R h2)
    let hFull := if h1.isAppOfArity ``Eq.refl 2 then hStep
      else mkEqTrans sepPropTy (mkSepConj B R) mid2 full hStep h1
    (full, hFull)
  else
    let res := mkSepConj B R
    (res, mkEqRefl sepPropTy res)

private meta def fastSepRwOne (rule : TSyntax `Lean.Parser.Tactic.rwRule) : TacticM Unit := withMainContext do
  let fallback : TacticM Unit := evalTactic (← `(tactic| sep_rw [$rule]))
  let (symm, termStx) ← match rule with
    | `(Lean.Parser.Tactic.rwRule| ← $t:term) => pure (true, t)
    | `(Lean.Parser.Tactic.rwRule| $t:term) => pure (false, t)
    | _ => fallback; return
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.isAppOfArity ``AtomSep.Entails 2 then fallback; return
  let P := ty.getArg! 0; let G := ty.getArg! 1
  let some hExpr ← try some <$> elabTerm termStx none catch _ => pure none | fallback; return
  let hTy := (← instantiateMVars (← inferType hExpr)).cleanupAnnotations
  let (A, B, hEnt) ← do
    if hTy.isAppOfArity ``AtomSep.Entails 2 && !symm then
      pure (hTy.getArg! 0, hTy.getArg! 1, hExpr)
    else if hTy.isAppOfArity ``Eq 3 then
      let eqTy := hTy.getArg! 0
      if !(← withReducible (isDefEq eqTy sepPropTy)) then fallback; return
      let a0 := hTy.getArg! 1; let b0 := hTy.getArg! 2
      if symm then
        let hSymm := mkApp4 (mkConst ``Eq.symm [Level.one]) sepPropTy a0 b0 hExpr
        pure (b0, a0, mkApp3 (mkConst ``AtomSep.Entails.of_eq) b0 a0 hSymm)
      else
        pure (a0, b0, mkApp3 (mkConst ``AtomSep.Entails.of_eq) a0 b0 hExpr)
    else fallback; return
  if B.cleanupAnnotations.isAppOfArity ``AtomSep.bupd 1 then fallback; return
  let mvR ← mkFreshExprMVar (some sepPropTy)
  if let some hEq ← proveFastSepPermEq? P (mkSepConj A mvR) then
    let R ← instantiateMVars mvR
    let (nextP, hRA) := rightAssocSepWith B R
    let nextMv ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) nextP G)
    mvarId.assign (mkAppN (mkConst ``fast_rw_frame) #[P, A, B, R, nextP, G, hEq, hEnt, hRA, nextMv])
    setGoals [nextMv.mvarId!]
    return
  if let some hEq ← proveFastSepPermEq? P A then
    let nextMv ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) B G)
    mvarId.assign (mkAppN (mkConst ``fast_rw_exact) #[P, A, B, G, hEq, hEnt, nextMv])
    setGoals [nextMv.mvarId!]
    return
  fallback

end FastLocalTactics

local elab "fast_bv" : tactic => fastBvTac
local elab "v5_fast_perm" : tactic => fastSepPermTac
local elab "v5_fast_cancel" : tactic => fastSepCancelTac
local elab "v5_fast_rw " "[" rules:Lean.Parser.Tactic.rwRule,* "]" : tactic => do
  for rule in rules.getElems do
    fastSepRwOne rule

private structure PksmCtx (ab : AllocaId → BitVec 64) (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) : Prop where
  ab0 : (ab 0).toNat + 496 ≤ 2 ^ 64
  ab0_al : (ab 0).toNat % 8 = 0
  ab1 : (ab 1).toNat + 8 ≤ 2 ^ 64
  ab1_eq : ab 1 = ab 0 + 504#64
  bs_lt : bs.length < 2 ^ 32
  sret_al : sretPtr.toNat % 8 = 0
  sret_bd : sretPtr.toNat + 248 ≤ 2 ^ 64
  slice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64

private abbrev pksmPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pksmL2.allocas ab ∗
    matchGprList 0 rets fun _ =>
      ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)

private abbrev pksmWpBlk {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } pksmL2 ab post post (fun o _ => onExit o) blk args

private theorem bupd_store_wrap {P : SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w addrVar valVar rest env k}
    (h : P ⊢ |==> wpOps (progArch arm64V4Arch .erased pksmProg ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased pksmProg ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ..).elim_bupd

private theorem bupd_load_wrap {P : SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w addrVar rest env k}
    (h : P ⊢ |==> wpOps (progArch arm64V4Arch .erased pksmProg ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased pksmProg ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad ..).elim_bupd

private theorem pksmWpBlk_bupd_pre {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp} {blk : BlockId} {args : List Val} {P Q : SepProp}
    (hBupd : P ⊢ |==> Q)
    (hCont : Q ⊢ pksmWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pksmL2.allocas ab ∗ k r)) blk args)
    (hAbs : blockAbsorbsBupd pksmTryFrom_l1 16 blk true = true := by decide +kernel) :
    P ⊢ pksmWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pksmL2.allocas ab ∗ k r)) blk args :=
  Entails.trans hBupd (Entails.trans (bupd_mono hCont)
    (wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun _ _ => Entails.of_eq (bupd_trans _)) hAbs))

private theorem sepEx_pull {α : Type _} {P : α → SepProp} {Q R : SepProp}
    (h : ∀ x, (P x ∗ Q) ⊢ R) : (sepExists P ∗ Q) ⊢ R := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem sepPure2_pull {p : Prop} {A Q R : SepProp}
    (h : p → (A ∗ Q) ⊢ R) : ((⌜p⌝ ∗ A) ∗ Q) ⊢ R := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem pure_frame_pre {p : Prop} {P R F : SepProp} (hp : p) (h : P ⊢ R ∗ F) :
    P ⊢ (⌜p⌝ ∗ R) ∗ F :=
  Entails.trans h (sepConj_mono_left F (pure_sepConj_intro_left hp Entails.rfl))

private theorem l1_slt1_true {x : BitVec 64} (h : x = vecNoneNicheWord ∨ x = 0#64) :
    ((x - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 x 1#64) = true := by
  rcases h with rfl | rfl <;> decide

private theorem l1_slt1_false {n : Nat} (h1 : 1 ≤ n) (h63 : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 n) 1#64) = false := by
  have h : (BitVec.ofNat 64 n).slt 1#64 = false := slt1_false_of_pos h1 h63
  revert h; generalize BitVec.ofNat 64 n = x; intro h
  simp only [ProofLib.V4.evalOvfPred]; bv_solve

private theorem l1_sgt_iff (x k : BitVec 32) :
    (!x - k == 0#32 && !(x - k).slt 0#32 != ProofLib.V4.evalOvfPred .subS .w32 x k) = k.slt x := by
  simp only [ProofLib.V4.evalOvfPred]; bv_solve

private theorem l1_sub_eq_zero_iff {w : Nat} (a b : BitVec w) :
    (a - b == 0#w) = (a == b) := by
  have h : a - b = 0#w ↔ a = b := by
    constructor <;> intro heq
    · have := congrArg (· + b) heq; simpa [BitVec.sub_add_cancel] using this
    · subst heq; exact BitVec.sub_self a
  cases h1 : (a - b == 0#w) <;> cases h2 : (a == b) <;> simp_all

private theorem l1_ugt_eq (a b : BitVec 64) :
    (b.ule a && !(a - b == 0#64)) = b.ult a := by bv_solve

private theorem l1_not_ule_eq (a b : BitVec 64) :
    (!a.ule b) = b.ult a := by bv_solve

private theorem l1_not_beq_zero {w : Nat} (a b : BitVec w) :
    (!a == b) = (a != b) := rfl

private theorem l1_trunc32_zext64 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by bv_solve

private theorem l1_lsr4_trunc8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) >>> 4)) = b >>> 4 := by bv_solve

private theorem l1_le79_eq (x : BitVec 32) :
    (!((79#32).ule x && !x - 79#32 == 0#32)) = x.ule 79#32 := by bv_solve

private theorem l1_zext64_mask32 (x : BitVec 32) :
    BitVec.zeroExtend 64 x &&& 4294967295#64 = BitVec.zeroExtend 64 x := by bv_solve

private theorem l1_trunc8_zext64_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by bv_solve

private theorem ovf_cleanup_true {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    (ProofLib.V4.evalOvfPred .addU .w64 (capW - 1#64) 3#64 && (capW + 2#64 != 0#64)) = true := by
  rcases h with rfl | rfl <;> decide

private theorem ovf_cleanup_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    (ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 cap - 1#64) 3#64 &&
      (BitVec.ofNat 64 cap + 2#64 != 0#64)) = false := by
  have hc := cleanup_cond_of_pos_cap h1 h63
  have h2 : BitVec.ofNat 64 cap + 2#64 = (BitVec.ofNat 64 cap - 1#64) + 3#64 := by fast_bv
  rw [h2]; exact hc

private theorem ovf_add2_true {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ProofLib.V4.evalOvfPred .addU .w64 (capW - 1#64) 2#64 = true := by
  rcases h with rfl | rfl <;> decide

private theorem ovf_add2_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 cap - 1#64) 2#64 = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; exact h1), htn]; rfl
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, hsub,
    show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_false_iff_not]; omega

private abbrev PksmPostRo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) ∗
  ptsTo (pl.atomAddr cst16_off570Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) ∗
  ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id) .discarded
    lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes ∗
  ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
    lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes

private abbrev PksmAllRo (pl : LinkPlacement) : SepProp :=
  PksmPostRo pl ∗
  ptsTo (pl.atomAddr cst16_off580Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off580Atom))) ∗
  ptsTo (pl.atomAddr cst16_off590Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off590Atom))) ∗
  ptsTo (pl.atomAddr cst16_off5a0Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom))) ∗
  ptsTo (pl.atomAddr cst8_offc8Atom.id) .discarded (leBytes64 1#64)

private theorem ro16_580_ok : isSpeCopyTag (ro16SpeTag cst16_off580Atom) = true := by decide +kernel
private theorem ro16_590_ok : isSpeCopyTag (ro16SpeTag cst16_off590Atom) = true := by decide +kernel
private theorem ro16_5a0_ok : isSpeCopyTag (ro16SpeTag cst16_off5a0Atom) = true := by decide +kernel

private theorem pksmAllRo_of_ctx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) : ctx ⊢ PksmAllRo pl := by
  have h560 : ctx ⊢ ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) := by
    have hb : realizeRODataBytes cst16_off560Atom pl =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by
      change cst16_off560Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans (Entails.trans hcodecs
      (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel)) (ro_alias_cst16_off560 hpl))
      (roDataAtomLoaded_realizes_bytes cst16_off560Atom pl)
  have h570 : ctx ⊢ ptsTo (pl.atomAddr cst16_off570Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) := by
    have hb : realizeRODataBytes cst16_off570Atom pl =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64) := by
      change cst16_off570Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans hcodecs
      (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel))
      (roDataAtomLoaded_realizes_bytes cst16_off570Atom pl)
  have h573 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel))
      (roDataAtomLoaded_realizes_bytes lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom pl)
  have h572 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes :=
    Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel))
      (roDataAtomLoaded_realizes_bytes lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom pl)
  have h580 : ctx ⊢ ptsTo (pl.atomAddr cst16_off580Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off580Atom))) := by
    have hb : realizeRODataBytes cst16_off580Atom pl =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off580Atom)) := by
      change cst16_off580Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans (Entails.trans hcodecs
      (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel)) (ro_alias_cst16_off580 hpl))
      (roDataAtomLoaded_realizes_bytes cst16_off580Atom pl)
  have h590 : ctx ⊢ ptsTo (pl.atomAddr cst16_off590Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off590Atom))) := by
    have hb : realizeRODataBytes cst16_off590Atom pl =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off590Atom)) := by
      change cst16_off590Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans (Entails.trans hcodecs
      (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel)) (ro_alias_cst16_off590 hpl))
      (roDataAtomLoaded_realizes_bytes cst16_off590Atom pl)
  have h5a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off5a0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom))) := by
    have hb : realizeRODataBytes cst16_off5a0Atom pl =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom)) := by
      change cst16_off5a0Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans (Entails.trans hcodecs
      (by unfold ProtocolCodecsCoreNoTryFromCtx; v5_fast_cancel)) (ro_alias_cst16_off5a0 hpl))
      (roDataAtomLoaded_realizes_bytes cst16_off5a0Atom pl)
  have hc8 : ctx ⊢ ptsTo (pl.atomAddr cst8_offc8Atom.id) .discarded (leBytes64 1#64) := by
    have hb : realizeRODataBytes cst8_offc8Atom pl = leBytes64 1#64 := by
      change cst8_offc8Atom.bytes = _; decide +kernel
    exact hb ▸ Entails.trans (Entails.trans (Entails.trans hmerged
      (by unfold ProtocolMergedRoCtx; v5_fast_cancel)) (ro_alias_cst8_offc8 hpl))
      (roDataAtomLoaded_realizes_bytes cst8_offc8Atom pl)
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  dsimp only [PksmAllRo, PksmPostRo]
  exact Entails.trans hdup (sepConj_mono
    (Entails.trans hdup (sepConj_mono h560
      (Entails.trans hdup (sepConj_mono h570 (Entails.trans hdup (sepConj_mono h573 h572))))))
    (Entails.trans hdup (sepConj_mono h580
      (Entails.trans hdup (sepConj_mono h590 (Entails.trans hdup (sepConj_mono h5a0 hc8)))))))

section CleanupLadders
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem pksm_blk96 {ext : Arm64EnvCtx} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) ext ab (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 96 [] := by
  prog_steps_block; dsimp only [pksmPost, matchGprList]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by v5_fast_perm) (sepConj_mono (allocaPksm_intro ab hc.ab0 hc.ab1) ?_)
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by v5_fast_perm)

private theorem pksm_blk95_copy {ext : Arm64EnvCtx} {tag : Nat}
    {payloadK tailRest tail192 : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hcopy : isSpeCopyTag tag = true)
    (h40 : payloadK.length + tailRest.length = 40) (ht192 : tail192.length = 192) :
    (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payloadK ∗
     ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest ∗
     ptsTo (sretPtr + 0x38#64) .full tail192 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) ext ab (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 95
      [.int .w64 sretPtr,
       .v128 (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)] := by
  prog_steps_block; refine Entails.trans ?_ (pksm_blk96 hc hpa hsa)
  rw [hnone]
  have hp := pack_sret248_copy_q0 m.Block hc.sret_bd hcopy h40 ht192
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; v5_fast_perm

private theorem pksm_blk95_tail232 {ext : Arm64EnvCtx} {tail232 : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (ht232 : tail232.length = 232) :
    (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full tail232 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) ext ab (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 95
      [.int .w64 sretPtr,
       .v128 (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) 0)] := by
  prog_steps_block; refine Entails.trans ?_ (pksm_blk96 hc hpa hsa)
  rw [hnone]
  have hp := pack_sret248_copy2_tail232 m.Block hc.sret_bd ht232
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; v5_fast_perm

private theorem pksm_blk137
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (cap : Nat) {ptr : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnz : ptr ≠ 0#64) :
    (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit ptr cap ∗ m.Block ptr cap ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 137
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap)] := by
  prog_steps_block
  prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptr, cap, pa, sa)) => _
  prog_term; prog_term
  exact Entails.trans (by v5_fast_perm) (pksm_blk96 hc hpa hsa)

private theorem pksm_blk113
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {capBk ptrBk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (CleanupVecOwn m.Block capBk ptrBk ∗ ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 113
      [.int .w64 ptrBk, .int .w64 capBk] := by
  refine elim_pksmCleanup capBk ptrBk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    exact Entails.trans (by v5_fast_perm) (pksm_blk96 hc hpa hsa)
  · subst hcap; prog_steps_block; prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block; exact Entails.trans (by v5_fast_perm) (pksm_blk137 L cap hc hpa hsa hnz)

private abbrev PksmAb0Post (ab : AllocaId → BitVec 64) (ptrBk ptrMsg ptrIk : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗
  ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗ ptsToUninit (ab 0 + 0x60#64) 400 ∗
  ptsToU64 (ab 1) .full ptrIk

private theorem pksmAb0Post_reclaim (ab : AllocaId → BitVec 64) (ptrBk ptrMsg ptrIk : BitVec 64) :
    PksmAb0Post ab ptrBk ptrMsg ptrIk ⊢ |==> (ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8) :=
  Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm)
    (bupd_pair (ab0_reclaim_80_88 (ab 0) ptrBk ptrMsg) (bupd_u64 (ab 1) ptrIk))

private theorem pksm_blk157
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capBk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capBk ptrBk ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 157
      [.int .w64 capBk] := by
  refine elim_pksmSomeCleanup capBk ptrBk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk96 hc hpa hsa)
    exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    dsimp only [PksmAb0Post]; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk137 L cap hc hpa hsa hnz)
    exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))

private theorem pksm_blk155
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capBk capIk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
     PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 155
      [.int .w64 capBk, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
  refine elim_pksmSomeCleanup capIk ptrIk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk157 L ptrBk ptrMsg ptrIk hc hpa hsa)
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    dsimp only [PksmAb0Post]; rw [hc.ab1_eq]; prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrIk, cap, pa, sa)) => _
    prog_term; prog_term; rw [← hc.ab1_eq]
    exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (pksm_blk157 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk154
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (capM : Nat) (ptrBk ptrMsg ptrIk : BitVec 64) {capBk capIk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnz : ptrMsg ≠ 0#64) :
    (PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     ptsToUninit ptrMsg capM ∗ m.Block ptrMsg capM ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 154
      [.int .w64 (BitVec.ofNat 64 capM), .int .w64 capBk, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
  dsimp only [PksmAb0Post]; prog_steps_block
  prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrMsg, capM, pa, sa)) => _
  prog_term; prog_term
  exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (pksm_blk155 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk153
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capBk capIk capMsg : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 153
      [.int .w64 capMsg, .int .w64 capBk, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
  refine elim_pksmSomeCleanup capMsg ptrMsg (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk155 L ptrBk ptrMsg ptrIk hc hpa hsa)
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    exact Entails.trans (by v5_fast_perm) (pksm_blk154 L cap ptrBk ptrMsg ptrIk hc hpa hsa hnz)

private theorem pksm_blk152
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (cap : Nat) (ptrBk ptrMsg ptrIk : BitVec 64) {ptr capBk capIk capMsg : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnz : ptr ≠ 0#64) :
    (PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     ptsToUninit ptr cap ∗ m.Block ptr cap ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 152
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 capMsg, .int .w64 capBk, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
  prog_steps_block
  prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptr, cap, pa, sa)) => _
  prog_term; prog_term
  exact Entails.trans (by v5_fast_perm) (pksm_blk153 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk150_optKyber
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {kyberPtr kyberLen capBk capIk capMsg : BitVec 64}
    {kpkOpt : Option (BitVec 32)} {kctOpt : Option (List (BitVec 8))} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hptrNz : kyberPtr ≠ 0#64) :
    (OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf kpkOpt kctOpt) ∗
     PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 150
      [.int .w64 capMsg, .int .w64 capBk, .int .w64 kyberLen,
       .int .w64 capIk, .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  cases hko : kyberPayloadOf kpkOpt kctOpt with
  | none =>
    dsimp only [OptBoxSliceRegOwn]
    exact sepPure2_pull fun h0 => False.elim (hptrNz h0)
  | some kp =>
    dsimp only [OptBoxSliceRegOwn, BoxSliceRetOwn]
    refine sepPure2_pull fun ⟨h63, hnz, _, hlen⟩ => ?_
    subst hlen
    by_cases h0 : kp.ciphertext.length = 0
    · simp only [h0, ↓reduceIte]; prog_steps_block
      exact Entails.trans (by v5_fast_perm) (pksm_blk153 L ptrBk ptrMsg ptrIk hc hpa hsa)
    · simp only [h0, ↓reduceIte]; prog_steps_block
      prog_branch_false by exact bv64_ne_zero_of_pos (by omega) h63
      prog_steps_block
      refine pksmWpBlk_bupd_pre ?_ (pksm_blk152 L kp.ciphertext.length ptrBk ptrMsg ptrIk hc hpa hsa hnz)
      exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_u (a := kyberPtr) (bs := kp.ciphertext) rfl) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))

private theorem pksm_blk135
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {capKct ptrKct : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (CleanupVecOwn m.Block capKct ptrKct ∗ ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 135
      [.int .w64 ptrKct, .int .w64 capKct] := by
  refine elim_pksmCleanup capKct ptrKct (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    exact Entails.trans (by v5_fast_perm) (pksm_blk96 hc hpa hsa)
  · subst hcap; prog_steps_block; prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block; exact Entails.trans (by v5_fast_perm) (pksm_blk137 L cap hc hpa hsa hnz)

private theorem pksm_blk133
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capKct ptrKct capBk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
     PksmAb0Post ab ptrBk ptrMsg ptrIk ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 133
      [.int .w64 capBk, .int .w64 ptrKct, .int .w64 capKct] := by
  refine elim_pksmSomeCleanup capBk ptrBk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk135 L hc hpa hsa)
    exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    dsimp only [PksmAb0Post]; prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrBk, cap, pa, sa)) => _
    prog_term; prog_term
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk135 L hc hpa hsa)
    exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))

private theorem pksm_blk131
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capKct ptrKct capBk capIk : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
     CleanupVecOwn m.Block capKct ptrKct ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 131
      [.int .w64 capBk, .int .w64 ptrKct, .int .w64 capIk,
       .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  refine elim_pksmSomeCleanup capIk ptrIk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk133 L ptrBk ptrMsg ptrIk hc hpa hsa)
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    dsimp only [PksmAb0Post]; rw [hc.ab1_eq]; prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrIk, cap, pa, sa)) => _
    prog_term; prog_term; rw [← hc.ab1_eq]
    exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (pksm_blk133 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk129
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ptrBk ptrMsg ptrIk : BitVec 64) {capKct ptrKct capBk capIk capMsg : BitVec 64} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
     PksmAb0Post ab ptrBk ptrMsg ptrIk ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 129
      [.int .w64 ptrMsg, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  refine elim_pksmSomeCleanup capMsg ptrMsg (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · subst h0; prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk131 L ptrBk ptrMsg ptrIk hc hpa hsa)
  · subst hcap; prog_steps_block
    prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrMsg, cap, pa, sa)) => _
    prog_term; prog_term
    exact Entails.trans (by v5_fast_perm) (pksm_blk131 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk94
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {errBox : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
     ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo sretPtr .full sretBs ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 94
      [.int .w64 sretPtr, .int .w64 errBox] := by
  dsimp only [PksmPostRo]
  have h128 : ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) =
      ptsToU128 (pl.atomAddr cst16_off560Atom.id) .discarded
        (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) 0) := by
    simpa only [show BitVec.ofNat 64 2 = 2#64 from rfl] using
      ro16_as_u128 (pl.atomAddr cst16_off560Atom.id) 2
  rw [h128]
  prog_steps_block
  prog_ext_call! (pkExt_dropDecErr L dqSlice smPhys smSlots (errBox, 4, pa, sa)) => _
  prog_steps_block
  refine pksmWpBlk_bupd_pre ?_ (pksm_blk95_tail232 (tail232 := sretBs.drop 16) hc hpa hsa hnone (by simp [hsretLen]))
  refine Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (sret248_split_err16 (sretPtr := sretPtr) hsretLen) (bupd_intro _)) (bupd_mono ?_))
  v5_fast_cancel

private theorem pksm_blk84
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {errBox capKct ptrKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64}
    {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248) :
    (CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capBk ptrBk ∗
     CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
     PksmPostRo pl ∗ ptsToUninit (ab 0) 496 ∗ ptsToU64 (ab 1) .full ptrIk ∗
     ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo sretPtr .full sretBs ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 84
      [.int .w64 ptrMsg, .int .w64 ptrBk, .int .w64 sretPtr, .int .w64 capMsg,
       .int .w64 capBk, .int .w64 errBox, .int .w64 ptrKct, .int .w64 capIk,
       .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  have h86 : (CleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capIk ptrIk ∗
      CleanupVecOwn m.Block capMsg ptrMsg ∗ PksmPostRo pl ∗ ptsToUninit (ab 0) 496 ∗
      ptsToU64 (ab 1) .full ptrIk ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 86
        [.int .w64 ptrBk, .int .w64 sretPtr, .int .w64 ptrMsg, .int .w64 capMsg,
         .int .w64 capBk, .int .w64 errBox, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
    have h88 : (CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
        PksmPostRo pl ∗ ptsToUninit (ab 0) 496 ∗ ptsToU64 (ab 1) .full ptrIk ∗
        ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo sretPtr .full sretBs ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 88
          [.int .w64 sretPtr, .int .w64 ptrMsg, .int .w64 capMsg, .int .w64 errBox,
           .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
      have h90 : (CleanupVecOwn m.Block capMsg ptrMsg ∗ PksmPostRo pl ∗
          ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
          ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo sretPtr .full sretBs ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
          pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
            (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 90
            [.int .w64 sretPtr, .int .w64 ptrMsg, .int .w64 capMsg, .int .w64 errBox] := by
        refine elim_pksmCleanup capMsg ptrMsg (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
        · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
          exact Entails.trans (by v5_fast_perm) (pksm_blk94 L hc hpa hsa hnone hsretLen)
        · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
          prog_steps_block
          prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrMsg, cap, pa, sa)) => _
          prog_term; prog_term
          exact Entails.trans (by v5_fast_perm) (pksm_blk94 L hc hpa hsa hnone hsretLen)
      refine elim_pksmCleanup capIk ptrIk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
      · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
        refine pksmWpBlk_bupd_pre ?_ h90
        exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_u64 (ab 1) ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
      · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
        rw [hc.ab1_eq]; prog_steps_block
        prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrIk, cap, pa, sa)) => _
        prog_term; prog_term
        rw [← hc.ab1_eq]
        refine pksmWpBlk_bupd_pre ?_ h90
        exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_u64 (ab 1) ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
    refine elim_pksmCleanup capBk ptrBk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
      exact Entails.trans (by v5_fast_perm) h88
    · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
      prog_steps_block
      prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrBk, cap, pa, sa)) => _
      prog_term; prog_term
      exact Entails.trans (by v5_fast_perm) h88
  refine elim_pksmCleanup capKct ptrKct (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
    exact Entails.trans (by v5_fast_perm) h86
  · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
    prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrKct, cap, pa, sa)) => _
    prog_steps_block
    exact Entails.trans (by v5_fast_perm) h86

end CleanupLadders

/-! ## 3. Post-Decode Error Epilogues (`B102..B116, B120..B128, B145..B149`) -/

section PostDecodeErr
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
  (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem ro560_u128 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) =
    ptsToU128 (pl.atomAddr cst16_off560Atom.id) .discarded
      (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) 0) := by
  simpa only [show BitVec.ofNat 64 2 = 2#64 from rfl] using
    ro16_as_u128 (pl.atomAddr cst16_off560Atom.id) 2

private theorem ro570_u128 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr cst16_off570Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) =
    ptsToU128 (pl.atomAddr cst16_off570Atom.id) .discarded
      (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) 0) := by
  simpa only [show BitVec.ofNat 64 24 = 24#64 from rfl] using
    ro16_as_u128 (pl.atomAddr cst16_off570Atom.id) 24

private theorem lanon573_split_4x16 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes ⊢
      ∃ₛ w0 w1 w2 w3 : BitVec 128,
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id) .discarded w0 ∗
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id + 0x10#64) .discarded w1 ∗
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id + 0x20#64) .discarded w2 ∗
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.id + 0x30#64) .discarded w3 := by
  have heq : lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 16) ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 32) ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 48) ++
      lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes.drop 64 := by decide +kernel
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 0))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 16))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 32))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes 48))
  conv_lhs => rw [heq]
  have hl16 : ∀ w, (leBytes128 w).length = 16 := fun _ => rfl
  simp only [List.append_assoc]
  rw [ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel),
      ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel)]
  simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]
  v5_fast_cancel

private theorem lanon572_split_reads (pl : LinkPlacement) :
    ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes ⊢
      ∃ₛ w0 w1 w2 : BitVec 128, ∃ₛ w3 : BitVec 64,
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded w0 ∗
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x10#64) .discarded w1 ∗
        ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x20#64) .discarded w2 ∗
        ptsToU64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x2e#64) .discarded w3 := by
  have heq1 : lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 16) ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 32) ++
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes.drop 48 := by decide +kernel
  have heq2 : lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes.take 46 ++
      leBytes64 (word64OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 46) := by decide +kernel
  have h46 : (lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes.take 46).length = 46 := by decide +kernel
  have hl16 : ∀ w, (leBytes128 w).length = 16 := fun _ => rfl
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 0))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 16))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 32))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 46))
  have h1 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes ⊢
      ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
        (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 0) ∗
      ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x10#64) .discarded
        (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 16) ∗
      ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x20#64) .discarded
        (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 32) := by
    conv_lhs => rw [heq1]
    simp only [List.append_assoc]
    rw [ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel),
        ptsTo_append (by decide +kernel)]
    simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]
    v5_fast_cancel
  have h2 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes ⊢
      ptsToU64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x2e#64) .discarded
        (word64OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes 46) := by
    conv_lhs => rw [heq2]
    rw [ptsTo_append (by decide +kernel), h46]; dsimp only [ptsToU64]; v5_fast_cancel
  refine Entails.trans (Entails.of_eq (pers_dup _)) (Entails.trans (sepConj_mono h1 h2) (by v5_fast_perm))

private abbrev PksmB98Head (ab : AllocaId → BitVec 64)
    (w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w28 w38 w48 ptrBk ptrMsg ptrIk : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 16 ∗ ptsToU32 (ab 0 + 0x10#64) .full w10 ∗ ptsToU32 (ab 0 + 0x14#64) .full w14 ∗
  ptsToU32 (ab 0 + 0x18#64) .full w18 ∗ ptsToU32 (ab 0 + 0x1c#64) .full w1c ∗
  ptsToU64 (ab 0 + 0x20#64) .full w20 ∗ ptsToU64 (ab 0 + 0x28#64) .full w28 ∗
  ptsToU32 (ab 0 + 0x30#64) .full w30 ∗ ptsToU32 (ab 0 + 0x34#64) .full w34 ∗
  ptsToU64 (ab 0 + 0x38#64) .full w38 ∗ ptsToUninit (ab 0 + 0x40#64) 4 ∗
  ptsToU32 (ab 0 + 0x44#64) .full w44 ∗ ptsToU64 (ab 0 + 0x48#64) .full w48 ∗
  ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗
  ptsToU64 (ab 1) .full ptrIk

private theorem pksmB98Head_to_ab0Post (ab : AllocaId → BitVec 64)
    (w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w28 w38 w48 ptrBk ptrMsg ptrIk : BitVec 64) :
    (PksmB98Head ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk ∗
     ptsToUninit (ab 0 + 0x60#64) 400) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk :=
  Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm)
    (Entails.trans (bupd_pair (ab0_reclaim_b98_head (ab 0) w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48) (bupd_intro _))
      (bupd_mono (by dsimp only [PksmAb0Post]; v5_fast_perm)))

private theorem pksm_blk105 {ab0Res vecsRes : SepProp}
    {capKct ptrKct capIk ptrIk capMsg ptrMsg : BitVec 64}
    {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hab0 : ab0Res ⊢ |==> ptsToUninit (ab 0) 496)
    (hvecs : vecsRes ⊢ |==> (CleanupVecOwn m.Block capKct ptrKct ∗
      CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg)) :
    (ab0Res ∗ vecsRes ∗ PksmPostRo pl ∗ ptsToU64 (ab 1) .full ptrIk ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 105
      [.int .w64 ptrMsg, .int .w64 sretPtr, .int .w64 capMsg, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  have h107 : (CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
      ptsToUninit (ab 0) 496 ∗ ptsToU64 (ab 1) .full ptrIk ∗
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 107
        [.int .w64 ptrMsg, .int .w64 capMsg, .int .w64 capIk, .int .w64 (ab 0 + 512#64)] := by
    refine elim_pksmCleanup capIk ptrIk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
      refine pksmWpBlk_bupd_pre ?_ (pksm_blk113 L hc hpa hsa)
      exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_u64 (ab 1) ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
    · subst hcap; prog_steps_block; prog_branch_false by exact ovf_cleanup_false h1 h63
      rw [hc.ab1_eq]; prog_steps_block
      prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrIk, cap, pa, sa)) => _
      prog_steps_block; rw [← hc.ab1_eq]
      refine pksmWpBlk_bupd_pre ?_ (pksm_blk113 L hc hpa hsa)
      exact Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_u64 (ab 1) ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
  dsimp only [PksmPostRo]; rw [ro560_u128 pl]
  generalize hsretP : ptsTo sretPtr .full sretBs = sretP
  prog_enter; prog_steps 15; subst hsretP
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_pair (bupd_pair hab0 hvecs)
    (sret248_split_err16 (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps 1
  have hp := pack_sret248_copy2_tail232 m.Block hc.sret_bd (tail232 := sretBs.drop 16) (by simp [hsretLen])
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; rw [← hnone]
  refine Entails.trans (by v5_fast_cancel : _ ⊢ CleanupVecOwn m.Block capKct ptrKct ∗
      CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
      ptsToUninit (ab 0) 496 ∗ ptsToU64 (ab 1) .full ptrIk ∗
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)
    (elim_pksmCleanup capKct ptrKct (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_))
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    exact Entails.trans (by v5_fast_perm) h107
  · subst hcap; prog_steps_block; prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrKct, cap, pa, sa)) => _
    prog_steps_block; exact Entails.trans (by v5_fast_perm) h107

private theorem pksm_blk109 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Res vecsRes : SepProp} {capKct ptrKct capBk capMsg : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hab0 : ab0Res ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk)
    (hvecs : vecsRes ⊢ |==> (SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct ∗
      CleanupVecOwn m.Block capMsg ptrMsg)) :
    (ab0Res ∗ vecsRes ∗ PksmPostRo pl ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 109
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct, .int .w64 capKct] := by
  have h111 : (CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
      PksmAb0Post ab ptrBk ptrMsg ptrIk ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 111
        [.int .w64 capMsg, .int .w64 ptrKct, .int .w64 capKct] := by
    refine elim_pksmCleanup capKct ptrKct (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · dsimp only [PksmAb0Post]; prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
      refine pksmWpBlk_bupd_pre ?_ (pksm_blk113 L hc hpa hsa)
      exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
    · subst hcap; dsimp only [PksmAb0Post]; prog_steps_block; prog_branch_false by exact ovf_cleanup_false h1 h63
      prog_steps_block
      prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrKct, cap, pa, sa)) => _
      prog_steps_block
      refine pksmWpBlk_bupd_pre ?_ (pksm_blk113 L hc hpa hsa)
      exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) (Entails.trans (bupd_pair (pksmAb0Post_reclaim ab ptrBk ptrMsg ptrIk) (bupd_intro _)) (bupd_mono (by v5_fast_perm)))
  dsimp only [PksmPostRo]; rw [ro560_u128 pl]
  generalize hsretP : ptsTo sretPtr .full sretBs = sretP
  prog_enter; prog_steps 8; subst hsretP
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair (bupd_pair hab0 hvecs) (sret248_split_err16 (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps 1
  have hp := pack_sret248_copy2_tail232 m.Block hc.sret_bd (tail232 := sretBs.drop 16) (by simp [hsretLen])
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; rw [← hnone]
  refine Entails.trans (by v5_fast_cancel : _ ⊢ SomeCleanupVecOwn m.Block capBk ptrBk ∗
      CleanupVecOwn m.Block capKct ptrKct ∗ CleanupVecOwn m.Block capMsg ptrMsg ∗
      PksmAb0Post ab ptrBk ptrMsg ptrIk ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)
    (elim_pksmSomeCleanup capBk ptrBk (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_))
  · subst h0; prog_steps_block; exact Entails.trans (by v5_fast_perm) h111
  · subst hcap; prog_steps_block; prog_branch_false by exact bv64_ne_zero_of_pos h1 h63
    dsimp only [PksmAb0Post]; prog_steps_block
    prog_ext_call! (pkExt_dealloc L dqSlice smPhys smSlots (ptrBk, cap, pa, sa)) => _
    prog_term; prog_term; exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_perm) h111

private theorem pksm_blk115 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Res vecsRes : SepProp} {capKct ptrKct capBk capIk : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hab0 : ab0Res ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk)
    (hvecs : vecsRes ⊢ |==> (SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗
      CleanupVecOwn m.Block capKct ptrKct)) :
    (ab0Res ∗ vecsRes ∗ PksmPostRo pl ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 115
      [.int .w64 sretPtr, .int .w64 capBk, .int .w64 ptrKct, .int .w64 capIk,
       .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  dsimp only [PksmPostRo]; rw [ro560_u128 pl]
  generalize hsretP : ptsTo sretPtr .full sretBs = sretP
  prog_enter; prog_steps 8; subst hsretP
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair (bupd_pair hab0 hvecs) (sret248_split_err16 (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps_block
  have hp := pack_sret248_copy2_tail232 m.Block hc.sret_bd (tail232 := sretBs.drop 16) (by simp [hsretLen])
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; rw [← hnone]
  exact Entails.trans (by v5_fast_cancel) (pksm_blk131 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk116 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Rest vecsRes : SepProp} {capKct ptrKct capBk capIk capMsg : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hab0 : (ab0Rest ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk)
    (hvecs : vecsRes ⊢ |==> (SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
      SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct)) :
    (ab0Rest ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗ vecsRes ∗ PksmPostRo pl ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 116
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  dsimp only [PksmPostRo]; rw [ro560_u128 pl]
  generalize hsretP : ptsTo sretPtr .full sretBs = sretP
  prog_enter; prog_steps 10; subst hsretP
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair (bupd_pair hab0 hvecs) (sret248_split_err16 (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps_block
  have hp := pack_sret248_copy2_tail232 m.Block hc.sret_bd (tail232 := sretBs.drop 16) (by simp [hsretLen])
  simp only [Val.encodeLE, Val.as128]; v5_fast_rw [hp]; rw [← hnone]
  exact Entails.trans (by v5_fast_cancel) (pksm_blk129 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk128 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Res vecsRes : SepProp} {capKct ptrKct capBk capIk capMsg w8 w10 : BitVec 64}
    {tag : Nat} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hcopy : isSpeCopyTag tag = true)
    (hab0 : ab0Res ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk)
    (hvecs : vecsRes ⊢ |==> (SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
      SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct)) :
    (ab0Res ∗ vecsRes ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 128
      [.int .w64 ptrMsg, .int .w64 w8, .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag),
       .int .w64 w10, .int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  refine pksmWpBlk_bupd_pre (Entails.trans (by v5_fast_perm)
    (bupd_pair (bupd_pair (bupd_pair hab0 hvecs) (sret248_split_deser_err (sretPtr := sretPtr) hsretLen)) (bupd_intro _))) ?_
  prog_steps_block
  have hp := pack_sret248_copy_q0 m.Block (sretPtr := sretPtr) (tag := tag)
    (payloadK := leBytes64 (w8 ||| (w10 &&& 0xff#64)))
    (tailRest := (sretBs.drop 24).take 32) (tail192 := sretBs.drop 56)
    hc.sret_bd hcopy (by simp [leBytes64, hsretLen]) (by simp [hsretLen])
  simp only [Val.encodeLE, Val.as64]
  have h16 : (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag))) =
      ptsTo sretPtr .full (leBytes128 (word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [leBytes64])]
    simpa [leBytes64] using (ptsTo_append (addr := sretPtr) (dq := .full)
      (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) (by simp [leBytes64])).symm
  dsimp only [vecNoneNicheWord] at h16 hp ⊢
  rw [show (leBytes64 (w8 ||| w10 &&& 255#64)).length = 8 from rfl] at hp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
  v5_fast_rw [h16]; v5_fast_rw [hp]; rw [← hnone]
  exact Entails.trans (by v5_fast_perm) (pksm_blk129 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk102 (w10 w14 w18 w1c w30 w34 w44 : BitVec 32)
    (w20 w28 w38 w48 ptrBk ptrMsg ptrIk : BitVec 64)
    {vecsRes : SepProp} {capKct ptrKct capBk capIk capMsg : BitVec 64} {e : SignalProtocolError}
    {bkBs sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hdeser : PublicKey.deserialize bkBs = .error e)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248)
    (hvecs : vecsRes ⊢ |==> (SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
      SomeCleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capKct ptrKct)) :
    (PksmB98Head ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk ∗
     ptsToUninit (ab 0 + 0x60#64) 200 ∗ CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.error e) ∗
     ptsToUninit (ab 0 + 0x150#64) 160 ∗ vecsRes ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 102
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  rcases deserialize_err_cases hdeser with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · have hcu : CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.error .noKeyTypeIdentifier) ⊢
        ∃ₛ pad7 tail24 : List (BitVec 8), ⌜(ab 0 + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
          ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗ ptsTo (ab 0 + 0x129#64) .full pad7 ∗
          ptsToU8 (ab 0 + 0x130#64) .full 0#8 ∗ ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (ab 0 + 0x138#64) .full tail24 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail24 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail24)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsToU64 (ab 0 + 0x128#64 + 8#64) .full 0#64 =
          (ptsToU8 (ab 0 + 0x130#64) .full 0#8 ∗ ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU8]
        rw [show leBytes64 0#64 = [0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
        simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 0x130#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
      v5_fast_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    v5_fast_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail24 => pure_sepConj_elim_left fun ⟨_, hp7, ht24⟩ => ?_
    prog_steps_block; prog_branch_false by decide
    prog_steps_block; prog_enter
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := progArch arm64V4Arch .erased pksmProg (pksmExt L dqSlice smPhys smSlots) {} (fun o _ => onExit o)) fun v hv => ?_
    cases v with
    | int w u =>
      cases w with
      | w64 =>
        prog_steps_block
        have hr400 : (ptsToUninit (ab 0 + 0x60#64) 200 ∗ ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗
            ptsTo (ab 0 + 0x129#64) .full pad7 ∗ ptsToU8 (ab 0 + 0x130#64) .full 0#8 ∗
            ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            ptsTo (ab 0 + 0x138#64) .full tail24 ∗ ptsToUninit (ab 0 + 0x150#64) 160) ⊢
            |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
          Entails.trans (by v5_fast_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x60#64) 200))
            (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 0x128#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 0x129#64) hp7)
              (bupd_join_u (bupd_u8 (ab 0 + 0x130#64) 0#8)
                (bupd_join_u (bupd_u (a := ab 0 + 0x131#64) (bs := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (n := 7) rfl)
                  (bupd_u (a := ab 0 + 0x138#64) ht24)))))
              (bupd_intro (ptsToUninit (ab 0 + 0x150#64) 160))))
        have hab0 := Entails.trans (bupd_pair (bupd_intro (PksmB98Head ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) hr400)
          (Entails.trans (bupd_mono (pksmB98Head_to_ab0Post ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) (Entails.of_eq (bupd_trans _)))
        have htag : (0x8000000000000007#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 7 := by decide
        rw [htag]
        exact Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm)
          (pksm_blk128 L ptrBk ptrMsg ptrIk hc hpa hsa hnone hsretLen (by decide) hab0 hvecs)
      | _ => simp [Val.ty] at hv
    | _ => simp [Val.ty] at hv
  · have hcu : CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.error (.badKeyType t)) ⊢
        ∃ₛ pad7 tail30 : List (BitVec 8), ⌜(ab 0 + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
          ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗ ptsTo (ab 0 + 0x129#64) .full pad7 ∗
          ptsToU8 (ab 0 + 0x130#64) .full 1#8 ∗ ptsToU8 (ab 0 + 0x131#64) .full t ∗
          ptsTo (ab 0 + 0x132#64) .full tail30 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail30 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail30)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsTo (ab 0 + 0x128#64 + 8#64) .full [1#8, t] =
          (ptsToU8 (ab 0 + 0x130#64) .full 1#8 ∗ ptsToU8 (ab 0 + 0x131#64) .full t) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU8]
        simpa only [List.cons_append, List.nil_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 0x130#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp)
      v5_fast_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    v5_fast_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail30 => pure_sepConj_elim_left fun ⟨_, hp7, ht30⟩ => ?_
    prog_steps_block; prog_steps_block; prog_steps_block
    have hr400 : (ptsToUninit (ab 0 + 0x60#64) 200 ∗ ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗
        ptsTo (ab 0 + 0x129#64) .full pad7 ∗ ptsToU8 (ab 0 + 0x130#64) .full 1#8 ∗
        ptsToU8 (ab 0 + 0x131#64) .full t ∗ ptsTo (ab 0 + 0x132#64) .full tail30 ∗
        ptsToUninit (ab 0 + 0x150#64) 160) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
      Entails.trans (by v5_fast_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x60#64) 200))
        (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 0x128#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 0x129#64) hp7)
          (bupd_join_u (bupd_u8 (ab 0 + 0x130#64) 1#8) (bupd_join_u (bupd_u8 (ab 0 + 0x131#64) t) (bupd_u (a := ab 0 + 0x132#64) ht30)))))
          (bupd_intro (ptsToUninit (ab 0 + 0x150#64) 160))))
    have hab0 := Entails.trans (bupd_pair (bupd_intro (PksmB98Head ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) hr400)
      (Entails.trans (bupd_mono (pksmB98Head_to_ab0Post ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) (Entails.of_eq (bupd_trans _)))
    have htag : (0x8000000000000002#64 + 6#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 8 := by decide
    rw [htag]
    exact Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm)
      (pksm_blk128 L ptrBk ptrMsg ptrIk hc hpa hsa hnone hsretLen (by decide) hab0 hvecs)
  · have hcu : CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.error (.badKeyLength n)) ⊢
        ∃ₛ pad7 tail16 : List (BitVec 8), ⌜(ab 0 + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
          ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗ ptsTo (ab 0 + 0x129#64) .full pad7 ∗
          ptsToU8 (ab 0 + 0x130#64) .full 2#8 ∗ ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsToU64 (ab 0 + 0x138#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab 0 + 0x140#64) .full tail16 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail16 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsToU64 (ab 0 + 0x128#64 + 8#64) .full 2#64 =
          (ptsToU8 (ab 0 + 0x130#64) .full 2#8 ∗ ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU8]
        rw [show leBytes64 2#64 = [2#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
        simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 0x130#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
      v5_fast_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    v5_fast_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, hp7, ht16⟩ => ?_
    prog_steps_block; prog_steps_block; prog_steps_block
    have hr400 : (ptsToUninit (ab 0 + 0x60#64) 200 ∗ ptsToU8 (ab 0 + 0x128#64) .full 1#8 ∗
        ptsTo (ab 0 + 0x129#64) .full pad7 ∗ ptsToU8 (ab 0 + 0x130#64) .full 2#8 ∗
        ptsTo (ab 0 + 0x131#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsToU64 (ab 0 + 0x138#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab 0 + 0x140#64) .full tail16 ∗
        ptsToUninit (ab 0 + 0x150#64) 160) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
      Entails.trans (by v5_fast_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x60#64) 200))
        (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 0x128#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 0x129#64) hp7)
          (bupd_join_u (bupd_u8 (ab 0 + 0x130#64) 2#8)
            (bupd_join_u (bupd_u (a := ab 0 + 0x131#64) (bs := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (n := 7) rfl)
              (bupd_join_u (bupd_u64 (ab 0 + 0x138#64) (BitVec.ofNat 64 n)) (bupd_u (a := ab 0 + 0x140#64) ht16))))))
          (bupd_intro (ptsToUninit (ab 0 + 0x150#64) 160))))
    have hab0 := Entails.trans (bupd_pair (bupd_intro (PksmB98Head ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) hr400)
      (Entails.trans (bupd_mono (pksmB98Head_to_ab0Post ab w10 w14 w18 w1c w30 w34 w44 w20 w28 w38 w48 ptrBk ptrMsg ptrIk)) (Entails.of_eq (bupd_trans _)))
    have htag : (0x8000000000000002#64 + 7#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 9 := by decide
    rw [htag]
    exact Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm)
      (pksm_blk128 L ptrBk ptrMsg ptrIk hc hpa hsa hnone hsretLen (by decide) hab0 hvecs)

private theorem pksm_blk123 (ptrBk ptrMsg ptrIk : BitVec 64)
    {capKct ptrKct capBk capIk capMsg : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hpa : physOut + mallocPhysCost 68 ≤ pa) (hsa : slotsOut + mallocSlotsCost 68 ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248) :
    (CleanupVecOwn m.Block capKct ptrKct ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ PksmPostRo pl ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 123
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  dsimp only [PksmPostRo]; rw [ro570_u128 pl]
  v5_fast_rw [lanon573_split_4x16 pl]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun w0 => sepExists_elim fun w1 => sepExists_elim fun w2 => sepExists_elim fun w3 => ?_
  prog_steps_block
  prog_ext_call! (pkExt_noAlloc L dqSlice smPhys smSlots) => _
  prog_steps_block
  prog_ext_call! (pkExt_alloc L dqSlice smPhys smSlots (pa, sa)) => r0
  · exact ⟨by decide, by change 68 ≤ MAX_MALLOC_REQ; unfold MAX_MALLOC_REQ; omega, by decide, by decide,
      by simpa only [show (68#64 : BitVec 64).toNat = 68 from rfl] using Nat.le_trans (Nat.le_add_left _ _) hpa,
      by simpa only [show (68#64 : BitVec 64).toNat = 68 from rfl] using Nat.le_trans (Nat.le_add_left _ _) hsa⟩
  simp only [show ({ x0 := r0 } : Arm64.RegBlock).x0 = r0 from rfl,
    show ({ x0 := 68#64, x1 := 1#64 } : Arm64.RegBlock).x0 = 68#64 from rfl,
    show (68#64 : BitVec 64).toNat = 68 from rfl, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hr0nz, _, _, hr0bd⟩ => ?_
  prog_steps_block
  prog_branch_false by rw [beq_eq_false_iff_ne]; exact hr0nz
  have hr0sp : ptsToUninit r0 68 =
      (ptsToUninit r0 16 ∗ ptsToUninit (r0 + 0x10#64) 16 ∗ ptsToUninit (r0 + 0x20#64) 16 ∗
       ptsToUninit (r0 + 0x30#64) 16 ∗ ptsToUninit (r0 + 0x40#64) 4) := by
    rw [ptsToUninit_add (addr := r0) (m := 16) (n := 52) (by decide),
        ptsToUninit_add (addr := r0 + 16#64) (m := 16) (n := 36) (by decide),
        ptsToUninit_add (addr := r0 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
        ptsToUninit_add (addr := r0 + 16#64 + 16#64 + 16#64) (m := 16) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hr0sp]
  prog_enter; prog_steps 1
  refine bupd_load_wrap ?_
  refine Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (sret248_split_err_str (sretPtr := sretPtr) hsretLen) (bupd_intro _)) (bupd_mono ?_))
  prog_steps_block
  have hl16 : ∀ w, (leBytes128 w).length = 16 := fun _ => rfl
  have hl4 : (leBytes32 0x746e6573#32).length = 4 := rfl
  let strBs : List (BitVec 8) :=
    leBytes128 w0 ++ leBytes128 w1 ++ leBytes128 w2 ++ leBytes128 w3 ++ leBytes32 0x746e6573#32
  have hstrLen : strBs.length = 68 := by simp [strBs, hl16, hl4]
  have hstr68 : (ptsTo r0 .full (leBytes128 w0) ∗ ptsTo (r0 + 0x10#64) .full (leBytes128 w1) ∗
      ptsTo (r0 + 0x20#64) .full (leBytes128 w2) ∗ ptsTo (r0 + 0x30#64) .full (leBytes128 w3) ∗
      ptsTo (r0 + 0x40#64) .full (leBytes32 0x746e6573#32)) = ptsTo r0 .full strBs := by
    dsimp only [strBs]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hl16, hl4]), ptsTo_append (by simp [hl16, hl4]),
        ptsTo_append (by simp [hl16, hl4]), ptsTo_append (by simp [hl16, hl4])]
    simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [Val.encodeLE, Val.as128]
  v5_fast_rw [hstr68]
  have hpack := pack_sret248_str24 m.Block (sretPtr := sretPtr) (bufPtr := r0)
    (strBs := strBs) (tail15 := (sretBs.drop 41).take 15) (tail192 := sretBs.drop 56)
    hc.sret_bd (by omega) (by omega) hr0nz (by omega) (by simp [hsretLen]) (by simp [hsretLen])
  simp only [hstrLen, ptsToU64, ptsToU8] at hpack
  v5_fast_rw [hpack]; rw [← hnone]
  refine Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_cancel : _ ⊢ CleanupVecOwn m.Block capKct ptrKct ∗
      SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
      SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap (pa - mallocPhysCost 68) (sa - mallocSlotsCost 68))
    (elim_pksmCleanup capKct ptrKct (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_))
  · prog_branch_true by exact ovf_add2_true h0
    exact Entails.trans (by v5_fast_perm) (pksm_blk153 L ptrBk ptrMsg ptrIk (pa := pa - mallocPhysCost 68) (sa := sa - mallocSlotsCost 68) hc (by omega) (by omega))
  · subst hcap; prog_branch_false by exact ovf_add2_false h1 h63
    prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk152 L cap ptrBk ptrMsg ptrIk (pa := pa - mallocPhysCost 68) (sa := sa - mallocSlotsCost 68) hc (by omega) (by omega) hnz)

private theorem pksm_blk148 (ptrBk ptrMsg ptrIk : BitVec 64)
    {r0 capBk capIk capMsg : BitVec 64} {w0 w1 w2 : BitVec 128} {w3 : BitVec 64}
    {tail15 tail192 : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (ht15 : tail15.length = 15) (ht192 : tail192.length = 192)
    (hr0nz : r0 ≠ 0#64) (hr0bd : r0.toNat + 54 ≤ 2 ^ 64) :
    (ptsToUninit r0 54 ∗ m.Block r0 54 ∗
     ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
     ptsToUninit (sretPtr + 0x18#64) 8 ∗ ptsToUninit (sretPtr + 0x20#64) 8 ∗
     ptsToUninit (sretPtr + 0x28#64) 1 ∗ ptsTo (sretPtr + 0x29#64) .full tail15 ∗
     ptsTo (sretPtr + 0x38#64) .full tail192 ∗
     ptsToU128 (pl.atomAddr cst16_off570Atom.id) .discarded
       (word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) 0) ∗
     ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id) .discarded w0 ∗
     ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x10#64) .discarded w1 ∗
     ptsToU128 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x20#64) .discarded w2 ∗
     ptsToU64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.id + 0x2e#64) .discarded w3 ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 148
      [.int .w64 r0, .int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 capIk,
       .int .w64 (ab 0 + 512#64)] := by
  have hr0sp : ptsToUninit r0 54 =
      (ptsToUninit r0 16 ∗ ptsToUninit (r0 + 0x10#64) 16 ∗ ptsToUninit (r0 + 0x20#64) 16 ∗
       ptsToUninit (r0 + 0x30#64) 6) := by
    rw [ptsToUninit_add (addr := r0) (m := 16) (n := 38) (by decide),
        ptsToUninit_add (addr := r0 + 16#64) (m := 16) (n := 22) (by decide),
        ptsToUninit_add (addr := r0 + 16#64 + 16#64) (m := 16) (n := 6) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hr0sp]
  prog_steps_block
  refine bupd_store_wrap ?_
  have hl16 : ∀ w, (leBytes128 w).length = 16 := fun _ => rfl
  refine Entails.trans (by v5_fast_perm) (Entails.trans
    (bupd_pair (pksm_b148_overlap54_bupd (r0 := r0) (bs16 := leBytes128 w2) (hl16 w2)) (bupd_intro _))
    (bupd_mono ?_))
  prog_steps_block
  have hl8 : (leBytes64 w3).length = 8 := rfl
  have hstr54 : (ptsTo r0 .full (leBytes128 w0) ∗ ptsTo (r0 + 0x10#64) .full (leBytes128 w1) ∗
      ptsTo (r0 + 0x20#64) .full ((leBytes128 w2).take 14) ∗
      ptsTo (r0 + 0x2e#64) .full (leBytes64 w3)) =
      ptsTo r0 .full (leBytes128 w0 ++ leBytes128 w1 ++ (leBytes128 w2).take 14 ++ leBytes64 w3) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hl16, hl8]), ptsTo_append (by simp [hl16, hl8]),
        ptsTo_append (by simp [hl16, hl8])]
    simp only [hl16, List.length_take, Nat.min_eq_left (by decide : 14 ≤ 16), BitVec.add_assoc, BitVec.reduceAdd]
  simp only [Val.encodeLE, Val.as128]
  v5_fast_rw [hstr54]
  have hstrLen : (leBytes128 w0 ++ leBytes128 w1 ++ (leBytes128 w2).take 14 ++ leBytes64 w3).length = 54 := by
    simp [hl16, hl8]
  have hpack := pack_sret248_str24 m.Block (sretPtr := sretPtr) (bufPtr := r0)
    (strBs := leBytes128 w0 ++ leBytes128 w1 ++ (leBytes128 w2).take 14 ++ leBytes64 w3)
    (tail15 := tail15) (tail192 := tail192)
    hc.sret_bd (by omega) (by omega) hr0nz (by omega) ht15 ht192
  simp only [hstrLen, ptsToU64, ptsToU8] at hpack
  v5_fast_rw [hpack]; rw [← hnone]
  exact Entails.trans (by v5_fast_cancel) (pksm_blk153 L ptrBk ptrMsg ptrIk hc hpa hsa)

private theorem pksm_blk147 (ptrBk ptrMsg ptrIk : BitVec 64)
    {capBk capIk capMsg : BitVec 64} {sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hpa : physOut + mallocPhysCost 54 ≤ pa) (hsa : slotsOut + mallocSlotsCost 54 ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248) :
    (SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ PksmPostRo pl ∗ PksmAb0Post ab ptrBk ptrMsg ptrIk ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 147
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 capIk,
       .int .w64 (ab 0 + 512#64)] := by
  refine pksmWpBlk_bupd_pre (Entails.trans (by v5_fast_perm)
    (bupd_pair (sret248_split_err_str (sretPtr := sretPtr) hsretLen) (bupd_intro _))) ?_
  dsimp only [PksmPostRo]; rw [ro570_u128 pl]
  v5_fast_rw [lanon572_split_reads pl]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun w0 => sepExists_elim fun w1 => sepExists_elim fun w2 => sepExists_elim fun w3 => ?_
  prog_steps_block
  prog_ext_call! (pkExt_noAlloc L dqSlice smPhys smSlots) => _
  prog_steps_block
  prog_ext_call! (pkExt_alloc L dqSlice smPhys smSlots (pa, sa)) => r0
  · exact ⟨by decide, by change 54 ≤ MAX_MALLOC_REQ; unfold MAX_MALLOC_REQ; omega, by decide, by decide,
      by simpa only [show (54#64 : BitVec 64).toNat = 54 from rfl] using Nat.le_trans (Nat.le_add_left _ _) hpa,
      by simpa only [show (54#64 : BitVec 64).toNat = 54 from rfl] using Nat.le_trans (Nat.le_add_left _ _) hsa⟩
  simp only [show ({ x0 := r0 } : Arm64.RegBlock).x0 = r0 from rfl,
    show ({ x0 := 54#64, x1 := 1#64 } : Arm64.RegBlock).x0 = 54#64 from rfl,
    show (54#64 : BitVec 64).toNat = 54 from rfl, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hr0nz, _, _, hr0bd⟩ => ?_
  prog_steps_block
  prog_branch_false by rw [beq_eq_false_iff_ne]; exact hr0nz
  exact Entails.trans (by dsimp only [PksmAb0Post]; v5_fast_cancel)
    (pksm_blk148 L ptrBk ptrMsg ptrIk hc (by omega) (by omega) hnone (by simp [hsretLen]) (by simp [hsretLen]) hr0nz hr0bd)

private theorem pksm_blk145 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Rest : SepProp} {kyberPtr kyberLen capBk capIk capMsg : BitVec 64}
    {kpkOpt : Option (BitVec 32)} {kctOpt : Option (List (BitVec 8))}
    {spe48 sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hspe48 : spe48.length = 48) (hsretLen : sretBs.length = 248)
    (hab0 : (ab0Rest ∗
        ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 8 16) 0) ∗
        ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 24 16) 0) ∗
        ptsToU64 (ab 0 + 0x150#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice spe48 40 8) 0)) ⊢
      |==> PksmAb0Post ab ptrBk ptrMsg ptrIk) :
    (ab0Rest ∗
     ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 8 16) 0) ∗
     ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 24 16) 0) ∗
     ptsToU64 (ab 0 + 0x150#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice spe48 40 8) 0) ∗
     (ptsTo (sretPtr + 8#64) .full spe48 -∗ DefsLayout.SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf kpkOpt kctOpt) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 145
      [.int .w64 (word64OfBytesLE spe48 0), .int .w64 sretPtr, .int .w64 capMsg,
       .int .w64 capBk, .int .w64 kyberLen, .int .w64 capIk, .int .w64 kyberPtr,
       .int .w64 (ab 0 + 512#64)] := by
  prog_enter; prog_steps 7
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair hab0 (sret248_split_ik_err (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps 15
  simp only [Val.encodeLE, Val.as128, Val.as64]
  have h48 := reconstruct_48_spe_ik spe48 (sretPtr + 8#64) hspe48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48
  v5_fast_rw [h48]
  have hp := pack_sret_none_wand (block := m.Block) (sretPtr := sretPtr)
    (raw48 := spe48) (tail192 := sretBs.drop 56) hc.sret_bd (by simp [hsretLen])
  dsimp only [ptsToU64, vecNoneNicheWord] at hp ⊢
  v5_fast_rw [hp]; rw [← hnone]
  by_cases hkp : kyberPtr = 0#64
  · subst hkp; prog_branch_false by rfl
    prog_steps_block
    cases hko : kyberPayloadOf kpkOpt kctOpt with
    | none =>
      dsimp only [OptBoxSliceRegOwn]
      exact Entails.trans (by v5_fast_cancel) (pksm_blk153 L ptrBk ptrMsg ptrIk hc hpa hsa)
    | some kp =>
      dsimp only [OptBoxSliceRegOwn]
      v5_fast_rw [boxSliceRetOwn_ptr_ne_zero]
      exact pure_sepConj_elim_left fun hne => False.elim (hne rfl)
  · prog_branch_true by rw [bne_iff_ne]; exact hkp
    exact Entails.trans (by v5_fast_perm) (pksm_blk150_optKyber L ptrBk ptrMsg ptrIk (kpkOpt := kpkOpt) (kctOpt := kctOpt) hc hpa hsa hkp)

private theorem pksm_blk149 (ptrBk ptrMsg ptrIk : BitVec 64)
    {ab0Rest : SepProp} {kyberPtr kyberLen capBk capIk capMsg : BitVec 64}
    {kpkOpt : Option (BitVec 32)} {kctOpt : Option (List (BitVec 8))}
    {spe48 sretBs : List (BitVec 8)} {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hspe48 : spe48.length = 48) (hsretLen : sretBs.length = 248)
    (hab0 : (ab0Rest ∗ ptsToU64 (ab 0 + 0x38#64) .full kyberLen ∗
        ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 0 16) 0) ∗
        ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 16 16) 0) ∗
        ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 32 16) 0)) ⊢
      |==> PksmAb0Post ab ptrBk ptrMsg ptrIk) :
    (ab0Rest ∗ ptsToU64 (ab 0 + 0x38#64) .full kyberLen ∗
     ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 0 16) 0) ∗
     ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 32 16) 0) ∗
     (ptsTo (sretPtr + 8#64) .full spe48 -∗ DefsLayout.SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf kpkOpt kctOpt) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 149
      [.int .w64 sretPtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 capIk,
       .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  generalize hsretP : ptsTo sretPtr .full sretBs = sretP
  prog_enter; prog_steps 11; subst hsretP
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair hab0 (sret248_split_sm_err (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps 10
  simp only [Val.encodeLE, Val.as128, Val.as64]
  have h48 := reconstruct_48_q3 spe48 (sretPtr + 8#64) hspe48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48
  v5_fast_rw [h48]
  have hp := pack_sret_none_wand (block := m.Block) (sretPtr := sretPtr)
    (raw48 := spe48) (tail192 := sretBs.drop 56) hc.sret_bd (by simp [hsretLen])
  dsimp only [ptsToU64, vecNoneNicheWord] at hp ⊢
  v5_fast_rw [hp]; rw [← hnone]
  by_cases hkp : kyberPtr = 0#64
  · subst hkp; prog_branch_true by rfl
    cases hko : kyberPayloadOf kpkOpt kctOpt with
    | none =>
      dsimp only [OptBoxSliceRegOwn]
      exact Entails.trans (by v5_fast_cancel) (pksm_blk153 L ptrBk ptrMsg ptrIk hc hpa hsa)
    | some kp =>
      dsimp only [OptBoxSliceRegOwn]
      v5_fast_rw [boxSliceRetOwn_ptr_ne_zero]
      exact pure_sepConj_elim_left fun hne => False.elim (hne rfl)
  · prog_branch_false by rw [beq_eq_false_iff_ne]; exact hkp
    exact Entails.trans (by v5_fast_perm) (pksm_blk150_optKyber L ptrBk ptrMsg ptrIk (kpkOpt := kpkOpt) (kctOpt := kctOpt) hc hpa hsa hkp)

end PostDecodeErr

/-! ## 4. Post-Decode Happy Path & Dispatch (`B143..B83`) -/

section PostDecodeOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
  (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem ptsTo_split_16x2 (p : BitVec 64) (xs : List (BitVec 8)) (hl : xs.length = 32) :
    ptsTo p .full xs ⊢
      ptsToU128 p .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) ∗
      ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) := by
  have hr := reconstruct_32_from_16_16 xs p hl
  have h0 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) = xs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]; simp [AtomSep.Pure.readSlice]
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) = xs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hl] : (xs.drop 16).length ≤ 16)]
  dsimp only [ptsToU128]; rw [h0, h1]
  have hsp := ptsTo_append (addr := p) (dq := .full) (bs1 := xs.take 16) (bs2 := xs.drop 16) (by simp [hl])
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at hsp
  exact Entails.of_eq hsp

private theorem ptsTo_split_16x3 (p : BitVec 64) (xs : List (BitVec 8)) (hl : xs.length = 48) :
    ptsTo p .full xs ⊢
      ptsToU128 p .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) ∗
      ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) ∗
      ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 32 16) 0) := by
  have h0 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) = xs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]; simp [AtomSep.Pure.readSlice]
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) = (xs.drop 16).take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]; simp [AtomSep.Pure.readSlice]
  have h2 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 32 16) 0) = xs.drop 32 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hl] : (xs.drop 32).length ≤ 16)]
  dsimp only [ptsToU128]; rw [h0, h1, h2]
  have ha : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have hd : xs.drop 32 = (xs.drop 16).drop 16 := by simp [List.drop_drop]
    rw [hd, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [ha]
  rw [ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl])]
  simp only [List.length_take, List.length_drop, hl, Nat.min_eq_left (by decide : 16 ≤ 48),
    Nat.min_eq_left (by decide : 16 ≤ 48 - 16), BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

private theorem ptsTo_split_8_16_16_8 (p : BitVec 64) (xs : List (BitVec 8)) (hl : xs.length = 48) :
    ptsTo p .full xs ⊢
      ptsToU64 p .full (word64OfBytesLE xs 0) ∗
      ptsToU128 (p + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 8 16) 0) ∗
      ptsToU128 (p + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 24 16) 0) ∗
      ptsToU64 (p + 0x28#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice xs 40 8) 0) := by
  have h0 : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) (by omega)
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 8 16) 0) = (xs.drop 8).take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]; simp [AtomSep.Pure.readSlice]
  have h2 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 24 16) 0) = (xs.drop 24).take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]; simp [AtomSep.Pure.readSlice]
  have h3 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice xs 40 8) 0) = xs.drop 40 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.readSlice, hl])]
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hl] : (xs.drop 40).length ≤ 8)]
  dsimp only [ptsToU64, ptsToU128]; rw [h0, h1, h2, h3]
  have ha : xs = xs.take 8 ++ ((xs.drop 8).take 16 ++ ((xs.drop 24).take 16 ++ xs.drop 40)) := by
    have hd1 : xs.drop 40 = (xs.drop 24).drop 16 := by simp [List.drop_drop]
    have hd2 : xs.drop 24 = (xs.drop 8).drop 16 := by simp [List.drop_drop]
    rw [hd1, List.take_append_drop, hd2, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [ha]
  rw [ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl]), ptsTo_append (by simp [hl])]
  simp only [List.length_take, List.length_drop, hl, Nat.min_eq_left (by decide : 8 ≤ 48),
    Nat.min_eq_left (by decide : 16 ≤ 48 - 8), Nat.min_eq_left (by decide : 16 ≤ 48 - 24),
    BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

private theorem ptsTo_split_16x7 (p : BitVec 64) (xs : List (BitVec 8)) (hl : xs.length = 112) :
    ptsTo p .full xs ⊢
      ptsToU128 p .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) ∗
      ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) ∗
      ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 32 16) 0) ∗
      ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 48 16) 0) ∗
      ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 64 16) 0) ∗
      ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 80 16) 0) ∗
      ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice xs 96 16) 0) := by
  have hslice : ∀ k, k ≤ 96 → leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs k 16) 0) = (xs.drop k).take 16 := by
    intro k hk; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [AtomSep.Pure.readSlice, hl]; omega)]; simp [AtomSep.Pure.readSlice]
  dsimp only [ptsToU128]
  rw [hslice 0 (by decide), hslice 16 (by decide), hslice 32 (by decide), hslice 48 (by decide),
      hslice 64 (by decide), hslice 80 (by decide), hslice 96 (by decide)]
  rw [List.drop_zero, List.take_of_length_le (by simp [hl] : (xs.drop 96).length ≤ 16)]
  have ha : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ ((xs.drop 32).take 16 ++
      ((xs.drop 48).take 16 ++ ((xs.drop 64).take 16 ++ ((xs.drop 80).take 16 ++ xs.drop 96))))) := by
    have h6 : xs.drop 96 = (xs.drop 80).drop 16 := by simp [List.drop_drop]
    have h5 : xs.drop 80 = (xs.drop 64).drop 16 := by simp [List.drop_drop]
    have h4 : xs.drop 64 = (xs.drop 48).drop 16 := by simp [List.drop_drop]
    have h3 : xs.drop 48 = (xs.drop 32).drop 16 := by simp [List.drop_drop]
    have h2 : xs.drop 32 = (xs.drop 16).drop 16 := by simp [List.drop_drop]
    rw [h6, List.take_append_drop, h5, List.take_append_drop, h4, List.take_append_drop,
        h3, List.take_append_drop, h2, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [ha]
  repeat (rw [ptsTo_append (by simp [hl])])
  simp only [List.length_take, List.length_drop, hl, Nat.min_eq_left (by decide : 16 ≤ 112),
    Nat.min_eq_left (by decide : 16 ≤ 112 - 16), Nat.min_eq_left (by decide : 16 ≤ 112 - 32),
    Nat.min_eq_left (by decide : 16 ≤ 112 - 48), Nat.min_eq_left (by decide : 16 ≤ 112 - 64),
    Nat.min_eq_left (by decide : 16 ≤ 112 - 80), BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

private abbrev PksmB117Bk (ab : AllocaId → BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) : SepProp :=
  ptsToU64 (ab 0 + 0x60#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
  ptsToU8 (ab 0 + 0x68#64) .full b31 ∗ ptsToUninit (ab 0 + 0x69#64) 7 ∗
  ptsToU32 (ab 0 + 0x70#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
  ptsToU16 (ab 0 + 0x74#64) .full (word16OfBytesLE [b13, b14] 0) ∗ ptsToUninit (ab 0 + 0x76#64) 2 ∗
  ptsTo (ab 0 + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗ ptsToUninit (ab 0 + 0x7f#64) 1

private theorem pksmB117Bk_reclaim (ab : AllocaId → BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ⊢
      |==> ptsToUninit (ab 0 + 0x60#64) 32 := by
  dsimp only [PksmB117Bk, ptsToU64, ptsToU32, ptsToU16, ptsToU8]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b23, b24, b25, b26, b27, b28, b29, b30]) (off := 0) (by simp),
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b9, b10, b11, b12]) (off := 0) (by simp),
      AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b13, b14]) (off := 0) (by simp)]
  exact ab0_reclaim_b117_bk (ab 0) b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31

private abbrev PksmB140Head (ab : AllocaId → BitVec 64)
    (b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 : BitVec 8)
    (kpkVal pkTag pkVal sid regTag regVal : BitVec 32)
    (lenMsg w38 ptrBk ptrMsg ptrIk : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 0x0c#64) .full (b7.zeroExtend 32) ∗
  ptsToU32 (ab 0 + 0x10#64) .full kpkVal ∗ ptsToU32 (ab 0 + 0x14#64) .full pkTag ∗
  ptsToU32 (ab 0 + 0x18#64) .full pkVal ∗ ptsToU32 (ab 0 + 0x1c#64) .full sid ∗
  ptsToU64 (ab 0 + 0x20#64) .full lenMsg ∗ ptsToUninit (ab 0 + 0x28#64) 8 ∗
  ptsToU32 (ab 0 + 0x30#64) .full regTag ∗ ptsToU32 (ab 0 + 0x34#64) .full regVal ∗
  ptsToU64 (ab 0 + 0x38#64) .full w38 ∗ ptsToUninit (ab 0 + 0x40#64) 4 ∗
  ptsToU32 (ab 0 + 0x44#64) .full (b8.zeroExtend 32) ∗
  ptsToU64 (ab 0 + 0x48#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
  ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗
  ptsToU64 (ab 1) .full ptrIk

private theorem pksmB140Head_reclaim (ab : AllocaId → BitVec 64)
    (b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 : BitVec 8)
    (kpkVal pkTag pkVal sid regTag regVal : BitVec 32)
    (lenMsg w38 ptrBk ptrMsg ptrIk : BitVec 64) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal pkTag pkVal sid regTag regVal lenMsg w38 ptrBk ptrMsg ptrIk ∗
     ptsToUninit (ab 0 + 0x60#64) 400) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk :=
  Entails.trans (by dsimp only [PksmB140Head]; v5_fast_perm)
    (Entails.trans (bupd_pair (ab0_reclaim_b143_head (ab 0) (b7.zeroExtend 32) kpkVal pkTag pkVal sid regTag regVal (b8.zeroExtend 32)
        lenMsg w38 (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0)) (bupd_intro _))
      (bupd_mono (by dsimp only [PksmAb0Post]; v5_fast_perm)))

private theorem pksm_b143_reclaim_ab0 (ab : AllocaId → BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (kpkVal pkTag pkVal sid regTag regVal : BitVec 32) (lenMsg kyberLen ptrBk ptrMsg ptrIk : BitVec 64)
    (ikBs raw112 : List (BitVec 8)) (hik : ikBs.length = 32) (h112 : raw112.length = 112) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal pkTag pkVal sid regTag regVal lenMsg kyberLen ptrBk ptrMsg ptrIk ∗
     PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
     ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice ikBs 0 16) 0) ∗
     ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice ikBs 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
     ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 48 16) 0) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 64 16) 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 80 16) 0) ∗
     ptsToU128 (ab 0 + 0x100#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 96 16) 0) ∗
     ptsToUninit (ab 0 + 0x110#64) 224) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk := by
  have hik32 := reconstruct_32_from_16_16 ikBs (ab 0 + 0x80#64) hik
  have hsm112 := reconstruct_112_q7 raw112 (ab 0 + 0xa0#64) h112
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hik32 hsm112
  have htail : (PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
      ptsTo (ab 0 + 0x80#64) .full ikBs ∗ ptsTo (ab 0 + 0xa0#64) .full raw112 ∗ ptsToUninit (ab 0 + 0x110#64) 224) ⊢
      |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
    Entails.trans (bupd_pair (pksmB117Bk_reclaim ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31) (bupd_intro _))
      (Entails.trans (bupd_mono (ab0_reclaim_b143_tail (ab 0) ikBs raw112 hik h112)) (Entails.of_eq (bupd_trans _)))
  refine Entails.trans (by dsimp only [ptsToU128]; v5_fast_rw [hik32, hsm112]; v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_intro _) htail)
      (Entails.trans (bupd_mono (pksmB140Head_reclaim ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal pkTag pkVal sid regTag regVal lenMsg kyberLen ptrBk ptrMsg ptrIk))
        (Entails.of_eq (bupd_trans _))))

private theorem pksm_b143_pack_sret (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (vb : BitVec 8) (baseKey idKey : PublicKey) (inner : SignalMessage)
    (p : ProtoPreKeySignalMessage) (sid : BitVec 32) (bs : List (BitVec 8))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (smCap : Nat) (raw112 pad4 pad7 : List (BitVec 8))
    (serPtr serLen kyberPtr kyberLen : BitVec 64) (kpkVal pkVal : BitVec 32)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hb32 : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (h112 : raw112.length = 112) (hp4 : pad4.length = 4) (hp7 : pad7.length = 7)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗
     ptsToU128 (sretPtr + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
     ptsToU128 (sretPtr + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
     ptsToU128 (sretPtr + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
     ptsToU128 (sretPtr + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 48 16) 0) ∗
     ptsToU128 (sretPtr + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 64 16) 0) ∗
     ptsToU128 (sretPtr + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 80 16) 0) ∗
     ptsToU128 (sretPtr + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 96 16) 0) ∗
     ((ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗
       SignalMessageOwn block sretPtr .full inner inner.addresses) ∗
     ptsToU64 (sretPtr + 0x78#64) .full ((optU32Tag p.preKeyId &&& 1#32).zeroExtend 64 ||| (pkVal.zeroExtend 64 <<< 32)) ∗
     ptsToU64 (sretPtr + 0x80#64) .full serPtr ∗ ptsToU64 (sretPtr + 0x88#64) .full serLen ∗
     BoxSliceRetOwn block serPtr serLen bs ∗
     ptsToU64 (sretPtr + 0x90#64) .full kyberPtr ∗ ptsToU64 (sretPtr + 0x98#64) .full kyberLen ∗
     ptsToU32 (sretPtr + 0xa0#64) .full kpkVal ∗ ptsTo (sretPtr + 0xa4#64) .full pad4 ∗
     OptBoxSliceRegOwn block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) ∗
     ptsTo (sretPtr + 0xa8#64) .full [b0, b1, b2] ∗
     ptsToU32 (sretPtr + 0xab#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
     ptsToU8 (sretPtr + 0xaf#64) .full b7 ∗ ptsToU8 (sretPtr + 0xb0#64) .full b8 ∗
     ptsToU32 (sretPtr + 0xb1#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
     ptsToU16 (sretPtr + 0xb5#64) .full (word16OfBytesLE [b13, b14] 0) ∗
     ptsToU64 (sretPtr + 0xb7#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
     ptsToU64 (sretPtr + 0xbf#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
     ptsToU8 (sretPtr + 0xc7#64) .full b31 ∗
     ptsToU128 (sretPtr + 0xc8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
     ptsToU128 (sretPtr + 0xd8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
     ptsToU64 (sretPtr + 0xe8#64) .full ((p.registrationId.getD 0#32).zeroExtend 64 ||| (sid.zeroExtend 64 <<< 32)) ∗
     ptsToU8 (sretPtr + 0xf0#64) .full (vb >>> 4) ∗
     ptsTo (sretPtr + 0xf1#64) .full pad7) ⊢
      PreKeySignalMessageOwn block sretPtr .full
        { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
          signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
          baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := bs } inner.addresses := by
  have hsm := reconstruct_112_q7 raw112 (sretPtr + 8#64) h112
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsm
  have hpk : ptsToU64 (sretPtr + 0x78#64) .full ((optU32Tag p.preKeyId &&& 1#32).zeroExtend 64 ||| (pkVal.zeroExtend 64 <<< 32)) ⊢
      OptPreKeyIdAt (sretPtr + 0x78#64) .full p.preKeyId := by
    rw [and1_optU32Tag_32]; dsimp only [ptsToU64]; rw [pack_u32_pair_le64]
    exact pack_optPreKeyId (sretPtr + 0x78#64) (optU32Tag p.preKeyId) pkVal p.preKeyId
      (add_off_bd (tot := 248) hsret (by omega)) (by cases hp : p.preKeyId with | none => rfl | some v => exact ⟨rfl, hpk_v v hp⟩)
  have hser := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := sretPtr + 0x80#64) (retPtr := serPtr) (retLen := serLen) (bs := bs)
    (add_off_bd (tot := 248) hsret (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hser
  have hkyb := pack_optKyber_at_90 block (sretPtr + 0x90#64) kyberPtr kyberLen kpkVal pad4
    p.kyberPreKeyId p.kyberCiphertext (add_off_bd (tot := 248) hsret (by omega)) hp4 hkpk_v
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkyb
  have hbk := pksm_b143_pack_baseKey (sretPtr + 0xa8#64) baseKey
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    (add_off_bd (tot := 248) hsret (by omega)) hb32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbk
  have hik : (ptsToU128 (sretPtr + 0xc8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
      ptsToU128 (sretPtr + 0xd8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0)) ⊢
      IdentityKeyAt (sretPtr + 0xc8#64) .full ⟨idKey⟩ := by
    unfold IdentityKeyAt PublicKeyAt
    refine pure_sepConj_intro_left (add_off_bd (tot := 248) hsret (by omega)) ?_
    have hr := reconstruct_32_from_16_16 idKey.bytes.toList (sretPtr + 0xc8#64) (by simp)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr; exact hr
  have hregSid : ptsToU64 (sretPtr + 0xe8#64) .full ((p.registrationId.getD 0#32).zeroExtend 64 ||| (sid.zeroExtend 64 <<< 32)) =
      (ptsToU32 (sretPtr + 0xe8#64) .full (p.registrationId.getD 0#32) ∗ ptsToU32 (sretPtr + 0xec#64) .full sid) := by
    dsimp only [ptsToU64, ptsToU32]; rw [pack_u32_pair_le64]
    simpa only [show (leBytes32 (p.registrationId.getD 0#32)).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := sretPtr + 0xe8#64) (dq := .full) (bs1 := leBytes32 (p.registrationId.getD 0#32)) (bs2 := leBytes32 sid) (by simp [leBytes32])
  unfold PreKeySignalMessageOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret, hp7⟩ ?_
  rw [hregSid]
  v5_fast_rw [hpk, hser, hkyb, hbk, hik]
  refine Entails.trans (by dsimp only [ptsToU128]; v5_fast_rw [hsm]; v5_fast_perm : _ ⊢
      (((ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗
         SignalMessageOwn block sretPtr .full inner inner.addresses) ∗
       (ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗ ptsTo (sretPtr + 8#64) .full raw112)) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (by dsimp only; v5_fast_perm)

private theorem pksm_blk143 (vb : BitVec 8) (baseKey idKey : PublicKey) (inner : SignalMessage)
    (p : ProtoPreKeySignalMessage) (sid : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (smCap : Nat) (raw112 pad4 pad7 : List (BitVec 8))
    (serPtr serLen kyberPtr kyberLen : BitVec 64) (kpkVal pkVal regTag : BitVec 32)
    (lenMsg capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hb32 : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (h112 : raw112.length = 112) (hp4 : pad4.length = 4) (hp7 : pad7.length = 7)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k)
    (hparse : pksmParse bs = some
      { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := bs }) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid
       regTag (p.registrationId.getD 0#32) lenMsg kyberLen ptrBk ptrMsg ptrIk ∗
     PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
     ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
     ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
     ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 48 16) 0) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 64 16) 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 80 16) 0) ∗
     ptsToU128 (ab 0 + 0x100#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 96 16) 0) ∗
     ptsToUninit (ab 0 + 0x110#64) 224 ∗
     ((ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗
       SignalMessageOwn m.Block sretPtr .full inner inner.addresses) ∗
     BoxSliceRetOwn m.Block serPtr serLen bs ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗
     ptsToUninit (sretPtr + 0x28#64) 16 ∗ ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗
     ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 16 ∗ ptsToUninit (sretPtr + 0x78#64) 8 ∗
     ptsToUninit (sretPtr + 0x80#64) 8 ∗ ptsToUninit (sretPtr + 0x88#64) 8 ∗
     ptsToUninit (sretPtr + 0x90#64) 8 ∗ ptsToUninit (sretPtr + 0x98#64) 8 ∗
     ptsToUninit (sretPtr + 0xa0#64) 4 ∗ ptsTo (sretPtr + 0xa4#64) .full pad4 ∗
     ptsToUninit (sretPtr + 0xa8#64) 4 ∗ ptsToUninit (sretPtr + 0xac#64) 3 ∗
     ptsToUninit (sretPtr + 0xaf#64) 1 ∗ ptsToUninit (sretPtr + 0xb0#64) 1 ∗
     ptsToUninit (sretPtr + 0xb1#64) 4 ∗ ptsToUninit (sretPtr + 0xb5#64) 2 ∗
     ptsToUninit (sretPtr + 0xb7#64) 8 ∗ ptsToUninit (sretPtr + 0xbf#64) 8 ∗
     ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗
     ptsToUninit (sretPtr + 0xd8#64) 16 ∗ ptsToUninit (sretPtr + 0xe8#64) 8 ∗
     ptsToUninit (sretPtr + 0xf0#64) 1 ∗ ptsTo (sretPtr + 0xf1#64) .full pad7 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 143
      [.int .w64 serPtr, .int .w64 serLen, .int .w64 sretPtr, .int .w64 capMsg,
       .int .w64 capBk, .int .w64 (BitVec.ofNat 64 smCap), .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  have h03 : ptsTo (ab 0 + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] =
      (ptsToU32 (ab 0 + 0x78#64) .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
       ptsTo (ab 0 + 0x78#64 + 4#64) .full [b4, b5, b6]) := by
    dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)]
    exact ptsTo_append (addr := ab 0 + 0x78#64) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)
  have h36 := pk32_0_6_overlap (ab 0 + 0x78#64) b0 b1 b2 b3 b4 b5 b6
  dsimp only [PksmB140Head, PksmB117Bk]
  rw [h03]; prog_enter; prog_steps 2
  rw [h36]; prog_steps 18
  rw [← h36, ← h03]
  refine bupd_store_wrap ?_
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
  refine Entails.trans (by dsimp only [ptsToU32]; v5_fast_perm)
    (Entails.trans (bupd_pair (sm_pk_overlap_bupd (sretPtr + 0xa8#64) b0 b1 b2 b3) (bupd_intro _)) (bupd_mono ?_))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps 82
  refine bupd_store_wrap ?_
  have hrecl := pksm_b143_reclaim_ab0 ab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    kpkVal (optU32Tag p.preKeyId) pkVal sid regTag (p.registrationId.getD 0#32) lenMsg kyberLen ptrBk ptrMsg ptrIk
    idKey.bytes.toList raw112 (by simp) h112
  refine Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk]; v5_fast_perm)
    (Entails.trans (bupd_pair hrecl (bupd_intro _)) (bupd_mono ?_))
  prog_steps_block
  simp only [Val.encodeLE, Val.as128, Val.as64, Val.asInt, ↓reduceDIte,
    l1_lsr4_trunc8, l1_zext64_mask32, l1_trunc8_zext64_zext32]
  have hpack := pksm_b143_pack_sret m.Block sretPtr vb baseKey idKey inner p sid bs
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    smCap raw112 pad4 pad7 serPtr serLen kyberPtr kyberLen kpkVal pkVal
    hc.sret_bd hb32 h112 hp4 hp7 hpk_v hkpk_v
  dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8, ptsToU128] at hpack
  v5_fast_rw [hpack]
  have hopt : PreKeySignalMessageOwn m.Block sretPtr .full
      { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := bs } inner.addresses =
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) := by
    rw [hparse]; unfold PreKeySignalMessageOptOwn; rfl
  rw [hopt]
  refine Entails.trans (by v5_fast_perm : _ ⊢ SomeCleanupVecOwn m.Block capMsg ptrMsg ∗ _)
    (elim_pksmSomeCleanup capMsg ptrMsg (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_))
  · subst h0; prog_branch_false by decide
    prog_steps_block
    exact Entails.trans (by v5_fast_perm) (pksm_blk155 L ptrBk ptrMsg ptrIk hc hpa hsa)
  · subst hcap; prog_branch_true by
      simp only [bne_iff_ne]; intro heq; have h := bv64_ne_zero_of_pos h1 h63; rw [heq] at h; exact Bool.noConfusion h
    exact Entails.trans (by v5_fast_perm) (pksm_blk154 L cap ptrBk ptrMsg ptrIk hc hpa hsa hnz)

private theorem pksm_blk142 (vb : BitVec 8) (baseKey idKey : PublicKey) (inner : SignalMessage)
    (p : ProtoPreKeySignalMessage) (sid : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (smCap : Nat) (raw112 sretBs : List (BitVec 8))
    (kyberPtr kyberLen : BitVec 64) (kpkVal pkVal regTag : BitVec 32)
    (lenMsg capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hbs_ne0 : bs.length ≠ 0) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hpa : physOut + mallocPhysCost bs.length ≤ pa) (hsa : slotsOut + mallocSlotsCost bs.length ≤ sa)
    (hb32 : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (h112 : raw112.length = 112) (hsretLen : sretBs.length = 248)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k)
    (hparse : pksmParse bs = some
      { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := bs }) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid
       regTag (p.registrationId.getD 0#32) lenMsg kyberLen ptrBk ptrMsg ptrIk ∗
     PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
     ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
     ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
     ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
     ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
     ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
     ptsToUninit (ab 0 + 0xf0#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗
     ptsToUninit (ab 0 + 0x110#64) 24 ∗
     ptsToU64 (ab 0 + 0x128#64) .full (BitVec.ofNat 64 smCap) ∗
     ptsToU128 (ab 0 + 0x130#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
     ptsToU128 (ab 0 + 0x140#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
     ptsToU128 (ab 0 + 0x150#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
     ptsToU128 (ab 0 + 0x160#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 48 16) 0) ∗
     ptsToU128 (ab 0 + 0x170#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 64 16) 0) ∗
     ptsToU128 (ab 0 + 0x180#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 80 16) 0) ∗
     ptsToU128 (ab 0 + 0x190#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 96 16) 0) ∗
     ptsToUninit (ab 0 + 0x1a0#64) 80 ∗
     ((ptsToU64 sretPtr .full (BitVec.ofNat 64 smCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗
       SignalMessageOwn m.Block sretPtr .full inner inner.addresses) ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 142
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 capMsg, .int .w64 capBk, .int .w64 (ab 0 + 0x128#64),
       .int .w64 (BitVec.ofNat 64 smCap), .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  have hr224 : (ptsToUninit (ab 0 + 0x110#64) 24 ∗
      ptsToU64 (ab 0 + 0x128#64) .full (BitVec.ofNat 64 smCap) ∗
      ptsToU128 (ab 0 + 0x130#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 0 16) 0) ∗
      ptsToU128 (ab 0 + 0x140#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 16 16) 0) ∗
      ptsToU128 (ab 0 + 0x150#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 32 16) 0) ∗
      ptsToU128 (ab 0 + 0x160#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 48 16) 0) ∗
      ptsToU128 (ab 0 + 0x170#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 64 16) 0) ∗
      ptsToU128 (ab 0 + 0x180#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 80 16) 0) ∗
      ptsToU128 (ab 0 + 0x190#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice raw112 96 16) 0) ∗
      ptsToUninit (ab 0 + 0x1a0#64) 80) ⊢ |==> ptsToUninit (ab 0 + 0x110#64) 224 := by
    have hsm := reconstruct_112_q7 raw112 (ab 0 + 0x130#64) h112
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsm
    refine Entails.trans (by dsimp only [ptsToU128]; v5_fast_rw [hsm]; v5_fast_perm) ?_
    exact Entails.trans (by v5_fast_perm)
      (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x110#64) 24))
        (bupd_join_u (bupd_u64 (ab 0 + 0x128#64) (BitVec.ofNat 64 smCap))
          (bupd_join_u (bupd_u (a := ab 0 + 0x130#64) h112) (bupd_intro (ptsToUninit (ab 0 + 0x1a0#64) 80)) (ha := by fast_bv))
          (ha := by fast_bv)) (ha := by fast_bv))
  prog_enter; prog_steps 15
  refine bupd_store_wrap ?_
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair hr224 (sret248_split_ok (sretPtr := sretPtr) hsretLen)) (bupd_intro _)) (bupd_mono ?_))
  prog_steps_block
  prog_ext_call! (pkExt_boxClone L dqSlice smPhys smSlots (slicePtr, bs, pa, sa)) => (serPtr, serLen)
  · exact ⟨rfl, rfl, hbs_max, hc.slice_bd, by simp [hbs_ne0]; exact ⟨by omega, by omega⟩⟩
  simp only [hbs_ne0, ↓reduceIte,
    show ({ x0 := serPtr, x1 := serLen } : Arm64.RegBlock).x0 = serPtr from rfl,
    show ({ x0 := serPtr, x1 := serLen } : Arm64.RegBlock).x1 = serLen from rfl, sepConj_assoc]
  v5_fast_rw [boxSliceRetOwn_ptr_ne_zero]
  refine pure_sepConj_elim_left fun hserNz => ?_
  prog_steps_block
  prog_branch_false by rw [beq_eq_false_iff_ne]; exact hserNz
  simp only [Val.encodeLE, Val.as128]
  exact Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk, ptsToU128]; v5_fast_perm)
    (pksm_blk143 L vb baseKey idKey inner p sid
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
      smCap raw112 ((sretBs.drop 164).take 4) (sretBs.drop 241) serPtr serLen kyberPtr kyberLen kpkVal pkVal regTag
      lenMsg capBk ptrBk capIk ptrIk capMsg ptrMsg
      (pa := pa - mallocPhysCost bs.length) (sa := sa - mallocSlotsCost bs.length)
      hc (by omega) (by omega) hb32 h112 (by simp [hsretLen]) (by simp [hsretLen]) hpk_v hkpk_v hparse)

private theorem pksm_blk141 (vb : BitVec 8) (body bkBs ikBs msgBs : List (BitVec 8))
    (baseKey idKey : PublicKey) (p : ProtoPreKeySignalMessage) (sid : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (sretBs : List (BitVec 8)) (kyberPtr kyberLen lenIk : BitVec 64)
    (kpkVal pkVal regTag : BitVec 32) (capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hmsg_le : msgBs.length ≤ bsLen) (hmsg_lt32 : msgBs.length < 2 ^ 32)
    (hpa : physOut + smPhys + mallocPhysCost bs.length ≤ pa) (hsa : slotsOut + smSlots + mallocSlotsCost bs.length ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bkBs) (hik : p.identityKey = some ikBs)
    (hmsg : p.message = some msgBs) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true)
    (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey) (hdes_ik : PublicKey.deserialize ikBs = .ok idKey)
    (hb32 : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hsretLen : sretBs.length = 248)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid
       regTag (p.registrationId.getD 0#32) (BitVec.ofNat 64 msgBs.length) lenIk ptrBk ptrMsg ptrIk ∗
     PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
     ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
     ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
     ptsToUninit (ab 0 + 0xa0#64) 336 ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗
     OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 141
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 capMsg, .int .w64 capBk, .int .w64 (ab 0 + 0x128#64),
       .int .w64 kyberLen, .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  have hsp336 : ptsToUninit (ab 0 + 0xa0#64) 336 =
      (ptsToUninit (ab 0 + 0xa0#64) 16 ∗ ptsToUninit (ab 0 + 0xb0#64) 16 ∗
       ptsToUninit (ab 0 + 0xc0#64) 16 ∗ ptsToUninit (ab 0 + 0xd0#64) 16 ∗
       ptsToUninit (ab 0 + 0xe0#64) 16 ∗ ptsToUninit (ab 0 + 0xf0#64) 16 ∗
       ptsToUninit (ab 0 + 0x100#64) 16 ∗ ptsToUninit (ab 0 + 0x110#64) 24 ∗
       ptsToUninit (ab 0 + 0x128#64) 120 ∗ ptsToUninit (ab 0 + 0x1a0#64) 80) := by
    rw [ptsToUninit_add (addr := ab 0 + 0xa0#64) (m := 16) (n := 320) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xa0#64 + 16#64) (m := 16) (n := 304) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xa0#64 + 16#64 + 16#64) (m := 16) (n := 288) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xa0#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 272) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xa0#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 256) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := ab 0 + 0xf0#64) (m := 16) (n := 240) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xf0#64 + 16#64) (m := 16) (n := 224) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xf0#64 + 16#64 + 16#64) (m := 24) (n := 200) (by decide),
        ptsToUninit_add (addr := ab 0 + 0xf0#64 + 16#64 + 16#64 + 24#64) (m := 120) (n := 80) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp336]
  v5_fast_rw [optVecHeapOwn_borrow m.Block capMsg ptrMsg msgBs]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun capMsgNat => pure_sepConj_elim_left fun ⟨hcmW, hcmLe, hcm63, hcmNz, hcmBd, hcmBsBd⟩ => ?_
  prog_steps_block
  have h128_al : (ab 0 + 0x128#64).toNat % 8 = 0 := by have := hc.ab0; have := hc.ab0_al; fast_bv
  have h128_bd : (ab 0 + 0x128#64).toNat + 120 ≤ 2 ^ 64 := add_off_bd (tot := 496) hc.ab0 (by omega)
  prog_ext_call! (pkExt_smTry L dqSlice smPhys smSlots ⟨(ab 0 + 0x128#64, ptrMsg, msgBs, pa, sa), hmsg_le⟩) => _
  · dsimp only [Subtype.val]; exact ⟨rfl, rfl, rfl, hmsg_lt32, h128_al, h128_bd, hcmBsBd, by omega, by omega⟩
  dsimp only [Subtype.val]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
  cases hsm : SignalMessage.tryFrom protoSignalCodec msgBs with
  | error err =>
    dsimp only [SignalMessageResultOwn]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun tail64 => pure_sepConj_elim_left fun ⟨_, ht64⟩ => ?_
    v5_fast_rw [speOwn_unpack48 (block := m.Block) (ab 0 + 0x128#64 + 8#64) (sretPtr + 8#64) (add_off_bd (tot := 248) hc.sret_bd (by omega))]
    simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun spe48 => pure_sepConj_elim_left fun ⟨hspe48, _⟩ => ?_
    v5_fast_rw [ptsTo_split_16x3 (ab 0 + 0x130#64) spe48 hspe48]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps 13
    refine bupd_store_wrap ?_
    refine Entails.trans (by v5_fast_perm)
      (Entails.trans (bupd_pair (optVecHeapOwn_close_borrow m.Block capMsg ptrMsg capMsgNat msgBs hcmW hcmLe hcm63 hcmNz hcmBd) (bupd_intro _)) (bupd_mono ?_))
    prog_steps_block
    prog_branch_true by decide
    have hnone : pksmParse bs = none := by
      rw [hbs_eq]; exact pksmParse_none_of_sm_err hlo hhi hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik hsm
    have hab0_recl : ((ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 0x0c#64) .full (b7.zeroExtend 32) ∗
        ptsToU32 (ab 0 + 0x10#64) .full kpkVal ∗ ptsToU32 (ab 0 + 0x14#64) .full (optU32Tag p.preKeyId) ∗
        ptsToU32 (ab 0 + 0x18#64) .full pkVal ∗ ptsToU32 (ab 0 + 0x1c#64) .full sid ∗
        ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗ ptsToUninit (ab 0 + 0x28#64) 8 ∗
        ptsToU32 (ab 0 + 0x30#64) .full regTag ∗ ptsToU32 (ab 0 + 0x34#64) .full (p.registrationId.getD 0#32) ∗
        ptsToUninit (ab 0 + 0x40#64) 4 ∗ ptsToU32 (ab 0 + 0x44#64) .full (b8.zeroExtend 32) ∗
        ptsToU64 (ab 0 + 0x48#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
        ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗ ptsToU64 (ab 1) .full ptrIk ∗
        PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
        ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
        ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
        ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
        ptsToUninit (ab 0 + 0xf0#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗ ptsToUninit (ab 0 + 0x110#64) 24 ∗
        ptsToU64 (ab 0 + 0x128#64) .full vecNoneNicheWord ∗
        ptsToU128 (ab 0 + 0x130#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 0 16) 0) ∗
        ptsToU128 (ab 0 + 0x140#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 16 16) 0) ∗
        ptsToU128 (ab 0 + 0x150#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 32 16) 0) ∗
        ptsTo (ab 0 + 0x160#64) .full tail64 ∗ ptsToUninit (ab 0 + 0x1a0#64) 80) ∗
        ptsToU64 (ab 0 + 0x38#64) .full kyberLen ∗
        ptsToU128 (ab 0 + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 0 16) 0) ∗
        ptsToU128 (ab 0 + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 16 16) 0) ∗
        ptsToU128 (ab 0 + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 32 16) 0)) ⊢
        |==> PksmAb0Post ab ptrBk ptrMsg ptrIk := by
      have hik32 := reconstruct_32_from_16_16 idKey.bytes.toList (ab 0 + 0x80#64) (by simp)
      have hs1 := reconstruct_48_q3 spe48 (ab 0 + 0xa0#64) hspe48
      have hs2 := reconstruct_48_q3 spe48 (ab 0 + 0x130#64) hspe48
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hik32 hs1 hs2
      have hu88 : (ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
          ptsToUninit (ab 0 + 0xf0#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗
          ptsToUninit (ab 0 + 0x110#64) 24) ⊢ |==> ptsToUninit (ab 0 + 0xd0#64) 88 :=
        bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0xd0#64) 16))
          (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0xe0#64) 16))
            (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0xf0#64) 16))
              (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x100#64) 16))
                (bupd_intro (ptsToUninit (ab 0 + 0x110#64) 24)) (ha := by fast_bv))
              (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)
      have hu200 : (ptsToU64 (ab 0 + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0x130#64) .full spe48 ∗
          ptsTo (ab 0 + 0x160#64) .full tail64 ∗ ptsToUninit (ab 0 + 0x1a0#64) 80) ⊢
          |==> ptsToUninit (ab 0 + 0x128#64) 200 :=
        bupd_join_u (bupd_u64 (ab 0 + 0x128#64) vecNoneNicheWord)
          (bupd_join_u (bupd_u (a := ab 0 + 0x130#64) hspe48)
            (bupd_join_u (bupd_u (a := ab 0 + 0x160#64) ht64)
              (bupd_intro (ptsToUninit (ab 0 + 0x1a0#64) 80)) (ha := by fast_bv))
            (ha := by fast_bv)) (ha := by fast_bv)
      have ht400 : (PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
          ptsTo (ab 0 + 0x80#64) .full idKey.bytes.toList ∗ ptsTo (ab 0 + 0xa0#64) .full spe48 ∗
          ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
          ptsToUninit (ab 0 + 0xf0#64) 16 ∗ ptsToUninit (ab 0 + 0x100#64) 16 ∗ ptsToUninit (ab 0 + 0x110#64) 24 ∗
          ptsToU64 (ab 0 + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0x130#64) .full spe48 ∗
          ptsTo (ab 0 + 0x160#64) .full tail64 ∗ ptsToUninit (ab 0 + 0x1a0#64) 80) ⊢
          |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
        Entails.trans (by v5_fast_perm)
          (bupd_join_u (pksmB117Bk_reclaim ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31)
            (bupd_join_u (bupd_u (a := ab 0 + 0x80#64) (bs := idKey.bytes.toList) (n := 32) (by simp))
              (bupd_join_u (bupd_u (a := ab 0 + 0xa0#64) (bs := spe48) (n := 48) hspe48)
                (bupd_join_u hu88 hu200 (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv))
      refine Entails.trans (by dsimp only [ptsToU128]; v5_fast_rw [hik32, hs1, hs2]; dsimp only [PksmB140Head]; v5_fast_perm)
        (Entails.trans (bupd_pair (bupd_intro _) ht400)
          (Entails.trans (bupd_mono (pksmB140Head_reclaim ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid regTag (p.registrationId.getD 0#32) (BitVec.ofNat 64 msgBs.length) kyberLen ptrBk ptrMsg ptrIk))
            (Entails.of_eq (bupd_trans _))))
    simp only [Val.encodeLE, Val.as128, Val.as64]
    exact Entails.trans (by dsimp only [PksmB117Bk, ptsToU128, ptsToU64]; v5_fast_perm)
      (pksm_blk149 L ptrBk ptrMsg ptrIk (kpkOpt := p.kyberPreKeyId) (kctOpt := p.kyberCiphertext) (spe48 := spe48)
        (pa := pa') (sa := sa') hc (by omega) (by omega) hnone hspe48 hsretLen hab0_recl)
  | ok inner =>
    refine Entails.trans (sepConj_mono_left _ (unpack_signalMessage_8_112 m.Block inner inner.addresses (ab 0 + 0x128#64) sretPtr (by have := hc.sret_bd; omega))) ?_
    simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    refine sepExists_elim fun smCap => sepExists_elim fun raw112 => pure_sepConj_elim_left fun ⟨hsmCap63, h112⟩ => ?_
    v5_fast_rw [ptsTo_split_16x7 (ab 0 + 0x130#64) raw112 h112]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps 13
    refine bupd_store_wrap ?_
    refine Entails.trans (by v5_fast_perm)
      (Entails.trans (bupd_pair (optVecHeapOwn_close_borrow m.Block capMsg ptrMsg capMsgNat msgBs hcmW hcmLe hcm63 hcmNz hcmBd) (bupd_intro _)) (bupd_mono ?_))
    prog_steps_block
    prog_branch_false by exact add1_eq0_of_lt63 hsmCap63
    have hparse : pksmParse bs = some
        { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
          signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
          baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := bs } := by
      rw [hbs_eq]; exact pksmParse_some_of_ok hlo hhi hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik hsm
    simp only [Val.encodeLE, Val.as128, Val.as64]
    exact Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk, ptsToU128, ptsToU64]; v5_fast_perm)
      (pksm_blk142 L vb baseKey idKey inner p sid
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
        smCap raw112 sretBs kyberPtr kyberLen kpkVal pkVal regTag
        (BitVec.ofNat 64 msgBs.length) capBk ptrBk capIk ptrIk capMsg ptrMsg (pa := pa') (sa := sa')
        hc (by rw [hbs_eq]; simp) hbs_max (by omega) (by omega) hb32 h112 hsretLen hpk_v hkpk_v hparse)

private theorem pksm_blk140 (vb : BitVec 8) (body bkBs ikBs msgBs : List (BitVec 8))
    (baseKey : PublicKey) (p : ProtoPreKeySignalMessage) (sid : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (sretBs : List (BitVec 8)) (kyberPtr kyberLen : BitVec 64)
    (kpkVal pkVal regVal : BitVec 32) (capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hik_lt63 : ikBs.length < 2 ^ 63) (hmsg_le : msgBs.length ≤ bsLen) (hmsg_lt32 : msgBs.length < 2 ^ 32)
    (hpa : physOut + smPhys + mallocPhysCost bs.length ≤ pa) (hsa : slotsOut + smSlots + mallocSlotsCost bs.length ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bkBs) (hik : p.identityKey = some ikBs)
    (hmsg : p.message = some msgBs) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey)
    (hb32 : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hsretLen : sretBs.length = 248)
    (hreg_v : ∀ v, p.registrationId = some v → regVal = v)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k) :
    (PksmB140Head ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid
       (optU32Tag p.registrationId) regVal (BitVec.ofNat 64 msgBs.length) (BitVec.ofNat 64 ikBs.length) ptrBk ptrMsg ptrIk ∗
     PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
     ptsToUninit (ab 0 + 0x80#64) 368 ∗
     OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) ∗
     SomeCleanupVecOwn m.Block capBk ptrBk ∗
     OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗ OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 140
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 capMsg, .int .w64 capBk, .int .w64 (ab 0 + 0x128#64),
       .int .w64 kyberLen, .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 kyberPtr, .int .w64 (ab 0 + 512#64)] := by
  have hsp368 : ptsToUninit (ab 0 + 0x80#64) 368 =
      (ptsToUninit (ab 0 + 0x80#64) 16 ∗ ptsToUninit (ab 0 + 0x90#64) 16 ∗
       ptsToUninit (ab 0 + 0xa0#64) 136 ∗ ptsToUninit (ab 0 + 0x128#64) 48 ∗
       ptsToUninit (ab 0 + 0x158#64) 152) := by
    rw [ptsToUninit_add (addr := ab 0 + 0x80#64) (m := 16) (n := 352) (by decide),
        ptsToUninit_add (addr := ab 0 + 0x80#64 + 16#64) (m := 16) (n := 336) (by decide),
        ptsToUninit_add (addr := ab 0 + 0x80#64 + 16#64 + 16#64) (m := 136) (n := 200) (by decide),
        ptsToUninit_add (addr := ab 0 + 0x80#64 + 16#64 + 16#64 + 136#64) (m := 48) (n := 152) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp368]
  v5_fast_rw [optVecHeapOwn_borrow m.Block capIk ptrIk ikBs]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun capIkNat => pure_sepConj_elim_left fun ⟨hciW, hciLe, hci63, hciNz, hciBd, hciBsBd⟩ => ?_
  rw [hc.ab1_eq]; prog_steps_block; rw [← hc.ab1_eq]
  have hsel := pksm_select_optU32 p.registrationId regVal hreg_v
  rw [l1_not_beq_zero, hsel]
  prog_ext_call! (pkExt_ikTry L dqSlice smPhys smSlots (ab 0 + 0x128#64, ptrIk, ikBs)) => _
  · exact ⟨rfl, rfl, rfl, hik_lt63, add_off_bd (tot := 496) hc.ab0 (by omega), hciBsBd⟩
  have hdecIk : decodeIdentityKey ikBs = (PublicKey.deserialize ikBs).map IdentityKey.mk := rfl
  rw [hdecIk]
  cases hdes_ik : PublicKey.deserialize ikBs with
  | error err =>
    dsimp only [Except.map, ResultNeg2Own]
    v5_fast_rw [speOwn_unpack48 (block := m.Block) (ab 0 + 0x128#64) (sretPtr + 8#64) (add_off_bd (tot := 248) hc.sret_bd (by omega))]
    simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun spe48 => pure_sepConj_elim_left fun ⟨hspe48, hw0ne⟩ => ?_
    v5_fast_rw [ptsTo_split_8_16_16_8 (ab 0 + 0x128#64) spe48 hspe48]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps 9
    refine bupd_store_wrap ?_
    refine Entails.trans (by v5_fast_perm)
      (Entails.trans (bupd_pair (bupd_pair (optVecHeapOwn_close_borrow m.Block capIk ptrIk capIkNat ikBs hciW hciLe hci63 hciNz hciBd)
        (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)) (bupd_intro _)) (bupd_mono ?_))
    prog_steps_block
    prog_branch_true by
      rw [l1_not_beq_zero, bne_iff_ne]; intro heq; apply hw0ne; unfold resultOkNeg2Word; fast_bv
    have hnone : pksmParse bs = none := by
      rw [hbs_eq]; exact pksmParse_none_of_ik_err hlo hhi hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik
    have hab0_recl : ((ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 0x0c#64) .full (b7.zeroExtend 32) ∗
        ptsToU32 (ab 0 + 0x10#64) .full kpkVal ∗ ptsToU32 (ab 0 + 0x14#64) .full (optU32Tag p.preKeyId) ∗
        ptsToU32 (ab 0 + 0x18#64) .full pkVal ∗ ptsToU32 (ab 0 + 0x1c#64) .full sid ∗
        ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗ ptsToUninit (ab 0 + 0x28#64) 8 ∗
        ptsToU32 (ab 0 + 0x30#64) .full (optU32Tag p.registrationId) ∗ ptsToU32 (ab 0 + 0x34#64) .full (p.registrationId.getD 0#32) ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗ ptsToUninit (ab 0 + 0x40#64) 4 ∗
        ptsToU32 (ab 0 + 0x44#64) .full (b8.zeroExtend 32) ∗
        ptsToU64 (ab 0 + 0x48#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
        ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x58#64) .full ptrMsg ∗ ptsToU64 (ab 1) .full ptrIk ∗
        PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
        ptsToUninit (ab 0 + 0xa0#64) 136 ∗
        ptsToU64 (ab 0 + 0x128#64) .full (word64OfBytesLE spe48 0) ∗
        ptsToU128 (ab 0 + 0x130#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 8 16) 0) ∗
        ptsToU128 (ab 0 + 0x140#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 24 16) 0) ∗
        ptsToUninit (ab 0 + 0x158#64) 152) ∗
        ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 8 16) 0) ∗
        ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 24 16) 0) ∗
        ptsToU64 (ab 0 + 0x150#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice spe48 40 8) 0)) ⊢
        |==> PksmAb0Post ab ptrBk ptrMsg ptrIk := by
      have hs48 := reconstruct_48_spe_ik spe48 (ab 0 + 0x128#64) hspe48
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs48
      have ht400 : (PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
          ptsToU128 (ab 0 + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 8 16) 0) ∗
          ptsToU128 (ab 0 + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice spe48 24 16) 0) ∗
          ptsToUninit (ab 0 + 0xa0#64) 136 ∗ ptsTo (ab 0 + 0x128#64) .full spe48 ∗
          ptsToUninit (ab 0 + 0x158#64) 152) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 400 :=
        bupd_join_u (pksmB117Bk_reclaim ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31)
          (bupd_join_u (bupd_u (a := ab 0 + 0x80#64) (n := 16) rfl)
            (bupd_join_u (bupd_u (a := ab 0 + 0x90#64) (n := 16) rfl)
              (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0xa0#64) 136))
                (bupd_join_u (bupd_u (a := ab 0 + 0x128#64) hspe48)
                  (bupd_intro (ptsToUninit (ab 0 + 0x158#64) 152)) (ha := by fast_bv))
                (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)
      refine Entails.trans (by dsimp only [ptsToU128, ptsToU64]; v5_fast_rw [hs48]; dsimp only [PksmB140Head]; v5_fast_perm)
        (Entails.trans (bupd_pair (bupd_intro _) ht400)
          (Entails.trans (bupd_mono (pksmB140Head_reclaim ab b7 b8 b15 b16 b17 b18 b19 b20 b21 b22 kpkVal (optU32Tag p.preKeyId) pkVal sid (optU32Tag p.registrationId) (p.registrationId.getD 0#32) (BitVec.ofNat 64 msgBs.length) (BitVec.ofNat 64 ikBs.length) ptrBk ptrMsg ptrIk))
            (Entails.of_eq (bupd_trans _))))
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte]
    exact Entails.trans (by dsimp only [PksmB117Bk, ptsToU128, ptsToU32]; v5_fast_perm)
      (pksm_blk145 L ptrBk ptrMsg ptrIk (kpkOpt := p.kyberPreKeyId) (kctOpt := p.kyberCiphertext) (spe48 := spe48)
        (pa := pa) (sa := sa) hc (by omega) (by omega) hnone hspe48 hsretLen hab0_recl)
  | ok idKey =>
    dsimp only [Except.map, ResultNeg2Own, IdentityKeyAt, PublicKeyAt]
    simp only [AtomSep.sepExists_sepConj_right, sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd,
      show BitVec.ofNat 64 (8 + 32) = 40#64 from rfl, show (40 : Nat) - 32 = 8 from rfl]
    refine sepExists_elim fun pad8 => ?_
    refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜(ab 0 + 0x128#64).toNat + 48 ≤ 2 ^ 64 ∧ 32 ≤ 40 ∧ pad8.length = 8⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, hpad8⟩ => ?_
    refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜(ab 0 + 0x130#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    v5_fast_rw [ptsTo_split_16x2 (ab 0 + 0x130#64) idKey.bytes.toList (by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hr336 : (ptsToUninit (ab 0 + 0xa0#64) 136 ∗
        ptsToU64 (ab 0 + 0x128#64) .full resultOkNeg2Word ∗
        ptsToU128 (ab 0 + 0x130#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 0 16) 0) ∗
        ptsToU128 (ab 0 + 0x140#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice idKey.bytes.toList 16 16) 0) ∗
        ptsTo (ab 0 + 0x150#64) .full pad8 ∗ ptsToUninit (ab 0 + 0x158#64) 152) ⊢
        |==> ptsToUninit (ab 0 + 0xa0#64) 336 :=
      bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0xa0#64) 136))
        (bupd_join_u (bupd_u64 (ab 0 + 0x128#64) resultOkNeg2Word)
          (bupd_join_u (bupd_u (a := ab 0 + 0x130#64) (n := 16) rfl)
            (bupd_join_u (bupd_u (a := ab 0 + 0x140#64) (n := 16) rfl)
              (bupd_join_u (bupd_u (a := ab 0 + 0x150#64) hpad8)
                (bupd_intro (ptsToUninit (ab 0 + 0x158#64) 152)) (ha := by fast_bv))
              (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)
    prog_steps 9
    refine bupd_store_wrap ?_
    refine Entails.trans (by v5_fast_perm)
      (Entails.trans (bupd_pair (bupd_pair (optVecHeapOwn_close_borrow m.Block capIk ptrIk capIkNat ikBs hciW hciLe hci63 hciNz hciBd) hr336) (bupd_intro _)) (bupd_mono ?_))
    prog_steps_block
    prog_branch_false by decide
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte]
    exact Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk, ptsToU128, ptsToU32]; v5_fast_perm)
      (pksm_blk141 L vb body bkBs ikBs msgBs baseKey idKey p sid
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
        sretBs kyberPtr kyberLen (BitVec.ofNat 64 ikBs.length) kpkVal pkVal (optU32Tag p.registrationId)
        capBk ptrBk capIk ptrIk capMsg ptrMsg
        hc hbs_eq hbs_max hmsg_le hmsg_lt32 hpa hsa hlo hhi hdec hbk hik hmsg hsid hkyb hdes_bk hdes_ik hb32 hsretLen hpk_v hkpk_v)

private theorem pksm_blk117 (vb : BitVec 8) (body bkBs ikBs msgBs : List (BitVec 8))
    (baseKey : PublicKey) (p : ProtoPreKeySignalMessage) (sid : BitVec 32)
    (sretBs : List (BitVec 8)) {bkRes : SepProp}
    (kpkVal pkVal regVal : BitVec 32) (lenKct capKct ptrKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbnd : PksmFieldsBounded bs.length p) (hbs_le : bs.length ≤ bsLen)
    (hpa : physOut + smPhys + pksmPostPhys bs.length ≤ pa) (hsa : slotsOut + smSlots + pksmPostSlots ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bkBs) (hik : p.identityKey = some ikBs)
    (hmsg : p.message = some msgBs) (hsid : p.signedPreKeyId = some sid)
    (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey)
    (hsretLen : sretBs.length = 248)
    (hreg_v : ∀ v, p.registrationId = some v → regVal = v)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hkpk_v : ∀ k, p.kyberPreKeyId = some k → kpkVal = k)
    (hkct_len : ∀ kct, p.kyberCiphertext = some kct → lenKct = BitVec.ofNat 64 kct.length)
    (hbkClose : bkRes ⊢ |==> SomeCleanupVecOwn m.Block capBk ptrBk) :
    (PksmB98Head ab kpkVal (optU32Tag p.preKeyId) pkVal sid (optU32Tag p.registrationId) regVal (optU32Tag p.kyberPreKeyId)
       (BitVec.ofNat 64 msgBs.length) lenKct (BitVec.ofNat 64 ikBs.length) (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk ∗
     ptsToUninit (ab 0 + 0x60#64) 200 ∗ CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.ok baseKey) ∗
     ptsToUninit (ab 0 + 0x150#64) 160 ∗ PksmPostRo pl ∗
     bkRes ∗ OptVecHeapOwn m.Block capKct ptrKct p.kyberCiphertext ∗
     OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗ OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 117
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct, .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  rcases list_len32_ex (bs := baseKey.bytes.toList) (by simp) with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hb32⟩
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  simp only [AtomSep.sepExists_sepConj_right, sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜(ab 0 + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
  refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜(ab 0 + 0x129#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [pk32_split (ab 0 + 0x129#64) baseKey b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 hb32,
    ab0_split_b117_bk (ab 0)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hbk36 := pk32_0_6_overlap (ab 0 + 0x129#64) b0 b1 b2 b3 b4 b5 b6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbk36
  prog_enter; prog_steps 6
  v5_fast_rw [hbk36]; prog_steps 13
  refine bupd_store_wrap ?_
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
  refine Entails.trans (by dsimp only [ptsToU32]; v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair hbkClose (sm_pk_overlap_bupd (ab 0 + 0x78#64) b0 b1 b2 b3)) (bupd_intro _)) (bupd_mono ?_))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have hrecl40 : (ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗
      ptsTo (ab 0 + 0x129#64) .full [b0, b1, b2] ∗
      ptsToU32 (ab 0 + 0x12c#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
      ptsToU8 (ab 0 + 0x130#64) .full b7 ∗ ptsToU8 (ab 0 + 0x131#64) .full b8 ∗
      ptsToU32 (ab 0 + 0x132#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
      ptsToU16 (ab 0 + 0x136#64) .full (word16OfBytesLE [b13, b14] 0) ∗
      ptsToU64 (ab 0 + 0x138#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (ab 0 + 0x140#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (ab 0 + 0x148#64) .full b31 ∗ ptsTo (ab 0 + 0x149#64) .full pad7) ⊢
      |==> ptsToUninit (ab 0 + 0x128#64) 40 := by
    have hpk32 : (ptsTo (ab 0 + 0x129#64) .full [b0, b1, b2] ∗
        ptsToU32 (ab 0 + 0x12c#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
        ptsToU8 (ab 0 + 0x130#64) .full b7 ∗ ptsToU8 (ab 0 + 0x131#64) .full b8 ∗
        ptsToU32 (ab 0 + 0x132#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
        ptsToU16 (ab 0 + 0x136#64) .full (word16OfBytesLE [b13, b14] 0) ∗
        ptsToU64 (ab 0 + 0x138#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
        ptsToU64 (ab 0 + 0x140#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
        ptsToU8 (ab 0 + 0x148#64) .full b31) ⊢ ptsTo (ab 0 + 0x129#64) .full baseKey.bytes.toList := by
      rw [pk32_split (ab 0 + 0x129#64) baseKey b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 hb32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      conv_rhs => rw [← sepConj_assoc, hbk36]
      v5_fast_perm
    refine Entails.trans (by v5_fast_rw [hpk32]; v5_fast_perm)
      (bupd_join_u (bupd_u8 (ab 0 + 0x128#64) 0#8)
        (bupd_join_u (bupd_u (a := ab 0 + 0x129#64) (bs := baseKey.bytes.toList) (n := 32) (by simp))
          (bupd_u (a := ab 0 + 0x149#64) hpad7) (ha := by fast_bv)) (ha := by fast_bv))
  have hb0_6 : (ptsTo (ab 0 + 0x78#64) .full [b0, b1, b2] ∗
      ptsTo (ab 0 + 0x7b#64) .full (leBytes32 (word32OfBytesLE [b3, b4, b5, b6] 0))) =
      ptsTo (ab 0 + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)]
    have h := (ptsTo_append (addr := ab 0 + 0x78#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)).symm
    simpa [BitVec.add_assoc] using h
  v5_fast_rw [hb0_6]
  have hrecl368 : (ptsToUninit (ab 0 + 0x80#64) 168 ∗
      ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗ ptsTo (ab 0 + 0x129#64) .full [b0, b1, b2] ∗
      ptsToU32 (ab 0 + 0x12c#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
      ptsToU8 (ab 0 + 0x130#64) .full b7 ∗ ptsToU8 (ab 0 + 0x131#64) .full b8 ∗
      ptsToU32 (ab 0 + 0x132#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
      ptsToU16 (ab 0 + 0x136#64) .full (word16OfBytesLE [b13, b14] 0) ∗
      ptsToU64 (ab 0 + 0x138#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (ab 0 + 0x140#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (ab 0 + 0x148#64) .full b31 ∗ ptsTo (ab 0 + 0x149#64) .full pad7 ∗
      ptsToUninit (ab 0 + 0x150#64) 160) ⊢ |==> ptsToUninit (ab 0 + 0x80#64) 368 :=
    Entails.trans (by v5_fast_perm)
      (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x80#64) 168))
        (bupd_join_u hrecl40 (bupd_intro (ptsToUninit (ab 0 + 0x150#64) 160)) (ha := by fast_bv)) (ha := by fast_bv))
  have hreclAll : ∀ kpkTag : BitVec 32,
      (PksmB98Head ab kpkVal (optU32Tag p.preKeyId) pkVal sid (optU32Tag p.registrationId) regVal kpkTag
      (BitVec.ofNat 64 msgBs.length) lenKct (BitVec.ofNat 64 ikBs.length) (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk ∗
      PksmB117Bk ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 ∗
      ptsToUninit (ab 0 + 0x80#64) 168 ∗
      ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗ ptsTo (ab 0 + 0x129#64) .full [b0, b1, b2] ∗
      ptsToU32 (ab 0 + 0x12c#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
      ptsToU8 (ab 0 + 0x130#64) .full b7 ∗ ptsToU8 (ab 0 + 0x131#64) .full b8 ∗
      ptsToU32 (ab 0 + 0x132#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
      ptsToU16 (ab 0 + 0x136#64) .full (word16OfBytesLE [b13, b14] 0) ∗
      ptsToU64 (ab 0 + 0x138#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (ab 0 + 0x140#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (ab 0 + 0x148#64) .full b31 ∗ ptsTo (ab 0 + 0x149#64) .full pad7 ∗
      ptsToUninit (ab 0 + 0x150#64) 160) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk := fun kpkTag =>
    Entails.trans (by v5_fast_perm)
      (Entails.trans (bupd_pair (bupd_intro _)
        (bupd_join_u (pksmB117Bk_reclaim ab b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31)
          hrecl368 (ha := by fast_bv)))
        (Entails.trans (bupd_mono (pksmB98Head_to_ab0Post ab kpkVal (optU32Tag p.preKeyId) pkVal sid (optU32Tag p.registrationId) regVal kpkTag
          (BitVec.ofNat 64 msgBs.length) lenKct (BitVec.ofNat 64 ikBs.length) (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk))
          (Entails.of_eq (bupd_trans _))))
  have hik_le : ikBs.length ≤ bs.length := hbnd.2.2.1 ikBs hik
  have hmsg_le_bs : msgBs.length ≤ bs.length := hbnd.2.2.2 msgBs hmsg
  have hpost0 := pksm_post_heap_bounds (bsLen := bs.length) [] (Nat.zero_le _)
  v5_fast_rw [optVecHeapOwn_info m.Block capKct ptrKct p.kyberCiphertext]
  refine pure_sepConj_elim_left fun hkctInfo => ?_
  cases hkpk : p.kyberPreKeyId with
  | some kpk =>
    prog_branch_false by simp [optU32Tag]
    prog_steps_block
    cases hkct : p.kyberCiphertext with
    | none =>
      rcases hkctInfo with ⟨_, hcapNone⟩ | ⟨_, _, hne, _⟩
      · subst hcapNone
        prog_branch_true by decide
        have hkybF : kyberOk (vb >>> 4) p = false := by unfold kyberOk; simp [hkpk, hkct]
        have hnone : pksmParse bs = none := by
          rw [hbs_eq]; exact pksmParse_none_of_kyber_false hlo hhi hdec hbk hik hmsg hsid hkybF
        simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
        refine pksmWpBlk_bupd_pre (Entails.trans (by dsimp only [PksmB98Head, PksmB117Bk, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; v5_fast_perm)
          (bupd_pair (bupd_pair (hreclAll (optU32Tag (some kpk))) (bupd_pair (optVecHeapOwn_to_cleanup m.Block vecNoneNicheWord ptrKct none)
            (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
              (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)))) (bupd_intro _))) ?_
        exact Entails.trans (by dsimp only [PksmPostRo]; v5_fast_cancel)
          (pksm_blk123 L ptrBk ptrMsg ptrIk (pa := pa) (sa := sa) hc (by omega) (by omega) hnone hsretLen)
      · simp [hkct] at hne
    | some kctBs =>
      rcases hkctInfo with ⟨hne, _⟩ | ⟨kct', capKctNat, hsome, hcapEq, _, hck63⟩
      · simp [hkct] at hne
      · rw [hkct] at hsome; injection hsome with hkeq; subst hkeq; subst hcapEq
        prog_branch_false by exact add1_eq0_of_lt63 hck63
        have hkct_le : kctBs.length ≤ bs.length := hbnd.1 kctBs hkct
        have hkybT : kyberOk (vb >>> 4) p = true := by unfold kyberOk; simp [hkpk, hkct]
        have hpostK := pksm_post_heap_bounds (bsLen := bs.length) kctBs hkct_le
        have hlenK := hkct_len kctBs hkct
        subst hlenK
        have hsp16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 0x0c#64) 4) := by
          rw [ptsToUninit_add (addr := ab 0) (m := 12) (n := 4) (by decide)]
        rw [hsp16]
        prog_enter; prog_steps 5
        refine bupd_store_wrap ?_
        have hsp40 : ptsToUninit (ab 0 + 0x128#64) 40 =
            (ptsToUninit (ab 0 + 0x128#64) 8 ∗ ptsToUninit (ab 0 + 0x130#64) 8 ∗
             ptsToUninit (ab 0 + 0x138#64) 8 ∗ ptsToUninit (ab 0 + 0x140#64) 16) := by
          rw [ptsToUninit_add (addr := ab 0 + 0x128#64) (m := 8) (n := 32) (by decide),
              ptsToUninit_add (addr := ab 0 + 0x128#64 + 8#64) (m := 8) (n := 24) (by decide),
              ptsToUninit_add (addr := ab 0 + 0x128#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (by v5_fast_perm)
          (Entails.trans (bupd_pair (bupd_pair (bupd_u64 (ab 0 + 0x28#64) (BitVec.ofNat 64 kctBs.length)) hrecl40) (bupd_intro _)) (bupd_mono ?_))
        rw [hsp40]
        prog_steps_block
        have hvecK := repack_rustVecU8_from_heapOwn m.Block (hdr := ab 0 + 0x128#64)
          (capW := BitVec.ofNat 64 capKctNat) (ptrW := ptrKct) (bs := kctBs)
          (add_off_bd (tot := 496) hc.ab0 (by omega))
        simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte]
        dsimp only [ptsToU64] at hvecK
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvecK
        v5_fast_rw [hvecK]
        apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (xs := [ab 0 + 0x128#64]) rfl
          (pkExt_vecBox L dqSlice smPhys smSlots (ab 0 + 0x128#64, kctBs, pa, sa)) rfl rfl
        · dsimp only [abiGprPre, pkVecBoxS, vecIntoBoxedSliceBudgetSpec]
          apply pure_frame_pre ⟨rfl, by omega, by omega, by omega⟩
          v5_fast_perm
        · intro kyberPtr kyberLen; dsimp only [abiGprPost, pkVecBoxS, vecIntoBoxedSliceBudgetSpec]
          simp only [sepExists_sepConj_left, sepConj_assoc]
          refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
          prog_steps_block
          have hu368 : (ptsToUninit (ab 0 + 0x80#64) 168 ∗ ptsToUninit (ab 0 + 0x128#64) 24 ∗
              ptsToUninit (ab 0 + 0x140#64) 16 ∗ ptsToUninit (ab 0 + 0x150#64) 160) =
              ptsToUninit (ab 0 + 0x80#64) 368 := by
            rw [ptsToUninit_add (addr := ab 0 + 0x80#64) (m := 168) (n := 200) (by decide),
                ptsToUninit_add (addr := ab 0 + 0x80#64 + 168#64) (m := 24) (n := 176) (by decide),
                ptsToUninit_add (addr := ab 0 + 0x80#64 + 168#64 + 24#64) (m := 16) (n := 160) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hbs_ne0 : bs.length ≠ 0 := by rw [hbs_eq]; simp
          simp only [hbs_ne0, ↓reduceIte] at hpostK
          have hoptK : BoxSliceRetOwn m.Block kyberPtr kyberLen kctBs =
              OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) := by
            rw [hkpk, hkct]; rfl
          rw [hoptK]
          have htr7 : BitVec.truncate 32 (b7.zeroExtend 64) = b7.zeroExtend 32 := by bv_solve
          have htr8 : BitVec.truncate 32 (b8.zeroExtend 64) = b8.zeroExtend 32 := by bv_solve
          rw [htr7, htr8]
          exact Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk, PksmPostRo, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; v5_fast_rw [hu368]; v5_fast_cancel)
            (pksm_blk140 L vb body bkBs ikBs msgBs baseKey p sid
              b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
              sretBs kyberPtr kyberLen kpkVal pkVal regVal capBk ptrBk capIk ptrIk capMsg ptrMsg (pa := pa') (sa := sa')
              hc hbs_eq hbs_max (by have := hc.bs_lt; omega) (by omega) (by have := hc.bs_lt; omega)
              (by omega) (by omega) hlo hhi hdec hbk hik hmsg hsid hkybT hdes_bk hb32 hsretLen hreg_v hpk_v hkpk_v)
  | none =>
    prog_branch_true by simp [optU32Tag]
    prog_steps_block
    cases hkct : p.kyberCiphertext with
    | some kctBs =>
      rcases hkctInfo with ⟨hne, _⟩ | ⟨kct', capKctNat, hsome, hcapEq, _, hck63⟩
      · simp [hkct] at hne
      · rw [hkct] at hsome; injection hsome with hkeq; subst hkeq; subst hcapEq
        prog_branch_false by exact add1_eq0_of_lt63 hck63
        have hkybF : kyberOk (vb >>> 4) p = false := by unfold kyberOk; simp [hkpk, hkct]
        have hnone : pksmParse bs = none := by
          rw [hbs_eq]; exact pksmParse_none_of_kyber_false hlo hhi hdec hbk hik hmsg hsid hkybF
        simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
        refine pksmWpBlk_bupd_pre (Entails.trans (by dsimp only [PksmB98Head, PksmB117Bk, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; v5_fast_perm)
          (bupd_pair (bupd_pair (hreclAll (optU32Tag none)) (bupd_pair (optVecHeapOwn_to_cleanup m.Block (BitVec.ofNat 64 capKctNat) ptrKct (some kctBs))
            (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
              (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs)))) (bupd_intro _))) ?_
        exact Entails.trans (by dsimp only [PksmPostRo]; v5_fast_cancel)
          (pksm_blk123 L ptrBk ptrMsg ptrIk (pa := pa) (sa := sa) hc (by omega) (by omega) hnone hsretLen)
    | none =>
      rcases hkctInfo with ⟨_, hcapNone⟩ | ⟨_, _, hne, _⟩
      · subst hcapNone
        prog_branch_true by decide
        prog_steps_block
        by_cases hv40 : BitVec.ule 0x40#32 (BitVec.truncate 32 (vb.zeroExtend 64)) = true
        · prog_branch_true by exact hv40
          have hnotPre : ¬ (vb >>> 4 ≤ preKyberVersion) := (vb_ge40_iff hlo hhi).mp hv40
          have hkybF : kyberOk (vb >>> 4) p = false := by unfold kyberOk; simp [hkpk, hkct, hnotPre]
          have hnone : pksmParse bs = none := by
            rw [hbs_eq]; exact pksmParse_none_of_kyber_false hlo hhi hdec hbk hik hmsg hsid hkybF
          simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
          refine pksmWpBlk_bupd_pre (Entails.trans (by dsimp only [PksmB98Head, PksmB117Bk, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; v5_fast_perm)
            (bupd_pair (bupd_pair (hreclAll (optU32Tag none))
              (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block capIk ptrIk ikBs)
                (optVecHeapOwn_some_to_cleanup m.Block capMsg ptrMsg msgBs))) (bupd_intro _))) ?_
          exact Entails.trans (by dsimp only [PksmPostRo, OptVecHeapOwn]; v5_fast_cancel)
            (pksm_blk147 L ptrBk ptrMsg ptrIk hc (by omega) (by omega) hnone hsretLen)
        · prog_branch_false by exact Bool.eq_false_iff.mpr hv40
          have hpre : vb >>> 4 ≤ preKyberVersion := Classical.byContradiction fun h => hv40 ((vb_ge40_iff hlo hhi).mpr h)
          have hkybT : kyberOk (vb >>> 4) p = true := by unfold kyberOk; simp [hkpk, hkct, hpre]
          have hsp16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 0x0c#64) 4) := by
            rw [ptsToUninit_add (addr := ab 0) (m := 12) (n := 4) (by decide)]
          rw [hsp16]
          refine pksmWpBlk_bupd_pre (Entails.trans (by v5_fast_perm)
            (bupd_pair (bupd_pair (bupd_u64 (ab 0 + 0x28#64) lenKct) hrecl368) (bupd_intro _))) ?_
          prog_steps_block
          have hbs_ne0 : bs.length ≠ 0 := by rw [hbs_eq]; simp
          simp only [hbs_ne0, ↓reduceIte] at hpost0
          have hoptK : OptVecHeapOwn m.Block vecNoneNicheWord ptrKct none ⊢
              OptBoxSliceRegOwn m.Block 0#64 ptrKct (kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext) := by
            rw [hkpk, hkct]; dsimp only [kyberPayloadOf, OptBoxSliceRegOwn, OptVecHeapOwn]
            exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left rfl Entails.rfl
          have htr7 : BitVec.truncate 32 (b7.zeroExtend 64) = b7.zeroExtend 32 := by bv_solve
          have htr8 : BitVec.truncate 32 (b8.zeroExtend 64) = b8.zeroExtend 32 := by bv_solve
          simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte, htr7, htr8]
          v5_fast_rw [hoptK]
          exact Entails.trans (by dsimp only [PksmB140Head, PksmB117Bk, PksmPostRo, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; v5_fast_cancel)
            (pksm_blk140 L vb body bkBs ikBs msgBs baseKey p sid
              b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
              sretBs 0#64 ptrKct kpkVal pkVal regVal capBk ptrBk capIk ptrIk capMsg ptrMsg (pa := pa) (sa := sa)
              hc hbs_eq hbs_max (by have := hc.bs_lt; omega) (by omega) (by have := hc.bs_lt; omega)
              (by omega) (by omega) hlo hhi hdec hbk hik hmsg hsid hkybT hdes_bk hb32 hsretLen hreg_v hpk_v hkpk_v)
      · simp [hkct] at hne

private theorem pksm_blk98 (vb : BitVec 8) (body bkBs : List (BitVec 8))
    (p : ProtoPreKeySignalMessage) (sretBs : List (BitVec 8))
    (regVal pkVal sidVal kpkVal : BitVec 32) (capBkNat : Nat)
    (capKct ptrKct lenKct ptrBk capIk ptrIk lenIk capMsg ptrMsg lenMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbnd : PksmFieldsBounded bs.length p) (hbs_le : bs.length ≤ bsLen)
    (hpa : physOut + smPhys + pksmPostPhys bs.length ≤ pa) (hsa : slotsOut + smSlots + pksmPostSlots ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p) (hbk : p.baseKey = some bkBs) (hsretLen : sretBs.length = 248)
    (hreg_v : ∀ v, p.registrationId = some v → regVal = v)
    (hpk_v : ∀ v, p.preKeyId = some v → pkVal = v)
    (hsid_v : ∀ v, p.signedPreKeyId = some v → sidVal = v)
    (hkpk_v : ∀ v, p.kyberPreKeyId = some v → kpkVal = v)
    (hkct_l : ∀ xs, p.kyberCiphertext = some xs → lenKct = BitVec.ofNat 64 xs.length)
    (hik_l : ∀ xs, p.identityKey = some xs → lenIk = BitVec.ofNat 64 xs.length)
    (hmsg_l : ∀ xs, p.message = some xs → lenMsg = BitVec.ofNat 64 xs.length) :
    (ptsToUninit (ab 0) 296 ∗
     ptsTo (ab 0 + 0x128#64) .full (Val.encodeLE .w64 (.int .w64 0x8000000000000002#64)) ∗
     ptsToU64 (ab 0 + 0x130#64) .full ptrKct ∗ ptsToU64 (ab 0 + 0x138#64) .full lenKct ∗
     ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 capBkNat) ∗ ptsToU64 (ab 0 + 0x148#64) .full ptrBk ∗
     ptsToU64 (ab 0 + 0x150#64) .full (BitVec.ofNat 64 bkBs.length) ∗
     ptsToUninit (ab 0 + 0x158#64) 152 ∗ ptsToU64 (ab 1) .full ptrIk ∗ PksmPostRo pl ∗
     OptVecHeapOwn m.Block capKct ptrKct p.kyberCiphertext ∗
     OptVecHeapOwn m.Block (BitVec.ofNat 64 capBkNat) ptrBk (some bkBs) ∗
     OptVecHeapOwn m.Block capIk ptrIk p.identityKey ∗
     OptVecHeapOwn m.Block capMsg ptrMsg p.message ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 98
      [.int .w64 ptrMsg, .int .w64 (BitVec.zeroExtend 64 (optU32Tag p.kyberPreKeyId)),
       .int .w64 (BitVec.ofNat 64 bkBs.length), .int .w64 ptrBk,
       .int .w64 (BitVec.zeroExtend 64 sidVal), .int .w64 (BitVec.zeroExtend 64 pkVal),
       .int .w64 (BitVec.zeroExtend 64 (optU32Tag p.preKeyId)), .int .w64 (BitVec.zeroExtend 64 kpkVal),
       .int .w64 lenMsg, .int .w64 lenIk,
       .int .w64 (BitVec.zeroExtend 64 regVal), .int .w64 (BitVec.zeroExtend 64 (optU32Tag p.registrationId)),
       .int .w64 lenKct, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 slicePtr, .int .w64 capMsg, .int .w64 (BitVec.ofNat 64 capBkNat),
       .int .w64 (BitVec.zeroExtend 64 (optU32Tag p.signedPreKeyId)), .int .w64 ptrKct,
       .int .w64 capIk, .int .w64 (vb.zeroExtend 64), .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  rw [ab0_split_b98_head (ab 0)]
  prog_steps_block
  have hp40_ex : ∃ p40 : List (BitVec 8), p40.length = 40 ∧
      (ptsToU64 (ab 0 + 0x130#64) .full ptrKct ∗ ptsToU64 (ab 0 + 0x138#64) .full lenKct ∗
       ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 capBkNat) ∗ ptsToU64 (ab 0 + 0x148#64) .full ptrBk ∗
       ptsToU64 (ab 0 + 0x150#64) .full (BitVec.ofNat 64 bkBs.length)) = ptsTo ((ab 0 + 0x128#64) + 8#64) .full p40 := by
    refine ⟨leBytes64 ptrKct ++ leBytes64 lenKct ++ leBytes64 (BitVec.ofNat 64 capBkNat) ++ leBytes64 ptrBk ++ leBytes64 (BitVec.ofNat 64 bkBs.length),
      by simp [leBytes64], ?_⟩
    dsimp only [ptsToU64]; simp only [List.append_assoc]
    repeat (rw [ptsTo_append (by simp [leBytes64])])
    simp only [show ∀ w, (leBytes64 w).length = 8 from fun _ => rfl, BitVec.add_assoc, BitVec.reduceAdd]
  rcases hp40_ex with ⟨p40_1, hp40_1_len, hp40_1_pts⟩
  have hspe2 : (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 2 := by decide
  have h130_eq : (ab 0 + 0x130#64 : BitVec 64) = (ab 0 + 0x128#64) + 8#64 := by fast_bv
  have hu64_spe : ptsTo (ab 0 + 0x128#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 2)) =
      ptsToU64 (ab 0 + 0x128#64) .full (speTagBaseWord + BitVec.ofNat 64 2) := rfl
  simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte]
  rw [hspe2]; v5_fast_rw [hp40_1_pts]
  refine Entails.trans (by dsimp only [PksmB98Head, PksmPostRo, ptsToU64, ptsToU32]; v5_fast_perm : _ ⊢
      ptsToU64 (ab 0 + 0x128#64) .full (speTagBaseWord + BitVec.ofNat 64 2) ∗
      ptsTo ((ab 0 + 0x128#64) + 8#64) .full p40_1 ∗
      PksmB98Head ab kpkVal (optU32Tag p.preKeyId) pkVal sidVal (optU32Tag p.registrationId) regVal (optU32Tag p.kyberPreKeyId)
        lenMsg lenKct lenIk (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk ∗
      ptsToUninit (ab 0 + 0x60#64) 200 ∗ ptsToUninit (ab 0 + 0x158#64) 152 ∗ PksmPostRo pl ∗
      OptVecHeapOwn m.Block capKct ptrKct p.kyberCiphertext ∗
      OptVecHeapOwn m.Block (BitVec.ofNat 64 capBkNat) ptrBk (some bkBs) ∗
      OptVecHeapOwn m.Block capIk ptrIk p.identityKey ∗
      OptVecHeapOwn m.Block capMsg ptrMsg p.message ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ?_
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 0x128#64]) rfl
    (pkExt_dropSpe L dqSlice smPhys smSlots (ab 0 + 0x128#64, 2, p40_1)) rfl rfl
  · dsimp only [abiGprPre, pkDropSpeS, dropGlueSpeCopySpec]
    apply pure_frame_pre ⟨rfl, add_off_bd (tot := 496) hc.ab0 (by omega), by decide, by decide, hp40_1_len⟩
    v5_fast_perm
  · intro _r; dsimp only [abiGprPost, pkDropSpeS, dropGlueSpeCopySpec]
    have hsp48 : ptsToUninit (ab 0 + 0x128#64) 48 = (ptsToUninit (ab 0 + 0x128#64) 8 ∗ ptsToUninit (ab 0 + 0x130#64) 40) := by
      rw [ptsToUninit_add (addr := ab 0 + 0x128#64) (m := 8) (n := 40) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_fast_rw [hsp48]
    prog_steps_block
    v5_fast_rw [optVecHeapOwn_info m.Block capIk ptrIk p.identityKey]
    refine pure_sepConj_elim_left fun hikInfo => ?_
    have h400_of_spe : (ptsToUninit (ab 0 + 0x60#64) 200 ∗
        ptsTo (ab 0 + 0x128#64) .full (Val.encodeLE .w64 (.int .w64 0x8000000000000002#64)) ∗
        ptsToUninit (ab 0 + 0x130#64) 40 ∗ ptsToUninit (ab 0 + 0x158#64) 152) ⊢
        |==> ptsToUninit (ab 0 + 0x60#64) 400 := by
      simp only [Val.encodeLE, Val.as64]
      exact Entails.trans (by v5_fast_perm)
        (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x60#64) 200))
          (bupd_join_u (bupd_u64 (ab 0 + 0x128#64) 0x8000000000000002#64)
            (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x130#64) 40))
              (bupd_intro (ptsToUninit (ab 0 + 0x158#64) 152)) (ha := by fast_bv))
            (ha := by fast_bv)) (ha := by fast_bv))
    have hab0_post_spe : (PksmB98Head ab kpkVal (optU32Tag p.preKeyId) pkVal sidVal (optU32Tag p.registrationId) regVal (optU32Tag p.kyberPreKeyId)
        lenMsg lenKct lenIk (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk ∗
        ptsToUninit (ab 0 + 0x60#64) 200 ∗
        ptsTo (ab 0 + 0x128#64) .full (Val.encodeLE .w64 (.int .w64 0x8000000000000002#64)) ∗
        ptsToUninit (ab 0 + 0x130#64) 40 ∗ ptsToUninit (ab 0 + 0x158#64) 152) ⊢
        |==> PksmAb0Post ab ptrBk ptrMsg ptrIk :=
      Entails.trans (by v5_fast_perm) (Entails.trans (bupd_pair (bupd_intro _) h400_of_spe)
        (Entails.trans (bupd_mono (pksmB98Head_to_ab0Post ab kpkVal (optU32Tag p.preKeyId) pkVal sidVal (optU32Tag p.registrationId) regVal (optU32Tag p.kyberPreKeyId)
          lenMsg lenKct lenIk (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk)) (Entails.of_eq (bupd_trans _))))
    cases hik : p.identityKey with
    | none =>
      rcases hikInfo with ⟨_, hcapNone⟩ | ⟨_, _, hne, _⟩
      · subst hcapNone
        prog_branch_true by decide
        have hnone : pksmParse bs = none := by
          rw [hbs_eq]; exact pksmParse_none_of_missing hlo hhi hdec (Or.inr (Or.inl hik))
        have hvecs := bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capBkNat) ptrBk bkBs)
          (bupd_pair (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext)
            (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg p.message))
        exact Entails.trans (by dsimp only [PksmB98Head, PksmPostRo, OptVecHeapOwn, ptsToU64, ptsToU32]; v5_fast_cancel)
          (pksm_blk109 L ptrBk ptrMsg ptrIk hc (by omega) (by omega) hnone hsretLen hab0_post_spe hvecs)
      · simp [hik] at hne
    | some ikBs =>
      rcases hikInfo with ⟨hne, _⟩ | ⟨ik', capIkNat, hsome, hcapEq, _, hci63⟩
      · simp [hik] at hne
      · rw [hik] at hsome; injection hsome with hieq; subst hieq; subst hcapEq
        prog_branch_false by exact add1_eq0_of_lt63 hci63
        have hlenIk := hik_l ikBs hik; subst hlenIk
        -- B99: dropGlueSpe #2, check message
        prog_steps_block
        refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x130#64) 40 ∗ _)
          ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 0x130#64) 40 _ fun p40_2 hp40_2 => ?_)
        change (ptsTo (ab 0 + 0x130#64) .full p40_2 ∗ _) ⊢ _
        simp only [Val.encodeLE, Val.as64]; rw [hspe2, hu64_spe, h130_eq]
        apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 0x128#64]) rfl
          (pkExt_dropSpe L dqSlice smPhys smSlots (ab 0 + 0x128#64, 2, p40_2)) rfl rfl
        · dsimp only [abiGprPre, pkDropSpeS, dropGlueSpeCopySpec]
          apply pure_frame_pre ⟨rfl, add_off_bd (tot := 496) hc.ab0 (by omega), by decide, by decide, hp40_2⟩
          v5_fast_perm
        · intro _r2; dsimp only [abiGprPost, pkDropSpeS, dropGlueSpeCopySpec]
          v5_fast_rw [hsp48]
          prog_steps_block
          v5_fast_rw [optVecHeapOwn_info m.Block capMsg ptrMsg p.message]
          refine pure_sepConj_elim_left fun hmsgInfo => ?_
          cases hmsg : p.message with
          | none =>
            rcases hmsgInfo with ⟨_, hcapNone⟩ | ⟨_, _, hne, _⟩
            · subst hcapNone
              prog_branch_true by decide
              have hnone : pksmParse bs = none := by
                rw [hbs_eq]; exact pksmParse_none_of_missing hlo hhi hdec (Or.inr (Or.inr (Or.inl hmsg)))
              have hvecs := bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capIkNat) ptrIk ikBs)
                (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capBkNat) ptrBk bkBs)
                  (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext))
              exact Entails.trans (by dsimp only [PksmB98Head, PksmPostRo, OptVecHeapOwn, ptsToU64, ptsToU32]; v5_fast_cancel)
                (pksm_blk115 L ptrBk ptrMsg ptrIk hc (by omega) (by omega) hnone hsretLen hab0_post_spe hvecs)
            · simp [hmsg] at hne
          | some msgBs =>
            rcases hmsgInfo with ⟨hne, _⟩ | ⟨msg', capMsgNat, hsome, hcapEq, _, hcm63⟩
            · simp [hmsg] at hne
            · rw [hmsg] at hsome; injection hsome with hmeq; subst hmeq; subst hcapEq
              prog_branch_false by exact add1_eq0_of_lt63 hcm63
              have hlenMsg := hmsg_l msgBs hmsg; subst hlenMsg
              -- B100: dropGlueSpe #3, check signedPreKeyId
              prog_steps_block
              refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x130#64) 40 ∗ _)
                ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 0x130#64) 40 _ fun p40_3 hp40_3 => ?_)
              change (ptsTo (ab 0 + 0x130#64) .full p40_3 ∗ _) ⊢ _
              simp only [Val.encodeLE, Val.as64]; rw [hspe2, hu64_spe, h130_eq]
              apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 0x128#64]) rfl
                (pkExt_dropSpe L dqSlice smPhys smSlots (ab 0 + 0x128#64, 2, p40_3)) rfl rfl
              · dsimp only [abiGprPre, pkDropSpeS, dropGlueSpeCopySpec]
                apply pure_frame_pre ⟨rfl, add_off_bd (tot := 496) hc.ab0 (by omega), by decide, by decide, hp40_3⟩
                v5_fast_perm
              · intro _r3; dsimp only [abiGprPost, pkDropSpeS, dropGlueSpeCopySpec]
                v5_fast_rw [hsp48]
                prog_steps_block
                cases hsid : p.signedPreKeyId with
                | none =>
                  prog_branch_true by simp [optU32Tag]
                  have hnone : pksmParse bs = none := by
                    rw [hbs_eq]; exact pksmParse_none_of_missing hlo hhi hdec (Or.inr (Or.inr (Or.inr hsid)))
                  have hvecs := bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capMsgNat) ptrMsg msgBs)
                    (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capIkNat) ptrIk ikBs)
                      (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capBkNat) ptrBk bkBs)
                        (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext)))
                  have hab0_116 : ((ptsToUninit (ab 0) 16 ∗ ptsToU32 (ab 0 + 0x10#64) .full kpkVal ∗
                      ptsToU32 (ab 0 + 0x14#64) .full (optU32Tag p.preKeyId) ∗ ptsToU32 (ab 0 + 0x18#64) .full pkVal ∗
                      ptsToU32 (ab 0 + 0x1c#64) .full sidVal ∗ ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗
                      ptsToU64 (ab 0 + 0x28#64) .full lenKct ∗ ptsToU32 (ab 0 + 0x30#64) .full (optU32Tag p.registrationId) ∗
                      ptsToU32 (ab 0 + 0x34#64) .full regVal ∗ ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗
                      ptsToUninit (ab 0 + 0x40#64) 4 ∗ ptsToU32 (ab 0 + 0x44#64) .full (optU32Tag p.kyberPreKeyId) ∗
                      ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 bkBs.length) ∗ ptsToU64 (ab 0 + 0x50#64) .full ptrBk ∗
                      ptsToU64 (ab 1) .full ptrIk ∗ ptsToUninit (ab 0 + 0x60#64) 200 ∗
                      ptsTo (ab 0 + 0x128#64) .full (Val.encodeLE .w64 (.int .w64 0x8000000000000002#64)) ∗
                      ptsToUninit (ab 0 + 0x130#64) 40 ∗ ptsToUninit (ab 0 + 0x158#64) 152) ∗
                      ptsToU64 (ab 0 + 0x58#64) .full ptrMsg) ⊢ |==> PksmAb0Post ab ptrBk ptrMsg ptrIk :=
                    Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm) hab0_post_spe
                  exact Entails.trans (by dsimp only [PksmB98Head]; v5_fast_perm)
                    (pksm_blk116 L ptrBk ptrMsg ptrIk (pa := pa) (sa := sa) hc (by omega) (by omega) hnone hsretLen hab0_116 hvecs)
                | some sid =>
                  have hsidEq := hsid_v sid hsid; subst hsidEq
                  prog_branch_false by simp [optU32Tag]
                  -- B101: dropGlueSpe #4, PublicKey::deserialize(baseKey)
                  prog_steps_block
                  refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x130#64) 40 ∗ _)
                    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 0x130#64) 40 _ fun p40_4 hp40_4 => ?_)
                  change (ptsTo (ab 0 + 0x130#64) .full p40_4 ∗ _) ⊢ _
                  simp only [Val.encodeLE, Val.as64]; rw [hspe2, hu64_spe, h130_eq]
                  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 0x128#64]) rfl
                    (pkExt_dropSpe L dqSlice smPhys smSlots (ab 0 + 0x128#64, 2, p40_4)) rfl rfl
                  · dsimp only [abiGprPre, pkDropSpeS, dropGlueSpeCopySpec]
                    apply pure_frame_pre ⟨rfl, add_off_bd (tot := 496) hc.ab0 (by omega), by decide, by decide, hp40_4⟩
                    v5_fast_perm
                  · intro _r4; dsimp only [abiGprPost, pkDropSpeS, dropGlueSpeCopySpec]
                    have hsp40_160 : (ptsToUninit (ab 0 + 0x128#64) 48 ∗ ptsToUninit (ab 0 + 0x158#64) 152) =
                        (ptsToUninit (ab 0 + 0x128#64) 40 ∗ ptsToUninit (ab 0 + 0x150#64) 160) := by
                      rw [ptsToUninit_add (addr := ab 0 + 0x128#64) (m := 40) (n := 8) (by decide),
                          sepConj_assoc, ptsToUninit_add (addr := ab 0 + 0x150#64) (m := 8) (n := 152) (by decide)]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    v5_fast_rw [hsp40_160]
                    v5_fast_rw [optVecHeapOwn_borrow m.Block (BitVec.ofNat 64 capBkNat) ptrBk bkBs]
                    simp only [sepExists_sepConj_left, sepConj_assoc]
                    refine sepExists_elim fun capBk' => pure_sepConj_elim_left fun ⟨hcbW, hcbLe, hcb63', hcbNz, hcbBd, hcbBsBd⟩ => ?_
                    prog_steps_block
                    have hbk_le : bkBs.length ≤ bs.length := hbnd.2.1 bkBs hbk
                    apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (sretPtr := ab 0 + 0x128#64)
                      (xs := [ptrBk, BitVec.ofNat 64 bkBs.length]) rfl
                      (pkExt_pkDeser L dqSlice smPhys smSlots (ab 0 + 0x128#64, ptrBk, bkBs)) rfl rfl
                    · dsimp only [abiSret2Pre, pkDeserS, publicKeyDeserializeSpec]
                      apply pure_frame_pre ⟨rfl, rfl, rfl, by have := hc.bs_lt; omega, add_off_bd (tot := 496) hc.ab0 (by omega), hcbBsBd⟩
                      v5_fast_perm
                    · dsimp only [abiSret2Post, pkDeserS, publicKeyDeserializeSpec]
                      have hbkClose := optVecHeapOwn_close_borrow m.Block (BitVec.ofNat 64 capBkNat) ptrBk capBk' bkBs hcbW hcbLe hcb63' hcbNz hcbBd
                      cases hdes_bk : PublicKey.deserialize bkBs with
                      | error err =>
                        v5_fast_rw [curve_err_tag_peek (ab 0 + 0x128#64) err (deserialize_err_cases hdes_bk)]
                        prog_steps_block
                        refine Entails.trans (by v5_fast_perm : _ ⊢
                            ((ptsToU8 (ab 0 + 0x128#64) .full 1#8 -∗ CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.error err)) ∗
                             ptsToU8 (ab 0 + 0x128#64) .full 1#8) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                        have hnone : pksmParse bs = none := by
                          rw [hbs_eq]; exact pksmParse_none_of_deser_err hlo hhi hdec hbk hik hmsg hsid hdes_bk
                        have hvecs := bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capMsgNat) ptrMsg msgBs)
                          (bupd_pair (optVecHeapOwn_some_to_cleanup m.Block (BitVec.ofNat 64 capIkNat) ptrIk ikBs)
                            (bupd_pair hbkClose (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext)))
                        exact Entails.trans (by dsimp only [PksmB98Head, ptsToU64, ptsToU32]; v5_fast_cancel)
                          (pksm_blk102 L kpkVal (optU32Tag p.preKeyId) pkVal sidVal (optU32Tag p.registrationId) regVal (optU32Tag p.kyberPreKeyId)
                            (BitVec.ofNat 64 msgBs.length) lenKct (BitVec.ofNat 64 ikBs.length) (BitVec.ofNat 64 bkBs.length) ptrBk ptrMsg ptrIk
                            (pa := pa) (sa := sa) hc (by omega) (by omega) hdes_bk hnone hsretLen hvecs)
                      | ok baseKey =>
                        have htag0 : CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.ok baseKey) ⊢
                            ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗
                            (ptsToU8 (ab 0 + 0x128#64) .full 0#8 -∗ CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.ok baseKey)) := by
                          dsimp only [CurvePubKeyResultOwn]
                          refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
                          refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗
                              (PublicKeyAt (ab 0 + 0x128#64 + 1#64) .full baseKey ∗ ptsTo (ab 0 + 0x128#64 + 33#64) .full pad7))
                            (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
                          exact Entails.trans (pure_sepConj_intro_left hp (by v5_fast_perm))
                            (sepExists_intro (fun pad7' => ⌜(ab 0 + 0x128#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7'.length = 7⌝ ∗
                              ptsToU8 (ab 0 + 0x128#64) .full 0#8 ∗ PublicKeyAt (ab 0 + 0x128#64 + 1#64) .full baseKey ∗
                              ptsTo (ab 0 + 0x128#64 + 33#64) .full pad7') pad7)
                        v5_fast_rw [htag0]
                        prog_steps_block
                        refine Entails.trans (by v5_fast_perm : _ ⊢
                            ((ptsToU8 (ab 0 + 0x128#64) .full 0#8 -∗ CurvePubKeyResultOwn (ab 0 + 0x128#64) .full (.ok baseKey)) ∗
                             ptsToU8 (ab 0 + 0x128#64) .full 0#8) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                        exact Entails.trans (by dsimp only [PksmB98Head, PksmPostRo, ptsToU64, ptsToU32]; v5_fast_perm)
                          (pksm_blk117 L vb body bkBs ikBs msgBs baseKey p sidVal sretBs kpkVal pkVal regVal
                            lenKct capKct ptrKct (BitVec.ofNat 64 capBkNat) ptrBk (BitVec.ofNat 64 capIkNat) ptrIk (BitVec.ofNat 64 capMsgNat) ptrMsg
                            hc hbs_eq hbs_max hbnd hbs_le hpa hsa hlo hhi hdec hbk hik hmsg hsid hdes_bk hsretLen hreg_v hpk_v hkpk_v hkct_l hbkClose)

private theorem pksm_blk92 (vb : BitVec 8) (body : List (BitVec 8))
    (p : ProtoPreKeySignalMessage) (sretBs : List (BitVec 8))
    (capKct ptrKct lenKct capBk ptrBk lenBk capIk ptrIk lenIk capMsg ptrMsg lenMsg : BitVec 64) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbnd : PksmFieldsBounded bs.length p) (hbs_le : bs.length ≤ bsLen)
    (hpa : physOut + smPhys + pksmPostPhys bs.length ≤ pa) (hsa : slotsOut + smSlots + pksmPostSlots ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p) (hsretLen : sretBs.length = 248)
    (hkct_l : ∀ xs, p.kyberCiphertext = some xs → lenKct = BitVec.ofNat 64 xs.length)
    (hbk_l : ∀ xs, p.baseKey = some xs → lenBk = BitVec.ofNat 64 xs.length)
    (hik_l : ∀ xs, p.identityKey = some xs → lenIk = BitVec.ofNat 64 xs.length)
    (hmsg_l : ∀ xs, p.message = some xs → lenMsg = BitVec.ofNat 64 xs.length) :
    (ptsToUninit (ab 0) 296 ∗
     ptsToU64 (ab 0 + 0x128#64) .full capKct ∗ ptsToU64 (ab 0 + 0x130#64) .full ptrKct ∗ ptsToU64 (ab 0 + 0x138#64) .full lenKct ∗
     ptsToU64 (ab 0 + 0x140#64) .full capBk ∗ ptsToU64 (ab 0 + 0x148#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x150#64) .full lenBk ∗
     ptsToU64 (ab 0 + 0x158#64) .full capIk ∗ ptsToU64 (ab 0 + 0x160#64) .full ptrIk ∗ ptsToU64 (ab 0 + 0x168#64) .full lenIk ∗
     ptsToU64 (ab 0 + 0x170#64) .full capMsg ∗ ptsToU64 (ab 0 + 0x178#64) .full ptrMsg ∗ ptsToU64 (ab 0 + 0x180#64) .full lenMsg ∗
     OptU32WordAt (ab 0 + 0x188#64) .full p.registrationId ∗ OptU32WordAt (ab 0 + 0x190#64) .full p.preKeyId ∗
     OptU32WordAt (ab 0 + 0x198#64) .full p.signedPreKeyId ∗ OptU32WordAt (ab 0 + 0x1a0#64) .full p.kyberPreKeyId ∗
     ptsToUninit (ab 0 + 0x1a8#64) 72 ∗ ptsToU64 (ab 1) .full ptrIk ∗ PksmPostRo pl ∗
     OptVecHeapOwn m.Block capKct ptrKct p.kyberCiphertext ∗ OptVecHeapOwn m.Block capBk ptrBk p.baseKey ∗
     OptVecHeapOwn m.Block capIk ptrIk p.identityKey ∗ OptVecHeapOwn m.Block capMsg ptrMsg p.message ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 92
      [.int .w64 ptrMsg, .int .w64 ptrBk, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 slicePtr, .int .w64 capMsg, .int .w64 capBk, .int .w64 ptrKct, .int .w64 capIk,
       .int .w64 (vb.zeroExtend 64), .int .w64 capKct, .int .w64 (ab 0 + 512#64)] := by
  v5_fast_rw [optVecHeapOwn_info m.Block capKct ptrKct p.kyberCiphertext]
  refine pure_sepConj_elim_left fun hkctInfo => ?_
  have hadd2 : (capKct + 2#64 != 0#64) = true := by
    apply add2_ne0_of_opt
    rcases hkctInfo with ⟨_, hc0⟩ | ⟨_, c, _, hc0, _, hc63⟩
    · exact Or.inl hc0
    · exact Or.inr ⟨c, hc0, hc63⟩
  prog_steps_block
  prog_branch_true by exact hadd2
  -- B97: unpack 4 OptU32WordAt into u64 pairs and load all 4 + 4 lens
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x188#64) p.registrationId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun regVal => pure_sepConj_elim_left fun ⟨hreg_m, _⟩ => ?_
  have hreg_v : ∀ v, p.registrationId = some v → regVal = v := fun v hv => by simpa [hv] using hreg_m
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x190#64) p.preKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun pkVal => pure_sepConj_elim_left fun ⟨hpk_m, _⟩ => ?_
  have hpk_v : ∀ v, p.preKeyId = some v → pkVal = v := fun v hv => by simpa [hv] using hpk_m
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x198#64) p.signedPreKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun sidVal => pure_sepConj_elim_left fun ⟨hsid_m, _⟩ => ?_
  have hsid_v : ∀ v, p.signedPreKeyId = some v → sidVal = v := fun v hv => by simpa [hv] using hsid_m
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x1a0#64) p.kyberPreKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun kpkVal => pure_sepConj_elim_left fun ⟨hkpk_m, _⟩ => ?_
  have hkpk_v : ∀ v, p.kyberPreKeyId = some v → kpkVal = v := fun v hv => by simpa [hv] using hkpk_m
  v5_fast_rw [ptsToU32_pair_eq_u64 (ab 0 + 0x188#64) (optU32Tag p.registrationId) regVal,
          ptsToU32_pair_eq_u64 (ab 0 + 0x190#64) (optU32Tag p.preKeyId) pkVal,
          ptsToU32_pair_eq_u64 (ab 0 + 0x198#64) (optU32Tag p.signedPreKeyId) sidVal,
          ptsToU32_pair_eq_u64 (ab 0 + 0x1a0#64) (optU32Tag p.kyberPreKeyId) kpkVal]
  have hlo32 : ∀ lo hi : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 hi <<< 32 ||| BitVec.zeroExtend 64 lo) = lo := by
    intro lo hi; bv_solve
  have hhi32 : ∀ lo hi : BitVec 32, BitVec.truncate 32 ((BitVec.zeroExtend 64 hi <<< 32 ||| BitVec.zeroExtend 64 lo) >>> 32) = hi := by
    intro lo hi; bv_solve
  prog_steps_block
  simp only [hlo32, hhi32]
  v5_fast_rw [optVecHeapOwn_info m.Block capBk ptrBk p.baseKey]
  refine pure_sepConj_elim_left fun hbkInfo => ?_
  cases hbk : p.baseKey with
  | none =>
    rcases hbkInfo with ⟨_, hcapNone⟩ | ⟨_, _, hne, _⟩
    · subst hcapNone
      prog_branch_true by decide
      have hnone : pksmParse bs = none := by
        rw [hbs_eq]; exact pksmParse_none_of_missing hlo hhi hdec (Or.inl hbk)
      let w88 := BitVec.zeroExtend 64 regVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.registrationId)
      let w90 := BitVec.zeroExtend 64 pkVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.preKeyId)
      let w98 := BitVec.zeroExtend 64 sidVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.signedPreKeyId)
      let wa0 := BitVec.zeroExtend 64 kpkVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.kyberPreKeyId)
      have hab0_recl : (ptsToUninit (ab 0) 296 ∗
          ptsTo (ab 0 + 0x128#64) .full (Val.encodeLE .w64 (.int .w64 0x8000000000000002#64)) ∗
          ptsToU64 (ab 0 + 0x130#64) .full ptrKct ∗ ptsToU64 (ab 0 + 0x138#64) .full lenKct ∗
          ptsToU64 (ab 0 + 0x140#64) .full vecNoneNicheWord ∗ ptsToU64 (ab 0 + 0x148#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x150#64) .full lenBk ∗
          ptsToU64 (ab 0 + 0x158#64) .full capIk ∗ ptsToU64 (ab 0 + 0x160#64) .full ptrIk ∗ ptsToU64 (ab 0 + 0x168#64) .full lenIk ∗
          ptsToU64 (ab 0 + 0x170#64) .full capMsg ∗ ptsToU64 (ab 0 + 0x178#64) .full ptrMsg ∗ ptsToU64 (ab 0 + 0x180#64) .full lenMsg ∗
          ptsToU64 (ab 0 + 0x188#64) .full w88 ∗ ptsToU64 (ab 0 + 0x190#64) .full w90 ∗
          ptsToU64 (ab 0 + 0x198#64) .full w98 ∗ ptsToU64 (ab 0 + 0x1a0#64) .full wa0 ∗
          ptsToUninit (ab 0 + 0x1a8#64) 72) ⊢ |==> ptsToUninit (ab 0) 496 := by
        simp only [Val.encodeLE, Val.as64]
        exact Entails.trans (by v5_fast_perm)
          (bupd_join_u (bupd_intro (ptsToUninit (ab 0) 296))
            (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x128#64) 0x8000000000000002#64)
              (bupd_join_u (bupd_u64 (ab 0 + 0x130#64) ptrKct) (bupd_u64 (ab 0 + 0x138#64) lenKct) (ha := by fast_bv)) (ha := by fast_bv))
              (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x140#64) vecNoneNicheWord)
                (bupd_join_u (bupd_u64 (ab 0 + 0x148#64) ptrBk) (bupd_u64 (ab 0 + 0x150#64) lenBk) (ha := by fast_bv)) (ha := by fast_bv))
                (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x158#64) capIk)
                  (bupd_join_u (bupd_u64 (ab 0 + 0x160#64) ptrIk) (bupd_u64 (ab 0 + 0x168#64) lenIk) (ha := by fast_bv)) (ha := by fast_bv))
                  (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x170#64) capMsg)
                    (bupd_join_u (bupd_u64 (ab 0 + 0x178#64) ptrMsg) (bupd_u64 (ab 0 + 0x180#64) lenMsg) (ha := by fast_bv)) (ha := by fast_bv))
                    (bupd_join_u (bupd_u64 (ab 0 + 0x188#64) w88)
                      (bupd_join_u (bupd_u64 (ab 0 + 0x190#64) w90)
                        (bupd_join_u (bupd_u64 (ab 0 + 0x198#64) w98)
                          (bupd_join_u (bupd_u64 (ab 0 + 0x1a0#64) wa0)
                            (bupd_intro (ptsToUninit (ab 0 + 0x1a8#64) 72)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv))
                    (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv))
      have hvecs := bupd_pair (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext)
        (bupd_pair (optVecHeapOwn_to_cleanup m.Block capIk ptrIk p.identityKey)
          (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg p.message))
      exact Entails.trans (by dsimp only [PksmPostRo, OptVecHeapOwn, w88, w90, w98, wa0]; v5_fast_cancel)
        (pksm_blk105 L hc (by omega) (by omega) hnone hsretLen hab0_recl hvecs)
    · simp [hbk] at hne
  | some bkBs =>
    rcases hbkInfo with ⟨hne, _⟩ | ⟨bk', capBkNat, hsome, hcapEq, _, hcb63⟩
    · simp [hbk] at hne
    · rw [hbk] at hsome; injection hsome with hbeq; subst hbeq; subst hcapEq
      prog_branch_false by exact add1_eq0_of_lt63 hcb63
      have hlenBk := hbk_l bkBs hbk; subst hlenBk
      let w88 := BitVec.zeroExtend 64 regVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.registrationId)
      let w90 := BitVec.zeroExtend 64 pkVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.preKeyId)
      let w98 := BitVec.zeroExtend 64 sidVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.signedPreKeyId)
      let wa0 := BitVec.zeroExtend 64 kpkVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag p.kyberPreKeyId)
      have ht152 : (ptsToU64 (ab 0 + 0x158#64) .full capIk ∗ ptsToU64 (ab 0 + 0x160#64) .full ptrIk ∗ ptsToU64 (ab 0 + 0x168#64) .full lenIk ∗
          ptsToU64 (ab 0 + 0x170#64) .full capMsg ∗ ptsToU64 (ab 0 + 0x178#64) .full ptrMsg ∗ ptsToU64 (ab 0 + 0x180#64) .full lenMsg ∗
          ptsToU64 (ab 0 + 0x188#64) .full w88 ∗ ptsToU64 (ab 0 + 0x190#64) .full w90 ∗
          ptsToU64 (ab 0 + 0x198#64) .full w98 ∗ ptsToU64 (ab 0 + 0x1a0#64) .full wa0 ∗
          ptsToUninit (ab 0 + 0x1a8#64) 72) ⊢ |==> ptsToUninit (ab 0 + 0x158#64) 152 :=
        Entails.trans (by v5_fast_perm)
          (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x158#64) capIk) (bupd_join_u (bupd_u64 (ab 0 + 0x160#64) ptrIk) (bupd_u64 (ab 0 + 0x168#64) lenIk) (ha := by fast_bv)) (ha := by fast_bv))
            (bupd_join_u (bupd_join_u (bupd_u64 (ab 0 + 0x170#64) capMsg) (bupd_join_u (bupd_u64 (ab 0 + 0x178#64) ptrMsg) (bupd_u64 (ab 0 + 0x180#64) lenMsg) (ha := by fast_bv)) (ha := by fast_bv))
              (bupd_join_u (bupd_u64 (ab 0 + 0x188#64) w88)
                (bupd_join_u (bupd_u64 (ab 0 + 0x190#64) w90)
                  (bupd_join_u (bupd_u64 (ab 0 + 0x198#64) w98)
                    (bupd_join_u (bupd_u64 (ab 0 + 0x1a0#64) wa0)
                      (bupd_intro (ptsToUninit (ab 0 + 0x1a8#64) 72)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv))
              (ha := by fast_bv)) (ha := by fast_bv))
      refine pksmWpBlk_bupd_pre (Entails.trans (by dsimp only [w88, w90, w98, wa0]; v5_fast_perm) (bupd_pair ht152 (bupd_intro _))) ?_
      exact Entails.trans (by dsimp only [PksmPostRo]; v5_fast_perm)
        (pksm_blk98 L vb body bkBs p sretBs regVal pkVal sidVal kpkVal capBkNat
          capKct ptrKct lenKct ptrBk capIk ptrIk lenIk capMsg ptrMsg lenMsg
          hc hbs_eq hbs_max hbnd hbs_le hpa hsa hlo hhi hdec hbk hsretLen
          hreg_v hpk_v hsid_v hkpk_v hkct_l hik_l hmsg_l)

private theorem pksm_blk83_ok (vb : BitVec 8) (body : List (BitVec 8))
    (p : ProtoPreKeySignalMessage) (sretBs : List (BitVec 8)) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbnd : PksmFieldsBounded bs.length p) (hbs_le : bs.length ≤ bsLen)
    (hpa : physOut + smPhys + pksmPostPhys bs.length ≤ pa) (hsa : slotsOut + smSlots + pksmPostSlots ≤ sa)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p) (hsretLen : sretBs.length = 248) :
    (ptsToUninit (ab 0) 296 ∗ PksmProtoFieldsOwn m.Block (ab 0) p ∗
     ptsToUninit (ab 0 + 0x1a8#64) 72 ∗ ptsToUninit (ab 1) 8 ∗ PksmPostRo pl ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 83
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 0#64, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  dsimp only [PksmProtoFieldsOwn]
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x128#64) p.kyberCiphertext]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capKct => sepExists_elim fun ptrKct => sepExists_elim fun lenKct => pure_sepConj_elim_left fun ⟨_, hkct_l⟩ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x140#64) p.baseKey]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capBk => sepExists_elim fun ptrBk => sepExists_elim fun lenBk => pure_sepConj_elim_left fun ⟨_, hbk_l⟩ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x158#64) p.identityKey]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capIk => sepExists_elim fun ptrIk => sepExists_elim fun lenIk => pure_sepConj_elim_left fun ⟨_, hik_l⟩ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x170#64) p.message]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capMsg => sepExists_elim fun ptrMsg => sepExists_elim fun lenMsg => pure_sepConj_elim_left fun ⟨_, hmsg_l⟩ => ?_
  rw [hc.ab1_eq]; prog_steps_block; rw [← hc.ab1_eq]
  simp only [Val.encodeLE, Val.as64]
  exact Entails.trans (by dsimp only [PksmPostRo, ptsToU64]; v5_fast_perm)
    (pksm_blk92 L vb body p sretBs capKct ptrKct lenKct capBk ptrBk lenBk capIk ptrIk lenIk capMsg ptrMsg lenMsg
      hc hbs_eq hbs_max hbnd hbs_le hpa hsa hlo hhi hdec hsretLen hkct_l hbk_l hik_l hmsg_l)

private theorem pksm_blk83_err (vb : BitVec 8) (p : ProtoPreKeySignalMessage)
    (errBox : BitVec 64) (sretBs : List (BitVec 8)) {pa sa : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hnone : pksmParse bs = none) (hsretLen : sretBs.length = 248) :
    (ptsToUninit (ab 0) 296 ∗ PksmProtoFieldsOwn m.Block (ab 0) p ∗
     ptsToUninit (ab 0 + 0x1a8#64) 72 ∗ ptsToUninit (ab 1) 8 ∗ PksmPostRo pl ∗
     ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
      (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 83
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 errBox, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  have herrNz : ProstDecodeErrorBoxOwn m.Block 4 errBox ⊢
      ⌜errBox ≠ 0#64⌝ ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox := by
    dsimp only [ProstDecodeErrorBoxOwn]
    refine sepExists_elim fun kb => sepExists_elim fun cap => sepExists_elim fun es => pure_sepConj_elim_left fun h => ?_
    v5_fast_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb cap es]
    refine pure_sepConj_elim_left fun hnz => ?_
    exact pure_sepConj_intro_left hnz
      (Entails.trans (pure_sepConj_intro_left h Entails.rfl)
        (Entails.trans (sepExists_intro (fun es' => ⌜ProstKindNonOwning kb ∧ cap ≤ 4⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb cap es') es)
          (Entails.trans (sepExists_intro (fun cap' => ∃ₛ es', ⌜ProstKindNonOwning kb ∧ cap' ≤ 4⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb cap' es') cap)
            (sepExists_intro (fun kb' => ∃ₛ cap', ∃ₛ es', ⌜ProstKindNonOwning kb' ∧ cap' ≤ 4⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' cap' es') kb))))
  v5_fast_rw [herrNz]
  refine pure_sepConj_elim_left fun herr_ne0 => ?_
  dsimp only [PksmProtoFieldsOwn]
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x128#64) p.kyberCiphertext]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capKct => sepExists_elim fun ptrKct => sepExists_elim fun lenKct => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x140#64) p.baseKey]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capBk => sepExists_elim fun ptrBk => sepExists_elim fun lenBk => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x158#64) p.identityKey]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capIk => sepExists_elim fun ptrIk => sepExists_elim fun lenIk => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optVecU8_to_words m.Block (ab 0 + 0x170#64) p.message]
  simp only [sepExists_sepConj_left, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun capMsg => sepExists_elim fun ptrMsg => sepExists_elim fun lenMsg => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x188#64) p.registrationId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun regVal => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x190#64) p.preKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun pkVal => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x198#64) p.signedPreKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun sidVal => pure_sepConj_elim_left fun _ => ?_
  v5_fast_rw [optU32_to_u32_pair (ab 0 + 0x1a0#64) p.kyberPreKeyId]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun kpkVal => pure_sepConj_elim_left fun _ => ?_
  prog_enter; prog_steps 17
  refine bupd_store_wrap ?_
  have hab0_recl : (ptsToUninit (ab 0) 296 ∗
      ptsToU64 (ab 0 + 0x128#64) .full capKct ∗ ptsToU64 (ab 0 + 0x130#64) .full ptrKct ∗ ptsToU64 (ab 0 + 0x138#64) .full lenKct ∗
      ptsToU64 (ab 0 + 0x140#64) .full capBk ∗ ptsToU64 (ab 0 + 0x148#64) .full ptrBk ∗ ptsToU64 (ab 0 + 0x150#64) .full lenBk ∗
      ptsToU64 (ab 0 + 0x158#64) .full capIk ∗ ptsToU64 (ab 0 + 0x160#64) .full ptrIk ∗ ptsToU64 (ab 0 + 0x168#64) .full lenIk ∗
      ptsToU64 (ab 0 + 0x170#64) .full capMsg ∗ ptsToU64 (ab 0 + 0x178#64) .full ptrMsg ∗ ptsToU64 (ab 0 + 0x180#64) .full lenMsg ∗
      ptsToU32 (ab 0 + 0x188#64) .full (optU32Tag p.registrationId) ∗ ptsToU32 (ab 0 + 0x18c#64) .full regVal ∗
      ptsToU32 (ab 0 + 0x190#64) .full (optU32Tag p.preKeyId) ∗ ptsToU32 (ab 0 + 0x194#64) .full pkVal ∗
      ptsToU32 (ab 0 + 0x198#64) .full (optU32Tag p.signedPreKeyId) ∗ ptsToU32 (ab 0 + 0x19c#64) .full sidVal ∗
      ptsToU32 (ab 0 + 0x1a0#64) .full (optU32Tag p.kyberPreKeyId) ∗ ptsToU32 (ab 0 + 0x1a4#64) .full kpkVal ∗
      ptsToUninit (ab 0 + 0x1a8#64) 72) ⊢ |==> ptsToUninit (ab 0) 496 :=
    Entails.trans (by v5_fast_perm)
      (bupd_join_u (bupd_intro (ptsToUninit (ab 0) 296))
        (ab0_reclaim_b83_tail (ab 0) capKct ptrKct lenKct capBk ptrBk lenBk capIk ptrIk lenIk capMsg ptrMsg lenMsg
          (optU32Tag p.registrationId) regVal (optU32Tag p.preKeyId) pkVal (optU32Tag p.signedPreKeyId) sidVal (optU32Tag p.kyberPreKeyId) kpkVal)
        (ha := by fast_bv))
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (bupd_pair (bupd_pair hab0_recl
      (bupd_pair (optVecHeapOwn_to_cleanup m.Block capKct ptrKct p.kyberCiphertext)
        (bupd_pair (optVecHeapOwn_to_cleanup m.Block capBk ptrBk p.baseKey)
          (bupd_pair (optVecHeapOwn_to_cleanup m.Block capIk ptrIk p.identityKey)
            (optVecHeapOwn_to_cleanup m.Block capMsg ptrMsg p.message))))) (bupd_intro _)) (bupd_mono ?_))
  rw [hc.ab1_eq]; prog_steps_block; rw [← hc.ab1_eq]
  prog_branch_false by rw [beq_eq_false_iff_ne]; exact herr_ne0
  simp only [Val.encodeLE, Val.as64]
  exact Entails.trans (by dsimp only [PksmPostRo, ptsToU64]; v5_fast_perm)
    (pksm_blk84 L (ptrIk := ptrIk) hc hpa hsa hnone hsretLen)

end PostDecodeOk

/-! ## 5. Protobuf Decode Loop (`B8..B82`) -/

section DecodeLoop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private abbrev PksmLoopSlice (slicePtr : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (body : List (BitVec 8)) : SepProp :=
  ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body

private theorem body_slice_bd {slicePtr : BitVec 64} {vb : BitVec 8} {bs body : List (BitVec 8)}
    (hbs_eq : bs = vb :: body) (hbd : slicePtr.toNat + bs.length ≤ 2 ^ 64) :
    (slicePtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
  rw [hbs_eq, List.length_cons] at hbd
  by_cases h0 : body.length = 0
  · rw [h0]; fast_bv
  · fast_bv

private theorem pksmL2_blk83 :
    ∃ params rest term,
      pksmL2.blocks[83]? =
        some { params := params,
               ops := .pure (.const .w64 0xffffffffffffff28#64) [] :: .pure (.bin .add .w64) [1, 0] :: .load .w64 0 :: rest,
               term := term } :=
  ⟨_, _, _, rfl⟩

private theorem pksmWpBlk_bupd_83 {ext : Arm64EnvCtx} {post : List Val → SepProp}
    {P Q : SepProp} {args : List Val}
    (hBupd : P ⊢ |==> Q)
    (hCont : Q ⊢ pksmWpBlk (onExit := onExit) ext ab post 83 args) :
    P ⊢ pksmWpBlk (onExit := onExit) ext ab post 83 args := by
  rcases pksmL2_blk83 with ⟨params, rest, term, h83⟩
  have hEmit := (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak_erased
    (ProofLib.V4.LeakEvent.blockEntry 83)
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
    (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } pksmL2 ab post post (fun o _ => onExit o) 83 args)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [h83, hEmit]; dsimp only
  have he1 : ∀ X : SepProp, X ⊢ emp ∗ X := fun _ => by v5_fast_perm
  have he2 : ∀ X : SepProp, emp ∗ X ⊢ X := fun _ => by v5_fast_perm
  change P ⊢ emp ∗ _
  refine Entails.trans ?_ (he1 _)
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
  refine bupd_load_wrap (rest := rest) (Entails.trans hBupd (bupd_mono (Entails.trans hCont ?_)))
  refine Entails.trans (ProofLib.V4.wpBlockTerm_elim
    (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } pksmL2 ab post post (fun o _ => onExit o) 83 args) ?_
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [h83, hEmit]; dsimp only
  change emp ∗ _ ⊢ _
  refine Entails.trans (he2 _) ?_
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
  exact Entails.rfl

private theorem pksm_cur_reclaim_b83 (ab0 : BitVec 64) :
    (ptsToUninit ab0 280 ∗ ptsToUninit (ab0 + 0x118#64) 16 ∗
     ptsToUninit (ab0 + 0x1a8#64) 8 ∗ ptsToUninit (ab0 + 0x1b0#64) 64) ⊢
      |==> (ptsToUninit ab0 296 ∗ ptsToUninit (ab0 + 0x1a8#64) 72) :=
  Entails.trans (by v5_fast_perm)
    (bupd_pair (bupd_join_u (bupd_intro (ptsToUninit ab0 280)) (bupd_intro (ptsToUninit (ab0 + 0x118#64) 16)))
      (bupd_join_u (bupd_intro (ptsToUninit (ab0 + 0x1a8#64) 8)) (bupd_intro (ptsToUninit (ab0 + 0x1b0#64) 64)) (ha := by fast_bv)))

private theorem pksm_cur_u64_reclaim (ab0 : BitVec 64) :
    (ptsToUninit ab0 280 ∗ ptsToUninit (ab0 + 0x118#64) 16 ∗ ptsToU64 (ab0 + 0x1a8#64) .full (ab0 + 0x118#64)) ⊢
      |==> (ptsToUninit ab0 296 ∗ ptsToUninit (ab0 + 0x1a8#64) 8) :=
  Entails.trans (by v5_fast_perm)
    (bupd_pair (bupd_join_u (bupd_intro (ptsToUninit ab0 280)) (bupd_intro (ptsToUninit (ab0 + 0x118#64) 16)))
      (bupd_u64 (ab0 + 0x1a8#64) (ab0 + 0x118#64)))

private theorem pksm_blk66
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {vb : BitVec 8} {body : List (BitVec 8)} {p : ProtoPreKeySignalMessage} {s : L.ops.State}
    {curPtr : BitVec 64} {sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hbs_max : bs.length ≤ MAX_MALLOC_REQ) (hbs_le : bs.length ≤ bsLen)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto body = some p) (hbnd : PksmFieldsBounded bs.length p)
    (hInv : L.ops.Inv s 0)
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (hsretLen : sretBs.length = 248) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗ ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr [] ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 66
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  prog_steps_block
  v5_fast_rw [L.exit_ok hInv]
  refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hpa, hsa⟩ => ?_
  v5_fast_rw [pksmProtoFieldsL_to_own L (ab 0) s p]
  have hre : PksmLoopSlice slicePtr dqSlice vb body = ptsTo slicePtr dqSlice bs := by
    rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
  v5_fast_rw [hre]
  refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_ok L vb body p sretBs hc hbs_eq hbs_max hbnd hbs_le
    (Nat.le_trans hokP hpa) (Nat.le_trans hokS hsa) hlo hhi hdec hsretLen)
  v5_fast_rw [cursor_to_uninit (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr []]
  v5_fast_rw [pksm_cur_reclaim_b83 (ab 0)]
  refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_blk82
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {errBox msgPtr msgLen fieldPtr fieldLen : BitVec 64} {vb : BitVec 8}
    {pa sa : Nat} {p : ProtoPreKeySignalMessage} {sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost 128) (hsaOut : slotsOut ≤ sa - mallocSlotsCost 128)
    (hsretLen : sretBs.length = 248) (hnone : pksmParse bs = none) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 296 ∗ PksmProtoFieldsOwn m.Block (ab 0) p ∗
      ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ ptsToU64 (ab 0 + 0x1b0#64) .full errBox ∗
      ptsToUninit (ab 0 + 0x1b8#64) 56 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ProstDecodeErr0Own m.Block errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 82
        [.int .w64 (ab 0 + 0x1b0#64), .int .w64 msgPtr, .int .w64 msgLen,
         .int .w64 fieldPtr, .int .w64 fieldLen,
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  v5_fast_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
  refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
  prog_enter
  let entry : ProstStackEntry := { msgPtr := msgPtr, msgLen := msgLen, fieldPtr := fieldPtr, fieldLen := fieldLen }
  have hbud : DefsSpecsWire.ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa := by
    simp only [DefsSpecsWire.ProstPushBudgetOk, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
      DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.ProstGrowBudgetOk, MAX_MALLOC_REQ]
    exact ⟨by decide, hpa128, hsa128⟩
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0 + 0x1b0#64, msgPtr, msgLen, fieldPtr, fieldLen]) rfl
    (pkExt_errPush L dqSlice smPhys smSlots (ab 0 + 0x1b0#64, errBox, kb, 0, [], entry, pa, sa)) rfl rfl
  · dsimp only [abiGprPre, pkErrPushS, prostDecodeErrorPushCallSpec, entry]
    apply pure_frame_pre ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
    v5_fast_perm
  · dsimp only [abiGprPost, pkErrPushS, prostDecodeErrorPushCallSpec]
    prog_steps_block
    have hcap4 : DefsSpecsWire.prostPushCapAfter 0 ([] : List ProstStackEntry).length = 4 := by
      simp [DefsSpecsWire.prostPushCapAfter, DefsSpecsWire.prostRawVecGrowOneCap]
    have hph : DefsSpecsWire.prostPushPhysAfter 0 ([] : List ProstStackEntry).length pa = pa - mallocPhysCost 128 := by
      simp [DefsSpecsWire.prostPushPhysAfter, DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.prostGrowPhysAfter]
    have hsl : DefsSpecsWire.prostPushSlotsAfter 0 ([] : List ProstStackEntry).length sa = sa - mallocSlotsCost 128 := by
      simp [DefsSpecsWire.prostPushSlotsAfter, DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.prostGrowSlotsAfter]
    rw [hcap4, hph, hsl]
    v5_fast_rw [prostDecodeErrorBox4_of_inner hkn (Nat.le_refl 4)]
    have h72 : (ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ ptsToU64 (ab 0 + 0x1b0#64) .full errBox ∗ ptsToUninit (ab 0 + 0x1b8#64) 56) ⊢
        |==> ptsToUninit (ab 0 + 0x1a8#64) 72 :=
      bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x1a8#64) 8))
        (bupd_join_u (bupd_u64 (ab 0 + 0x1b0#64) errBox) (bupd_intro (ptsToUninit (ab 0 + 0x1b8#64) 56)) (ha := by fast_bv))
        (ha := by fast_bv)
    refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_err L vb p errBox sretBs hc hpaOut hsaOut hnone hsretLen)
    v5_fast_rw [h72]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_blk70
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {tagW : BitVec 64} {k : Nat} {vb : BitVec 8} {pa sa : Nat}
    {p : ProtoPreKeySignalMessage} {sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hk : k < 11) (htag : tagW = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost 72) (hsaOut : slotsOut ≤ sa - mallocSlotsCost 72)
    (hsretLen : sretBs.length = 248) (hnone : pksmParse bs = none) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 296 ∗ PksmProtoFieldsOwn m.Block (ab 0) p ∗
      ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 70
        [.int .w64 tagW, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  have hkb_bd : (ab 0 + 0x1b0#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (tot := 496) hc.ab0 (by omega)
  have h64s : ptsToUninit (ab 0 + 0x1b0#64) 64 =
      (ptsToUninit (ab 0 + 0x1b0#64) 8 ∗ ptsToUninit (ab 0 + 0x1b8#64) 40 ∗ ptsToUninit (ab 0 + 0x1e0#64) 16) := by
    rw [uninit_split2 (a := ab 0 + 0x1b0#64) (a' := ab 0 + 0x1b8#64) (m := 8) (n := 56),
      uninit_split2 (a := ab 0 + 0x1b8#64) (a' := ab 0 + 0x1e0#64) (m := 40) (n := 16)]
  v5_fast_rw [h64s]
  prog_steps_block
  refine Entails.trans (by v5_fast_perm : _ ⊢ ptsToUninit (ab 0 + 0x1b8#64) 40 ∗ _)
    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 0x1b8#64) 40 _ fun pad40 hpad => ?_)
  change (ptsTo (ab 0 + 0x1b8#64) .full pad40 ∗ _) ⊢ _
  let kb := leBytes64 tagW ++ pad40
  have hkb_len : kb.length = 48 := by simp [kb, hpad]
  have hjoinKb : (ptsTo (ab 0 + 0x1b0#64) .full (Val.encodeLE .w64 (.int .w64 tagW)) ∗ ptsTo (ab 0 + 0x1b8#64) .full pad40) =
      ptsTo (ab 0 + 0x1b0#64) .full kb := by
    simp only [Val.encodeLE, Val.as64, kb]
    rw [ptsTo_append (by simp; have := hc.ab0; omega)]; simp [BitVec.add_assoc]
  v5_fast_rw [hjoinKb]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 0x1b0#64]) rfl
    (pkExt_errFrom L dqSlice smPhys smSlots (ab 0 + 0x1b0#64, kb, pa, sa)) rfl rfl
  · dsimp only [abiGprPre, pkErrFromS, prostDecodeErrorFromCallSpec]
    apply pure_frame_pre ⟨rfl, hkb_bd, hkb_len, hpa72, hsa72⟩
    v5_fast_perm
  · intro errBox; dsimp only [abiGprPost, pkErrFromS, prostDecodeErrorFromCallSpec]
    prog_steps_block
    v5_fast_rw [prostDecodeErrorBox4_of_inner (prostKindNonOwning_of_word pad40 hpad hk htag) (Nat.zero_le 4)]
    have h72 : (ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ ptsTo (ab 0 + 0x1b0#64) .full kb ∗ ptsToUninit (ab 0 + 0x1e0#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 0x1a8#64) 72 :=
      bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 0x1a8#64) 8))
        (bupd_join_u (bupd_u hkb_len) (bupd_intro (ptsToUninit (ab 0 + 0x1e0#64) 16)) (ha := by fast_bv))
        (ha := by fast_bv)
    refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_err L vb p errBox sretBs hc hpaOut hsaOut hnone hsretLen)
    v5_fast_rw [h72]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_blk71_err
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {errBox curPtr curLenW : BitVec 64} {vb : BitVec 8} {pa sa : Nat}
    {p : ProtoPreKeySignalMessage} {pad8 sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hpad8 : pad8.length = 8) (hsretLen : sretBs.length = 248) (hnone : pksmParse bs = none) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗ ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗
      ptsToU64 (ab 0 + 0x118#64) .full curPtr ∗ ptsToU64 (ab 0 + 0x120#64) .full curLenW ∗
      PksmProtoFieldsOwn m.Block (ab 0) p ∗
      ptsToU64 (ab 0 + 0x1b0#64) .full 1#64 ∗ ptsToU64 (ab 0 + 0x1b8#64) .full errBox ∗
      ptsTo (ab 0 + 0x1c0#64) .full pad8 ∗ ptsToUninit (ab 0 + 0x1c8#64) 40 ∗
      ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
      ProstDecodeErr0Own m.Block errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 71
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  prog_steps_block
  v5_fast_rw [prostDecodeErrorBox4_of_err0 m.Block errBox]
  have h296 : (ptsToUninit (ab 0) 280 ∗ ptsToU64 (ab 0 + 0x118#64) .full curPtr ∗ ptsToU64 (ab 0 + 0x120#64) .full curLenW) ⊢
      |==> ptsToUninit (ab 0) 296 :=
    bupd_join_u (bupd_intro (ptsToUninit (ab 0) 280))
      (bupd_join_u (bupd_u64 (ab 0 + 0x118#64) curPtr) (bupd_u64 (ab 0 + 0x120#64) curLenW) (ha := by fast_bv))
  have h72 : (ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗
      ptsToU64 (ab 0 + 0x1b0#64) .full 1#64 ∗ ptsToU64 (ab 0 + 0x1b8#64) .full errBox ∗
      ptsTo (ab 0 + 0x1c0#64) .full pad8 ∗ ptsToUninit (ab 0 + 0x1c8#64) 40) ⊢
      |==> ptsToUninit (ab 0 + 0x1a8#64) 72 :=
    bupd_join_u (bupd_u64 (ab 0 + 0x1a8#64) (ab 0 + 0x118#64))
      (bupd_join_u (bupd_u64 (ab 0 + 0x1b0#64) 1#64)
        (bupd_join_u (bupd_u64 (ab 0 + 0x1b8#64) errBox)
          (bupd_join_u (bupd_u hpad8) (bupd_intro (ptsToUninit (ab 0 + 0x1c8#64) 40)) (ha := by fast_bv))
          (ha := by fast_bv)) (ha := by fast_bv)) (ha := by fast_bv)
  refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_err L vb p errBox sretBs hc hpa hsa hnone hsretLen)
  v5_fast_rw [h296, h72]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_blk65_err
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {errBox curPtr' : BitVec 64} {curLen' : Nat} {vb : BitVec 8} {pa sa : Nat}
    {p : ProtoPreKeySignalMessage} {sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hsretLen : sretBs.length = 248) (hnone : pksmParse bs = none) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗ ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗
      SliceRefOwn (ab 0 + 0x118#64) curPtr' curLen' ∗ PksmProtoFieldsOwn m.Block (ab 0) p ∗
      ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ProstDecodeErr0Own m.Block errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 65
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 errBox, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  prog_steps_block
  v5_fast_rw [prostDecodeErrorBox4_of_err0 m.Block errBox]
  refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_err L vb p errBox sretBs hc hpa hsa hnone hsretLen)
  v5_fast_rw [sliceRef_to_uninit (ab 0 + 0x118#64) curPtr' curLen',
    bupd_u64 (ab 0 + 0x1a8#64) (ab 0 + 0x118#64), pksm_cur_reclaim_b83 (ab 0)]
  refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_blk9_step
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {vb : BitVec 8} {body : List (BitVec 8)} {p : ProtoPreKeySignalMessage} {s : L.ops.State}
    {cur sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hbs_max : bs.length ≤ MAX_MALLOC_REQ) (hbs_le : bs.length ≤ bsLen)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hcur_le : cur.length ≤ body.length)
    (hdec : decodeProtoLoop cur.length p cur = decodeProto body)
    (hbnd : PksmFieldsBounded bs.length p) (hInv : L.ops.Inv s cur.length)
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (hsretLen : sretBs.length = 248)
    (hCont10 : cur ≠ [] →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - cur.length)) cur ∗
        PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 (BitVec.ofNat 64 cur.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (ab 0 + 0x120#64),
           .int .w64 (ab 0 + 0x118#64), .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8]) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - cur.length)) cur ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
         .int .w64 (ab 0 + 512#64), .v128 q8] := by
  let curPtr := (slicePtr + 1#64) + BitVec.ofNat 64 (body.length - cur.length)
  v5_fast_rw [cursor_unpack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr cur]
  refine pure_sepConj_elim_left fun ⟨hb1, hb2, hb3⟩ => ?_
  prog_steps_block
  have hcurLt : cur.length < 2 ^ 64 := by
    have : body.length < 2 ^ 32 := by have := hc.bs_lt; rw [hbs_eq] at this; simp at this; omega
    omega
  cases cur with
  | nil =>
    prog_branch_true by rfl
    have hdec' : decodeProto body = some p := hdec.symm
    v5_fast_rw [cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr [] hb1 hb2 hb3]
    refine Entails.trans ?_ (pksm_blk66 L (curPtr := curPtr) hc hbs_eq hbs_max hbs_le hlo hhi hdec' hbnd hInv hokP hokS hsretLen)
    v5_fast_perm
  | cons b t =>
    prog_branch_false by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurLt] at ht; simp at ht
    v5_fast_rw [cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr (b :: t) hb1 hb2 hb3]
    refine Entails.trans ?_ (hCont10 (by simp)); v5_fast_perm

private theorem pksm_arm_skip
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {wt : WireType} {tag curLen : Nat} {vb : BitVec 8} {body : List (BitVec 8)}
    {p : ProtoPreKeySignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (htag29 : tag < 2 ^ 29) (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ body.length) (hrest_drop : rest = body.drop (body.length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 248)
    (hstep : match skipField (2 * rest.length + 2) recursionLimit tag wt rest with
      | none => decodeProto body = none
      | some nextBs => decodeProtoLoop nextBs.length p nextBs = decodeProto body)
    (hCont9 : ∀ nextBs q8', skipField (2 * rest.length + 2) recursionLimit tag wt rest = some nextBs →
      q8'.truncate 64 = q8.truncate 64 → nextBs.length ≤ body.length →
      nextBs = body.drop (body.length - nextBs.length) → L.ops.Inv s nextBs.length →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
        PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
           .int .w64 (ab 0 + 512#64), .v128 q8']) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 62
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 (BitVec.ofNat 64 tag),
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
         .int .w64 (ab 0 + 512#64), .v128 q8] := by
  have hb32 : body.length < 2 ^ 32 := by have := hc.bs_lt; rw [hbs_eq] at this; simp at this; omega
  have hbBd : (slicePtr + 1#64).toNat + body.length ≤ 2 ^ 64 := body_slice_bd hbs_eq hc.slice_bd
  prog_steps_block
  dsimp only [PksmLoopSlice]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [BitVec.ofNat 64 wt.toNat, BitVec.ofNat 64 tag, ab 0 + 0x1a8#64, 0x64#64]) rfl
    (pkExt_skip L dqSlice smPhys smSlots (wt, tag, ab 0 + 0x1a8#64, ab 0 + 0x118#64, slicePtr + 1#64, body, rest, curLen, s)) rfl rfl
  · dsimp only [abiGprPre, pkSkipS, deserSubSkipFieldSpec]
    apply pure_frame_pre ⟨by fast_bv, by fast_bv, rfl, rfl, htag29, hrest_lt, hrest_le, hrest_drop, hb32, hbBd, hInv⟩
    v5_fast_perm
  · intro errBox; dsimp only [abiGprPost, pkSkipS, deserSubSkipFieldSpec]
    cases hsk : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
    | none =>
      rw [hsk] at hstep
      refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨herrNz, hpa, hsa⟩ => ?_
      prog_steps_block
      prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
      have hnone : pksmParse bs = none := by rw [hbs_eq]; exact pksmParse_none_of_decode_none hlo hhi hstep
      have hre : (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body) = ptsTo slicePtr dqSlice bs := by
        rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
      v5_fast_rw [pksmProtoFieldsL_to_own L (ab 0) s p, prostDecodeErrorBox4_of_err0 m.Block errBox, hre]
      prog_steps_block; prog_steps_block
      refine pksmWpBlk_bupd_83 ?_ (pksm_blk83_err L vb p errBox sretBs hc (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa) hnone hsretLen)
      v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]
      have h72 : (ptsToUninit (ab 0 + 0x1a8#64) 8 ∗ ptsToUninit (ab 0 + 0x1b0#64) 64) ⊢ |==> ptsToUninit (ab 0 + 0x1a8#64) 72 :=
        bupd_join_u (bupd_intro _) (bupd_intro _) (ha := by fast_bv)
      v5_fast_rw [h72]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm
    | some nextBs =>
      rw [hsk] at hstep
      refine sepPure2_pull fun ⟨hr0, hn_le, hn_drop⟩ => ?_
      prog_steps_block
      prog_branch_true by rw [hr0]; rfl
      have hn_lt : nextBs.length ≤ rest.length := (skipField_some_suffix _ _ _ _ _ _ hsk).1
      have hInv' : L.ops.Inv s nextBs.length := L.inv_shrink hInv (by omega)
      refine Entails.trans ?_ (hCont9 nextBs _ hsk (by assumption) hn_le hn_drop hInv')
      dsimp only [PksmLoopSlice]; v5_fast_perm

private abbrev pksmU32Blk : Fin 4 → BlockId
  | ⟨0, _⟩ => 52 | ⟨1, _⟩ => 48 | ⟨2, _⟩ => 32 | ⟨3, _⟩ => 60

private abbrev pksmU32CallBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 54 | ⟨1, _⟩ => 50 | ⟨2, _⟩ => 34 | ⟨3, _⟩ => 8

private abbrev pksmU32Slot (ab0 : BitVec 64) : Fin 4 → BitVec 64
  | ⟨0, _⟩ => ab0 + 0x188#64 | ⟨1, _⟩ => ab0 + 0x190#64 | ⟨2, _⟩ => ab0 + 0x198#64 | ⟨3, _⟩ => ab0 + 0x1a0#64

private abbrev pksmU32Val (ab0 : BitVec 64) : Fin 4 → BitVec 64
  | ⟨0, _⟩ => ab0 + 0x18c#64 | ⟨1, _⟩ => ab0 + 0x194#64 | ⟨2, _⟩ => ab0 + 0x19c#64 | ⟨3, _⟩ => ab0 + 0x1a4#64

private abbrev pksmU32Get (p : ProtoPreKeySignalMessage) : Fin 4 → Option (BitVec 32)
  | ⟨0, _⟩ => p.registrationId | ⟨1, _⟩ => p.preKeyId | ⟨2, _⟩ => p.signedPreKeyId | ⟨3, _⟩ => p.kyberPreKeyId

private abbrev pksmU32Set (p : ProtoPreKeySignalMessage) (v : Option (BitVec 32)) : Fin 4 → ProtoPreKeySignalMessage
  | ⟨0, _⟩ => { p with registrationId := v } | ⟨1, _⟩ => { p with preKeyId := v }
  | ⟨2, _⟩ => { p with signedPreKeyId := v } | ⟨3, _⟩ => { p with kyberPreKeyId := v }

private abbrev pksmU32Rest
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) : Fin 4 → SepProp
  | ⟨0, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗ L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗
      OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨1, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗ L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗
      OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨2, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗ L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗
      OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗ OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨3, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗ L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗
      OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗ OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗
      OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId

private theorem pksmProtoFieldsL_u32_split
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) (idx : Fin 4) :
    PksmProtoFieldsL L ab0 s p ⊢ OptU32WordAt (pksmU32Slot ab0 idx) .full (pksmU32Get p idx) ∗ pksmU32Rest L ab0 s p idx := by
  fin_cases idx <;> dsimp only [PksmProtoFieldsL, pksmU32Slot, pksmU32Get, pksmU32Rest] <;> v5_fast_perm

private theorem pksmProtoFieldsL_u32_unsplit
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) (v : Option (BitVec 32)) (idx : Fin 4) :
    (OptU32WordAt (pksmU32Slot ab0 idx) .full v ∗ pksmU32Rest L ab0 s p idx) ⊢ PksmProtoFieldsL L ab0 s (pksmU32Set p v idx) := by
  fin_cases idx <;> dsimp only [PksmProtoFieldsL, pksmU32Slot, pksmU32Set, pksmU32Rest] <;> v5_fast_perm

private theorem pksm_arm_u32
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (idx : Fin 4) {wt : WireType} {curLen : Nat} {vb : BitVec 8} {body : List (BitVec 8)}
    {p : ProtoPreKeySignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hq8 : q8.truncate 64 = 1#64) (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ body.length) (hrest_drop : rest = body.drop (body.length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 248)
    (hstep : match mergeUint32 wt rest with
      | none => decodeProto body = none
      | some (v, nextBs) => decodeProtoLoop nextBs.length (pksmU32Set p (some v) idx) nextBs = decodeProto body)
    (hCont9 : ∀ v nextBs q8', mergeUint32 wt rest = some (v, nextBs) →
      q8'.truncate 64 = 1#64 → nextBs.length ≤ body.length →
      nextBs = body.drop (body.length - nextBs.length) → L.ops.Inv s nextBs.length →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
        PksmProtoFieldsL L (ab 0) s (pksmU32Set p (some v) idx) ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗
        ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
           .int .w64 (ab 0 + 512#64), .v128 q8']) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) (pksmU32Blk idx)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
  have hb32 : body.length < 2 ^ 32 := by have := hc.bs_lt; rw [hbs_eq] at this; simp at this; omega
  have hbBd : (slicePtr + 1#64).toNat + body.length ≤ 2 ^ 64 := body_slice_bd hbs_eq hc.slice_bd
  have hre : (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body) = ptsTo slicePtr dqSlice bs := by
    rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
  v5_fast_rw [pksmProtoFieldsL_u32_split L (ab 0) s p idx]
  v5_fast_rw [optU32_to_u32_pair (pksmU32Slot (ab 0) idx) (pksmU32Get p idx)]
  refine sepEx_pull fun curV => sepPure2_pull fun ⟨_, hbdSlot⟩ => ?_
  have hvalEq : pksmU32Slot (ab 0) idx + 4#64 = pksmU32Val (ab 0) idx := by
    fin_cases idx <;> dsimp only [pksmU32Slot, pksmU32Val] <;> fast_bv
  have hbdVal : (pksmU32Val (ab 0) idx).toNat + 4 ≤ 2 ^ 64 := by
    fin_cases idx <;> dsimp only [pksmU32Val] <;> exact add_off_bd (tot := 496) hc.ab0 (by omega)
  have hStepCall : ∀ v0 : BitVec 32,
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
        ptsToU32 (pksmU32Slot (ab 0) idx) .full 1#32 ∗ ptsToU32 (pksmU32Val (ab 0) idx) .full v0 ∗
        pksmU32Rest L (ab 0) s p idx ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) (pksmU32CallBlk idx)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
    intro v0
    have hPack := fun v => pack_optU32_some_at (slot := pksmU32Slot (ab 0) idx) (v := v) hbdSlot
    have hUnsplit := fun v => pksmProtoFieldsL_u32_unsplit L (ab 0) s p (some v) idx
    let pErr := pksmU32Set p (some v0) idx
    have hToOwn := pksmProtoFieldsL_to_own L (ab 0) s pErr
    have h64s : ptsToUninit (ab 0 + 0x1b0#64) 64 = (ptsToUninit (ab 0 + 0x1b0#64) 8 ∗ ptsToUninit (ab 0 + 0x1b8#64) 56) :=
      uninit_split2 (m := 8) (n := 56)
    fin_cases idx <;> (
      dsimp only [pksmU32CallBlk, pksmU32Slot, pksmU32Val] at hvalEq hbdVal hPack hUnsplit hToOwn ⊢
      prog_steps_block
      dsimp only [PksmLoopSlice]
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 wt.toNat, _, ab 0 + 0x1a8#64]) rfl
        (pkExt_int32 L dqSlice smPhys smSlots (wt, _, ab 0 + 0x1a8#64, ab 0 + 0x118#64, slicePtr + 1#64, v0, body, rest, curLen, s)) rfl rfl
      · dsimp only [abiGprPre, pkInt32S, deserSubInt32MergeSpec]
        apply pure_frame_pre ⟨by fast_bv, rfl, rfl, hbdVal, hrest_lt, hrest_le, hrest_drop, hb32, hbBd, hInv⟩
        v5_fast_perm
      · intro errBox; dsimp only [abiGprPost, pkInt32S, deserSubInt32MergeSpec]
        cases hm32 : mergeUint32 wt rest with
        | none =>
          rw [hm32] at hstep
          refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp128, hs128, hpOut, hsOut⟩ => ?_
          prog_steps_block
          v5_fast_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
          refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
          v5_fast_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
          refine pure_sepConj_elim_left fun herrNz => ?_
          first
          | prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
          | prog_branch_true by rw [bne_iff_ne]; exact herrNz
          v5_fast_rw [h64s]; prog_steps_block; prog_steps_block
          have hnone : pksmParse bs = none := by rw [hbs_eq]; exact pksmParse_none_of_decode_none hlo hhi hstep
          have hpv := hPack v0; rw [hvalEq] at hpv; v5_fast_rw [hpv]
          v5_fast_rw [hUnsplit v0, hToOwn]
          have hErr0 : ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ⊢ ProstDecodeErr0Own m.Block errBox :=
            Entails.trans (pure_sepConj_intro_left hkn Entails.rfl)
              (sepExists_intro (fun kb' => ⌜ProstKindNonOwning kb'⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' 0 []) kb)
          v5_fast_rw [hErr0, hre]
          refine pksmWpBlk_bupd_pre ?_ (pksm_blk82 L (errBox := errBox) (vb := vb) (p := pErr) hc
            hp128 hs128 (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hsretLen hnone)
          v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]
          refine Entails.trans ?_ (bupd_intro _); dsimp only [Val.encodeLE, Val.as64, ptsToU64]; v5_fast_perm
        | some vn =>
          obtain ⟨v, nextBs⟩ := vn; rw [hm32] at hstep
          refine sepPure2_pull fun ⟨hr0, hn_le, hn_drop⟩ => ?_
          prog_steps_block
          first
          | prog_branch_true by rw [hr0]; rfl
          | prog_branch_false by rw [hr0]; decide
          have hn_lt := (mergeUint32_some_suffix hm32).1
          have hInv' : L.ops.Inv s nextBs.length := L.inv_shrink hInv (by omega)
          have hpv := hPack v; rw [hvalEq] at hpv; v5_fast_rw [hpv, hUnsplit v]
          refine Entails.trans ?_ (hCont9 v nextBs _ hm32 (by rwa [← hq8]) hn_le hn_drop hInv')
          dsimp only [PksmLoopSlice]; v5_fast_perm)
  cases hcurF : pksmU32Get p idx with
  | some cv =>
    fin_cases idx <;> (
      dsimp only [pksmU32Blk, pksmU32Slot, pksmU32Val] at hvalEq hStepCall ⊢
      prog_steps_block
      prog_branch_true by simp [optU32Tag]
      rw [hvalEq]; exact Entails.trans (by dsimp only [optU32Tag]; v5_fast_perm) (hStepCall curV))
  | none =>
    have hjoin := ptsToU32_pair_eq_u64 (pksmU32Slot (ab 0) idx) (optU32Tag none) curV
    have hsp := ptsToU64_split_u32 (pksmU32Slot (ab 0) idx) 1#64
    fin_cases idx <;> (
      dsimp only [pksmU32Blk, pksmU32Slot, pksmU32Val] at hvalEq hjoin hsp hStepCall ⊢
      prog_steps_block
      prog_branch_false by simp [optU32Tag]
      v5_fast_rw [hjoin]
      prog_enter; prog_steps 2; rw [hq8]
      prog_steps_block
      rw [hvalEq] at hsp
      simp only [Val.encodeLE, Val.as64]
      change (ptsToU64 _ .full 1#64 ∗ _) ⊢ _
      v5_fast_rw [hsp]
      exact Entails.trans (by v5_fast_perm) (hStepCall 0#32))

private abbrev pksmVecBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 44 | ⟨1, _⟩ => 25 | ⟨2, _⟩ => 56 | ⟨3, _⟩ => 38

private abbrev pksmVecCallBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 46 | ⟨1, _⟩ => 27 | ⟨2, _⟩ => 58 | ⟨3, _⟩ => 40

private abbrev pksmVecErrBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 47 | ⟨1, _⟩ => 28 | ⟨2, _⟩ => 59 | ⟨3, _⟩ => 41

private abbrev pksmVecSlot (ab0 : BitVec 64) : Fin 4 → BitVec 64
  | ⟨0, _⟩ => ab0 + 0x128#64 | ⟨1, _⟩ => ab0 + 0x140#64 | ⟨2, _⟩ => ab0 + 0x158#64 | ⟨3, _⟩ => ab0 + 0x170#64

private abbrev pksmVecGet (p : ProtoPreKeySignalMessage) : Fin 4 → Option (List (BitVec 8))
  | ⟨0, _⟩ => p.kyberCiphertext | ⟨1, _⟩ => p.baseKey | ⟨2, _⟩ => p.identityKey | ⟨3, _⟩ => p.message

private abbrev pksmVecSet (p : ProtoPreKeySignalMessage) (v : Option (List (BitVec 8))) : Fin 4 → ProtoPreKeySignalMessage
  | ⟨0, _⟩ => { p with kyberCiphertext := v } | ⟨1, _⟩ => { p with baseKey := v }
  | ⟨2, _⟩ => { p with identityKey := v } | ⟨3, _⟩ => { p with message := v }

private abbrev pksmVecRest
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) : Fin 4 → SepProp
  | ⟨0, _⟩ => L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗ L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗
      L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗ OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗
      OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨1, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗
      L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗ OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗
      OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨2, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 3 s (ab0 + 0x170#64) p.message ∗ OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗
      OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId
  | ⟨3, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 0x128#64) p.kyberCiphertext ∗ L.ops.OptVecSlot 1 s (ab0 + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (ab0 + 0x158#64) p.identityKey ∗ OptU32WordAt (ab0 + 0x188#64) .full p.registrationId ∗
      OptU32WordAt (ab0 + 0x190#64) .full p.preKeyId ∗ OptU32WordAt (ab0 + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (ab0 + 0x1a0#64) .full p.kyberPreKeyId

private theorem pksmProtoFieldsL_vec_split
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) (idx : Fin 4) :
    PksmProtoFieldsL L ab0 s p ⊢
      L.ops.OptVecSlot idx s (pksmVecSlot ab0 idx) (pksmVecGet p idx) ∗ pksmVecRest L ab0 s p idx := by
  fin_cases idx <;> dsimp only [PksmProtoFieldsL, pksmVecSlot, pksmVecGet, pksmVecRest] <;> v5_fast_perm

private theorem pksmProtoFieldsL_vec_unsplit
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s s' : L.ops.State) (p : ProtoPreKeySignalMessage) (v : Option (List (BitVec 8))) (idx : Fin 4)
    (hEq : ∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) :
    (L.ops.OptVecSlot idx s' (pksmVecSlot ab0 idx) v ∗ pksmVecRest L ab0 s p idx) ⊢
      PksmProtoFieldsL L ab0 s' (pksmVecSet p v idx) := by
  fin_cases idx <;> dsimp only [PksmProtoFieldsL, pksmVecSlot, pksmVecSet, pksmVecRest]
  · rw [hEq 1 (by decide), hEq 2 (by decide), hEq 3 (by decide)]; v5_fast_perm
  · rw [hEq 0 (by decide), hEq 2 (by decide), hEq 3 (by decide)]; v5_fast_perm
  · rw [hEq 0 (by decide), hEq 1 (by decide), hEq 3 (by decide)]; v5_fast_perm
  · rw [hEq 0 (by decide), hEq 1 (by decide), hEq 2 (by decide)]; v5_fast_perm

private theorem pksmVecRest_err_to_own
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) (oldBs : List (BitVec 8)) (idx : Fin 4) :
    (RustVecU8Own m.Block (pksmVecSlot ab0 idx) .full oldBs ∗ pksmVecRest L ab0 s p idx) ⊢
      PksmProtoFieldsOwn m.Block ab0 (pksmVecSet p (some oldBs) idx) := by
  fin_cases idx <;> dsimp only [PksmProtoFieldsOwn, pksmVecSlot, pksmVecSet, pksmVecRest]
  · v5_fast_rw [optVec_to_some (block := m.Block) (slot := ab0 + 0x128#64) (bs := oldBs),
      L.optVecSlot_to_own 1 s (ab0 + 0x140#64) p.baseKey, L.optVecSlot_to_own 2 s (ab0 + 0x158#64) p.identityKey,
      L.optVecSlot_to_own 3 s (ab0 + 0x170#64) p.message]; v5_fast_perm
  · v5_fast_rw [optVec_to_some (block := m.Block) (slot := ab0 + 0x140#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 0x128#64) p.kyberCiphertext, L.optVecSlot_to_own 2 s (ab0 + 0x158#64) p.identityKey,
      L.optVecSlot_to_own 3 s (ab0 + 0x170#64) p.message]; v5_fast_perm
  · v5_fast_rw [optVec_to_some (block := m.Block) (slot := ab0 + 0x158#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 0x128#64) p.kyberCiphertext, L.optVecSlot_to_own 1 s (ab0 + 0x140#64) p.baseKey,
      L.optVecSlot_to_own 3 s (ab0 + 0x170#64) p.message]; v5_fast_perm
  · v5_fast_rw [optVec_to_some (block := m.Block) (slot := ab0 + 0x170#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 0x128#64) p.kyberCiphertext, L.optVecSlot_to_own 1 s (ab0 + 0x140#64) p.baseKey,
      L.optVecSlot_to_own 2 s (ab0 + 0x158#64) p.identityKey]; v5_fast_perm

private theorem pksm_vec_err_to_82
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (idx : Fin 4) {errBox : BitVec 64} {vb : BitVec 8} {body : List (BitVec 8)} {pa sa : Nat}
    {p : ProtoPreKeySignalMessage} {s : L.ops.State} {oldBs sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hp128 : mallocPhysCost 128 ≤ pa) (hs128 : mallocSlotsCost 128 ≤ sa)
    (hpOut : physOut ≤ pa - mallocPhysCost 128) (hsOut : slotsOut ≤ sa - mallocSlotsCost 128)
    (hsretLen : sretBs.length = 248) (hnone : pksmParse bs = none) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗ ptsToUninit (ab 0 + 0x118#64) 16 ∗
      RustVecU8Own m.Block (pksmVecSlot (ab 0) idx) .full oldBs ∗ pksmVecRest L (ab 0) s p idx ∗
      ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
      ProstDecodeErr0Own m.Block errBox ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ m.Heap pa sa) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) (pksmVecErrBlk idx)
        [.int .w64 errBox, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
  have h64s : ptsToUninit (ab 0 + 0x1b0#64) 64 = (ptsToUninit (ab 0 + 0x1b0#64) 8 ∗ ptsToUninit (ab 0 + 0x1b8#64) 56) :=
    uninit_split2 (m := 8) (n := 56)
  have hre : PksmLoopSlice slicePtr dqSlice vb body = ptsTo slicePtr dqSlice bs := by
    rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
  v5_fast_rw [h64s, pksmVecRest_err_to_own L (ab 0) s p oldBs idx, hre]
  fin_cases idx
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk82 L (errBox := errBox) (vb := vb) (p := pksmVecSet p (some oldBs) 0) hc
      hp128 hs128 hpOut hsOut hsretLen hnone)
    v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; v5_fast_perm
  · prog_steps_block; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk82 L (errBox := errBox) (vb := vb) (p := pksmVecSet p (some oldBs) 1) hc
      hp128 hs128 hpOut hsOut hsretLen hnone)
    v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; v5_fast_perm
  · prog_steps_block; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk82 L (errBox := errBox) (vb := vb) (p := pksmVecSet p (some oldBs) 2) hc
      hp128 hs128 hpOut hsOut hsretLen hnone)
    v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; v5_fast_perm
  · prog_steps_block; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk82 L (errBox := errBox) (vb := vb) (p := pksmVecSet p (some oldBs) 3) hc
      hp128 hs128 hpOut hsOut hsretLen hnone)
    v5_fast_rw [pksm_cur_u64_reclaim (ab 0)]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; v5_fast_perm

private theorem pksm_vec_zero_pack
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (idx : Fin 4) (s : L.ops.State) (slot : BitVec 64)
    (hcap0 : L.ops.capEq idx s 0) (hbd : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo slot .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
      ptsTo (slot + 8#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗
      ptsTo (slot + 16#64) .full (Val.encodeLE .w64 (.int .w64 0#64))) ⊢
      L.ops.VecSlot idx s slot [] := by
  simp only [Val.encodeLE, Val.as64]
  have hjoin : (ptsTo slot .full (leBytes64 0#64) ∗ ptsTo (slot + 8#64) .full (leBytes64 1#64)) =
      ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) := by
    rw [ptsTo_append (by simp)]; rfl
  rw [← sepConj_assoc, hjoin]
  exact L.vecSlot_zero_init idx s slot hcap0 hbd

private theorem pksm_arm_vec
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (idx : Fin 4) {wt : WireType} {curLen : Nat} {vb : BitVec 8} {body : List (BitVec 8)}
    {p : ProtoPreKeySignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hbs_le : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ body.length) (hrest_drop : rest = body.drop (body.length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 248)
    (hstep : match mergeBytes wt rest with
      | none => decodeProto body = none
      | some (valBs, nextBs) => decodeProtoLoop nextBs.length (pksmVecSet p (some valBs) idx) nextBs = decodeProto body)
    (hCont9 : ∀ valBs nextBs s' q8', mergeBytes wt rest = some (valBs, nextBs) →
      q8'.truncate 64 = q8.truncate 64 → nextBs.length ≤ body.length →
      nextBs = body.drop (body.length - nextBs.length) → L.ops.Inv s' nextBs.length →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
        PksmProtoFieldsL L (ab 0) s' (pksmVecSet p (some valBs) idx) ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗
        ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s') ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
           .int .w64 (ab 0 + 512#64), .v128 q8']) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) (pksmVecBlk idx)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
  have hbLe : body.length ≤ bsLen := by rw [hbs_eq, List.length_cons] at hbs_le; omega
  have hbBd : (slicePtr + 1#64).toNat + body.length ≤ 2 ^ 64 := body_slice_bd hbs_eq hc.slice_bd
  v5_fast_rw [pksmProtoFieldsL_vec_split L (ab 0) s p idx]
  have hCallBlk : ∀ (oldBs : List (BitVec 8)),
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
        L.ops.VecSlot idx s (pksmVecSlot (ab 0) idx) oldBs ∗ pksmVecRest L (ab 0) s p idx ∗
        ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
        PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) (pksmVecCallBlk idx)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
    intro oldBs
    have hToOpt := fun s' valBs => L.vecSlot_to_opt_some idx s' (pksmVecSlot (ab 0) idx) valBs
    have hUnsplit := fun s' valBs hEq => pksmProtoFieldsL_vec_unsplit L (ab 0) s s' p (some valBs) idx hEq
    have hErr82 := fun errBox pa sa hp128 hs128 hpOut hsOut hnone =>
      pksm_vec_err_to_82 L idx (smPhys := smPhys) (smSlots := smSlots) (dqSlice := dqSlice) (physOut := physOut) (slotsOut := slotsOut)
        (errBox := errBox) (vb := vb) (body := body) (pa := pa) (sa := sa) (p := p) (s := s) (oldBs := oldBs)
        hc hbs_eq hp128 hs128 hpOut hsOut hsretLen hnone
    fin_cases idx <;> (
      dsimp only [pksmVecCallBlk, pksmVecSlot, pksmVecErrBlk] at hToOpt hUnsplit hErr82 ⊢
      prog_steps_block
      dsimp only [PksmLoopSlice]
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 wt.toNat, _, ab 0 + 0x1a8#64]) rfl
        (pkExt_bytes L dqSlice smPhys smSlots (_, wt, _, ab 0 + 0x1a8#64, ab 0 + 0x118#64, slicePtr + 1#64, oldBs, body, rest, curLen, s)) rfl rfl
      · dsimp only [abiGprPre, pkBytesS, deserSubBytesMergeVecSpec]
        apply pure_frame_pre ⟨by fast_bv, rfl, rfl, hrest_lt, hrest_le, hrest_drop, hbLe, hbsLen32, hbBd, hInv⟩
        v5_fast_perm
      · intro errBox; dsimp only [abiGprPost, pkBytesS, deserSubBytesMergeVecSpec]
        cases hmb : mergeBytes wt rest with
        | none =>
          rw [hmb] at hstep
          refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp128, hs128, hpOut, hsOut⟩ => ?_
          prog_steps_block
          v5_fast_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
          refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
          v5_fast_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
          refine pure_sepConj_elim_left fun herrNz => ?_
          prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
          have hErr0 : ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ⊢ ProstDecodeErr0Own m.Block errBox :=
            Entails.trans (pure_sepConj_intro_left hkn Entails.rfl)
              (sepExists_intro (fun kb' => ⌜ProstKindNonOwning kb'⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' 0 []) kb)
          v5_fast_rw [hErr0]
          have hnone : pksmParse bs = none := by rw [hbs_eq]; exact pksmParse_none_of_decode_none hlo hhi hstep
          refine Entails.trans ?_ (hErr82 errBox pa sa hp128 hs128 (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hnone)
          dsimp only [pksmVecSlot, PksmLoopSlice]; v5_fast_perm
        | some vn =>
          obtain ⟨valBs, nextBs⟩ := vn; rw [hmb] at hstep
          refine sepEx_pull fun s' => sepPure2_pull fun ⟨hr0, hInv', hEq, hn_le, hn_drop⟩ => ?_
          prog_steps_block
          prog_branch_true by rw [hr0]; rfl
          v5_fast_rw [hToOpt s' valBs, hUnsplit s' valBs hEq]
          refine Entails.trans ?_ (hCont9 valBs nextBs s' _ hmb (by assumption) hn_le hn_drop hInv')
          dsimp only [PksmLoopSlice]; v5_fast_perm)
  cases hcurF : pksmVecGet p idx with
  | some oldBs =>
    v5_fast_rw [L.optVecSlot_some_unpack idx s (pksmVecSlot (ab 0) idx) oldBs]
    refine sepEx_pull fun cap => sepPure2_pull fun ⟨hcap63, hcapEq⟩ => ?_
    have hRep := L.vecSlot_repack idx s (pksmVecSlot (ab 0) idx) cap oldBs hcapEq
    fin_cases idx <;> (
      dsimp only [pksmVecBlk, pksmVecSlot] at hCallBlk hRep ⊢
      prog_steps_block
      prog_branch_true by rw [l1_not_beq_zero, bne_iff_ne]; fast_bv
      v5_fast_rw [hRep]
      refine Entails.trans ?_ (hCallBlk oldBs); v5_fast_perm)
  | none =>
    v5_fast_rw [L.optVecSlot_none_unpack idx s (pksmVecSlot (ab 0) idx)]
    refine sepEx_pull fun t1 => sepEx_pull fun t2 => sepPure2_pull fun ⟨hcap0, hbdS, ht1, ht2⟩ => ?_
    have hPack := pksm_vec_zero_pack L idx s (pksmVecSlot (ab 0) idx) hcap0 hbdS
    fin_cases idx <;> (
      dsimp only [pksmVecBlk, pksmVecSlot] at hCallBlk hbdS hPack ⊢
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hPack
      prog_steps_block
      prog_branch_false by decide
      prog_steps_block
      v5_fast_rw [hPack]
      refine Entails.trans ?_ (hCallBlk []); v5_fast_perm)

private theorem pksm_blk18_dispatch
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {key : BitVec 64} {vb : BitVec 8} {body : List (BitVec 8)}
    {p : ProtoPreKeySignalMessage} {s : L.ops.State} {cur rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hbs_max : bs.length ≤ MAX_MALLOC_REQ) (hbs_le : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hq8 : q8.truncate 64 = 1#64) (hcur_pos : 1 ≤ cur.length)
    (hdv : decodeVarint cur = some (key, rest))
    (hrest_lt : rest.length < cur.length)
    (hrest_le : rest.length ≤ body.length) (hrest_drop : rest = body.drop (body.length - rest.length))
    (hdec : decodeProtoLoop cur.length p cur = decodeProto body)
    (hbnd : PksmFieldsBounded bs.length p) (hInv : L.ops.Inv s cur.length)
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS) (hsretLen : sretBs.length = 248)
    (hIH : ∀ p' s' nextBs q8', nextBs.length < cur.length →
      nextBs.length ≤ body.length → nextBs = body.drop (body.length - nextBs.length) →
      decodeProtoLoop nextBs.length p' nextBs = decodeProto body →
      PksmFieldsBounded bs.length p' → L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 → nextBs ≠ [] →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
        PksmProtoFieldsL L (ab 0) s' p' ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s') ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 (BitVec.ofNat 64 nextBs.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (ab 0 + 0x120#64),
           .int .w64 (ab 0 + 0x118#64), .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8']) :
    (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
      ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
      PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 18
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 key,
         .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
  have hre : PksmLoopSlice slicePtr dqSlice vb body = ptsTo slicePtr dqSlice bs := by
    rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
  have h296b : (ptsToUninit (ab 0) 280 ∗ ptsToUninit (ab 0 + 0x118#64) 16) ⊢ |==> ptsToUninit (ab 0) 296 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  have hCurCons : ∃ b0 rest0, cur = b0 :: rest0 := by
    cases cur with
    | nil => simp at hcur_pos
    | cons b0 rest0 => exact ⟨b0, rest0, rfl⟩
  rcases hCurCons with ⟨b0, rest0, hcurEq⟩
  have hErrTo70 : ∀ (tagW : BitVec 64) (k : Nat),
      k < 11 → tagW = speTagBaseWord + BitVec.ofNat 64 k → decodeKey cur = none →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest ∗
        PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 70
        [.int .w64 tagW, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64)] := by
    intro tagW k hk htag hdkNone
    have hdecN : decodeProto body = none := by
      rw [← hdec, hcurEq]; dsimp only [List.length_cons, decodeProtoLoop]; rw [← hcurEq, hdkNone]
    have hnone : pksmParse bs = none := by rw [hbs_eq]; exact pksmParse_none_of_decode_none hlo hhi hdecN
    v5_fast_rw [L.exit_err_from hcur_pos hInv]
    refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp72, hs72, hpOut, hsOut⟩ => ?_
    v5_fast_rw [pksmProtoFieldsL_to_own L (ab 0) s p, hre]
    refine pksmWpBlk_bupd_pre ?_ (pksm_blk70 L (vb := vb) (p := p) hc hk htag hp72 hs72
      (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hsretLen hnone)
    v5_fast_rw [cursor_to_uninit (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest, h296b]
    refine Entails.trans ?_ (bupd_intro _); v5_fast_perm
  have h64_8848 : ptsToUninit (ab 0 + 0x1b0#64) 64 =
      (ptsToUninit (ab 0 + 0x1b0#64) 8 ∗ ptsToUninit (ab 0 + 0x1b8#64) 8 ∗ ptsToUninit (ab 0 + 0x1c0#64) 48) := by
    rw [uninit_split2 (a := ab 0 + 0x1b0#64) (a' := ab 0 + 0x1b8#64) (m := 8) (n := 56),
      uninit_split2 (a := ab 0 + 0x1b8#64) (a' := ab 0 + 0x1c0#64) (m := 8) (n := 48)]
  have h64_rec : ∀ w : BitVec 64,
      (ptsToUninit (ab 0 + 0x1b0#64) 8 ∗ ptsTo (ab 0 + 0x1b8#64) .full (Val.encodeLE .w64 (.int .w64 w)) ∗
        ptsToUninit (ab 0 + 0x1c0#64) 48) ⊢ |==> ptsToUninit (ab 0 + 0x1b0#64) 64 := fun w => by
    have h56 : (ptsTo (ab 0 + 0x1b8#64) .full (Val.encodeLE .w64 (.int .w64 w)) ∗ ptsToUninit (ab 0 + 0x1c0#64) 48) ⊢
        |==> ptsToUninit (ab 0 + 0x1b8#64) 56 :=
      bupd_join_u (bupd_u (by simp [Val.encodeLE, Val.as64])) (bupd_intro _) (ha := by fast_bv)
    exact bupd_join_u (bupd_intro _) h56 (ha := by fast_bv)
  prog_steps_block
  by_cases hk32 : key.toNat < 2 ^ 32
  · have hlsr0 : (key >>> 32 == 0#64) = true := (lsr32_eq_zero_iff key).mpr hk32
    prog_branch_false by rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hlsr0
    prog_steps_block
    have hand7 := and7_toNat key
    by_cases hwt6 : key.toNat % 8 < 6
    · obtain ⟨wt, hwtSome, hwtNat⟩ := wireType_of_lt6 hwt6
      prog_branch_false by
        rw [BitVec.ule, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat, hand7]; omega
      prog_steps_block
      obtain ⟨htag64, htag32, htag29⟩ := lsr3_w32_eq_div8 hk32
      by_cases htag0 : key.toNat / 8 = 0
      · prog_branch_true by rw [beq_iff_eq, htag32, htag0]
        have hdkNone := decodeKey_none_of_tag0 hdv hk32 hwtSome htag0
        prog_steps_block
        exact hErrTo70 _ 5 (by omega) (by decide) hdkNone
      · have htagPos : 1 ≤ key.toNat / 8 := by omega
        prog_branch_false by
          rw [beq_eq_false_iff_ne, htag32]; intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.toNat / 8 < 2 ^ 32 by omega)] at ht; omega
        have hdkSome := decodeKey_of_valid hdv hk32 hwtSome htagPos
        have hLoopEq : match mergeProtoField p (key.toNat / 8) wt rest with
            | none => decodeProto body = none
            | some (p', nextBs) => decodeProtoLoop nextBs.length p' nextBs = decodeProto body := by
          have h1 := hdec; rw [hcurEq] at h1; dsimp only [List.length_cons, decodeProtoLoop] at h1
          rw [← hcurEq, hdkSome] at h1; dsimp only at h1
          cases hmf : mergeProtoField p (key.toNat / 8) wt rest with
          | none => rw [hmf] at h1; exact h1.symm
          | some pr =>
            obtain ⟨p', nextBs⟩ := pr; rw [hmf] at h1; dsimp only at h1
            have hn_le_rest := (pksm_mergeField_suffix_only hmf).1
            have hcurL : cur.length = rest0.length + 1 := by rw [hcurEq]; rfl
            rw [← h1]; exact pksm_decodeLoop_fuel_irrel nextBs.length rest0.length p' nextBs (Nat.le_refl _) (by omega)
        have hwtEq : key &&& 7#64 = BitVec.ofNat 64 wt.toNat := by
          apply BitVec.eq_of_toNat_eq; rw [hand7, hwtNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.toNat % 8 < 2 ^ 64 by omega)]
        rw [hwtEq, htag64]
        let tag := key.toNat / 8
        have hLoopTag : match mergeProtoField p tag wt rest with
            | none => decodeProto body = none
            | some (p', nextBs) => decodeProtoLoop nextBs.length p' nextBs = decodeProto body := hLoopEq
        have ht29 : tag < 2 ^ 29 := htag29
        have htagTr : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by fast_bv
        have hrest_bs : rest.length ≤ bs.length := by rw [hbs_eq, List.length_cons]; omega
        have hContStep : ∀ p' s' nextBs q8',
            mergeProtoField p tag wt rest = some (p', nextBs) →
            nextBs.length ≤ body.length → nextBs = body.drop (body.length - nextBs.length) →
            L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 →
            (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
              ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
                ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
              PksmProtoFieldsL L (ab 0) s' p' ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
              ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s') ⊢
            pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
              (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
              [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
               .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (vb.zeroExtend 64),
               .int .w64 (ab 0 + 512#64), .v128 q8'] := by
          intro p' s' nextBs q8' hmf hn_le hn_drop hInv' hq8'
          have hdec' : decodeProtoLoop nextBs.length p' nextBs = decodeProto body := by
            rw [hmf] at hLoopEq; exact hLoopEq
          have hn_lt : nextBs.length < cur.length := Nat.lt_of_le_of_lt (pksm_mergeField_suffix_only hmf).1 hrest_lt
          have hbnd' := pksm_mergeField_bounded hbnd hrest_bs hmf
          exact pksm_blk9_step L hc hbs_eq hbs_max hbs_le hlo hhi hn_le hdec' hbnd' hInv' hokP hokS hsretLen
            (fun hne => hIH p' s' nextBs q8' hn_lt hn_le hn_drop hdec' hbnd' hInv' hq8' hne)
        have hslt_iff : ∀ k : Nat, k < 2 ^ 31 → (BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 tag) = true ↔ k < tag) := by
          intro k hk
          rw [BitVec.slt, decide_eq_true_eq,
            BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]; omega),
            BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)]; omega)]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)]
          omega
        have hne_tag : ∀ k : Nat, k < 2 ^ 32 → tag ≠ k → (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = false := by
          intro k hk hne; rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega), Nat.mod_eq_of_lt hk] at ht; omega
        prog_steps_block
        by_cases hgt4 : 4 < tag
        · prog_branch_true by rw [htagTr, l1_sgt_iff]; exact (hslt_iff 4 (by decide)).mpr hgt4
          prog_steps_block
          by_cases hgt6 : 6 < tag
          · prog_branch_true by rw [htagTr, l1_sgt_iff]; exact (hslt_iff 6 (by decide)).mpr hgt6
            prog_steps_block
            by_cases ht7 : tag = 7
            · prog_branch_true by rw [htagTr, ht7]; rfl
              refine pksm_arm_u32 L 3 hc hbs_eq hlo hhi hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht7]; dsimp only [mergeProtoField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht7] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
            · prog_branch_false by rw [htagTr, l1_sub_eq_zero_iff]; exact hne_tag 7 (by decide) ht7
              prog_steps_block
              by_cases ht8 : tag = 8
              · prog_branch_false by rw [htagTr, ht8]; rfl
                refine pksm_arm_vec L 0 hc hbs_eq hbs_le hbsLen32 hlo hhi hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                  (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                    hContStep _ s' nextBs q8' (by rw [ht8]; dsimp only [mergeProtoField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
                rw [ht8] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
                cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
              · prog_branch_true by
                  rw [htagTr, l1_sub_eq_zero_iff, l1_not_beq_zero, bne_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)] at ht; omega
                have hge9 : ∃ n, tag = n + 9 := ⟨tag - 9, by omega⟩
                rcases hge9 with ⟨n9, hn9⟩
                refine pksm_arm_skip L hc hbs_eq hlo hhi htag29 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                  (fun nextBs q8' hsk hq8' hn_le hn_drop hInv' =>
                    hContStep p s nextBs q8' (by
                      rw [show key.toNat / 8 = n9 + 9 from hn9] at hsk
                      rw [hn9]; dsimp only [mergeProtoField]; rw [hsk]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
                rw [show key.toNat / 8 = n9 + 9 from hn9]
                rw [hn9] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
                cases hsk : skipField (2 * rest.length + 2) recursionLimit (n9 + 9) wt rest <;> (rw [hsk] at hLoopTag; exact hLoopTag)
          · prog_branch_false by rw [htagTr, l1_sgt_iff]; exact Bool.eq_false_iff.mpr fun h => hgt6 ((hslt_iff 6 (by decide)).mp h)
            prog_steps_block
            by_cases ht5 : tag = 5
            · prog_branch_true by rw [htagTr, ht5]; rfl
              refine pksm_arm_u32 L 0 hc hbs_eq hlo hhi hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht5]; dsimp only [mergeProtoField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht5] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
            · have ht6 : tag = 6 := by omega
              prog_branch_false by rw [htagTr, ht6]; decide
              prog_steps_block
              prog_branch_false by rw [htagTr, ht6]; rfl
              refine pksm_arm_u32 L 2 hc hbs_eq hlo hhi hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht6]; dsimp only [mergeProtoField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht6] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
        · prog_branch_false by rw [htagTr, l1_sgt_iff]; exact Bool.eq_false_iff.mpr fun h => hgt4 ((hslt_iff 4 (by decide)).mp h)
          prog_steps_block
          by_cases hgt2 : 2 < tag
          · prog_branch_true by rw [htagTr, l1_sgt_iff]; exact (hslt_iff 2 (by decide)).mpr hgt2
            prog_steps_block
            by_cases ht3 : tag = 3
            · prog_branch_true by rw [htagTr, ht3]; rfl
              refine pksm_arm_vec L 2 hc hbs_eq hbs_le hbsLen32 hlo hhi hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                  hContStep _ s' nextBs q8' (by rw [ht3]; dsimp only [mergeProtoField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
              rw [ht3] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
            · have ht4 : tag = 4 := by omega
              prog_branch_false by rw [htagTr, ht4]; decide
              prog_steps_block
              prog_branch_false by rw [htagTr, ht4]; rfl
              refine pksm_arm_vec L 3 hc hbs_eq hbs_le hbsLen32 hlo hhi hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                  hContStep _ s' nextBs q8' (by rw [ht4]; dsimp only [mergeProtoField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
              rw [ht4] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
          · prog_branch_false by rw [htagTr, l1_sgt_iff]; exact Bool.eq_false_iff.mpr fun h => hgt2 ((hslt_iff 2 (by decide)).mp h)
            prog_steps_block
            by_cases ht1 : tag = 1
            · prog_branch_true by rw [htagTr, ht1]; rfl
              refine pksm_arm_u32 L 1 hc hbs_eq hlo hhi hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht1]; dsimp only [mergeProtoField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht1] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
            · have ht2 : tag = 2 := by omega
              prog_branch_false by rw [htagTr, ht2]; decide
              prog_steps_block
              prog_branch_false by rw [htagTr, ht2]; rfl
              refine pksm_arm_vec L 1 hc hbs_eq hbs_le hbsLen32 hlo hhi hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                  hContStep _ s' nextBs q8' (by rw [ht2]; dsimp only [mergeProtoField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
              rw [ht2] at hLoopTag; dsimp only [mergeProtoField] at hLoopTag
              cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
    · prog_branch_true by
        rw [BitVec.ule, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, hand7]; omega
      have hdkNone := decodeKey_none_of_wt_ge6 hdv hk32 (by omega)
      v5_fast_rw [h64_8848]; prog_steps_block
      refine pksmWpBlk_bupd_pre ?_ (hErrTo70 _ 3 (by omega) (by decide) hdkNone)
      v5_fast_rw [h64_rec (key &&& 7#64)]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm
  · have hlsrNe : (key >>> 32 != 0#64) = true := by
      rw [bne_iff_ne]; intro h; exact hk32 ((lsr32_eq_zero_iff key).mp (beq_iff_eq.mpr h))
    prog_branch_true by exact hlsrNe
    have hdkNone := decodeKey_none_of_ge32 hdv (by omega)
    v5_fast_rw [h64_8848]; prog_steps_block
    refine pksmWpBlk_bupd_pre ?_ (hErrTo70 _ 4 (by omega) (by decide) hdkNone)
    v5_fast_rw [h64_rec key]; refine Entails.trans ?_ (bupd_intro _); v5_fast_perm

private theorem pksm_loop_10
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {vb : BitVec 8} {body sretBs : List (BitVec 8)}
    (hc : PksmCtx ab sretPtr slicePtr bs) (hbs_eq : bs = vb :: body)
    (hbs_max : bs.length ≤ MAX_MALLOC_REQ) (hbs_le : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4))
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS) (hsretLen : sretBs.length = 248) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (p : ProtoPreKeySignalMessage) (s : L.ops.State) (q8 : BitVec 128),
      cur.length = n → cur ≠ [] → cur.length ≤ body.length →
      cur = body.drop (body.length - cur.length) →
      decodeProtoLoop cur.length p cur = decodeProto body →
      PksmFieldsBounded bs.length p → L.ops.Inv s cur.length → q8.truncate 64 = 1#64 →
      (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
        ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - cur.length)) cur ∗
        PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
        ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ⊢
        pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
          (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 (BitVec.ofNat 64 cur.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (ab 0 + 0x120#64),
           .int .w64 (ab 0 + 0x118#64), .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cur p s q8 hcurN hcurNe hcur_le hcur_drop hdec hbnd hInv hq8
    let curPtr := (slicePtr + 1#64) + BitVec.ofNat 64 (body.length - cur.length)
    have hb32 : body.length < 2 ^ 32 := by have := hc.bs_lt; rw [hbs_eq] at this; simp at this; omega
    have hb64 : body.length < 2 ^ 64 := Nat.lt_trans hb32 (by decide)
    have hbBd : (slicePtr + 1#64).toNat + body.length ≤ 2 ^ 64 := body_slice_bd hbs_eq hc.slice_bd
    have hre : (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body) = ptsTo slicePtr dqSlice bs := by
      rw [hbs_eq]; exact (slice_split_first (by rw [← hbs_eq]; exact hc.slice_bd)).symm
    have hIH : ∀ p' s' nextBs q8', nextBs.length < cur.length →
        nextBs.length ≤ body.length → nextBs = body.drop (body.length - nextBs.length) →
        decodeProtoLoop nextBs.length p' nextBs = decodeProto body →
        PksmFieldsBounded bs.length p' → L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 → nextBs ≠ [] →
        (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
          ProstBufCursorOwn (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - nextBs.length)) nextBs ∗
          PksmProtoFieldsL L (ab 0) s' p' ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
          ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s') ⊢
          pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
            (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
            [.int .w64 (BitVec.ofNat 64 nextBs.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64), .int .w64 1#64, .int .w64 (ab 0 + 0x120#64),
             .int .w64 (ab 0 + 0x118#64), .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8'] :=
      fun p' s' nextBs q8' hlt hle hdrop hdec' hbnd' hInv' hq8' hne' =>
        ih nextBs.length (by omega) nextBs p' s' q8' rfl hne' hle hdrop hdec' hbnd' hInv' hq8'
    cases cur with
    | nil => exact absurd rfl hcurNe
    | cons b0 curTail =>
      change (b0 :: curTail).length ≤ body.length at hcur_le
      change b0 :: curTail = body.drop (body.length - (b0 :: curTail).length) at hcur_drop
      have hcurPos : 1 ≤ (b0 :: curTail).length := by simp
      have hcur64 : (b0 :: curTail).length < 2 ^ 64 := by omega
      have hnone_of_dv : decodeVarint (b0 :: curTail) = none → pksmParse bs = none := by
        intro hdvN
        have hdkN : decodeKey (b0 :: curTail) = none := decodeKey_none_of_varint_none hdvN
        have hloopN : decodeProto body = none := by
          rw [← hdec, show (b0 :: curTail).length = curTail.length + 1 from rfl]; simp [decodeProtoLoop, hdkN]
        rw [hbs_eq]; exact pksmParse_none_of_decode_none hlo hhi hloopN
      have hcurBd_of : ∀ k, k ≤ body.length →
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - k)).toNat + k ≤ 2 ^ 64 := fun k hk => by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : body.length - k < 2 ^ 64)]
        have hmod := Nat.mod_le ((slicePtr + 1#64).toNat + (body.length - k)) (2 ^ 64); omega
      have hcat1 : body = body.take (body.length - (b0 :: curTail).length) ++ (b0 :: curTail) := by
        conv_lhs => rw [← List.take_append_drop (body.length - (b0 :: curTail).length) body]
        exact congrArg (List.take (body.length - (b0 :: curTail).length) body ++ ·) hcur_drop.symm
      have hsplit0 : ptsTo (slicePtr + 1#64) dqSlice body =
          (ptsTo (slicePtr + 1#64) dqSlice (body.take (body.length - (b0 :: curTail).length)) ∗
           ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) := by
        have hcat : body = (body.take (body.length - (b0 :: curTail).length) ++ [b0]) ++ curTail := by
          rw [List.append_assoc, List.singleton_append]; exact hcat1
        conv_lhs => rw [hcat]
        have htakeL : (body.take (body.length - (b0 :: curTail).length)).length =
            body.length - (b0 :: curTail).length := by rw [List.length_take, Nat.min_eq_left (by omega)]
        rw [ptsTo_append (by rw [← List.length_append, ← hcat]; exact hb64.le),
          ptsTo_append (by simp only [List.length_singleton, htakeL]; omega)]
        simp only [List.length_append, List.length_singleton, htakeL, ptsToU8, curPtr, BitVec.ofNat_add, BitVec.add_assoc, sepConj_assoc]
      v5_fast_rw [cursor_unpack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr (b0 :: curTail)]
      refine pure_sepConj_elim_left fun ⟨hb1, hb2, hb3⟩ => ?_
      dsimp only [PksmLoopSlice]; v5_fast_rw [hsplit0]
      prog_steps_block
      v5_fast_rw [hsplit0.symm]
      by_cases hb7 : (b0.signExtend 64 &&& 0x8000000000000000#64 != 0#64) = true
      · prog_branch_true by exact hb7
        -- Shared helper for B14 (fast slice varint decode)
        have hBlk14 : (11 ≤ (b0 :: curTail).length ∨ ((b0 :: curTail).getLast hcurNe).getLsbD 7 = false) →
            (PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
              ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗
              ptsToU64 (ab 0 + 0x118#64) .full curPtr ∗
              ptsToU64 (ab 0 + 0x120#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
              PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
              ptsTo sretPtr .full sretBs ∗
              ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body ∗ L.ops.LoopHeap s) ⊢
              pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
                (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 14
                [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 (b0 :: curTail).length), .int .w64 sretPtr,
                 .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr, .int .w64 (ab 0 + 0x128#64),
                 .int .w64 1#64, .int .w64 (ab 0 + 0x120#64), .int .w64 (ab 0 + 0x118#64),
                 .int .w64 (vb.zeroExtend 64), .int .w64 (ab 0 + 512#64), .v128 q8] := by
          intro hcond
          have h64s : ptsToUninit (ab 0 + 0x1b0#64) 64 = (ptsToUninit (ab 0 + 0x1b0#64) 24 ∗ ptsToUninit (ab 0 + 0x1c8#64) 40) :=
            uninit_split2 (a := ab 0 + 0x1b0#64) (a' := ab 0 + 0x1c8#64) (m := 24) (n := 40)
          v5_fast_rw [h64s]; prog_steps_block
          apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
            (xs := [ab 0 + 0x1b0#64, curPtr, BitVec.ofNat 64 (b0 :: curTail).length]) rfl
            (pkExt_vslice L dqSlice smPhys smSlots (ab 0 + 0x1b0#64, slicePtr + 1#64, body, b0 :: curTail, s)) rfl rfl
          · dsimp only [abiGprPre, pkVSliceS, deserSubDecodeVarintSliceSpec]
            apply pure_frame_pre ⟨rfl, rfl, rfl, ⟨hcurNe, hcond⟩, hcur_le, hcur_drop, hb32,
              add_off_bd (tot := 496) hc.ab0 (by omega), hbBd, hInv⟩
            v5_fast_perm
          · dsimp only [abiGprPost, pkVSliceS, deserSubDecodeVarintSliceSpec]
            cases hdv : decodeVarint (b0 :: curTail) with
            | none =>
              refine sepEx_pull fun boxPtr => sepEx_pull fun pad8 => sepEx_pull fun pa => sepEx_pull fun sa =>
                sepPure2_pull fun ⟨hpad8, _hboxNz, hpa, hsa⟩ => ?_
              v5_fast_rw [ptsToU64_split_u32 (ab 0 + 0x1b0#64) 1#64]
              prog_steps_block
              prog_branch_true by decide
              v5_fast_rw [(ptsToU64_split_u32 (ab 0 + 0x1b0#64) 1#64).symm, pksmProtoFieldsL_to_own L (ab 0) s p, hre]
              refine Entails.trans ?_ (pksm_blk71_err L (errBox := boxPtr) (curPtr := curPtr) (curLenW := BitVec.ofNat 64 (b0 :: curTail).length)
                (p := p) hc (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa) hpad8 hsretLen (hnone_of_dv hdv))
              v5_fast_perm
            | some vr =>
              rcases vr with ⟨key, rest⟩; dsimp only
              have ⟨hk1, hkle, hsub, hptr, hlt, hle, hdrop⟩ :=
                slice_varint_cursor_advance (protoPtr := slicePtr + 1#64) hdv hcur_le hcur_drop hb32
              v5_fast_rw [ptsToU64_split_u32 (ab 0 + 0x1b0#64) 0#64]
              prog_steps_block
              prog_branch_false by decide
              prog_steps_block
              prog_branch_false by
                rw [l1_not_ule_eq, BitVec.ult, decide_eq_false_iff_not]
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
                  Nat.mod_eq_of_lt (show (b0 :: curTail).length - rest.length < 2 ^ 64 by omega)]
                omega
              prog_steps_block
              have h64_rec : (ptsToU32 (ab 0 + 0x1b0#64) .full 0#32 ∗ ptsToU32 (ab 0 + 0x1b4#64) .full 0#32 ∗
                  ptsToU64 (ab 0 + 0x1b8#64) .full key ∗
                  ptsToU64 (ab 0 + 0x1c0#64) .full (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
                  ptsToUninit (ab 0 + 0x1c8#64) 40) ⊢ |==> ptsToUninit (ab 0 + 0x1b0#64) 64 :=
                Entails.trans (by v5_fast_perm)
                  (bupd_join_u (bupd_join_u (bupd_u32 (ab 0 + 0x1b0#64) 0#32) (bupd_u32 (ab 0 + 0x1b4#64) 0#32) (ha := by fast_bv))
                    (bupd_join_u (bupd_u64 (ab 0 + 0x1b8#64) key)
                      (bupd_join_u (bupd_u64 (ab 0 + 0x1c0#64) (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length))) (bupd_intro (ptsToUninit (ab 0 + 0x1c8#64) 40)) (ha := by fast_bv))
                      (ha := by fast_bv)) (ha := by fast_bv))
              refine pksmWpBlk_bupd_pre (Q := PksmPostRo pl ∗ ptsToUninit (ab 0) 280 ∗
                  ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) ∗ ptsToU64 (ab 0 + 0x118#64) .full curPtr ∗
                  ptsToU64 (ab 0 + 0x120#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
                  PksmProtoFieldsL L (ab 0) s p ∗ ptsToUninit (ab 0 + 0x1b0#64) 64 ∗ ptsToUninit (ab 1) 8 ∗
                  ptsTo sretPtr .full sretBs ∗ PksmLoopSlice slicePtr dqSlice vb body ∗ L.ops.LoopHeap s) ?_ ?_
              · v5_fast_rw [h64_rec]; refine Entails.trans ?_ (bupd_intro _); dsimp only [PksmLoopSlice]; v5_fast_perm
              · prog_steps_block
                have hb3' := hcurBd_of rest.length hle
                dsimp only [curPtr] at *
                simp only [Val.encodeLE, Val.as64, hptr, hsub]
                change (ptsToU64 (ab 0 + 0x120#64) .full (BitVec.ofNat 64 rest.length) ∗
                  ptsToU64 (ab 0 + 0x118#64) .full ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) ∗ _) ⊢ _
                rw [show ab 0 + 0x120#64 = ab 0 + 0x118#64 + 8#64 by fast_bv]
                v5_fast_rw [cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
                  ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - rest.length)) rest hb1 hb2 hb3']
                refine Entails.trans ?_ (pksm_blk18_dispatch L hc hbs_eq hbs_max hbs_le hbsLen32 hlo hhi
                  (by rwa [← hq8]) hcurPos hdv hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
                v5_fast_perm
        -- B12: check curLen > 10
        prog_steps_block
        by_cases hgt10 : BitVec.ult 10#64 (BitVec.ofNat 64 (b0 :: curTail).length) = true
        · prog_branch_true by rw [l1_ugt_eq]; exact hgt10
          refine Entails.trans ?_ (hBlk14 (Or.inl (gt10_to_ge11 hcur64 hgt10))); v5_fast_perm
        · prog_branch_false by rw [l1_ugt_eq]; exact Bool.eq_false_iff.mpr hgt10
          -- B13: load last byte of cur
          have hsplitLast : ptsTo (slicePtr + 1#64) dqSlice body =
              (ptsTo (slicePtr + 1#64) dqSlice (body.take (body.length - (b0 :: curTail).length)) ∗
               ptsTo curPtr dqSlice (b0 :: curTail).dropLast ∗
               ptsToU8 ((curPtr + BitVec.ofNat 64 (b0 :: curTail).length) + 0xffffffffffffffff#64) dqSlice ((b0 :: curTail).getLast hcurNe)) := by
            conv_lhs => rw [hcat1]
            have htakeL : (body.take (body.length - (b0 :: curTail).length)).length =
                body.length - (b0 :: curTail).length := by rw [List.length_take, Nat.min_eq_left (by omega)]
            rw [ptsTo_append (by rw [← List.length_append, ← hcat1]; exact hb64.le), htakeL]
            change (ptsTo (slicePtr + 1#64) dqSlice (body.take (body.length - (b0 :: curTail).length)) ∗
              ptsTo curPtr dqSlice (b0 :: curTail)) = _
            have hb3' : curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64 := hb3
            rw [ptsTo_split_last_byte hcurNe hcur64 hb3']
          v5_fast_rw [hsplitLast]
          prog_steps_block
          v5_fast_rw [hsplitLast.symm]
          by_cases hlast : ((((b0 :: curTail).getLast hcurNe).signExtend 32).zeroExtend 64 &&& 0x80000000#64 != 0#64) = true
          · prog_branch_true by exact hlast
            -- B64: decodeVarintSlow
            v5_fast_rw [cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64) curPtr (b0 :: curTail) hb1 hb2 hb3]
            prog_steps_block
            apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (xs := [ab 0 + 0x1a8#64]) rfl
              (pkExt_slow L dqSlice smPhys smSlots (ab 0 + 0x1a8#64, ab 0 + 0x118#64, slicePtr + 1#64, body, b0 :: curTail, s)) rfl rfl
            · dsimp only [abiGprPre, pkSlowS, deserSubDecodeVarintSlowSpec]
              apply pure_frame_pre ⟨rfl, hcurPos, hcur_le, hcur_drop, hb32, hbBd, hInv⟩
              v5_fast_perm
            · intro r0 r1; dsimp only [abiGprPost, pkSlowS, deserSubDecodeVarintSlowSpec]
              cases hdv : decodeVarint (b0 :: curTail) with
              | none =>
                refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hr0, _hr1, hpa, hsa⟩ => ?_
                subst hr0; prog_steps_block
                v5_fast_rw [pksmProtoFieldsL_to_own L (ab 0) s p, hre]
                refine Entails.trans ?_ (pksm_blk65_err L
                  (curPtr' := curPtr + BitVec.ofNat 64 (min 10 (b0 :: curTail).length))
                  (curLen' := (b0 :: curTail).length - min 10 (b0 :: curTail).length)
                  (p := p) hc (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa) hsretLen (hnone_of_dv hdv))
                v5_fast_perm
              | some vr =>
                rcases vr with ⟨key, rest⟩; dsimp only
                refine sepPure2_pull fun ⟨hr0, hr1, hle, hdrop⟩ => ?_
                subst hr0; subst hr1; prog_steps_block
                have ⟨_, _, _, _, hlt, _, _⟩ :=
                  slice_varint_cursor_advance (protoPtr := slicePtr + 1#64) hdv hcur_le hcur_drop hb32
                refine Entails.trans ?_ (pksm_blk18_dispatch L hc hbs_eq hbs_max hbs_le hbsLen32 hlo hhi
                  (by rwa [← hq8]) hcurPos hdv hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
                dsimp only [PksmLoopSlice]; v5_fast_perm
          · prog_branch_false by exact Bool.eq_false_iff.mpr hlast
            refine Entails.trans ?_ (hBlk14 (Or.inr (bit7_false_of_sext32 hlast))); v5_fast_perm
      · -- B11 → B17 → B18 (fast 1-byte varint)
        prog_branch_false by exact Bool.eq_false_iff.mpr hb7
        have ⟨hdv, hptr, hsub, hlt, hle, hdrop⟩ :=
          fast1_cursor_advance (protoPtr := slicePtr + 1#64) hcur_le hcur_drop hb32 (bit7_false_of_sext64 hb7)
        prog_steps_block; prog_steps_block
        have hb3' := hcurBd_of curTail.length hle
        dsimp only [curPtr]
        rw [hptr, hsub]
        change (ptsToU64 (ab 0 + 0x118#64 + 8#64) .full (BitVec.ofNat 64 curTail.length) ∗
          ptsToU64 (ab 0 + 0x118#64) .full ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - curTail.length)) ∗ _) ⊢ _
        v5_fast_rw [cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (body.length - curTail.length)) curTail hb1 hb2 hb3']
        refine Entails.trans ?_ (pksm_blk18_dispatch L hc hbs_eq hbs_max hbs_le hbsLen32 hlo hhi hq8 hcurPos hdv
          hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
        dsimp only [PksmLoopSlice]; v5_fast_perm

end DecodeLoop

/-! ## 6. Entry Prologue (`B0..B7`) & Whole-Function Polymorphic V5 Seam -/

section EntryAndTop

private theorem pksm_mat_empty_fields (block : BitVec 64 → Nat → SepProp) {ab0 : BitVec 64} {R Q : SepProp}
    (hab0 : ab0.toNat + 496 ≤ 2 ^ 64)
    (hMat : ∀ a n F, (∀ bs, bs.length = n → (ptsTo a .full bs ∗ F) ⊢ Q) → (ptsToUninit a n ∗ F) ⊢ Q)
    (h : (PksmProtoFieldsOwn block ab0 emptyProto ∗ R) ⊢ Q) :
    (ptsToU64 (ab0 + 0x128#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 0x130#64) 16 ∗
     ptsToU64 (ab0 + 0x140#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 0x148#64) 16 ∗
     ptsToU64 (ab0 + 0x158#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 0x160#64) 16 ∗
     ptsToU64 (ab0 + 0x170#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 0x178#64) 16 ∗
     ptsToU32 (ab0 + 0x188#64) .full 0#32 ∗ ptsToUninit (ab0 + 0x18c#64) 4 ∗
     ptsToU32 (ab0 + 0x190#64) .full 0#32 ∗ ptsToUninit (ab0 + 0x194#64) 4 ∗
     ptsToU32 (ab0 + 0x198#64) .full 0#32 ∗ ptsToUninit (ab0 + 0x19c#64) 4 ∗
     ptsToU32 (ab0 + 0x1a0#64) .full 0#32 ∗ ptsToUninit (ab0 + 0x1a4#64) 4 ∗ R) ⊢ Q := by
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x130#64) 16 _ fun tKct htKct => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x148#64) 16 _ fun tBk htBk => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x160#64) 16 _ fun tIk htIk => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x178#64) 16 _ fun tMsg htMsg => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x18c#64) 4 _ fun tReg htReg => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x194#64) 4 _ fun tPk htPk => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x19c#64) 4 _ fun tSid htSid => ?_)
  refine Entails.trans (by v5_fast_perm) (hMat (ab0 + 0x1a4#64) 4 _ fun tKpk htKpk => ?_)
  have hpack := pack_pksm_empty_proto_fields block hab0 htKct htBk htIk htMsg htReg htPk htSid htKpk
  refine Entails.trans ?_ h; v5_fast_rw [hpack]; sep_frame

private theorem pksmWpBlk_uninit_83 {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {args : List Val}
    (a : BitVec 64) (n : Nat) (F : SepProp)
    (h : ∀ bs, bs.length = n → (ptsTo a .full bs ∗ F) ⊢ pksmWpBlk (onExit := onExit) ext ab post 83 args) :
    (ptsToUninit a n ∗ F) ⊢ pksmWpBlk (onExit := onExit) ext ab post 83 args := by
  rcases pksmL2_blk83 with ⟨params, rest, term, hBlk⟩
  have hElim : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.pure (.const .w64 0xffffffffffffff28#64) [] :: .pure (.bin .add .w64) [1, 0] :: .load .w64 0 :: rest)
        args.reverse
        (fun env' => ProofLib.V4.wpTerm (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext 83
          (wpBlockTerm (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } pksmL2 ab post post (fun o _ => onExit o))
          post post term env')) :=
    ProofLib.Core.V5.instElimUninitWpOpsPure _ _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Core.V5.instElimUninitWpOpsPure _ _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Core.V5.instElimUninitWpOpsLoad _ _ _ _ _ _ _ _ _ _))
  have hEmit := (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak_erased
    (ProofLib.V4.LeakEvent.blockEntry 83)
  refine ProofLib.Core.V5.wpBlockTerm_elim_uninit
    (A := progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    a n F hBlk (hElim := hElim) fun bs hbs => ?_
  refine Entails.trans (h bs hbs) (Entails.trans (ProofLib.V4.wpBlockTerm_elim
    (progArch arm64V4Arch .erased pksmProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } pksmL2 ab post post (fun o _ => onExit o) 83 args) ?_)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk, hEmit]; dsimp only
  change (emp ∗ _) ⊢ _; v5_fast_perm

private theorem pksm_blk0_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
    {bs sretBs : List (BitVec 8)} {physAvail slotsAvail physOut slotsOut : Nat}
    (hc : PksmCtx ab sretPtr slicePtr bs)
    (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hpa_post : physOut + smPhys + pksmPostPhys bs.length ≤ physAvail)
    (hsa_post : slotsOut + smSlots + pksmPostSlots ≤ slotsAvail)
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 248)
    (hEnter : 2 ≤ bs.length →
      (m.Heap physAvail slotsAvail ∗ PksmProtoFieldsOwn m.Block (ab 0) emptyProto) ⊢
        ∃ₛ s0 : L.ops.State, ⌜L.ops.Inv s0 (bs.length - 1)⌝ ∗
          PksmProtoFieldsL L (ab 0) s0 emptyProto ∗ L.ops.LoopHeap s0) :
    (PksmAllRo pl ∗ ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ⊢
      pksmWpBlk (onExit := onExit) (pksmExt L dqSlice smPhys smSlots) ab
        (pksmPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 0
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] := by
  have hbs_max : bs.length ≤ MAX_MALLOC_REQ := (vecIntoBoxed_cost_bounds (Nat.le_refl bs.length) hc.bs_lt).1
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hc.bs_lt (by decide)
  have hpa_out : physOut ≤ physAvail := by omega
  have hsa_out : slotsOut ≤ slotsAvail := by omega
  have hsym : ∀ k, (progArch arm64V4Arch .erased pksmProg (pksmExt L dqSlice smPhys smSlots)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (pksmExt L dqSlice smPhys smSlots) k = pksmSymAddr pl k := fun _ => rfl
  dsimp only [PksmAllRo]
  prog_steps_block
  cases hbs_cases : bs with
  | nil =>
    subst hbs_cases
    prog_branch_true by decide
    -- B3 → B95 (empty input)
    refine pksmWpBlk_bupd_pre (Q := ptsTo (pl.atomAddr cst16_off5a0Atom.id) .discarded
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom))) ∗
        ptsToUninit (ab 0) 496 ∗ ptsToUninit (ab 1) 8 ∗
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsTo (sretPtr + 0x18#64) .full ((sretBs.drop 24).take 32) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56) ∗
        ptsTo slicePtr dqSlice [] ∗ m.Heap physAvail slotsAvail) ?_ ?_
    · v5_fast_rw [sret248_split_err0 hsretLen]; refine Entails.trans ?_ (bupd_intro _); v5_fast_cancel
    · v5_fast_rw [ro16_as_u128 (pl.atomAddr cst16_off5a0Atom.id) (ro16SpeTag cst16_off5a0Atom)]
      prog_enter; prog_steps 3; simp only [hsym, pksmSymAddr]; prog_steps_block
      refine Entails.trans ?_ (pksm_blk95_copy (tag := ro16SpeTag cst16_off5a0Atom)
        (payloadK := leBytes64 0#64) (tailRest := (sretBs.drop 24).take 32) (tail192 := sretBs.drop 56)
        hc hpa_out hsa_out rfl ro16_5a0_ok (by simp [leBytes64, hsretLen]) (by simp [hsretLen]))
      simp only [Val.encodeLE, Val.as64, leBytes64, List.length_cons, List.length_nil]
      rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 8 = sretPtr + 0x18#64 by fast_bv]
      v5_fast_cancel
  | cons vb body =>
    subst hbs_cases
    have hl64 : body.length + 1 < 2 ^ 64 := by simpa only [List.length_cons] using hbs64
    prog_branch_false by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt hl64] at ht; omega
    -- B1: load version byte at slicePtr
    have hsp := slice_split_first (dq := dqSlice) hc.slice_bd
    v5_fast_rw [hsp]
    change (ptsToU8 slicePtr dqSlice vb ∗ _) ⊢ _
    prog_steps_block
    by_cases hv3 : vb >>> 4 < preKyberVersion
    · prog_branch_false by rw [l1_trunc32_zext64]; exact vb_lt30_of_lt hv3
      -- B2 → B95 (LegacyCiphertextVersion)
      have hnone : pksmParse (vb :: body) = none := by unfold pksmParse; simp [hv3]
      v5_fast_rw [ro16_as_u128 (pl.atomAddr cst16_off590Atom.id) (ro16SpeTag cst16_off590Atom)]
      prog_enter; prog_steps 1; simp only [hsym, pksmSymAddr]; prog_steps 1
      refine bupd_store_wrap ?_
      v5_fast_rw [sret248_split_err1 hsretLen]
      refine Entails.trans ?_ (bupd_intro _)
      prog_steps_block
      v5_fast_rw [show (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body) = ptsTo slicePtr dqSlice (vb :: body) from hsp.symm]
      refine Entails.trans ?_ (pksm_blk95_copy (tag := ro16SpeTag cst16_off590Atom)
        (payloadK := [vb >>> 4]) (tailRest := (sretBs.drop 17).take 39) (tail192 := sretBs.drop 56)
        hc hpa_out hsa_out hnone ro16_590_ok (by simp [hsretLen]) (by simp [hsretLen]))
      simp only [l1_lsr4_trunc8, List.length_singleton]
      rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 1 = sretPtr + 0x11#64 by fast_bv]
      v5_fast_cancel
    · prog_branch_true by rw [l1_trunc32_zext64]; exact vb_ge30_of_not_lt hv3
      -- B4: check vb ≤ 0x4f
      prog_steps_block
      by_cases hv4 : currentVersion < vb >>> 4
      · prog_branch_false by rw [l1_le79_eq]; exact vb_gt4f_of_gt hv4
        -- B5 → B95 (UnrecognizedCiphertextVersion)
        have hnone : pksmParse (vb :: body) = none := by unfold pksmParse; simp [hv3, hv4]
        v5_fast_rw [ro16_as_u128 (pl.atomAddr cst16_off580Atom.id) (ro16SpeTag cst16_off580Atom)]
        prog_enter; prog_steps 1; simp only [hsym, pksmSymAddr]; prog_steps 1
        refine bupd_store_wrap ?_
        v5_fast_rw [sret248_split_err1 hsretLen]
        refine Entails.trans ?_ (bupd_intro _)
        prog_steps_block
        v5_fast_rw [show (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice body) = ptsTo slicePtr dqSlice (vb :: body) from hsp.symm]
        refine Entails.trans ?_ (pksm_blk95_copy (tag := ro16SpeTag cst16_off580Atom)
          (payloadK := [vb >>> 4]) (tailRest := (sretBs.drop 17).take 39) (tail192 := sretBs.drop 56)
          hc hpa_out hsa_out hnone ro16_580_ok (by simp [hsretLen]) (by simp [hsretLen]))
        simp only [l1_lsr4_trunc8, List.length_singleton]
        rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 1 = sretPtr + 0x11#64 by fast_bv]
        v5_fast_cancel
      · prog_branch_true by rw [l1_le79_eq]; exact vb_le4f_of_not_gt hv4
        -- B6: initialize cursor + 8 empty proto fields
        have hsub1 : BitVec.ofNat 64 (vb :: body).length - 1#64 = BitVec.ofNat 64 body.length := by
          have := bv64_sub1_eq (n := (vb :: body).length) (by simp) hc.bs_lt
          simpa only [List.length_cons, Nat.add_sub_cancel] using this
        v5_fast_rw [ab0_split_b6 (ab 0)]
        prog_steps_block
        cases body with
        | nil =>
          prog_branch_true by simp
          -- B66 → B83 (empty protobuf payload)
          prog_steps_block
          have h296 : (ptsToUninit (ab 0) 280 ∗
              ptsTo (ab 0 + 0x118#64) .full (Val.encodeLE .w64 (.int .w64 (slicePtr + 1#64))) ∗
              ptsTo (ab 0 + 0x120#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 ([vb] : List (BitVec 8)).length - 1#64)))) ⊢
              |==> ptsToUninit (ab 0) 296 :=
            Entails.trans (by simp only [Val.encodeLE, Val.as64]; dsimp only [ptsToU64]; v5_fast_perm)
              (bupd_join_u (bupd_intro (ptsToUninit (ab 0) 280))
                (bupd_join_u (bupd_u64 (ab 0 + 0x118#64) (slicePtr + 1#64))
                  (bupd_u64 (ab 0 + 0x120#64) (BitVec.ofNat 64 ([vb] : List (BitVec 8)).length - 1#64)) (ha := by fast_bv)) (ha := by fast_bv))
          have h72 : (ptsTo (ab 0 + 0x1a8#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 0x118#64))) ∗
              ptsToUninit (ab 0 + 0x1b0#64) 64) ⊢ |==> ptsToUninit (ab 0 + 0x1a8#64) 72 :=
            Entails.trans (by simp only [Val.encodeLE, Val.as64]; dsimp only [ptsToU64]; v5_fast_perm)
              (bupd_join_u (bupd_u64 (ab 0 + 0x1a8#64) (ab 0 + 0x118#64))
                (bupd_intro (ptsToUninit (ab 0 + 0x1b0#64) 64)) (ha := by fast_bv))
          refine pksmWpBlk_bupd_83 (Q := PksmPostRo pl ∗ ptsToUninit (ab 0) 296 ∗ ptsToUninit (ab 1) 8 ∗
              ptsToU64 (ab 0 + 0x128#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
              ptsToU64 (ab 0 + 0x140#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 0x148#64) 16 ∗
              ptsToU64 (ab 0 + 0x158#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 0x160#64) 16 ∗
              ptsToU64 (ab 0 + 0x170#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 0x178#64) 16 ∗
              ptsToU32 (ab 0 + 0x188#64) .full 0#32 ∗ ptsToUninit (ab 0 + 0x18c#64) 4 ∗
              ptsToU32 (ab 0 + 0x190#64) .full 0#32 ∗ ptsToUninit (ab 0 + 0x194#64) 4 ∗
              ptsToU32 (ab 0 + 0x198#64) .full 0#32 ∗ ptsToUninit (ab 0 + 0x19c#64) 4 ∗
              ptsToU32 (ab 0 + 0x1a0#64) .full 0#32 ∗ ptsToUninit (ab 0 + 0x1a4#64) 4 ∗
              ptsToUninit (ab 0 + 0x1a8#64) 72 ∗ ptsTo sretPtr .full sretBs ∗
              ptsTo slicePtr dqSlice [vb] ∗ m.Heap physAvail slotsAvail) ?_ ?_
          · v5_fast_rw [show (ptsToU8 slicePtr dqSlice vb ∗ ptsTo (slicePtr + 1#64) dqSlice []) = ptsTo slicePtr dqSlice [vb] from hsp.symm,
              h296, h72]
            simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte]
            refine Entails.trans ?_ (bupd_intro _); dsimp only [ptsToU64, ptsToU32]; v5_fast_cancel
          · refine Entails.trans (by v5_fast_perm)
              (pksm_mat_empty_fields m.Block hc.ab0 (fun a n F => pksmWpBlk_uninit_83 a n F) ?_)
            refine Entails.trans ?_ (pksm_blk83_ok L vb [] emptyProto sretBs hc rfl hbs_max
              (pksmFieldsBounded_empty _) hbsLen hpa_post hsa_post hv3 hv4 rfl hsretLen)
            sep_frame
        | cons b0 bodyTail =>
          let body' := b0 :: bodyTail
          have hbs2 : 2 ≤ (vb :: body').length := by simp [body']
          have hl64' : bodyTail.length + 1 + 1 < 2 ^ 64 := by simpa only [List.length_cons] using hl64
          prog_branch_false by
            rw [l1_sub_eq_zero_iff, beq_eq_false_iff_ne]; intro h
            have ht := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, List.length_cons, Nat.mod_eq_of_lt hl64'] at ht; omega
          -- B7 → B10 (enter decode loop)
          prog_enter; prog_steps 1; simp only [hsym]; dsimp only [pksmSymAddr]
          refine Entails.trans (by v5_fast_perm)
            (pksm_mat_empty_fields m.Block hc.ab0
              (fun a n F h => (ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad ..).elim_uninit a n F h) ?_)
          v5_fast_rw [hEnter hbs2]
          refine sepEx_pull fun s0 => sepPure2_pull fun hInv0 => ?_
          prog_steps_block
          have hcurBd : (slicePtr + 1#64).toNat + body'.length ≤ 2 ^ 64 := body_slice_bd rfl hc.slice_bd
          have hcur0 : (slicePtr + 1#64) + BitVec.ofNat 64 (body'.length - body'.length) = slicePtr + 1#64 := by simp
          have hcurBd' : ((slicePtr + 1#64) + BitVec.ofNat 64 (body'.length - body'.length)).toNat + body'.length ≤ 2 ^ 64 := by
            rw [hcur0]; exact hcurBd
          have hb1 : (ab 0 + 0x1a8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (tot := 496) hc.ab0 (by omega)
          have hb2 : (ab 0 + 0x118#64).toNat + 16 ≤ 2 ^ 64 := add_off_bd (tot := 496) hc.ab0 (by omega)
          simp only [hsub1]
          have hrep := cursor_repack (ab 0 + 0x1a8#64) (ab 0 + 0x118#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 (body'.length - body'.length)) body' hb1 hb2 hcurBd'
          conv_lhs at hrep => rw [hcur0, show ab 0 + 0x118#64 + 8#64 = ab 0 + 0x120#64 by fast_bv]
          v5_fast_rw [show ptsTo (ab 0 + 0x1a8#64) .full (leBytes64 (ab 0 + 0x118#64)) = ptsToU64 (ab 0 + 0x1a8#64) .full (ab 0 + 0x118#64) from rfl,
            show ptsTo (ab 0 + 0x118#64) .full (leBytes64 (slicePtr + 1#64)) = ptsToU64 (ab 0 + 0x118#64) .full (slicePtr + 1#64) from rfl,
            show ptsTo (ab 0 + 0x120#64) .full (leBytes64 (BitVec.ofNat 64 body'.length)) = ptsToU64 (ab 0 + 0x120#64) .full (BitVec.ofNat 64 body'.length) from rfl,
            hrep]
          have hInv0' : L.ops.Inv s0 body'.length := by simpa only [body', List.length_cons, Nat.add_sub_cancel] using hInv0
          refine Entails.trans ?_ (pksm_loop_10 L (vb := vb) (body := body') hc rfl hbs_max hbsLen hbsLen32
            hv3 hv4 hokP hokS herrP herrS hsretLen body'.length body' emptyProto s0 (BitVec.zeroExtend 128 1#64)
            rfl (by simp [body']) (Nat.le_refl _) (by rw [Nat.sub_self, List.drop_zero]) rfl
            (pksmFieldsBounded_empty _) hInv0' (by decide))
          dsimp only [PksmLoopSlice]; v5_fast_cancel

end EntryAndTop

/-- Polymorphic whole-function ProofLib V5 verification of `PreKeySignalMessage::try_from`
(`pksmTryFromAtom`), parameterized over an arbitrary `ProtoDeser4LoopIface` and
`signalMessageTryFromSym` contract (instantiated with `ofStandard` in `CodecsPksm3` and
`ofDeser4` in `PoolAlloc4i5`). -/
public theorem pksm_try_from_v5_core_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {bsLen smPhys smSlots smStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (pksmSubStackNeed m smStack) okP okS errP errS)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physOut slotsOut : Nat) (extraPre : Prop)
    (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hpa_post : physOut + smPhys + pksmPostPhys bs.length ≤ physAvail)
    (hsa_post : slotsOut + smSlots + pksmPostSlots ≤ slotsAvail)
    (hokP : physOut + smPhys + pksmPostPhys bs.length ≤ okP)
    (hokS : slotsOut + smSlots + pksmPostSlots ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hEnter : 2 ≤ bs.length → ∀ ab0 : BitVec 64,
      (m.Heap physAvail slotsAvail ∗ PksmProtoFieldsOwn m.Block ab0 emptyProto) ⊢
        ∃ₛ s0 : L.ops.State, ⌜L.ops.Inv s0 (bs.length - 1)⌝ ∗
          PksmProtoFieldsL L ab0 s0 emptyProto ∗ L.ops.LoopHeap s0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bsLen →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx {
      stackNeed := pksmTryFromStackNeed m smStack
      pre := fun rb =>
        ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        ∃ₛ pa sa : Nat,
          ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
    } := by
  have hExt := pksmExt_sound L dqSlice smPhys smSlots hwire hpl hcore halloc hratchet hlog hrt hm hshrink hsm_ok hlog_align hlog_bnd
  have hLinked := pksmLinked_of_ext m smStack (pksmExt L dqSlice smPhys smSlots)
    (by simp [pksmExt, Arm64EnvCtx.empty]) (by simp [pksmExt, Arm64EnvCtx.empty]) hExt hpl hcodecs
  have hRoAll : ctx ⊢ PksmAllRo pl := pksmAllRo_of_ctx hpl hcodecs hmerged
  let baseSpec : AbiSpec := {
    stackNeed := pksmTryFromStackNeed m smStack
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
        slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
    post := fun _ _ =>
      ∃ₛ pa sa : Nat,
        ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
  }
  have hSymAddr : (pksmExt L dqSlice smPhys smSlots).symAddr 99 = pl.atomAddr pksmTryFromAtom.id := by
    simp [pksmExt, Arm64EnvCtx.empty, pksmSymAddr]
  rw [← hSymAddr]
  refine abiCallOk_of_wpProgCall_sret (sym := 99) (ccId := 0) (nArgs := 2) (tp := 0#64)
    (abiSpec := baseSpec) hLinked (by simp [pksmExt, Arm64EnvCtx.empty, pksmCallConvs]; rfl)
    (by dsimp only [baseSpec]; unfold pksmTryFromStackNeed; rw [pksm_stack_99_eq m smStack]; exact Nat.le_refl _)
    (fun sret xs => baseSpec.pre { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 })
    (fun sret xs => baseSpec.post { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 } {})
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretVal xs hLen
  match xs, hLen with
  | [ptrVal, lenVal], _ =>
    dsimp only [baseSpec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (sepConj_mono_left _ hRoAll) ?_
    refine Entails.trans (by v5_fast_perm : (PksmAllRo pl ∗ _) ⊢
      ⌜sretVal = sretPtr ∧ ptrVal = slicePtr ∧ lenVal = BitVec.ofNat 64 bs.length ∧
        extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
        slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, _, hbs32, hsretAl, hsretBd, hsliceBd⟩ => ?_
    subst sretVal ptrVal lenVal
    prog_materialize sretPtr; intro sretBs hsretLen
    prog_inline
    intro ab hab
    have hab1_eq := pksm_ab1_eq hab
    have hab0_al := pksm_ab0_al hab
    rw [midAllocaRes_pksm ab]
    refine Entails.trans (by v5_fast_perm : _ ⊢ ⌜(ab 0).toNat + 496 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hab0 => pure_sepConj_elim_left fun hab1 => ?_
    let hc : PksmCtx ab sretPtr slicePtr bs := ⟨hab0, hab0_al, hab1, hab1_eq, hbs32, hsretAl, hsretBd, hsliceBd⟩
    refine Entails.trans ?_ (pksm_blk0_entry L hc hbsLen hbsLen32 hpa_post hsa_post hokP hokS herrP herrS hsretLen
      (fun h2 => hEnter h2 (ab 0)))
    v5_fast_cancel

end LibsignalBinary.Proofs.Protocol.CodecsPksm3b
