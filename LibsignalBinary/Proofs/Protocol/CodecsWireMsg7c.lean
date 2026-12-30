/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SignalMsgTryFromDecomp
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `P035` (`SignalMessage::try_from`) ProofLib V5 Core Proof (`Protocol.CodecsWireMsg7c`)

Verifies all 118 blocks of `SignalMessage::try_from` (`smTryFromAtom`) directly against
`GeneratedLean.VDec.ProtoV5SignalMsgTryFromDecomp` via ProofLib V5 (`MidProg` / `wpProgCall`)
and exports the polymorphic whole-function seam `signal_message_try_from_v5_core_ok`
(parameterized over `ProtoDeser4LoopIface`) for `CodecsWireMsg7` and `PoolAlloc4h5`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val BlockId AllocaId SymId CallConvId CallConvTable V4CallSpec wpBlockTerm wpOps wpTerm Op Term)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv aapcs64Sret arm64CallConvTableOf
  FrameChunksAbLayout frameChunksAb Arm64AbiLowerSoundTermNoTpidrWith arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg midAllocaRes progArch wpProgCall wpBlockTerm_bupd_of_absorbs blockAbsorbsBupd)
open ProofLib.Arm64.V5 (mkV4SretSpec Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ExtSound_withCallFam_sret Arm64ProgLinked arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret
  wpProgOps_call_ext_sret wpProgOps_call_ext_sret_bupd bupd_pair)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (PublicKey ProtoSignalMessage SignalMessage SignalProtocolError preKyberVersion currentVersion macLength)
open CryptoVerification.LibsignalProtoCodec (WireType emptyProtoSignalMessage protoSignalCodec decodeVarint decodeKey
  mergeUint32 mergeBytes skipField mergeField decodeLoop recursionLimit)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal ProstStackEntry
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn SignalProtocolErrorValOwn RustVecU8Own OptVecU8Own PublicKeyAt SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn vecIntoBoxedSliceAtom boxSliceTryCloneAtom boxSliceTryCloneSpec box_slice_try_clone_ratchet_ok)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn publicKeyDeserializeSym publicKeyDeserializeSpec public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec drop_glue_decode_error_box_atom_ok
  dropGlueSpeAtom dropGlueSpeValSpec drop_glue_spe_val_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostSkipFieldAtom decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom
  ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (vecIntoBoxedPhysCost vecIntoBoxedSlotsCost RdlReallocShrinkOk
  freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx vecIntoBoxedSliceBudgetSpec vec_into_boxed_slice_budget_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (SmFieldsBounded smFieldsBounded_empty smPostPhys smPostSlots
  smSubStackNeed smTryFromStackNeed SmProtoFieldsOwn mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  prostKindNonOwning_of_word prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0 prostDecodeErrorInner_peek_nz
  skipField_some_suffix mergeUint32_some_suffix mergeBytes_some_suffix sm_decodeLoop_fuel_irrel
  sm_mergeField_bounded sm_mergeField_suffix_only decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (smTryFromAtom SmProtoFieldsL smProtoFieldsL_to_own sm_subStack_bounds add_off_bd)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (page_add_lo12 lsr32_eq_zero_iff and7_toNat wireType_of_lt6 wireType_none_of_ge6
  lsr3_w32_eq_div8 decodeKey_of_valid decodeKey_none_of_ge32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0
  fast1_cursor_advance slice_varint_cursor_advance bv64_sub9_eq bit7_false_of_sext64 bit7_false_of_sext32 gt10_to_ge11
  cleanup_cond_of_pos_cap leBytes64_pack_u32 deserialize_err_cases smNonDup_curve_err list_len32_ex vecIntoBoxed_cost_bounds
  ptsTo_split_last_byte cursor_unpack cursor_repack cursor_to_uninit sliceRef_to_uninit optU32_to_uninit optU32_to_u32_pair
  ptsToU32_pair_eq_u64 ptsToU64_split_u32 optVec_to_some
  pack_optU32_some_at pack_sm_empty_proto_fields ro16_as_u128 repack_vec_from_parts RkTailOwn PqReadyOwn AddrReadyOwn
  optVecHeap_to_pqReady addrReadyOwn_none addrReadyOwn_some boxSliceRetOwn_open pack_sret_err_q0_payload pack_sret_err_w64
  pk32_0_6_overlap pk32_split pk32_join pack_signalMessageOwn ptsToU32_split_3_1 bupd_u bupd_u8 bupd_u16 bupd_u32 bupd_u64
  bupd_join_u uninit_split2 sm_ab0_reclaim_64_72 elim_cleanup sm_pk_overlap_bupd pack_spe_copy2_at
  sret120_split_err0 sret120_split_err1 sret120_split_err8 sret120_split_ok sret113_split_b114
  ab0_split_b7 ab0_hdr3_bupd ab0_reclaim_b70_tail ab0_reclaim_b84_tail
  ab0_reclaim_b85_head ab0_reclaim_b91_head ab0_reclaim_b90_pk ab0_split_b85_head ab0_split_b90_pk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (ro16SpeTag ro_cst8_offa8_pts ro_cst16_4f0_pts ro_cst16_500_pts ro_cst16_510_pts ro_cst16_520_pts
  ro16_4f0_ok ro16_500_ok ro16_510_ok ro16_520_ok SmNonDupErr smNonDup_invalidProtobuf smNonDup_tooShort smNonDup_legacyVer smNonDup_unrecVer
  SmTryFromResOwn sm_tryFrom_of_valid_ver OptVecHeapOwn CleanupVecOwn optVecU8_to_words optVecHeapOwn_to_cleanup optVec_capW_ne_neg2
  slt_one_of_zero_or_neg1 slt_one_of_pos_cap sm_post_stack_bounds)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface VecTailOwn
  deserSubDecodeVarintSliceSpec deserSubDecodeVarintSlowSpec deserSubSkipFieldSpec deserSubInt32MergeSpec deserSubBytesMergeVecSpec)
open LibsignalBinary.Generated.Protocol (cst8_offa8Atom cst16_off4f0Atom cst16_off500Atom cst16_off510Atom cst16_off520Atom)
open GeneratedLean.VDec.ProtoV5SignalMsgTryFromDecomp (signalMsgTryFrom_hints signalMsgTryFrom_l1
  signalMsgTryFrom_cert1)

/-! ## 1. ProofLib V5 `MidProg` & External Callee Linking -/

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

private def smCallConvs : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [(0, aapcs64CallConv 2 0 0 0 true), (1, aapcs64CallConv 4 1 0 0 false),
     (2, aapcs64CallConv 3 0 0 0 false), (3, aapcs64CallConv 3 1 0 0 false),
     (4, aapcs64CallConv 1 2 0 0 false), (5, aapcs64CallConv 1 1 0 0 false),
     (6, aapcs64CallConv 5 1 0 0 false), (7, aapcs64CallConv 1 0 0 0 false),
     (8, aapcs64CallConv 2 0 0 0 true), (9, aapcs64CallConv 2 2 0 0 false)]

private def smSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off520Atom.id | 1 => pl.atomAddr cst16_off510Atom.id | 2 => pl.atomAddr cst16_off500Atom.id
  | 3 => pl.atomAddr cst8_offa8Atom.id | 4 => pl.atomAddr prostSkipFieldAtom.id | 5 => pl.atomAddr decodeVarintSliceAtom.id
  | 6 => pl.atomAddr prostInt32MergeAtom.id | 7 => pl.atomAddr prostBytesMergeVecAtom.id | 8 => pl.symAddr decodeVarintSlowSym
  | 9 => pl.symAddr decodeErrorFromKindSym | 10 => pl.atomAddr { unit := "libsignal_protocol", idx := 558 }
  | 11 => pl.atomAddr { unit := "libsignal_protocol", idx := 561 } | 12 => pl.atomAddr { unit := "libsignal_protocol", idx := 1267 }
  | 13 => pl.atomAddr { unit := "libsignal_protocol", idx := 563 } | 14 => pl.atomAddr { unit := "libsignal_protocol", idx := 559 }
  | 15 => pl.atomAddr { unit := "libsignal_protocol", idx := 562 } | 16 => pl.atomAddr { unit := "libsignal_protocol", idx := 560 }
  | 17 => pl.symAddr decodeErrorPushSym | 18 => pl.symAddr rustDeallocSym | 19 => pl.atomAddr dropGlueDecodeErrorAtom.id
  | 20 => pl.atomAddr cst16_off4f0Atom.id | 21 => pl.atomAddr dropGlueSpeAtom.id | 22 => pl.symAddr publicKeyDeserializeSym
  | 23 => pl.atomAddr vecIntoBoxedSliceAtom.id | 24 => pl.atomAddr boxSliceTryCloneAtom.id | _ => pl.atomAddr smTryFromAtom.id

private def smStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 99 => smTryFromStackNeed m
  | _ => smSubStackNeed m

private abbrev smL2 : ProofLib.V4.V4Fn := signalMsgTryFrom_l1

private def smProg : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := smL2, cc := 0, abPred := FrameChunksAbLayout 432 signalMsgTryFrom_hints.chunks }

private theorem signalMsgTryFrom_noTls : fnUsesTlsBase signalMsgTryFrom_l1 = false := by decide +kernel

private theorem sm_stack_99_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    smStackOf m 99 = signalMsgTryFrom_hints.frameSize + smSubStackNeed m := by
  simp only [smStackOf, signalMsgTryFrom_hints]; unfold smTryFromStackNeed; rfl

private theorem sm_ab1_eq {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout 432 signalMsgTryFrom_hints.chunks ab) :
    ab 1 = ab 0 + 328#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  dsimp only [frameChunksAb]
  have h1 : ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-((432 : Nat) : Int)) 1 signalMsgTryFrom_hints.chunks).getD (-((432 : Nat) : Int))) =
      0xffffffffffffff98#64 := by decide +kernel
  have h0 : ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-((432 : Nat) : Int)) 0 signalMsgTryFrom_hints.chunks).getD (-((432 : Nat) : Int))) =
      0xfffffffffffffe50#64 := by decide +kernel
  rw [h1, h0]; bv_omega

private theorem midAllocaRes_sm (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab =
      (⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 320 ∗
       ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl

private theorem allocaSm_intro (ab : AllocaId → BitVec 64)
    (h0 : (ab 0).toNat + 320 ≤ 2 ^ 64) (h1 : (ab 1).toNat + 8 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8) ⊢
      midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab := by
  rw [midAllocaRes_sm]
  exact pure_sepConj_intro_left h0 (sepConj_mono_right _ (pure_sepConj_intro_left h1 (by sep_perm)))

private theorem smLinked_of_ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (hSym : ext.symAddr = smSymAddr pl) (hCc : ext.callConvs = smCallConvs)
    (hExt : Arm64ExtSound onExit ctx ext (smStackOf m) .sysv)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) :
    Arm64ProgLinked onExit ctx smProg ext (smStackOf m) .sysv := by
  have hCode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded smTryFromAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers smTryFromAtom.id))
  refine (arm64ProgLinked_empty hExt).add (by rw [hCc]; rfl) ?_
  intro envCtx hEnvSym _ hEnvCc hEnvCalls
  rw [hSym] at hEnvCalls ⊢; rw [sm_stack_99_eq m]
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit smTryFromAtom pl ctx
    smCallConvs (aapcs64CallConv 2 0 0 0 true) signalMsgTryFrom_hints signalMsgTryFrom_l1 envCtx
    (smSubStackNeed m) (fun desc => smStackOf m desc.sym)
    rfl (fun _ h => h) signalMsgTryFrom_noTls hCode hVen signalMsgTryFrom_cert1
    (fun desc hmem => by
      simp only [signalMsgTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [signalMsgTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hLk hSig hCall ⊢; refine ⟨rfl, ?_⟩
         first | rw [LinkPlacement.resolveTarget_atom_zero] | rw [LinkPlacement.resolveTarget_sym_zero]
         exact hEnvCalls _ _ calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall))
    (fun desc hmem => by
      simp only [signalMsgTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hEnvSym, hSym]
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, LinkPlacement.resolveTarget_atom_zero]; rfl))
  exact hL1

private def abiGprPre (s : AbiSpec) : List (BitVec 64) → SepProp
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

private def abiSret2Pre (s : AbiSpec) (x8 : BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1] => s.pre { x8 := x8, x0 := x0, x1 := x1 }
  | _ => ⌜False⌝

private def abiSret2Post (s : AbiSpec) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp := s.post {} {}

section SmExtDef
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen okP okS errP errS : Nat}

private def smSkipS (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (p : WireType × Nat × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubSkipFieldSpec L.ops (smSubStackNeed m) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2

private def smVSliceS (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × L.ops.State) : AbiSpec :=
  deserSubDecodeVarintSliceSpec L.ops (smSubStackNeed m) errP errS p.1 p.2.1 dq p.2.2.1 p.2.2.2.1 p.2.2.2.2

private def smInt32S (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (p : WireType × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubInt32MergeSpec L.ops (smSubStackNeed m) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2

private def smBytesS (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (p : Fin 4 × WireType × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat × L.ops.State) : AbiSpec :=
  deserSubBytesMergeVecSpec L.ops bsLen (smSubStackNeed m) errP errS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 dq p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2

private def smSlowS (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × L.ops.State) : AbiSpec :=
  deserSubDecodeVarintSlowSpec L.ops (smSubStackNeed m) errP errS p.1 p.2.1 p.2.2.1 dq p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

private def smErrFromS (m : MallocngIface onExit pl) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  prostDecodeErrorFromCallSpec m.Heap m.Block p.1 .full p.2.1 p.2.2.1 p.2.2.2 (32 + m.mallocStackNeed)

private def smErrPushS (m : MallocngIface onExit pl)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × List ProstStackEntry × ProstStackEntry × Nat × Nat) : AbiSpec :=
  prostDecodeErrorPushCallSpec m.Heap m.Block p.1 .full p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)

private def smDeallocS (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : AbiSpec :=
  freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed

private def smDropDecErrS (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : AbiSpec :=
  dropGlueDecodeErrorBoxSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed

private def smDropSpeS (m : MallocngIface onExit pl) (p : BitVec 64 × SpeRuntimeVal × Nat × Nat) : AbiSpec :=
  dropGlueSpeValSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed

private def smPkDeserS (p : BitVec 64 × BitVec 64 × List (BitVec 8)) : AbiSpec :=
  publicKeyDeserializeSpec p.1 p.2.1 .full p.2.2

private def smVecBoxS (m : MallocngIface onExit pl) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  vecIntoBoxedSliceBudgetSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed))

private def smBoxCloneS (m : MallocngIface onExit pl) (dq : Dfrac) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) : AbiSpec :=
  boxSliceTryCloneSpec m.Heap m.Block p.1 dq p.2.1 p.2.2.1 p.2.2.2 m.mallocStackNeed

private def smExt (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) : Arm64EnvCtx :=
  ((((((((((((((Arm64EnvCtx.empty (smSymAddr pl) smCallConvs)
    |>.withCallFam 4 1 (fun p => mkV4GprSpec 1 4 1 (abiGprPre (smSkipS L dq p)) (abiGprPost (smSkipS L dq p))))
    |>.withCallFam 5 2 (fun p => mkV4GprSpec 2 3 0 (abiGprPre (smVSliceS L dq p)) (abiGprPost (smVSliceS L dq p))))
    |>.withCallFam 6 3 (fun p => mkV4GprSpec 3 3 1 (abiGprPre (smInt32S L dq p)) (abiGprPost (smInt32S L dq p))))
    |>.withCallFam 7 3 (fun p => mkV4GprSpec 3 3 1 (abiGprPre (smBytesS L dq p)) (abiGprPost (smBytesS L dq p))))
    |>.withCallFam 8 4 (fun p => mkV4GprSpec 4 1 2 (abiGprPre (smSlowS L dq p)) (abiGprPost (smSlowS L dq p))))
    |>.withCallFam 9 5 (fun p => mkV4GprSpec 5 1 1 (abiGprPre (smErrFromS m p)) (abiGprPost (smErrFromS m p))))
    |>.withCallFam 17 6 (fun p => mkV4GprSpec 6 5 1 (abiGprPre (smErrPushS m p)) (abiGprPost (smErrPushS m p))))
    |>.withCallFam 18 2 (fun p => mkV4GprSpec 2 3 0 (abiGprPre (smDeallocS m p)) (abiGprPost (smDeallocS m p))))
    |>.withCallFam 19 7 (fun p => mkV4GprSpec 7 1 0 (abiGprPre (smDropDecErrS m p)) (abiGprPost (smDropDecErrS m p))))
    |>.withCallFam 21 5 (fun p => mkV4GprSpec 5 1 1 (abiGprPre (smDropSpeS m p)) (abiGprPost (smDropSpeS m p))))
    |>.withCallFam 22 8 (fun p => mkV4SretSpec 8 2 (abiSret2Pre (smPkDeserS p)) (abiSret2Post (smPkDeserS p))))
    |>.withCallFam 23 4 (fun p => mkV4GprSpec 4 1 2 (abiGprPre (smVecBoxS m p)) (abiGprPost (smVecBoxS m p))))
    |>.withCallFam 24 9 (fun p => mkV4GprSpec 9 2 2 (abiGprPre (smBoxCloneS m dq p)) (abiGprPost (smBoxCloneS m dq p))))

private theorem smExt_boxClone (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 24 9 (mkV4GprSpec 9 2 2 (abiGprPre (smBoxCloneS m dq p)) (abiGprPost (smBoxCloneS m dq p))) := Or.inl ⟨rfl, rfl, p, rfl⟩
private theorem smExt_vecBox (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 23 4 (mkV4GprSpec 4 1 2 (abiGprPre (smVecBoxS m p)) (abiGprPost (smVecBoxS m p))) := Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)
private theorem smExt_pkDeser (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 22 8 (mkV4SretSpec 8 2 (abiSret2Pre (smPkDeserS p)) (abiSret2Post (smPkDeserS p))) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))
private theorem smExt_dropSpe (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 21 5 (mkV4GprSpec 5 1 1 (abiGprPre (smDropSpeS m p)) (abiGprPost (smDropSpeS m p))) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))
private theorem smExt_dropDecErr (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 19 7 (mkV4GprSpec 7 1 0 (abiGprPre (smDropDecErrS m p)) (abiGprPost (smDropDecErrS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))
private theorem smExt_dealloc (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 18 2 (mkV4GprSpec 2 3 0 (abiGprPre (smDeallocS m p)) (abiGprPost (smDeallocS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))
private theorem smExt_errPush (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 17 6 (mkV4GprSpec 6 5 1 (abiGprPre (smErrPushS m p)) (abiGprPost (smErrPushS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))
private theorem smExt_errFrom (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 9 5 (mkV4GprSpec 5 1 1 (abiGprPre (smErrFromS m p)) (abiGprPost (smErrFromS m p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))
private theorem smExt_slow (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 8 4 (mkV4GprSpec 4 1 2 (abiGprPre (smSlowS L dq p)) (abiGprPost (smSlowS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))
private theorem smExt_bytes (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 7 3 (mkV4GprSpec 3 3 1 (abiGprPre (smBytesS L dq p)) (abiGprPost (smBytesS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))
private theorem smExt_int32 (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 6 3 (mkV4GprSpec 3 3 1 (abiGprPre (smInt32S L dq p)) (abiGprPost (smInt32S L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))
private theorem smExt_vslice (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 5 2 (mkV4GprSpec 2 3 0 (abiGprPre (smVSliceS L dq p)) (abiGprPost (smVSliceS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))))))))))
private theorem smExt_skip (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac) (p) :
    (smExt L dq).calls 4 1 (mkV4GprSpec 1 4 1 (abiGprPre (smSkipS L dq p)) (abiGprPost (smSkipS L dq p))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))))))))))))

private theorem smExt_sound
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) (dq : Dfrac)
    (wire : ProtocolExtWire onExit pl ctx m) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    Arm64ExtSound onExit ctx (smExt L dq) (smStackOf m) .sysv := by
  have hsub := sm_subStack_bounds m; have hpost := sm_post_stack_bounds m; unfold smExt
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) (smSymAddr pl) smCallConvs (smStackOf m)
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 1) (nArgs := 4) (nRets := 1)
    (preFn := fun p => abiGprPre (smSkipS L dq p)) (postFn := fun p => abiGprPost (smSkipS L dq p)) (abiSpec := smSkipS L dq)
    h0 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.empty, smSymAddr, smSkipS] using L.skip_field_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 5) (ccId := 2) (nArgs := 3) (nRets := 0)
    (preFn := fun p => abiGprPre (smVSliceS L dq p)) (postFn := fun p => abiGprPost (smVSliceS L dq p)) (abiSpec := smVSliceS L dq)
    h1 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smVSliceS] using L.decode_varint_slice_ok p.1 p.2.1 dq p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 6) (ccId := 3) (nArgs := 3) (nRets := 1)
    (preFn := fun p => abiGprPre (smInt32S L dq p)) (postFn := fun p => abiGprPost (smInt32S L dq p)) (abiSpec := smInt32S L dq)
    h2 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smInt32S] using L.int32_merge_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 dq p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 7) (ccId := 3) (nArgs := 3) (nRets := 1)
    (preFn := fun p => abiGprPre (smBytesS L dq p)) (postFn := fun p => abiGprPost (smBytesS L dq p)) (abiSpec := smBytesS L dq)
    h3 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smBytesS] using L.bytes_merge_vec_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 dq p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 8) (ccId := 4) (nArgs := 1) (nRets := 2)
    (preFn := fun p => abiGprPre (smSlowS L dq p)) (postFn := fun p => abiGprPost (smSlowS L dq p)) (abiSpec := smSlowS L dq)
    h4 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smSlowS] using L.decode_varint_slow_ok p.1 p.2.1 p.2.2.1 dq p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 9) (ccId := 5) (nArgs := 1) (nRets := 1)
    (preFn := fun p => abiGprPre (smErrFromS m p)) (postFn := fun p => abiGprPost (smErrFromS m p)) (abiSpec := smErrFromS m)
    h5 rfl (fun _ => hsub.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smErrFromS] using wire.prost_err_from_ok p.1 .full p.2.1 p.2.2.1 p.2.2.2)
  have h7 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 17) (ccId := 6) (nArgs := 5) (nRets := 1)
    (preFn := fun p => abiGprPre (smErrPushS m p)) (postFn := fun p => abiGprPost (smErrPushS m p)) (abiSpec := smErrPushS m)
    h6 rfl (fun _ => hsub.2.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smErrPushS] using wire.prost_err_push_ok p.1 .full p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  have h8 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 18) (ccId := 2) (nArgs := 3) (nRets := 0)
    (preFn := fun p => abiGprPre (smDeallocS m p)) (postFn := fun p => abiGprPost (smDeallocS m p)) (abiSpec := smDeallocS m)
    h7 rfl (fun _ => hpost.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smDeallocS] using dealloc_no_refund_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  have h9 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 19) (ccId := 7) (nArgs := 1) (nRets := 0)
    (preFn := fun p => abiGprPre (smDropDecErrS m p)) (postFn := fun p => abiGprPost (smDropDecErrS m p)) (abiSpec := smDropDecErrS m)
    h8 rfl (fun _ => hpost.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smDropDecErrS] using drop_glue_decode_error_box_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hadrop hrt hm)
  have h10 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 21) (ccId := 5) (nArgs := 1) (nRets := 1)
    (preFn := fun p => abiGprPre (smDropSpeS m p)) (postFn := fun p => abiGprPost (smDropSpeS m p)) (abiSpec := smDropSpeS m)
    h9 rfl (fun _ => hpost.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smDropSpeS] using drop_glue_spe_val_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hadrop hrt hm)
  have h11 := arm64ExtSound_withCallFam_sret (sym := 22) (ccId := 8) (nArgs := 2)
    (preFn := fun p => abiSret2Pre (smPkDeserS p)) (postFn := fun p => abiSret2Post (smPkDeserS p)) (abiSpec := smPkDeserS)
    h10 rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smPkDeserS] using public_key_deserialize_sym_ok p.1 p.2.1 .full p.2.2 hpl hcore hlog hlog_align hlog_bnd)
  have h12 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 23) (ccId := 4) (nArgs := 1) (nRets := 2)
    (preFn := fun p => abiGprPre (smVecBoxS m p)) (postFn := fun p => abiGprPost (smVecBoxS m p)) (abiSpec := smVecBoxS m)
    h11 rfl (fun _ => hpost.2.2.1) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smVecBoxS] using vec_into_boxed_slice_budget_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hadrop hrt hm hshrink)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 24) (ccId := 9) (nArgs := 2) (nRets := 2)
    (preFn := fun p => abiGprPre (smBoxCloneS m dq p)) (postFn := fun p => abiGprPost (smBoxCloneS m dq p)) (abiSpec := smBoxCloneS m dq)
    h12 rfl (fun _ => hpost.2.2.2) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, smSymAddr, smBoxCloneS] using box_slice_try_clone_ratchet_ok m p.1 dq p.2.1 p.2.2.1 p.2.2.2 hpl hratchet hrt hm)

end SmExtDef

/-! ## 2. Shared V5 Block Helpers & Post-Loop Cleanup / Error Paths (`B71..B83, B100..B109`) -/

private structure SmCtx (ab : AllocaId → BitVec 64) (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) : Prop where
  ab0 : (ab 0).toNat + 320 ≤ 2 ^ 64
  ab1 : (ab 1).toNat + 8 ≤ 2 ^ 64
  ab1_eq : ab 1 = ab 0 + 328#64
  bs_lt : bs.length < 2 ^ 32
  sret_al : sretPtr.toNat % 8 = 0
  sret_bd : sretPtr.toNat + 120 ≤ 2 ^ 64
  slice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64

private abbrev smPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab ∗
    matchGprList 0 rets fun _ =>
      ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)

private abbrev smWpBlk {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } smL2 ab post post (fun o _ => onExit o) blk args

private theorem bupd_store_wrap {P : SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w addrVar valVar rest env k}
    (h : P ⊢ |==> wpOps (progArch arm64V4Arch .erased smProg ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased smProg ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ..).elim_bupd

private theorem bupd_load_wrap {P : SepProp} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w addrVar rest env k}
    (h : P ⊢ |==> wpOps (progArch arm64V4Arch .erased smProg ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased smProg ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad ..).elim_bupd

private theorem bupd_blk_wrap {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp} {blk : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ |==> smWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab ∗ k r)) blk args)
    (hAbs : blockAbsorbsBupd signalMsgTryFrom_l1 16 blk true = true := by decide +kernel) :
    P ⊢ smWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab ∗ k r)) blk args :=
  Entails.trans h (wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun _ _ => Entails.of_eq (bupd_trans _)) hAbs)

private theorem smWpBlk_bupd_pre {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp} {blk : BlockId} {args : List Val} {P Q : SepProp}
    (hBupd : P ⊢ |==> Q)
    (hCont : Q ⊢ smWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab ∗ k r)) blk args)
    (hAbs : blockAbsorbsBupd signalMsgTryFrom_l1 16 blk true = true := by decide +kernel) :
    P ⊢ smWpBlk (onExit := onExit) ext ab
      (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep smL2.allocas ab ∗ k r)) blk args :=
  Entails.trans hBupd (Entails.trans (bupd_mono hCont)
    (wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun _ _ => Entails.of_eq (bupd_trans _)) hAbs))

private abbrev SmRo4f0 (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))

private abbrev SmAb0Post (ab : AllocaId → BitVec 64) (a64 a72 : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 64#64) .full a64 ∗ ptsToU64 (ab 0 + 72#64) .full a72 ∗
  ptsToUninit (ab 0 + 80#64) 240 ∗ ptsToUninit (ab 1) 8

private abbrev SmErrTail (sretPtr : BitVec 64) (t40 t64 : List (BitVec 8)) : SepProp :=
  ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full t40 ∗ ptsTo (sretPtr + 0x38#64) .full t64

private theorem ovf_cleanup_true {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    (ProofLib.V4.evalOvfPred .addU .w64 (capW - 1#64) 3#64 && (capW + 2#64 != 0#64)) = true := by
  rcases h with rfl | rfl <;> decide

private theorem ovf_cleanup_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    (ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 cap - 1#64) 3#64 &&
      (BitVec.ofNat 64 cap + 2#64 != 0#64)) = false := by
  have hc := cleanup_cond_of_pos_cap h1 h63
  have h2 : BitVec.ofNat 64 cap + 2#64 = (BitVec.ofNat 64 cap - 1#64) + 3#64 := by bv_omega
  rw [h2]; exact hc

private theorem sm_blk83 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
    {bs : List (BitVec 8)} {physOut slotsOut pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) ext ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 83 [] := by
  prog_steps_block; dsimp only [smPost, matchGprList]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by sep_perm) (sepConj_mono (allocaSm_intro ab hc.ab0 hc.ab1) ?_)
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem sm_blk82 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
    {bs : List (BitVec 8)} {physOut slotsOut pa sa tag : Nat} {err : SignalProtocolError}
    {payloadK tailRest tail64 : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error err)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hplen : payloadK.length + tailRest.length = 40) (ht64 : tail64.length = 64) :
    (ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 16 ∗
     ptsTo (sretPtr + 0x10#64) .full payloadK ∗
     ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest ∗
     ptsTo (sretPtr + 0x38#64) .full tail64 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) ext ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 82
      [.int .w64 sretPtr,
       .v128 (Arm64.word128OfBytesLE
         (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)] := by
  prog_steps_block; refine Entails.trans ?_ (sm_blk83 hc hpa hsa)
  rw [htry]; dsimp only [SmTryFromResOwn]
  have hpack := pack_sret_err_q0_payload (block := m.Block) (sretPtr := sretPtr)
    (tag := tag) (payloadK := payloadK) (tailRest := tailRest) (tail64 := tail64) (err := err)
    hc.sret_bd hcopy hne23 hnd hplen ht64
  rw [show Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)) =
      Arm64.leBytes128 (Arm64.word128OfBytesLE
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) from rfl]
  sep_rw [hpack]; sep_frame

private theorem sm_blk6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
    {bs : List (BitVec 8)} {physOut slotsOut pa sa tag : Nat} {err : SignalProtocolError}
    {tail39 tail64 : List (BitVec 8)} (vShift : BitVec 64)
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error err)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (ht39 : tail39.length = 39) (ht64 : tail64.length = 64) :
    (ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
     ptsTo (sretPtr + 0x11#64) .full tail39 ∗ ptsTo (sretPtr + 0x38#64) .full tail64 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) ext ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 6
      [.int .w64 vShift, .int .w64 sretPtr,
       .v128 (Arm64.word128OfBytesLE
         (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)] := by
  prog_steps_block
  refine Entails.trans ?_ (sm_blk82 (payloadK := [vShift.truncate 8]) (tailRest := tail39)
    (tail64 := tail64) hc hpa hsa htry hcopy hne23 hnd (by simp [ht39]) ht64)
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show Val.encodeLE .w8 (.int .w8 (vShift.truncate 8)) = [vShift.truncate 8] from rfl]
  sep_frame

section CleanupAndPostErr
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen okP okS errP errS : Nat}
  (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem sm_blk109 {ptr cap : BitVec 64} (req : Nat) {pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) (hreq : ptr ≠ 0#64) :
    (ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab
      (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 109 [.int .w64 ptr, .int .w64 cap] := by
  prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (ptr, req, pa, sa)) => _
  prog_term; prog_term; exact Entails.trans (by sep_perm) (sm_blk83 hc hpa hsa)

private theorem sm_blk107 {addrCap : BitVec 64} (addrPtr a72 : BitVec 64) {pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (CleanupVecOwn m.Block addrCap addrPtr ∗ SmAb0Post ab addrPtr a72 ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 107 [.int .w64 addrCap] := by
  dsimp only [SmAb0Post]
  refine elim_cleanup addrCap addrPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    refine smWpBlk_bupd_pre ?_ (sm_blk83 hc hpa hsa)
    exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (sm_ab0_reclaim_64_72 (ab 0) addrPtr a72) (bupd_intro _)) (bupd_mono (by sep_perm)))
  · subst hcap; prog_steps_block
    prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block; refine smWpBlk_bupd_pre ?_ (sm_blk109 L cap hc hpa hsa hnz)
    exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (sm_ab0_reclaim_64_72 (ab 0) addrPtr a72) (bupd_intro _)) (bupd_mono (by sep_perm)))

private theorem sm_blk105 {addrCap pqCap : BitVec 64} (addrPtr pqPtr : BitVec 64) {pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block addrCap addrPtr ∗ SmAb0Post ab addrPtr pqPtr ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 105
      [.int .w64 addrCap, .int .w64 pqCap] := by
  refine elim_cleanup pqCap pqPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    exact Entails.trans (by sep_perm) (sm_blk107 L addrPtr pqPtr hc hpa hsa)
  · subst hcap; dsimp only [SmAb0Post]; prog_steps_block
    prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (pqPtr, cap, pa, sa)) => _
    prog_term; prog_term
    exact Entails.trans (by dsimp only [SmAb0Post]; sep_perm) (sm_blk107 L addrPtr pqPtr hc hpa hsa)

private theorem sm_blk104 {ptr cap addrCap pqCap : BitVec 64} (addrPtr pqPtr : BitVec 64) (req : Nat) {pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) (hnz : ptr ≠ 0#64) :
    (SmAb0Post ab addrPtr pqPtr ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗
     CleanupVecOwn m.Block addrCap addrPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 104
      [.int .w64 ptr, .int .w64 cap, .int .w64 addrCap, .int .w64 pqCap] := by
  prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (ptr, req, pa, sa)) => _
  prog_term; prog_term; exact Entails.trans (by sep_perm) (sm_blk105 L addrPtr pqPtr hc hpa hsa)

private theorem sm_blk102 {addrCap pqCap ctCap ctPtr : BitVec 64} (addrPtr pqPtr : BitVec 64) {pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    (CleanupVecOwn m.Block ctCap ctPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗
     CleanupVecOwn m.Block addrCap addrPtr ∗ SmAb0Post ab addrPtr pqPtr ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 102
      [.int .w64 addrCap, .int .w64 pqCap, .int .w64 ctCap, .int .w64 ctPtr] := by
  refine elim_cleanup ctCap ctPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact ovf_cleanup_true h0
    exact Entails.trans (by sep_perm) (sm_blk105 L addrPtr pqPtr hc hpa hsa)
  · subst hcap; prog_steps_block
    prog_branch_false by exact ovf_cleanup_false h1 h63
    prog_steps_block; exact Entails.trans (by sep_perm) (sm_blk104 L addrPtr pqPtr cap hc hpa hsa hnz)

private theorem sm_blk100 {rkCap rkPtr addrCap pqCap ctCap ctPtr : BitVec 64}
    (addrPtr pqPtr : BitVec 64) {rkCapN pa sa : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hcapW : rkCap = BitVec.ofNat 64 rkCapN) (h63 : rkCapN < 2 ^ 63) (hnz : rkPtr ≠ 0#64) :
    (SmAb0Post ab addrPtr pqPtr ∗
     (if rkCapN = 0 then emp else ptsToUninit rkPtr rkCapN ∗ m.Block rkPtr rkCapN) ∗
     CleanupVecOwn m.Block addrCap addrPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block ctCap ctPtr ∗
     SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 100
      [.int .w64 rkCap, .int .w64 addrCap, .int .w64 rkPtr, .int .w64 pqCap, .int .w64 ctCap, .int .w64 ctPtr] := by
  subst hcapW; by_cases h0 : rkCapN = 0
  · subst h0; simp only [↓reduceIte]; prog_steps_block
    exact Entails.trans (by sep_perm) (sm_blk102 L addrPtr pqPtr hc hpa hsa)
  · simp only [h0, ↓reduceIte]
    have hne : (BitVec.ofNat 64 rkCapN == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact h0 ht
    prog_steps_block
    prog_branch_false by exact hne
    prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (rkPtr, rkCapN, pa, sa)) => _
    prog_term; prog_term; exact Entails.trans (by sep_perm) (sm_blk102 L addrPtr pqPtr hc hpa hsa)

private theorem sm_blk81 {errBox : BitVec 64} (maxStackCap : Nat) {pa sa : Nat} {tail40 tail64 : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding)
    (ht40 : tail40.length = 40) (ht64 : tail64.length = 64) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗ SmErrTail sretPtr tail40 tail64 ∗
     ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 81
      [.int .w64 sretPtr, .int .w64 errBox] := by
  dsimp only [SmRo4f0, SmErrTail]; rw [ro16_as_u128]; prog_steps_block
  prog_ext_call! (smExt_dropDecErr L dqSlice (errBox, maxStackCap, pa, sa)) => _
  prog_steps_block
  refine Entails.trans ?_ (sm_blk82 (payloadK := []) (tailRest := tail40) (tail64 := tail64)
    hc hpa hsa htry ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by simp [ht40]) ht64)
  simp only [List.length_nil, BitVec.add_zero, AtomSep.ptsTo_nil]; sep_cancel

private theorem l1_slt1_true {x : BitVec 64} (h : x = vecNoneNicheWord ∨ x = 0#64) :
    ((x - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 x 1#64) = true := by
  rcases h with rfl | rfl <;> decide

private theorem l1_slt1_false {n : Nat} (h1 : 1 ≤ n) (h63 : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 n) 1#64) = false := by
  have h : (BitVec.ofNat 64 n).slt 1#64 = false := slt_one_of_pos_cap h1 h63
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

private theorem sm_err_cleanup_71 {rkCap rkPtr addrCap pqCap ctCap ctPtr errBox : BitVec 64}
    (addrPtr pqPtr : BitVec 64) (maxStackCap : Nat) {pa sa : Nat} {tail40 tail64 : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding)
    (ht40 : tail40.length = 40) (ht64 : tail64.length = 64) :
    (CleanupVecOwn m.Block rkCap rkPtr ∗ CleanupVecOwn m.Block ctCap ctPtr ∗
     CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block addrCap addrPtr ∗
     SmRo4f0 pl ∗ SmAb0Post ab addrPtr pqPtr ∗ SmErrTail sretPtr tail40 tail64 ∗
     ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 71
      [.int .w64 rkCap, .int .w64 sretPtr, .int .w64 addrCap, .int .w64 rkPtr,
       .int .w64 errBox, .int .w64 pqCap, .int .w64 ctCap, .int .w64 ctPtr] := by
  have h77 : (CleanupVecOwn m.Block addrCap addrPtr ∗ SmRo4f0 pl ∗ SmAb0Post ab addrPtr pqPtr ∗
      SmErrTail sretPtr tail40 tail64 ∗ ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 77
        [.int .w64 sretPtr, .int .w64 addrCap, .int .w64 errBox] := by
    dsimp only [SmAb0Post]
    refine elim_cleanup addrCap addrPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
      refine smWpBlk_bupd_pre ?_ (sm_blk81 L maxStackCap hc hpa hsa htry ht40 ht64)
      exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (sm_ab0_reclaim_64_72 (ab 0) addrPtr pqPtr) (bupd_intro _)) (bupd_mono (by sep_perm)))
    · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
      prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (addrPtr, cap, pa, sa)) => _; prog_term; prog_term
      refine smWpBlk_bupd_pre ?_ (sm_blk81 L maxStackCap hc hpa hsa htry ht40 ht64)
      exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (sm_ab0_reclaim_64_72 (ab 0) addrPtr pqPtr) (bupd_intro _)) (bupd_mono (by sep_perm)))
  have h75 : (CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block addrCap addrPtr ∗ SmRo4f0 pl ∗
      SmAb0Post ab addrPtr pqPtr ∗ SmErrTail sretPtr tail40 tail64 ∗ ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 75
        [.int .w64 sretPtr, .int .w64 addrCap, .int .w64 errBox, .int .w64 pqCap] := by
    refine elim_cleanup pqCap pqPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
      exact Entails.trans (by sep_perm) h77
    · subst hcap; dsimp only [SmAb0Post]; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
      prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (pqPtr, cap, pa, sa)) => _; prog_term; prog_term
      exact Entails.trans (by dsimp only [SmAb0Post]; sep_perm) h77
  have h73 : (CleanupVecOwn m.Block ctCap ctPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block addrCap addrPtr ∗
      SmRo4f0 pl ∗ SmAb0Post ab addrPtr pqPtr ∗ SmErrTail sretPtr tail40 tail64 ∗ ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 73
        [.int .w64 sretPtr, .int .w64 addrCap, .int .w64 errBox, .int .w64 pqCap, .int .w64 ctCap, .int .w64 ctPtr] := by
    refine elim_cleanup ctCap ctPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
    · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
      exact Entails.trans (by sep_perm) h75
    · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
      prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (ctPtr, cap, pa, sa)) => _; prog_term; prog_term; exact Entails.trans (by sep_perm) h75
  refine elim_cleanup rkCap rkPtr (fun h0 => ?_) (fun cap h1 h63 hcap hnz _ => ?_)
  · prog_steps_block; prog_branch_true by exact l1_slt1_true h0
    exact Entails.trans (by sep_perm) h73
  · subst hcap; prog_steps_block; prog_branch_false by exact l1_slt1_false h1 h63
    prog_steps_block; prog_ext_call! (smExt_dealloc L dqSlice (rkPtr, cap, pa, sa)) => _; prog_term; prog_term; exact Entails.trans (by sep_perm) h73

/-! ## 3. Post-Loop Validation, Key Deserialization, & Success/Error Assembly (`B70..B115`) -/

private theorem sm_blk113 {ctBoxPtr ctBoxLen pqCap' pqLen' addrW0 addrW1 : BitVec 64}
    {rkPtr pqPtr' w8 w24 w32 : BitVec 64} {w40 cntV prevCnt : BitVec 32}
    {verByte : BitVec 8} {rkCapN pa sa : Nat} {pk : PublicKey} {ctBs pqBs : List (BitVec 8)}
    {optAddr : Option (List (BitVec 8))} {sretBs : List (BitVec 8)}
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : BitVec 8)
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs_pos : 1 ≤ bs.length) (hsretLen : sretBs.length = 120)
    (hpk32 : pk.bytes.toList = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
      p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
    (hmP : mallocPhysCost bs.length ≤ pa) (hmS : mallocSlotsCost bs.length ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost bs.length) (hsaOut : slotsOut ≤ sa - mallocSlotsCost bs.length)
    (h63 : rkCapN < 2 ^ 63) (hnzRk : rkPtr ≠ 0#64)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .ok {
      messageVersion := verByte >>> 4, senderRatchetKey := pk, counter := cntV,
      previousCounter := prevCnt, ciphertext := ctBs, pqRatchet := pqBs,
      addresses := optAddr, serialized := bs }) :
    (ptsToU32 (ab 0) .full (p7.zeroExtend 32) ∗ ptsToU32 (ab 0 + 4#64) .full (p8.zeroExtend 32) ∗
     ptsToU64 (ab 0 + 8#64) .full w8 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU32 (ab 0 + 20#64) .full cntV ∗
     ptsToU64 (ab 0 + 24#64) .full w24 ∗ ptsToU64 (ab 0 + 32#64) .full w32 ∗
     ptsToU32 (ab 0 + 40#64) .full w40 ∗ ptsToU32 (ab 0 + 44#64) .full prevCnt ∗
     ptsToU64 (ab 0 + 48#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
     ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rkCapN) ∗
     ptsToU64 (ab 0 + 64#64) .full addrW1 ∗ ptsToU64 (ab 0 + 72#64) .full pqPtr' ∗
     ptsToU64 (ab 0 + 80#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
     ptsToU8 (ab 0 + 88#64) .full p31 ∗ ptsToUninit (ab 0 + 89#64) 7 ∗
     ptsToU32 (ab 0 + 96#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
     ptsToU16 (ab 0 + 100#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗ ptsToUninit (ab 0 + 102#64) 2 ∗
     ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
     ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
     ptsToUninit (ab 0 + 111#64) 209 ∗ ptsToUninit (ab 1) 8 ∗
     (if rkCapN = 0 then emp else ptsToUninit rkPtr rkCapN ∗ m.Block rkPtr rkCapN) ∗
     BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗ PqReadyOwn m.Block pqCap' pqPtr' pqLen' pqBs ∗
     AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗ ptsTo sretPtr .full sretBs ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 113
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 addrW0, .int .w64 rkPtr, .int .w64 ctBoxPtr, .int .w64 pqCap',
       .int .w64 (verByte.zeroExtend 64), .int .w64 ctBoxLen, .int .w64 pqLen'] := by
  have hbs_ne0 : bs.length ≠ 0 := by omega
  refine bupd_blk_wrap ?_; sep_rw [sret120_split_ok hsretLen]; refine Entails.trans ?_ (bupd_intro _)
  rw [sret113_split_b114 sretPtr]
  prog_steps_block
  prog_ext_call! (smExt_boxClone L dqSlice (slicePtr, bs, pa, sa)) => (serPtr, serLen)
  · dsimp only; simp only [hbs_ne0, ↓reduceIte]; exact ⟨trivial, trivial, hbs_max, hc.slice_bd, hmP, hmS⟩
  dsimp only; simp only [hbs_ne0, ↓reduceIte]
  have hserPeek : BoxSliceRetOwn m.Block serPtr serLen bs ⊢ ⌜serPtr ≠ 0#64⌝ ∗ BoxSliceRetOwn m.Block serPtr serLen bs := by
    unfold BoxSliceRetOwn; refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.1 (pure_sepConj_intro_left h Entails.rfl)
  sep_rw [hserPeek]; refine pure_sepConj_elim_left fun hserNz => ?_
  prog_steps_block
  prog_branch_false by exact beq_eq_false_iff_ne.mpr hserNz
  have hov : (ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
      ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) =
      (ptsToU32 (ab 0 + 104#64) .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
       ptsTo (ab 0 + 108#64) .full [p4, p5, p6]) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (pk32_0_6_overlap (ab 0 + 104#64) p0 p1 p2 p3 p4 p5 p6).symm
  sep_rw [hov]; prog_steps_block
  have hov2 : (ptsToU32 (ab 0 + 104#64) .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
      ptsTo (ab 0 + 108#64) .full [p4, p5, p6]) =
      (ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
       ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using pk32_0_6_overlap (ab 0 + 104#64) p0 p1 p2 p3 p4 p5 p6
  sep_rw [hov2]; prog_steps_block
  have hovS : (ptsTo (sretPtr + 56#64) .full (Val.encodeLE .w32 (.int .w32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0))) ∗
      ptsToUninit (sretPtr + 60#64) 3) ⊢ |==> (ptsTo (sretPtr + 56#64) .full [p0, p1, p2] ∗ ptsToUninit (sretPtr + 59#64) 4) := by
    simpa only [ptsToU32, Val.encodeLE, Val.asInt, ↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd] using sm_pk_overlap_bupd (sretPtr + 56#64) p0 p1 p2 p3
  refine bupd_store_wrap ?_; sep_rw [hovS]; refine Entails.trans ?_ (bupd_intro _)
  prog_steps_block
  have hreclaim : (ptsToU32 (ab 0) .full (p7.zeroExtend 32) ∗ ptsToU32 (ab 0 + 4#64) .full (p8.zeroExtend 32) ∗
      ptsToU64 (ab 0 + 8#64) .full w8 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU32 (ab 0 + 20#64) .full cntV ∗
      ptsToU64 (ab 0 + 24#64) .full w24 ∗ ptsToU64 (ab 0 + 32#64) .full w32 ∗
      ptsToU32 (ab 0 + 40#64) .full w40 ∗ ptsToU32 (ab 0 + 44#64) .full prevCnt ∗
      ptsToU64 (ab 0 + 48#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rkCapN) ∗
      ptsToU64 (ab 0 + 64#64) .full addrW1 ∗ ptsToU64 (ab 0 + 72#64) .full pqPtr' ∗
      ptsToU64 (ab 0 + 80#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
      ptsToU8 (ab 0 + 88#64) .full p31 ∗ ptsToUninit (ab 0 + 89#64) 7 ∗
      ptsToU32 (ab 0 + 96#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
      ptsToU16 (ab 0 + 100#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗ ptsToUninit (ab 0 + 102#64) 2 ∗
      ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
      ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
      ptsToUninit (ab 0 + 111#64) 209) ⊢ |==> ptsToUninit (ab 0) 320 := by
    rw [ptsToUninit_add (addr := ab 0 + 111#64) (m := 1) (n := 208) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm)
      (bupd_join_u (ab0_reclaim_b91_head (ab 0) w8 w24 w32 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) (BitVec.ofNat 64 rkCapN) (p7.zeroExtend 32) (p8.zeroExtend 32) cntV w40 prevCnt)
        (bupd_join_u (bupd_u64 (ab 0 + 64#64) addrW1)
          (bupd_join_u (bupd_u64 (ab 0 + 72#64) pqPtr')
            (bupd_join_u (ab0_reclaim_b90_pk (ab 0) (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) p31 (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) (Arm64.word16OfBytesLE [p13, p14] 0) p0 p1 p2)
              (bupd_intro (ptsToUninit (ab 0 + 112#64) 208))))))
  have hpack_sm : (PqReadyOwn m.Block pqCap' pqPtr' pqLen' pqBs ∗
      ptsToU64 sretPtr .full pqCap' ∗ ptsToU64 (sretPtr + 8#64) .full pqPtr' ∗ ptsToU64 (sretPtr + 0x10#64) .full pqLen' ∗
      ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗ ptsToU64 (sretPtr + 0x20#64) .full ctBoxLen ∗
      ptsToU64 (sretPtr + 0x28#64) .full serPtr ∗ ptsToU64 (sretPtr + 0x30#64) .full serLen ∗
      BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗ BoxSliceRetOwn m.Block serPtr serLen bs ∗
      ptsTo (sretPtr + 0x38#64) .full [p0, p1, p2] ∗
      ptsToU32 (sretPtr + 0x3b#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
      ptsToU8 (sretPtr + 0x3f#64) .full p7 ∗ ptsToU8 (sretPtr + 0x40#64) .full p8 ∗
      ptsToU32 (sretPtr + 0x41#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
      ptsToU16 (sretPtr + 0x45#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
      ptsToU64 (sretPtr + 0x47#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
      ptsToU64 (sretPtr + 0x4f#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
      ptsToU8 (sretPtr + 0x57#64) .full p31 ∗
      ptsToU64 (sretPtr + 0x58#64) .full addrW0 ∗ ptsToU64 (sretPtr + 0x60#64) .full addrW1 ∗
      AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
      ptsToU64 (sretPtr + 0x68#64) .full ((prevCnt.zeroExtend 64 <<< 32) ||| cntV.zeroExtend 64) ∗
      ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) ∗
      ptsTo (sretPtr + 0x71#64) .full (sretBs.drop 113)) ⊢
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) := by
    rw [htry]; dsimp only [SmTryFromResOwn]
    have hpk := pk32_join (sretPtr + 0x38#64) pk p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
      (add_off_bd (spF := sretPtr) (off := 0x38) (sz := 32) (by have := hc.sret_bd; omega)) hpk32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpk
    have h68 : ptsToU64 (sretPtr + 0x68#64) .full ((prevCnt.zeroExtend 64 <<< 32) ||| cntV.zeroExtend 64) =
        (ptsToU32 (sretPtr + 0x68#64) .full cntV ∗ ptsToU32 (sretPtr + 0x6c#64) .full prevCnt) := by
      rw [← CodecsWireMsg6.ptsToU32_pair_eq_u64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h68]
    have hpm := pack_signalMessageOwn m.Block (sretPtr := sretPtr) (pqCap' := pqCap') (pqPtr' := pqPtr')
      (pqLen' := pqLen') (ctBoxPtr := ctBoxPtr) (ctBoxLen := ctBoxLen) (serPtr := serPtr) (serLen := serLen)
      (addrW0 := addrW0) (addrW1 := addrW1) (verByte := verByte) (pk := pk) (cnt := cntV) (prevCnt := prevCnt)
      (ctBs := ctBs) (pqBs := pqBs) (bs := bs) (pad7 := sretBs.drop 113) (addrs := optAddr)
      hc.sret_bd (by simp [hsretLen])
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hpk) ?_)
    exact Entails.trans (by sep_perm) hpm
  have htrV : (BitVec.zeroExtend 64 (((verByte.zeroExtend 64).truncate 32) >>> 4)).truncate 8 = verByte >>> 4 := by
    bv_solve
  have horC : (cntV.zeroExtend 64 &&& 4294967295#64) ||| (prevCnt.zeroExtend 64 <<< 32) =
      (prevCnt.zeroExtend 64 <<< 32) ||| cntV.zeroExtend 64 := by bv_solve
  have hp8z : ∀ b : BitVec 8, (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)).truncate 8 = b := fun b => by bv_solve
  by_cases hrk0 : rkCapN = 0
  · subst hrk0; simp only [↓reduceIte]; prog_branch_true by decide
    refine smWpBlk_bupd_pre ?_ (sm_blk83 hc hpaOut hsaOut)
    refine Entails.trans (by sep_perm) (Entails.trans (bupd_pair hreclaim (bupd_intro _)) (bupd_mono ?_))
    simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte, htrV, horC, hp8z]
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8] at hpack_sm
    sep_rw [hpack_sm]; sep_frame
  · simp only [hrk0, ↓reduceIte]
    have hne : (BitVec.ofNat 64 rkCapN == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hrk0 ht
    prog_branch_false by exact hne
    prog_steps_block
    refine smWpBlk_bupd_pre ?_ (sm_blk109 L rkCapN hc hpaOut hsaOut hnzRk)
    refine Entails.trans (by sep_perm) (Entails.trans (bupd_pair hreclaim (bupd_intro _)) (bupd_mono ?_))
    simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte, htrV, horC, hp8z]
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8] at hpack_sm
    sep_rw [hpack_sm]; sep_frame

private abbrev SmB85Head (ab : AllocaId → BitVec 64) (w8 w24 w32 : BitVec 64)
    (w20 w40 w44 w48 : BitVec 32) (rkCapN : Nat) (addrPtr pqPtr : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
  ptsToU32 (ab 0 + 20#64) .full w20 ∗ ptsToU64 (ab 0 + 24#64) .full w24 ∗ ptsToU64 (ab 0 + 32#64) .full w32 ∗
  ptsToU32 (ab 0 + 40#64) .full w40 ∗ ptsToU32 (ab 0 + 44#64) .full w44 ∗ ptsToU32 (ab 0 + 48#64) .full w48 ∗
  ptsToUninit (ab 0 + 52#64) 4 ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rkCapN) ∗
  ptsToU64 (ab 0 + 64#64) .full addrPtr ∗ ptsToU64 (ab 0 + 72#64) .full pqPtr

private theorem sm_blk99 {rkPtr addrCap pqCap ctCap ctPtr byteArg baseWord : BitVec 64}
    (addrPtr pqPtr w8 w24 w32 : BitVec 64) (w20 w40 w44 w48 : BitVec 32)
    {rkCapN pa sa tag : Nat} {e : SignalProtocolError} {sretBs : List (BitVec 8)} {R152 : SepProp}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error e) (hsretLen : sretBs.length = 120)
    (h63 : rkCapN < 2 ^ 63) (hnzRk : rkPtr ≠ 0#64)
    (hR : R152 ⊢ |==> ptsToUninit (ab 0 + 80#64) 240)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr e) :
    (R152 ∗ SmB85Head ab w8 w24 w32 w20 w40 w44 w48 rkCapN addrPtr pqPtr ∗ ptsToUninit (ab 1) 8 ∗
     (if rkCapN = 0 then emp else ptsToUninit rkPtr rkCapN ∗ m.Block rkPtr rkCapN) ∗
     CleanupVecOwn m.Block addrCap addrPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block ctCap ctPtr ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 99
      [.int .w64 (BitVec.ofNat 64 rkCapN), .int .w64 byteArg, .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag),
       .int .w64 baseWord, .int .w64 sretPtr, .int .w64 addrCap, .int .w64 rkPtr, .int .w64 pqCap,
       .int .w64 ctCap, .int .w64 ctPtr] := by
  dsimp only [SmB85Head]; prog_enter; prog_pure_n 5
  refine bupd_store_wrap ?_
  sep_rw [sret120_split_err8 hsretLen, ab0_reclaim_b85_head (ab 0) w8 w24 w32 (BitVec.ofNat 64 rkCapN) w20 w40 w44 w48, hR]
  refine Entails.trans ?_ (bupd_intro _)
  prog_steps_block
  refine Entails.trans ?_ (sm_blk100 L addrPtr pqPtr hc hpa hsa rfl h63 hnzRk)
  have hpk := pack_sret_err_w64 (block := m.Block) (sretPtr := sretPtr) (tag := tag)
    (payloadW := byteArg ||| (baseWord &&& 0xff#64))
    (tail32 := (sretBs.drop 24).take 32) (tail64 := sretBs.drop 56) (err := e)
    hc.sret_bd hcopy hne23 hnd (by simp [hsretLen]) (by simp [hsretLen])
  rw [htry]; dsimp only [SmTryFromResOwn, SmAb0Post]
  simp only [Val.encodeLE, Val.as64]
  dsimp only [ptsToU64] at hpk; sep_rw [hpk]; sep_frame

private theorem sm_blk86_err {rkPtr addrCap pqCap ctCap ctPtr addrPtr pqPtr w8 w24 w32 : BitVec 64}
    {w20 w40 w44 w48 : BitVec 32} {rkCapN pa sa : Nat} {e : SignalProtocolError} {rkBs sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (hdeser : PublicKey.deserialize rkBs = .error e)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error e)
    (hsretLen : sretBs.length = 120) (h63 : rkCapN < 2 ^ 63) (hnzRk : rkPtr ≠ 0#64) :
    (SmB85Head ab w8 w24 w32 w20 w40 w44 w48 rkCapN addrPtr pqPtr ∗
     ptsToUninit (ab 0 + 80#64) 72 ∗ CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error e) ∗
     ptsToUninit (ab 0 + 192#64) 128 ∗ ptsToUninit (ab 1) 8 ∗
     (if rkCapN = 0 then emp else ptsToUninit rkPtr rkCapN ∗ m.Block rkPtr rkCapN) ∗
     CleanupVecOwn m.Block addrCap addrPtr ∗ CleanupVecOwn m.Block pqCap pqPtr ∗ CleanupVecOwn m.Block ctCap ctPtr ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 86
      [.int .w64 sretPtr, .int .w64 addrCap, .int .w64 rkPtr, .int .w64 pqCap, .int .w64 ctCap, .int .w64 ctPtr] := by
  dsimp only [SmB85Head]
  rcases deserialize_err_cases hdeser with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · -- .noKeyTypeIdentifier (tag 0 at +160 -> B87 -> B88 -> B99 -> B100)
    have hcu : CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error .noKeyTypeIdentifier) ⊢
        ∃ₛ pad7 tail24 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
          ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
          ptsToU8 (ab 0 + 160#64) .full 0#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (ab 0 + 168#64) .full tail24 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail24 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail24)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsToU64 (ab 0 + 152#64 + 8#64) .full 0#64 =
          (ptsToU8 (ab 0 + 160#64) .full 0#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU8]
        rw [show leBytes64 0#64 = [0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
        simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 160#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
      sep_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    sep_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail24 => pure_sepConj_elim_left fun ⟨_, hp7, ht24⟩ => ?_
    prog_steps_block; prog_branch_false by decide
    prog_steps_block; prog_enter
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch arm64V4Arch .erased smProg (smExt L dqSlice) {} (fun o _ => onExit o)) fun v hv => ?_
    cases v with
    | int w u =>
      cases w with
      | w64 =>
        prog_steps_block
        have hr152 : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
            ptsToU8 (ab 0 + 160#64) .full 0#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            ptsTo (ab 0 + 168#64) .full tail24 ∗ ptsToUninit (ab 0 + 80#64) 72 ∗ ptsToUninit (ab 0 + 192#64) 128) ⊢
            |==> ptsToUninit (ab 0 + 80#64) 240 :=
          Entails.trans (by sep_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 80#64) 72))
            (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 152#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 153#64) hp7)
              (bupd_join_u (bupd_u8 (ab 0 + 160#64) 0#8) (bupd_join_u (bupd_u (a := ab 0 + 161#64) (bs := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (n := 7) rfl) (bupd_u (a := ab 0 + 168#64) ht24)))))
              (bupd_intro (ptsToUninit (ab 0 + 192#64) 128))))
        have htag : (0x8000000000000007#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 7 := by decide
        rw [htag]
        refine Entails.trans ?_ (sm_blk99 L addrPtr pqPtr w8 w24 w32 w20 w40 w44 w48 hc hpa hsa htry hsretLen h63 hnzRk hr152 (by decide) (by decide) (smNonDup_curve_err hdeser))
        dsimp only [SmB85Head]; sep_perm
      | _ => simp [Val.ty] at hv
    | _ => simp [Val.ty] at hv
  · -- .badKeyType t (tag 1 at +160 -> B87 -> B97 -> B99 -> B100)
    have hcu : CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error (.badKeyType t)) ⊢
        ∃ₛ pad7 tail30 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
          ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
          ptsToU8 (ab 0 + 160#64) .full 1#8 ∗ ptsToU8 (ab 0 + 161#64) .full t ∗
          ptsTo (ab 0 + 162#64) .full tail30 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail30 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail30)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsTo (ab 0 + 152#64 + 8#64) .full [1#8, t] =
          (ptsToU8 (ab 0 + 160#64) .full 1#8 ∗ ptsToU8 (ab 0 + 161#64) .full t) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU8]
        simpa only [List.cons_append, List.nil_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 160#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp)
      sep_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    sep_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail30 => pure_sepConj_elim_left fun ⟨_, hp7, ht30⟩ => ?_
    prog_steps_block; prog_steps_block; prog_steps_block
    have hr152 : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
        ptsToU8 (ab 0 + 160#64) .full 1#8 ∗ ptsToU8 (ab 0 + 161#64) .full t ∗
        ptsTo (ab 0 + 162#64) .full tail30 ∗ ptsToUninit (ab 0 + 80#64) 72 ∗ ptsToUninit (ab 0 + 192#64) 128) ⊢
        |==> ptsToUninit (ab 0 + 80#64) 240 :=
      Entails.trans (by sep_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 80#64) 72))
        (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 152#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 153#64) hp7)
          (bupd_join_u (bupd_u8 (ab 0 + 160#64) 1#8) (bupd_join_u (bupd_u8 (ab 0 + 161#64) t) (bupd_u (a := ab 0 + 162#64) ht30)))))
          (bupd_intro (ptsToUninit (ab 0 + 192#64) 128))))
    have htag : (0x8000000000000002#64 + 6#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 8 := by decide
    rw [htag]
    refine Entails.trans ?_ (sm_blk99 L addrPtr pqPtr w8 w24 w32 w20 w40 w44 w48 hc hpa hsa htry hsretLen h63 hnzRk hr152 (by decide) (by decide) (smNonDup_curve_err hdeser))
    dsimp only [SmB85Head]; sep_perm
  · -- .badKeyLength n (tag 2 at +160 -> B94 -> B95 -> B99 -> B100)
    have hcu : CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error (.badKeyLength n)) ⊢
        ∃ₛ pad7 tail16 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
          ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
          ptsToU8 (ab 0 + 160#64) .full 2#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab 0 + 176#64) .full tail16 := by
      dsimp only [CurvePubKeyResultOwn]
      refine sepExists_elim fun pad7 => sepExists_elim fun tail16 => pure_sepConj_elim_left fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16)
      refine pure_sepConj_intro_left h ?_
      have h8 : ptsToU64 (ab 0 + 152#64 + 8#64) .full 2#64 =
          (ptsToU8 (ab 0 + 160#64) .full 2#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU8]
        rw [show leBytes64 2#64 = [2#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
        simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 160#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
      sep_rw [h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    sep_rw [hcu]; simp only [sepExists_sepConj_left, sepConj_assoc]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, hp7, ht16⟩ => ?_
    prog_steps_block; prog_steps_block; prog_steps_block
    have hr152 : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 153#64) .full pad7 ∗
        ptsToU8 (ab 0 + 160#64) .full 2#8 ∗ ptsTo (ab 0 + 161#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab 0 + 176#64) .full tail16 ∗
        ptsToUninit (ab 0 + 80#64) 72 ∗ ptsToUninit (ab 0 + 192#64) 128) ⊢ |==> ptsToUninit (ab 0 + 80#64) 240 :=
      Entails.trans (by sep_perm) (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 80#64) 72))
        (bupd_join_u (bupd_join_u (bupd_u8 (ab 0 + 152#64) 1#8) (bupd_join_u (bupd_u (a := ab 0 + 153#64) hp7)
          (bupd_join_u (bupd_u8 (ab 0 + 160#64) 2#8) (bupd_join_u (bupd_u (a := ab 0 + 161#64) (bs := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (n := 7) rfl)
            (bupd_join_u (bupd_u64 (ab 0 + 168#64) (BitVec.ofNat 64 n)) (bupd_u (a := ab 0 + 176#64) ht16)))))) (bupd_intro (ptsToUninit (ab 0 + 192#64) 128))))
    have htag : (0x8000000000000002#64 + 7#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 9 := by decide
    rw [htag]
    refine Entails.trans ?_ (sm_blk99 L addrPtr pqPtr w8 w24 w32 w20 w40 w44 w48 hc hpa hsa htry hsretLen h63 hnzRk hr152 (by decide) (by decide) (smNonDup_curve_err hdeser))
    dsimp only [SmB85Head]; sep_perm

private theorem sm_blk70_err {errBox : BitVec 64} {verByte : BitVec 8} (maxStackCap : Nat) {pa sa : Nat}
    {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (herrNz : errBox ≠ 0#64) (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
     ptsToUninit (ab 0 + 264#64) 56 ∗ ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
     ProstDecodeErrorBoxOwn m.Block maxStackCap errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 70
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 errBox, .int .w64 (verByte.zeroExtend 64)] := by
  unfold SmProtoFieldsOwn
  sep_rw [optVecU8_to_words m.Block (ab 0 + 152#64) pm.ratchetKey]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun rkC => sepExists_elim fun rkP => sepExists_elim fun rkL => pure_sepConj_elim_left fun _ => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 176#64) pm.ciphertext]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun ctC => sepExists_elim fun ctP => sepExists_elim fun ctL => pure_sepConj_elim_left fun _ => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 200#64) pm.pqRatchet]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun pqC => sepExists_elim fun pqP => sepExists_elim fun pqL => pure_sepConj_elim_left fun _ => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 224#64) pm.addresses]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun adC => sepExists_elim fun adP => sepExists_elim fun adL => pure_sepConj_elim_left fun _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step B70 up to op 21 (.store .w64 at ab0 + 64), where bupd_store_wrap fires!
  prog_enter; prog_steps 17
  rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 88) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 80) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 72) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine bupd_store_wrap ?_
  sep_rw [ab0_reclaim_b70_tail (ab 0) rkC rkP rkL ctC ctP ctL pqC pqP pqL adC adP adL pm.counter pm.previousCounter,
          sret120_split_err0 hsretLen,
          optVecHeapOwn_to_cleanup m.Block rkC rkP pm.ratchetKey,
          optVecHeapOwn_to_cleanup m.Block ctC ctP pm.ciphertext,
          optVecHeapOwn_to_cleanup m.Block pqC pqP pm.pqRatchet,
          optVecHeapOwn_to_cleanup m.Block adC adP pm.addresses]
  refine Entails.trans ?_ (bupd_intro _)
  prog_steps_block
  prog_branch_false by exact beq_eq_false_iff_ne.mpr herrNz
  refine Entails.trans ?_ (sm_err_cleanup_71 L adP pqP maxStackCap (tail40 := (sretBs.drop 16).take 40) (tail64 := sretBs.drop 56) hc hpa hsa htry (by simp [hsretLen]) (by simp [hsretLen]))
  dsimp only [SmAb0Post, SmErrTail]; simp only [Val.encodeLE, Val.as64]
  dsimp only [ptsToU64]; sep_frame

private theorem sepEx_pull {α : Type _} {P : α → SepProp} {Q R : SepProp}
    (h : ∀ x, (P x ∗ Q) ⊢ R) : (sepExists P ∗ Q) ⊢ R := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem sepPure2_pull {p : Prop} {A Q R : SepProp}
    (h : p → (A ∗ Q) ⊢ R) : ((⌜p⌝ ∗ A) ∗ Q) ⊢ R := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem sm_ro4f0_pack (sretPtr : BitVec 64) (sretBs : List (BitVec 8))
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hsretLen : sretBs.length = 120) :
    (ptsTo sretPtr .full (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))) 0))) ∗
     ptsTo (sretPtr + 16#64) .full ((sretBs.drop 16).take 40) ∗
     ptsTo (sretPtr + 56#64) .full (sretBs.drop 56)) ⊢
    SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) := by
  have hpack := pack_sret_err_q0_payload (block := m.Block) (sretPtr := sretPtr)
    (tag := ro16SpeTag cst16_off4f0Atom) (payloadK := []) (tailRest := (sretBs.drop 16).take 40)
    (tail64 := sretBs.drop 56) (err := .invalidProtobufEncoding)
    hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by simp [hsretLen]) (by simp [hsretLen])
  simp only [List.length_nil, BitVec.add_zero, AtomSep.ptsTo_nil, ptsToU128] at hpack
  exact Entails.trans (by sep_perm) hpack

private theorem sm_blk92 {rkP ctP adC adP adL pqC pqP pqL : BitVec 64} {w40 cntV prevV prevCnt : BitVec 32}
    {verByte : BitVec 8} {rkCapN ctCapN pa sa : Nat} {pk : PublicKey} {ctBs sretBs : List (BitVec 8)}
    {optPq optAddr : Option (List (BitVec 8))}
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : BitVec 8)
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ) (hbs_pos : 1 ≤ bs.length)
    (hsretLen : sretBs.length = 120)
    (hpk32 : pk.bytes.toList = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
                                p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
    (hct_le : ctBs.length ≤ bs.length) (hctLe : ctBs.length ≤ ctCapN) (hct63 : ctCapN < 2 ^ 63)
    (hnzCt : ctP ≠ 0#64) (hbdCt : ctP.toNat + ctCapN ≤ 2 ^ 64)
    (hrk63 : rkCapN < 2 ^ 63) (hnzRk : rkP ≠ 0#64)
    (hpqL : ∀ q, optPq = some q → pqL = BitVec.ofNat 64 q.length)
    (hadL : ∀ a, optAddr = some a → adL = BitVec.ofNat 64 a.length)
    (had_le : ∀ a, optAddr = some a → a.length ≤ bs.length)
    (hpaOk : smPostPhys bs.length + physOut ≤ pa) (hsaOk : smPostSlots + slotsOut ≤ sa)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .ok {
      messageVersion := verByte >>> 4, senderRatchetKey := pk, counter := cntV, previousCounter := prevCnt,
      ciphertext := ctBs, pqRatchet := optPq.getD [], addresses := optAddr, serialized := bs }) :
    (ptsToU32 (ab 0) .full (p7.zeroExtend 32) ∗ ptsToU32 (ab 0 + 4#64) .full (p8.zeroExtend 32) ∗
     ptsToU64 (ab 0 + 8#64) .full adL ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
     ptsToU32 (ab 0 + 20#64) .full cntV ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ctBs.length) ∗
     ptsToU64 (ab 0 + 32#64) .full pqL ∗ ptsToU32 (ab 0 + 40#64) .full w40 ∗
     ptsToU32 (ab 0 + 44#64) .full prevV ∗
     ptsToU64 (ab 0 + 48#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
     ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rkCapN) ∗
     ptsToU64 (ab 0 + 64#64) .full adP ∗ ptsToU64 (ab 0 + 72#64) .full pqP ∗
     ptsToU64 (ab 0 + 80#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
     ptsToU8 (ab 0 + 88#64) .full p31 ∗ ptsToUninit (ab 0 + 89#64) 7 ∗
     ptsToU32 (ab 0 + 96#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
     ptsToU16 (ab 0 + 100#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗ ptsToUninit (ab 0 + 102#64) 2 ∗
     ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
     ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
     ptsToUninit (ab 0 + 111#64) 1 ∗ ptsToUninit (ab 0 + 112#64) 40 ∗
     ptsToU64 (ab 0 + 152#64) .full 0x8000000000000002#64 ∗ ptsToUninit (ab 0 + 160#64) 40 ∗
     ptsToUninit (ab 0 + 200#64) 120 ∗ ptsToUninit (ab 1) 8 ∗
     (if rkCapN = 0 then emp else ptsToUninit rkP rkCapN ∗ m.Block rkP rkCapN) ∗
     (if ctCapN = 0 then emp else ptsTo ctP .full ctBs ∗ ptsToUninit (ctP + BitVec.ofNat 64 ctBs.length) (ctCapN - ctBs.length) ∗ m.Block ctP ctCapN) ∗
     OptVecHeapOwn m.Block pqC pqP optPq ∗ OptVecHeapOwn m.Block adC adP optAddr ∗
     ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 92
      [.int .w64 (prevCnt.zeroExtend 64), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
       .int .w64 slicePtr, .int .w64 adC, .int .w64 rkP, .int .w64 pqC,
       .int .w64 (verByte.zeroExtend 64), .int .w64 (BitVec.ofNat 64 ctCapN), .int .w64 ctP] := by
  prog_enter; prog_steps 1
  refine bupd_store_wrap ?_
  sep_rw [bupd_u32 (ab 0 + 44#64) prevV]; refine Entails.trans ?_ (bupd_intro _)
  prog_steps_block
  prog_materialize (ab 0 + 160#64); intro pad40_3 hpad40_3
  have hspe3 := pack_spe_copy2_at m.Block (ptr := ab 0 + 152#64) (pad40 := pad40_3) (add_off_bd (by have := hc.ab0; omega)) hpad40_3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe3
  sep_rw [hspe3]
  prog_ext_call! (smExt_dropSpe L dqSlice (ab 0 + 152#64, .copy 2 pad40_3, pa, sa)) => _rSpe3
  rw [ptsToUninit_add (addr := ab 0 + 112#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 112#64 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ab 0 + 112#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  have hctVec := repack_vec_from_parts m.Block (hdr := ab 0 + 112#64) (cap := ctCapN) (bs := ctBs)
    (add_off_bd (by have := hc.ab0; omega)) rfl rfl hctLe hct63 hnzCt hbdCt
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hctVec
  have ⟨hctMax, hctP, hctS⟩ := vecIntoBoxed_cost_bounds hct_le hc.bs_lt
  have hsmPost : smPostPhys bs.length = 3 * CodecsProstSpecs.bytesMergeStepPhys bs.length ∧ smPostSlots = 104 := ⟨rfl, rfl⟩
  simp only [Val.encodeLE, Val.as64]; sep_rw [hctVec]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (xs := [ab 0 + 112#64]) (smProg.fns 23 |> fun _ => rfl)
    (smExt_vecBox L dqSlice (ab 0 + 112#64, ctBs, pa, sa)) rfl rfl
  · dsimp only [abiGprPre, smVecBoxS, vecIntoBoxedSliceBudgetSpec]
    have hpre : (RustVecU8Own m.Block (ab 0 + 112#64) .full ctBs ∗ m.Heap pa sa) ⊢
        (⌜ab 0 + 112#64 = ab 0 + 112#64 ∧ ctBs.length ≤ MAX_MALLOC_REQ ∧
          vecIntoBoxedPhysCost ctBs ≤ pa ∧ vecIntoBoxedSlotsCost ctBs ≤ sa⌝ ∗
         RustVecU8Own m.Block (ab 0 + 112#64) .full ctBs ∗ m.Heap pa sa) :=
      pure_sepConj_intro_left ⟨rfl, by omega, by omega, by omega⟩ Entails.rfl
    sep_rw [hpre]; sep_frame; exact Entails.rfl
  intro ctBoxPtr ctBoxLen
  dsimp only [abiGprPost, smVecBoxS, vecIntoBoxedSliceBudgetSpec]
  refine sepEx_pull fun pa1 => sepEx_pull fun sa1 => sepPure2_pull fun ⟨hpa1, hsa1⟩ => ?_
  prog_steps_block
  sep_rw [optVecHeap_to_pqReady m.Block pqC pqP pqL optPq hpqL]
  cases had : optAddr with
  | none =>
    rw [had] at htry
    sep_rw [show OptVecHeapOwn m.Block adC adP none = (⌜adC = vecNoneNicheWord⌝ ∗ emp) from rfl]
    refine pure_sepConj_elim_left fun hadEq => ?_; subst hadEq
    rw [ite_eq_left (c := (vecNoneNicheWord + 1#64 == 0#64) = true) (by decide)]; prog_steps_block
    have hjoin209 : (ptsToUninit (ab 0 + 111#64) 1 ∗ ptsToUninit (ab 0 + 112#64) 24 ∗
        ptsToUninit (ab 0 + 136#64) 16 ∗ ptsToUninit (ab 0 + 152#64) 48 ∗
        ptsToUninit (ab 0 + 200#64) 120) = ptsToUninit (ab 0 + 111#64) 209 := by
      rw [ptsToUninit_add (addr := ab 0 + 111#64) (m := 1) (n := 208) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64) (m := 24) (n := 184) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64 + 24#64) (m := 16) (n := 168) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64 + 24#64 + 16#64) (m := 48) (n := 120) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hmP : mallocPhysCost bs.length ≤ pa1 := by have := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length); omega
    have hmS : mallocSlotsCost bs.length ≤ sa1 := by have := mallocSlotsCost_le_32 bs.length; omega
    have hpaOut : physOut ≤ pa1 - mallocPhysCost bs.length := by have := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length); omega
    have hsaOut : slotsOut ≤ sa1 - mallocSlotsCost bs.length := by have := mallocSlotsCost_le_32 bs.length; omega
    refine Entails.trans ?_ (sm_blk113 L (w8 := adL) (w24 := BitVec.ofNat 64 ctBs.length) (w32 := pqL) (w40 := w40)
      (addrW1 := adP) (pqPtr' := if (pqC + 1#64 != 0#64) = true then pqP else 1#64)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 hc hbs_max hbs_pos hsretLen hpk32
      hmP hmS hpaOut hsaOut hrk63 hnzRk htry)
    sep_rw [hjoin209, addrReadyOwn_none m.Block adP]
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]; sep_frame
  | some addrBs =>
    rw [had] at htry; have hadL_eq := hadL addrBs had; subst hadL_eq
    have had_le' : addrBs.length ≤ bs.length := had_le addrBs had
    sep_rw [show OptVecHeapOwn m.Block adC adP (some addrBs) = _ from rfl]
    refine sepEx_pull fun adCapN => sepPure2_pull fun ⟨hadCapW, hadLe, had63, hnzAd, hbdAd⟩ => ?_; subst hadCapW
    rw [ite_eq_right (c := (BitVec.ofNat 64 adCapN + 1#64 == 0#64) = true) (by rw [beq_iff_eq]; bv_omega)]
    rw [ptsToUninit_add (addr := ab 0 + 152#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := ab 0 + 152#64 + 8#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := ab 0 + 152#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
    have hadVec := repack_vec_from_parts m.Block (hdr := ab 0 + 152#64) (cap := adCapN) (bs := addrBs)
      (add_off_bd (by have := hc.ab0; omega)) rfl rfl hadLe had63 hnzAd hbdAd
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hadVec
    have ⟨hadMax, hadP, hadS⟩ := vecIntoBoxed_cost_bounds had_le' hc.bs_lt
    simp only [Val.encodeLE, Val.as64]; sep_rw [hadVec]
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (xs := [ab 0 + 152#64]) (smProg.fns 23 |> fun _ => rfl)
      (smExt_vecBox L dqSlice (ab 0 + 152#64, addrBs, pa1, sa1)) rfl rfl
    · dsimp only [abiGprPre, smVecBoxS, vecIntoBoxedSliceBudgetSpec]
      have hpre : (RustVecU8Own m.Block (ab 0 + 152#64) .full addrBs ∗ m.Heap pa1 sa1) ⊢
          (⌜ab 0 + 152#64 = ab 0 + 152#64 ∧ addrBs.length ≤ MAX_MALLOC_REQ ∧
            vecIntoBoxedPhysCost addrBs ≤ pa1 ∧ vecIntoBoxedSlotsCost addrBs ≤ sa1⌝ ∗
           RustVecU8Own m.Block (ab 0 + 152#64) .full addrBs ∗ m.Heap pa1 sa1) :=
        pure_sepConj_intro_left ⟨rfl, by omega, by omega, by omega⟩ Entails.rfl
      sep_rw [hpre]; sep_frame; exact Entails.rfl
    intro adBoxPtr adBoxLen
    dsimp only [abiGprPost, smVecBoxS, vecIntoBoxedSliceBudgetSpec]
    refine sepEx_pull fun pa2 => sepEx_pull fun sa2 => sepPure2_pull fun ⟨hpa2, hsa2⟩ => ?_
    prog_steps_block
    have hjoin209 : (ptsToUninit (ab 0 + 111#64) 1 ∗ ptsToUninit (ab 0 + 112#64) 24 ∗
        ptsToUninit (ab 0 + 136#64) 16 ∗ ptsToUninit (ab 0 + 152#64) 24 ∗
        ptsToUninit (ab 0 + 176#64) 24 ∗ ptsToUninit (ab 0 + 200#64) 120) = ptsToUninit (ab 0 + 111#64) 209 := by
      rw [ptsToUninit_add (addr := ab 0 + 111#64) (m := 1) (n := 208) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64) (m := 24) (n := 184) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64 + 24#64) (m := 16) (n := 168) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64 + 24#64 + 16#64) (m := 24) (n := 144) (by decide),
          ptsToUninit_add (addr := ab 0 + 111#64 + 1#64 + 24#64 + 16#64 + 24#64) (m := 24) (n := 120) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hmP : mallocPhysCost bs.length ≤ pa2 := by have := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length); omega
    have hmS : mallocSlotsCost bs.length ≤ sa2 := by have := mallocSlotsCost_le_32 bs.length; omega
    have hpaOut : physOut ≤ pa2 - mallocPhysCost bs.length := by have := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length); omega
    have hsaOut : slotsOut ≤ sa2 - mallocSlotsCost bs.length := by have := mallocSlotsCost_le_32 bs.length; omega
    refine Entails.trans ?_ (sm_blk113 L (w8 := BitVec.ofNat 64 addrBs.length) (w24 := BitVec.ofNat 64 ctBs.length)
      (w32 := pqL) (w40 := w40) (addrW1 := adBoxLen) (pqPtr' := if (pqC + 1#64 != 0#64) = true then pqP else 1#64)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 hc hbs_max hbs_pos hsretLen hpk32
      hmP hmS hpaOut hsaOut hrk63 hnzRk htry)
    sep_rw [hjoin209, addrReadyOwn_some m.Block adBoxPtr adBoxLen addrBs]
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]; sep_frame

private theorem sm_blk70_ok {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pm)
    (hbnd : SmFieldsBounded bs.length pm)
    (hpaOk : smPostPhys bs.length + physOut ≤ pa) (hsaOk : smPostSlots + slotsOut ≤ sa)
    (hsretLen : sretBs.length = 120) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
     ptsToUninit (ab 0 + 264#64) 56 ∗ ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
    smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 70
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
       .int .w64 0#64, .int .w64 (verByte.zeroExtend 64)] := by
  have htry0 := sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4; rw [hdec] at htry0; dsimp only at htry0
  have hpa_le : physOut ≤ pa := by omega
  have hsa_le : slotsOut ≤ sa := by omega
  unfold SmProtoFieldsOwn
  sep_rw [optVecU8_to_words m.Block (ab 0 + 152#64) pm.ratchetKey]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun rkC => sepExists_elim fun rkP => sepExists_elim fun rkL => pure_sepConj_elim_left fun hrkL => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 176#64) pm.ciphertext]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun ctC => sepExists_elim fun ctP => sepExists_elim fun ctL => pure_sepConj_elim_left fun hctL => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 200#64) pm.pqRatchet]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun pqC => sepExists_elim fun pqP => sepExists_elim fun pqL => pure_sepConj_elim_left fun hpqL => ?_
  sep_rw [optVecU8_to_words m.Block (ab 0 + 224#64) pm.addresses]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun adC => sepExists_elim fun adP => sepExists_elim fun adL => pure_sepConj_elim_left fun hadL => ?_
  sep_rw [optU32_to_u32_pair (ab 0 + 248#64) pm.counter]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun cntV => pure_sepConj_elim_left fun ⟨hcntV, _⟩ => ?_
  sep_rw [optU32_to_u32_pair (ab 0 + 256#64) pm.previousCounter]; simp only [sepExists_sepConj_left, sepConj_assoc]
  refine sepExists_elim fun prevV => pure_sepConj_elim_left fun ⟨hprevV, _⟩ => ?_
  rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 88) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 80) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 72) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrkNe2 : OptVecHeapOwn m.Block rkC rkP pm.ratchetKey ⊢
      ⌜rkC + 2#64 ≠ 0#64⌝ ∗ OptVecHeapOwn m.Block rkC rkP pm.ratchetKey := by
    cases pm.ratchetKey with
    | none =>
      dsimp only [OptVecHeapOwn]
      exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (by subst h; decide) (pure_sepConj_intro_left h Entails.rfl)
    | some rkBs =>
      dsimp only [OptVecHeapOwn]
      refine sepExists_elim fun cap => pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left (optVec_capW_ne_neg2 (.inr ⟨cap, h.2.2.1, h.1⟩)) ?_
      refine Entails.trans ?_ (sepExists_intro _ cap)
      exact pure_sepConj_intro_left h Entails.rfl
  sep_rw [hrkNe2]
  refine pure_sepConj_elim_left fun hne_neg2 => ?_
  prog_steps_block; prog_steps_block
  prog_branch_true by exact bne_iff_ne.mpr hne_neg2
  -- B84: step all loads and store 0x8000000000000002#64 at ab0 + 152
  prog_steps_block
  cases hrk : pm.ratchetKey with
  | none =>
    rw [hrk] at htry0
    sep_rw [show OptVecHeapOwn m.Block rkC rkP none = (⌜rkC = vecNoneNicheWord⌝ ∗ emp) from rfl]
    refine pure_sepConj_elim_left fun hrkEq => ?_; subst hrkEq
    prog_branch_true by decide
    dsimp only [SmRo4f0]; rw [ro16_as_u128]; prog_enter; prog_steps 1
    refine bupd_load_wrap ?_
    simp only [Val.encodeLE, Val.as64]
    have h152 : ptsTo (ab 0 + 152#64) .full (leBytes64 0x8000000000000002#64) =
        ptsToU64 (ab 0 + 152#64) .full 0x8000000000000002#64 := rfl
    sep_rw [h152, ab0_reclaim_b84_tail (ab 0) 0x8000000000000002#64 rkP rkL ctC ctP ctL pqC pqP pqL adC adP adL
              (optU32Tag pm.counter) cntV (optU32Tag pm.previousCounter) prevV,
            sret120_split_err0 hsretLen,
            optVecHeapOwn_to_cleanup m.Block ctC ctP pm.ciphertext,
            optVecHeapOwn_to_cleanup m.Block pqC pqP pm.pqRatchet,
            optVecHeapOwn_to_cleanup m.Block adC adP pm.addresses]
    refine Entails.trans ?_ (bupd_intro _)
    prog_steps_block
    refine Entails.trans ?_ (sm_blk102 L adP pqP hc hpa_le hsa_le)
    rw [htry0]; dsimp only [SmTryFromResOwn, SmAb0Post, ptsToU64]
    sep_rw [sm_ro4f0_pack (m := m) sretPtr sretBs hc.sret_bd hsretLen]; sep_frame
  | some rkBs =>
    rw [hrk] at htry0 hrkL; dsimp only at htry0; have hrkL_eq := hrkL.2 rkBs rfl; subst hrkL_eq
    sep_rw [show OptVecHeapOwn m.Block rkC rkP (some rkBs) = _ from rfl]
    refine sepEx_pull fun rkCapN => sepPure2_pull fun ⟨hrkCapW, hrkLe, hrk63, hnzRk, hbdRk⟩ => ?_; subst hrkCapW
    prog_branch_false by rw [beq_eq_false_iff_ne]; bv_omega
    -- B85: reclaim ab0 + 160..320 into uninit 160 right before B85's first store
    prog_enter; prog_steps 1
    refine bupd_store_wrap ?_
    have hre160 : (ptsToU64 (ab 0 + 160#64) .full rkP ∗ ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 rkBs.length) ∗
        ptsToU64 (ab 0 + 176#64) .full ctC ∗ ptsToU64 (ab 0 + 184#64) .full ctP ∗ ptsToU64 (ab 0 + 192#64) .full ctL ∗
        ptsToU64 (ab 0 + 200#64) .full pqC ∗ ptsToU64 (ab 0 + 208#64) .full pqP ∗ ptsToU64 (ab 0 + 216#64) .full pqL ∗
        ptsToU64 (ab 0 + 224#64) .full adC ∗ ptsToU64 (ab 0 + 232#64) .full adP ∗ ptsToU64 (ab 0 + 240#64) .full adL ∗
        ptsToU32 (ab 0 + 248#64) .full (optU32Tag pm.counter) ∗ ptsToU32 (ab 0 + 252#64) .full cntV ∗
        ptsToU32 (ab 0 + 256#64) .full (optU32Tag pm.previousCounter) ∗ ptsToU32 (ab 0 + 260#64) .full prevV ∗
        ptsToUninit (ab 0 + 264#64) 56) ⊢ |==> ptsToUninit (ab 0 + 160#64) 160 :=
      Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 (ab 0 + 160#64) rkP)
        (bupd_join_u (bupd_u64 (ab 0 + 168#64) (BitVec.ofNat 64 rkBs.length))
          (bupd_join_u (ab0_hdr3_bupd (ab 0 + 176#64) ctC ctP ctL)
            (bupd_join_u (ab0_hdr3_bupd (ab 0 + 200#64) pqC pqP pqL)
              (bupd_join_u (ab0_hdr3_bupd (ab 0 + 224#64) adC adP adL)
                (bupd_join_u (bupd_join_u (bupd_u32 (ab 0 + 248#64) (optU32Tag pm.counter)) (bupd_u32 (ab 0 + 252#64) cntV))
                  (bupd_join_u (bupd_join_u (bupd_u32 (ab 0 + 256#64) (optU32Tag pm.previousCounter)) (bupd_u32 (ab 0 + 260#64) prevV))
                    (bupd_intro (ptsToUninit (ab 0 + 264#64) 56)))))))))
    sep_rw [hre160]; refine Entails.trans ?_ (bupd_intro _)
    rw [ab0_split_b85_head (ab 0), ptsToUninit_add (addr := ab 0 + 160#64) (m := 40) (n := 120) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    -- B85: materialize 40B tail at ab0 + 160 for dropGlueSpe (call 21 5)
    prog_materialize (ab 0 + 160#64); intro pad40_1 hpad40_1
    have hspe1 := pack_spe_copy2_at m.Block (ptr := ab 0 + 152#64) (pad40 := pad40_1) (add_off_bd (by have := hc.ab0; omega)) hpad40_1
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hspe1
    simp only [Val.encodeLE, Val.as64]
    sep_rw [hspe1]
    prog_ext_call! (smExt_dropSpe L dqSlice (ab 0 + 152#64, .copy 2 pad40_1, pa, sa)) => _rSpe1
    prog_steps_block
    -- B85: call publicKeyDeserialize (call 22 8) with sret = ab0 + 152
    rw [ptsToUninit_add (addr := ab 0 + 152#64) (m := 40) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hrkSlice : (if rkCapN = 0 then emp else ptsTo rkP .full rkBs ∗ ptsToUninit (rkP + BitVec.ofNat 64 rkBs.length) (rkCapN - rkBs.length) ∗ m.Block rkP rkCapN) ⊢
        ptsTo rkP .full rkBs ∗ (if rkCapN = 0 then emp else ptsToUninit (rkP + BitVec.ofNat 64 rkBs.length) (rkCapN - rkBs.length) ∗ m.Block rkP rkCapN) := by
      by_cases h0 : rkCapN = 0
      · subst h0; have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]; sep_perm
      · simp only [h0, ↓reduceIte]; sep_perm
    sep_rw [hrkSlice]
    prog_ext_call! (smExt_pkDeser L dqSlice (ab 0 + 152#64, rkP, rkBs)) => _
    · dsimp only; exact ⟨rfl, rfl, rfl, by omega, add_off_bd (by have := hc.ab0; omega), by omega⟩
    have hrkCleanup : (ptsTo rkP .full rkBs ∗
        (if rkCapN = 0 then emp else ptsToUninit (rkP + BitVec.ofNat 64 rkBs.length) (rkCapN - rkBs.length) ∗ m.Block rkP rkCapN)) ⊢
        |==> (if rkCapN = 0 then emp else ptsToUninit rkP rkCapN ∗ m.Block rkP rkCapN) := by
      by_cases h0 : rkCapN = 0
      · subst h0; have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]; exact Entails.trans (by sep_perm) (bupd_intro emp)
      · simp only [h0, ↓reduceIte]
        have heq : rkBs.length + (rkCapN - rkBs.length) = rkCapN := by omega
        refine Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_join_u (bupd_u (a := rkP) rfl)
          (bupd_intro (ptsToUninit (rkP + BitVec.ofNat 64 rkBs.length) (rkCapN - rkBs.length)))
          (by omega) rfl) (bupd_intro _)) (bupd_mono ?_))
        rw [heq]; sep_perm
    prog_steps 1
    cases hdeser : PublicKey.deserialize rkBs with
    | error e =>
      rw [hdeser] at htry0; dsimp only at htry0
      refine bupd_load_wrap ?_
      sep_rw [hrkCleanup, optVecHeapOwn_to_cleanup m.Block ctC ctP pm.ciphertext,
              optVecHeapOwn_to_cleanup m.Block pqC pqP pm.pqRatchet,
              optVecHeapOwn_to_cleanup m.Block adC adP pm.addresses]
      refine Entails.trans ?_ (bupd_intro _)
      have hjoin128 : (ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 120) = ptsToUninit (ab 0 + 192#64) 128 := by
        rw [ptsToUninit_add (addr := ab 0 + 192#64) (m := 8) (n := 120) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hjoin128]
      -- Peek tag byte 1#8 at ab0 + 152, step B85 tail into B86, repack CurvePubKeyResultOwn, apply sm_blk86_err
      rcases deserialize_err_cases hdeser with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
      · sep_rw [show CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error .noKeyTypeIdentifier) = _ from rfl]
        refine sepEx_pull fun p7 => sepEx_pull fun t24 => sepPure2_pull fun h => ?_
        prog_steps_block
        refine Entails.trans ?_ (sm_blk86_err L (addrPtr := adP) (pqPtr := pqP) (w8 := adL) (w24 := ctL) (w32 := pqL)
          (w20 := cntV) (w40 := optU32Tag pm.previousCounter) (w44 := prevV) (w48 := optU32Tag pm.counter)
          hc hpa_le hsa_le hdeser htry0 hsretLen hrk63 hnzRk)
        dsimp only [SmB85Head, CurvePubKeyResultOwn, ptsToU64, ptsToU32]
        have hre : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full p7 ∗
            ptsToU64 (ab 0 + 152#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 152#64 + 16#64) .full t24) ⊢
            ∃ₛ pad7 tail24 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
              ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full pad7 ∗
              ptsToU64 (ab 0 + 152#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 152#64 + 16#64) .full tail24 := by
          refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
          refine Entails.trans ?_ (sepExists_intro _ p7); refine Entails.trans ?_ (sepExists_intro _ t24); exact Entails.rfl
        dsimp only [ptsToU64] at hre; simp only [Val.asInt, ↓reduceDIte]; sep_rw [hre]; sep_frame
      · sep_rw [show CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error (.badKeyType t)) = _ from rfl]
        refine sepEx_pull fun p7 => sepEx_pull fun t30 => sepPure2_pull fun h => ?_
        prog_steps_block
        refine Entails.trans ?_ (sm_blk86_err L (addrPtr := adP) (pqPtr := pqP) (w8 := adL) (w24 := ctL) (w32 := pqL)
          (w20 := cntV) (w40 := optU32Tag pm.previousCounter) (w44 := prevV) (w48 := optU32Tag pm.counter)
          hc hpa_le hsa_le hdeser htry0 hsretLen hrk63 hnzRk)
        dsimp only [SmB85Head, CurvePubKeyResultOwn, ptsToU64, ptsToU32]
        have hre : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full p7 ∗
            ptsTo (ab 0 + 152#64 + 8#64) .full [1#8, t] ∗ ptsTo (ab 0 + 152#64 + 10#64) .full t30) ⊢
            ∃ₛ pad7 tail30 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
              ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full pad7 ∗
              ptsTo (ab 0 + 152#64 + 8#64) .full [1#8, t] ∗ ptsTo (ab 0 + 152#64 + 10#64) .full tail30 := by
          refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
          refine Entails.trans ?_ (sepExists_intro _ p7); refine Entails.trans ?_ (sepExists_intro _ t30); exact Entails.rfl
        simp only [Val.asInt, ↓reduceDIte]; sep_rw [hre]; sep_frame
      · sep_rw [show CurvePubKeyResultOwn (ab 0 + 152#64) .full (.error (.badKeyLength n)) = _ from rfl]
        refine sepEx_pull fun p7 => sepEx_pull fun t16 => sepPure2_pull fun h => ?_
        prog_steps_block
        refine Entails.trans ?_ (sm_blk86_err L (addrPtr := adP) (pqPtr := pqP) (w8 := adL) (w24 := ctL) (w32 := pqL)
          (w20 := cntV) (w40 := optU32Tag pm.previousCounter) (w44 := prevV) (w48 := optU32Tag pm.counter)
          hc hpa_le hsa_le hdeser htry0 hsretLen hrk63 hnzRk)
        dsimp only [SmB85Head, CurvePubKeyResultOwn, ptsToU64, ptsToU32]
        have hre : (ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full p7 ∗
            ptsToU64 (ab 0 + 152#64 + 8#64) .full 2#64 ∗ ptsToU64 (ab 0 + 152#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
            ptsTo (ab 0 + 152#64 + 24#64) .full t16) ⊢
            ∃ₛ pad7 tail16 : List (BitVec 8), ⌜(ab 0 + 152#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
              ptsToU8 (ab 0 + 152#64) .full 1#8 ∗ ptsTo (ab 0 + 152#64 + 1#64) .full pad7 ∗
              ptsToU64 (ab 0 + 152#64 + 8#64) .full 2#64 ∗ ptsToU64 (ab 0 + 152#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
              ptsTo (ab 0 + 152#64 + 24#64) .full tail16 := by
          refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
          refine Entails.trans ?_ (sepExists_intro _ p7); refine Entails.trans ?_ (sepExists_intro _ t16); exact Entails.rfl
        dsimp only [ptsToU64] at hre; simp only [Val.asInt, ↓reduceDIte]; sep_rw [hre]; sep_frame
    | ok pk =>
      rw [hdeser] at htry0; dsimp only at htry0
      sep_rw [show CurvePubKeyResultOwn (ab 0 + 152#64) .full (.ok pk) = _ from rfl]
      refine sepEx_pull fun pad7pk => sepPure2_pull fun ⟨_, hpad7pk⟩ => ?_
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
              p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk32⟩ := list_len32_ex pk.bytes.property
      refine bupd_load_wrap ?_; sep_rw [hrkCleanup]; refine Entails.trans ?_ (bupd_intro _)
      prog_steps_block
      -- B90: split PublicKeyAt (ab0 + 153) via pk32_split and ab0 + 80..112 via ab0_split_b90_pk
      have hpkSp := pk32_split (ab 0 + 153#64) pk p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
        p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 hpk32
      have h80Sp : ptsToUninit (ab 0 + 80#64) 72 =
          (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 1 ∗ ptsToUninit (ab 0 + 89#64) 7 ∗
           ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 2 ∗ ptsToUninit (ab 0 + 102#64) 2 ∗
           ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 3 ∗ ptsToUninit (ab 0 + 111#64) 1 ∗
           ptsToUninit (ab 0 + 112#64) 40) := by
        rw [ptsToUninit_add (addr := ab 0 + 80#64) (m := 32) (n := 40) (by decide), ab0_split_b90_pk (ab 0)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpkSp
      sep_rw [show PublicKeyAt (ab 0 + 152#64 + 1#64) .full pk ⊢ ptsTo (ab 0 + 153#64) .full pk.bytes.toList by
        dsimp only [PublicKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_elim_left fun _ => Entails.rfl,
        show ptsTo (ab 0 + 152#64 + 33#64) .full pad7pk = ptsTo (ab 0 + 185#64) .full pad7pk by
        simp only [BitVec.add_assoc, BitVec.reduceAdd], hpkSp, h80Sp]
      prog_enter; prog_steps 3
      -- B90 at `load .w32` at `ab0 + 156`: apply pk32_0_6_overlap at `ab0 + 153`
      have hov153 : (ptsToU32 (ab 0 + 153#64) .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
          ptsTo (ab 0 + 157#64) .full [p4, p5, p6]) =
          (ptsTo (ab 0 + 153#64) .full [p0, p1, p2] ∗
           ptsToU32 (ab 0 + 156#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using pk32_0_6_overlap (ab 0 + 153#64) p0 p1 p2 p3 p4 p5 p6
      sep_rw [hov153]; prog_steps 10
      -- B90 at `store .w32` at `ab0 + 107`: shift 1-byte overlap at ab0 + 104
      refine bupd_store_wrap ?_
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
      have h104 : ptsTo (ab 0 + 104#64) .full (Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0)) =
          ptsToU32 (ab 0 + 104#64) .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) := rfl
      sep_rw [h104, sm_pk_overlap_bupd (ab 0 + 104#64) p0 p1 p2 p3]
      refine Entails.trans ?_ (bupd_intro _)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 20
      -- B90 at `store .w64` at `ab0 + 152`: reclaim CurvePubKeyResultOwn (152..192) + 8B -> uninit 8 + 40
      refine bupd_store_wrap ?_
      have hre152 : (ptsToU8 (ab 0 + 152#64) .full 0#8 ∗ ptsTo (ab 0 + 153#64) .full [p0, p1, p2] ∗
          ptsToU32 (ab 0 + 156#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
          ptsToU8 (ab 0 + 160#64) .full p7 ∗ ptsToU8 (ab 0 + 161#64) .full p8 ∗
          ptsToU32 (ab 0 + 162#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
          ptsToU16 (ab 0 + 166#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
          ptsToU64 (ab 0 + 168#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
          ptsToU64 (ab 0 + 176#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
          ptsToU8 (ab 0 + 184#64) .full p31 ∗ ptsTo (ab 0 + 185#64) .full pad7pk ∗
          ptsToUninit (ab 0 + 192#64) 8) ⊢ |==> (ptsToUninit (ab 0 + 152#64) 8 ∗ ptsToUninit (ab 0 + 160#64) 40) :=
        Entails.trans (by sep_perm) (bupd_pair
          (bupd_join_u (bupd_u8 (ab 0 + 152#64) 0#8) (bupd_join_u (bupd_u (a := ab 0 + 153#64) (bs := [p0, p1, p2]) (n := 3) rfl)
            (bupd_u32 (ab 0 + 156#64) (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0))))
          (bupd_join_u (bupd_u8 (ab 0 + 160#64) p7) (bupd_join_u (bupd_u8 (ab 0 + 161#64) p8)
            (bupd_join_u (bupd_u32 (ab 0 + 162#64) (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0))
              (bupd_join_u (bupd_u16 (ab 0 + 166#64) (Arm64.word16OfBytesLE [p13, p14] 0))
                (bupd_join_u (bupd_u64 (ab 0 + 168#64) (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0))
                  (bupd_join_u (bupd_u64 (ab 0 + 176#64) (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0))
                    (bupd_join_u (bupd_u8 (ab 0 + 184#64) p31)
                      (bupd_join_u (bupd_u (a := ab 0 + 185#64) hpad7pk) (bupd_intro (ptsToUninit (ab 0 + 192#64) 8)))))))))))
      sep_rw [hre152]; refine Entails.trans ?_ (bupd_intro _)
      prog_steps_block
      have hre90_tail : (ptsToU64 (ab 0 + 80#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
          ptsToU8 (ab 0 + 88#64) .full p31 ∗ ptsToUninit (ab 0 + 89#64) 7 ∗
          ptsToU32 (ab 0 + 96#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
          ptsToU16 (ab 0 + 100#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗ ptsToUninit (ab 0 + 102#64) 2 ∗
          ptsTo (ab 0 + 104#64) .full [p0, p1, p2] ∗
          ptsToU32 (ab 0 + 107#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
          ptsToUninit (ab 0 + 111#64) 1 ∗ ptsToUninit (ab 0 + 112#64) 40 ∗
          ptsToU64 (ab 0 + 152#64) .full 0x8000000000000002#64 ∗ ptsToUninit (ab 0 + 160#64) 40 ∗
          ptsToUninit (ab 0 + 200#64) 120) ⊢ |==> ptsToUninit (ab 0 + 80#64) 240 :=
        Entails.trans (by sep_perm) (bupd_join_u
          (ab0_reclaim_b90_pk (ab 0)
            (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) p31
            (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0)
            (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)
            (Arm64.word16OfBytesLE [p13, p14] 0) p0 p1 p2)
          (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 112#64) 40))
            (bupd_join_u (bupd_u64 (ab 0 + 152#64) 0x8000000000000002#64)
              (bupd_join_u (bupd_intro (ptsToUninit (ab 0 + 160#64) 40)) (bupd_intro (ptsToUninit (ab 0 + 200#64) 120))))))
      cases hcnt : pm.counter with
      | none =>
        rw [hcnt] at htry0; dsimp only at htry0; prog_branch_true by decide
        dsimp only [SmRo4f0]; rw [ro16_as_u128]; prog_enter; prog_steps 4
        refine bupd_store_wrap ?_
        dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8] at hre90_tail
        have hre85 := ab0_reclaim_b85_head (ab 0) adL ctL pqL (BitVec.ofNat 64 rkCapN) cntV (optU32Tag pm.previousCounter) prevV 0#32
        dsimp only [ptsToU64, ptsToU32] at hre85
        sep_rw [sret120_split_err0 hsretLen, hre85, hre90_tail,
                optVecHeapOwn_to_cleanup m.Block ctC ctP pm.ciphertext,
                optVecHeapOwn_to_cleanup m.Block pqC pqP pm.pqRatchet,
                optVecHeapOwn_to_cleanup m.Block adC adP pm.addresses]
        refine Entails.trans ?_ (bupd_intro _)
        prog_steps_block
        refine Entails.trans ?_ (sm_blk100 L adP pqP hc hpa_le hsa_le rfl hrk63 hnzRk)
        rw [htry0]; dsimp only [SmTryFromResOwn, SmAb0Post, ptsToU64]
        sep_rw [sm_ro4f0_pack (m := m) sretPtr sretBs hc.sret_bd hsretLen]; sep_frame
      | some cV =>
        rw [hcnt] at htry0 hcntV; dsimp only at htry0; subst hcntV; prog_branch_false by simp [optU32Tag]
        -- B91: split ab0 + 0..8 -> 4 + 4 and reclaim ab0 + 48..56 -> uninit 8 right before B91's first store
        prog_enter; prog_steps 1
        refine bupd_store_wrap ?_
        rw [ptsToUninit_add (addr := ab 0) (m := 4) (n := 4) (by decide)]
        have h48 : (ptsTo (ab 0 + 48#64) .full (Arm64.leBytes32 1#32) ∗ ptsToUninit (ab 0 + 52#64) 4) ⊢
            |==> ptsToUninit (ab 0 + 48#64) 8 :=
          bupd_join_u (bupd_u32 (ab 0 + 48#64) 1#32) (bupd_intro (ptsToUninit (ab 0 + 52#64) 4))
        simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
        sep_rw [h48]; refine Entails.trans ?_ (bupd_intro _)
        prog_steps_block
        -- B91: materialize 40B tail at ab0 + 160 for dropGlueSpe (call 21 5)
        prog_materialize (ab 0 + 160#64); intro pad40_2 hpad40_2
        have hspe2 := pack_spe_copy2_at m.Block (ptr := ab 0 + 152#64) (pad40 := pad40_2) (add_off_bd (by have := hc.ab0; omega)) hpad40_2
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hspe2
        simp only [Val.encodeLE, Val.as64]; sep_rw [hspe2]
        prog_ext_call! (smExt_dropSpe L dqSlice (ab 0 + 152#64, .copy 2 pad40_2, pa, sa)) => _rSpe2
        rw [ptsToUninit_add (addr := ab 0 + 152#64) (m := 8) (n := 40) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
        have hprevEq : (if (!(optU32Tag pm.previousCounter &&& 1#32 == 0#32)) = true then prevV else 0#32) = pm.previousCounter.getD 0#32 := by
          cases hpr : pm.previousCounter with
          | none => simp [optU32Tag]
          | some pv => rw [hpr] at hprevV; subst hprevV; simp [optU32Tag]
        cases hct : pm.ciphertext with
        | none =>
          rw [hct] at htry0; dsimp only at htry0
          sep_rw [show OptVecHeapOwn m.Block ctC ctP none = (⌜ctC = vecNoneNicheWord⌝ ∗ emp) from rfl]
          refine pure_sepConj_elim_left fun hctEq => ?_; subst hctEq
          prog_branch_true by decide
          dsimp only [SmRo4f0]; rw [ro16_as_u128]; prog_enter; prog_steps 4
          refine bupd_store_wrap ?_
          dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8] at hre90_tail
          have hre91 := ab0_reclaim_b91_head (ab 0) adL ctL pqL (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0)
            (BitVec.ofNat 64 rkCapN) ((p7.zeroExtend 64).truncate 32) ((p8.zeroExtend 64).truncate 32) cntV (optU32Tag pm.previousCounter) prevV
          dsimp only [ptsToU64, ptsToU32] at hre91
          sep_rw [sret120_split_err0 hsretLen, hre91, hre90_tail,
                  optVecHeapOwn_to_cleanup m.Block pqC pqP pm.pqRatchet,
                  optVecHeapOwn_to_cleanup m.Block adC adP pm.addresses]
          refine Entails.trans ?_ (bupd_intro _)
          prog_steps_block
          by_cases hrk0 : rkCapN = 0
          · subst hrk0; simp only [↓reduceIte]; prog_branch_true by decide
            refine Entails.trans ?_ (sm_blk105 L adP pqP hc hpa_le hsa_le)
            rw [htry0]; dsimp only [SmTryFromResOwn, SmAb0Post, ptsToU64]
            sep_rw [sm_ro4f0_pack (m := m) sretPtr sretBs hc.sret_bd hsretLen]; sep_frame
          · simp only [hrk0, ↓reduceIte]
            prog_branch_false by
              rw [beq_eq_false_iff_ne]; intro heq
              have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hrk0 ht
            prog_steps_block
            refine Entails.trans ?_ (sm_blk104 L adP pqP rkCapN hc hpa_le hsa_le hnzRk)
            rw [htry0]; dsimp only [SmTryFromResOwn, SmAb0Post, ptsToU64]
            sep_rw [sm_ro4f0_pack (m := m) sretPtr sretBs hc.sret_bd hsretLen]; sep_frame
        | some ctBs =>
          rw [hct] at htry0 hctL; dsimp only at htry0; have hctL_eq := hctL.2 ctBs rfl; subst hctL_eq
          have hct_le : ctBs.length ≤ bs.length := hbnd.2.1 ctBs hct
          sep_rw [show OptVecHeapOwn m.Block ctC ctP (some ctBs) = _ from rfl]
          refine sepEx_pull fun ctCapN => sepPure2_pull fun ⟨hctCapW, hctLe, hct63, hnzCt, hbdCt⟩ => ?_; subst hctCapW
          prog_branch_false by rw [beq_eq_false_iff_ne]; bv_omega
          rw [hprevEq]
          refine Entails.trans ?_ (sm_blk92 L (adP := adP) (pqP := pqP) (w40 := optU32Tag pm.previousCounter) (prevV := prevV)
            p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
            p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 hc hbs_max (by omega) hsretLen hpk32
            hct_le hctLe hct63 hnzCt hbdCt hrk63 hnzRk hpqL.2 hadL.2 hbnd.2.2.2 hpaOk hsaOk htry0)
          have hp7z : (BitVec.zeroExtend 64 p7).truncate 32 = BitVec.zeroExtend 32 p7 := by bv_omega
          have hp8z : (BitVec.zeroExtend 64 p8).truncate 32 = BitVec.zeroExtend 32 p8 := by bv_omega
          simp only [Val.encodeLE, Val.as64]; dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
          rw [hp7z, hp8z]; sep_frame

end CleanupAndPostErr

/-! ## 4. Protobuf Decode Loop (`B9..B69`) -/

section DecodeLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {bsLen okP okS errP errS : Nat}
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem slice_split_proto {slicePtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs9 : 9 ≤ bs.length) (hbd : slicePtr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo slicePtr dq bs =
      (ptsToU8 slicePtr dq (bs.headD 0) ∗
       ptsTo (slicePtr + 1#64) dq ((bs.take (bs.length - 8)).drop 1) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - 8)) dq (bs.drop (bs.length - 8))) := by
  have h1 : bs = bs.take (bs.length - 8) ++ bs.drop (bs.length - 8) := (List.take_append_drop _ _).symm
  have h2 : bs.take (bs.length - 8) = [bs.headD 0] ++ (bs.take (bs.length - 8)).drop 1 := by
    cases bs with
    | nil => simp at hbs9
    | cons b t =>
      have ht8 : 8 ≤ t.length := by simp only [List.length_cons] at hbs9; omega
      have hlen : (b :: t).length - 8 = (t.length - 8) + 1 := by simp only [List.length_cons]; omega
      rw [hlen]; simp [List.take_succ_cons]
  have hcat : bs = ([bs.headD 0] ++ (bs.take (bs.length - 8)).drop 1) ++ bs.drop (bs.length - 8) := by
    rw [← h2, ← h1]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  have hlen1 : ([bs.headD 0] ++ (bs.take (bs.length - 8)).drop 1).length = bs.length - 8 := by
    simp; omega
  rw [hlen1]; simp only [List.length_singleton, ptsToU8, BitVec.ofNat_eq_ofNat, sepConj_assoc]

private theorem smL2_blk70 :
    ∃ params rest term,
      smL2.blocks[70]? =
        some { params := params, ops := .pure (.allocaAddr 0 152) [] :: .load .w64 0 :: rest, term := term } :=
  ⟨_, _, _, rfl⟩

private theorem smWpBlk_bupd_70 {ext : Arm64EnvCtx} {post : List Val → SepProp}
    {P Q : SepProp} {args : List Val}
    (hBupd : P ⊢ |==> Q)
    (hCont : Q ⊢ smWpBlk (onExit := onExit) ext ab post 70 args) :
    P ⊢ smWpBlk (onExit := onExit) ext ab post 70 args := by
  rcases smL2_blk70 with ⟨params, rest, term, h70⟩
  have hEmit := (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak_erased
    (ProofLib.V4.LeakEvent.blockEntry 70)
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
    (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } smL2 ab post post (fun o _ => onExit o) 70 args)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [h70, hEmit]; dsimp only
  have he1 : ∀ X : SepProp, X ⊢ emp ∗ X := fun _ => by sep_perm
  have he2 : ∀ X : SepProp, emp ∗ X ⊢ X := fun _ => by sep_perm
  change P ⊢ emp ∗ _
  refine Entails.trans ?_ (he1 _)
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
  refine bupd_load_wrap (rest := rest) (Entails.trans hBupd (bupd_mono (Entails.trans hCont ?_)))
  refine Entails.trans (ProofLib.V4.wpBlockTerm_elim
    (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } smL2 ab post post (fun o _ => onExit o) 70 args) ?_
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [h70, hEmit]; dsimp only
  change emp ∗ _ ⊢ _
  refine Entails.trans (he2 _) ?_
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
  exact Entails.rfl

private theorem sm_blk60_err
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {errBox : BitVec 64} {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (herrNz : errBox ≠ 0#64) (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
      ptsToUninit (ab 0 + 264#64) 56 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 60
        [.int .w64 errBox, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64)] := by
  prog_steps_block
  exact sm_blk70_err L (verByte := verByte) 4 hc hpa hsa herrNz hsretLen htry

private theorem sm_blk69
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {errBox msgPtr msgLen fieldPtr fieldLen : BitVec 64} {verByte : BitVec 8}
    {pa sa : Nat} {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost 128) (hsaOut : slotsOut ≤ sa - mallocSlotsCost 128)
    (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
      ptsToU64 (ab 0 + 264#64) .full errBox ∗ ptsToUninit (ab 0 + 272#64) 48 ∗
      ptsToUninit (ab 1) 8 ∗ ptsTo sretPtr .full sretBs ∗
      ProstDecodeErr0Own m.Block errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 69
        [.int .w64 (ab 0 + 264#64), .int .w64 msgPtr, .int .w64 msgLen,
         .int .w64 fieldPtr, .int .w64 fieldLen,
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64)] := by
  sep_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
  refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
  prog_enter
  let entry : ProstStackEntry := { msgPtr := msgPtr, msgLen := msgLen, fieldPtr := fieldPtr, fieldLen := fieldLen }
  have hbud : DefsSpecsWire.ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa := by
    simp only [DefsSpecsWire.ProstPushBudgetOk, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
      DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.ProstGrowBudgetOk, MAX_MALLOC_REQ]
    exact ⟨by decide, hpa128, hsa128⟩
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 264#64, msgPtr, msgLen, fieldPtr, fieldLen]) rfl
    (smExt_errPush L dqSlice (ab 0 + 264#64, errBox, kb, 0, [], entry, pa, sa)) rfl rfl
  · dsimp only [abiGprPre, smErrPushS, prostDecodeErrorPushCallSpec, entry]
    have hpre : (ptsToU64 (ab 0 + 264#64) .full errBox ∗ ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ∗ m.Heap pa sa) ⊢
        (⌜ab 0 + 264#64 = ab 0 + 264#64 ∧ msgPtr = msgPtr ∧ msgLen = msgLen ∧
          fieldPtr = fieldPtr ∧ fieldLen = fieldLen ∧ DefsSpecsWire.ProstPushBudgetOk 0 [].length pa sa⌝ ∗
         ptsToU64 (ab 0 + 264#64) .full errBox ∗ ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ∗ m.Heap pa sa) :=
      pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩ Entails.rfl
    sep_rw [hpre]; sep_frame; exact Entails.rfl
  · intro _r; dsimp only [abiGprPost, smErrPushS, prostDecodeErrorPushCallSpec]
    prog_steps_block
    have hcap4 : DefsSpecsWire.prostPushCapAfter 0 ([] : List ProstStackEntry).length = 4 := by
      simp [DefsSpecsWire.prostPushCapAfter, DefsSpecsWire.prostRawVecGrowOneCap]
    have hph : DefsSpecsWire.prostPushPhysAfter 0 ([] : List ProstStackEntry).length pa = pa - mallocPhysCost 128 := by
      simp [DefsSpecsWire.prostPushPhysAfter, DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.prostGrowPhysAfter]
    have hsl : DefsSpecsWire.prostPushSlotsAfter 0 ([] : List ProstStackEntry).length sa = sa - mallocSlotsCost 128 := by
      simp [DefsSpecsWire.prostPushSlotsAfter, DefsSpecsWire.prostRawVecGrowOneCap, DefsSpecsWire.prostGrowSlotsAfter]
    rw [hcap4, hph, hsl]
    sep_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 4 ([] ++ [entry])]
    refine pure_sepConj_elim_left fun herrNz => ?_
    sep_rw [prostDecodeErrorBox4_of_inner hkn (Nat.le_refl 4)]
    have h56 : (ptsToU64 (ab 0 + 264#64) .full errBox ∗ ptsToUninit (ab 0 + 272#64) 48) ⊢
        |==> ptsToUninit (ab 0 + 264#64) 56 :=
      bupd_join_u (bupd_u64 _ _) (bupd_intro _) (by bv_omega)
    refine smWpBlk_bupd_70 ?_ (sm_blk70_err L (verByte := verByte) (pm := pm) 4 hc hpaOut hsaOut herrNz hsretLen htry)
    sep_rw [h56]; refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_blk59
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {tagW : BitVec 64} {k : Nat} {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs)
    (hk : k < 11) (htag : tagW = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost 72) (hsaOut : slotsOut ≤ sa - mallocSlotsCost 72)
    (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
      ptsToUninit (ab 0 + 264#64) 56 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 59
        [.int .w64 tagW, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64)] := by
  have hkb_bd : (ab 0 + 264#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 264) (sz := 48) (by have := hc.ab0; omega)
  have h56s : ptsToUninit (ab 0 + 264#64) 56 =
      (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 40 ∗ ptsToUninit (ab 0 + 312#64) 8) := by
    rw [uninit_split2 (a := ab 0 + 264#64) (a' := ab 0 + 272#64) (m := 8) (n := 48),
      uninit_split2 (a := ab 0 + 272#64) (a' := ab 0 + 312#64) (m := 40) (n := 8)]
  sep_rw [h56s]
  prog_steps_block
  refine Entails.trans (by rw [← sepConj_assoc, AtomSep.sepConj_comm (ptsTo _ _ _), sepConj_assoc]; exact Entails.rfl)
    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 272#64) 40 _ fun pad40 hpad => ?_)
  change (ptsTo (ab 0 + 272#64) .full pad40 ∗ _) ⊢ _
  let kb := leBytes64 tagW ++ pad40
  have hkb_len : kb.length = 48 := by simp [kb, hpad]
  have hjoinKb : (ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (.int .w64 tagW)) ∗ ptsTo (ab 0 + 272#64) .full pad40) =
      ptsTo (ab 0 + 264#64) .full kb := by
    simp only [Val.encodeLE, Val.as64, kb]
    rw [ptsTo_append (by simp; have := hc.ab0; omega)]; simp [BitVec.add_assoc]
  sep_rw [hjoinKb]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0 + 264#64]) rfl
    (smExt_errFrom L dqSlice (ab 0 + 264#64, kb, pa, sa)) rfl rfl
  · dsimp only [abiGprPre, smErrFromS, prostDecodeErrorFromCallSpec]
    have hpre : (ptsTo (ab 0 + 264#64) .full kb ∗ m.Heap pa sa) ⊢
        (⌜ab 0 + 264#64 = ab 0 + 264#64 ∧ (ab 0 + 264#64).toNat + 48 ≤ 2 ^ 64 ∧ kb.length = 48 ∧
          mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
         ptsTo (ab 0 + 264#64) .full kb ∗ m.Heap pa sa) :=
      pure_sepConj_intro_left ⟨rfl, hkb_bd, hkb_len, hpa72, hsa72⟩ Entails.rfl
    sep_rw [hpre]; sep_frame; exact Entails.rfl
  · intro errBox; dsimp only [abiGprPost, smErrFromS, prostDecodeErrorFromCallSpec]
    prog_steps_block
    sep_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
    refine pure_sepConj_elim_left fun herrNz => ?_
    sep_rw [prostDecodeErrorBox4_of_inner (prostKindNonOwning_of_word pad40 hpad hk htag) (Nat.zero_le 4)]
    have h56 : (ptsTo (ab 0 + 264#64) .full kb ∗ ptsToUninit (ab 0 + 312#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 264#64) 56 :=
      bupd_join_u (bupd_u hkb_len) (bupd_intro _) (by bv_omega)
    refine smWpBlk_bupd_70 ?_ (sm_blk70_err L (verByte := verByte) (pm := pm) 4 hc hpaOut hsaOut herrNz hsretLen htry)
    sep_rw [h56]; refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_blk61_err
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {errBox curPtr curLenW : BitVec 64} {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {pad8 sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (herrNz : errBox ≠ 0#64) (hpad8 : pad8.length = 8) (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗ ptsToU64 (ab 1) .full (ab 0 + 136#64) ∗
      ptsToU64 (ab 0 + 136#64) .full curPtr ∗ ptsToU64 (ab 0 + 144#64) .full curLenW ∗
      SmProtoFieldsOwn m.Block (ab 0) pm ∗
      ptsToU64 (ab 0 + 264#64) .full 1#64 ∗ ptsToU64 (ab 0 + 272#64) .full errBox ∗
      ptsTo (ab 0 + 280#64) .full pad8 ∗ ptsToUninit (ab 0 + 288#64) 32 ∗
      ptsTo sretPtr .full sretBs ∗
      ProstDecodeErr0Own m.Block errBox ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 61
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64)] := by
  prog_steps_block
  sep_rw [prostDecodeErrorBox4_of_err0 m.Block errBox]
  have h16 : (ptsToU64 (ab 0 + 136#64) .full curPtr ∗ ptsToU64 (ab 0 + 144#64) .full curLenW) ⊢
      |==> ptsToUninit (ab 0 + 136#64) 16 :=
    bupd_join_u (bupd_u64 _ _) (bupd_u64 _ _) (by bv_omega)
  have h152 : (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 136#64) 16) ⊢ |==> ptsToUninit (ab 0) 152 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  have h24 : (ptsToU64 (ab 0 + 264#64) .full 1#64 ∗ ptsToU64 (ab 0 + 272#64) .full errBox ∗ ptsTo (ab 0 + 280#64) .full pad8) ⊢
      |==> ptsToUninit (ab 0 + 264#64) 24 :=
    bupd_join_u (bupd_u64 _ _) (bupd_join_u (bupd_u64 _ _) (bupd_u hpad8) (by bv_omega)) (by bv_omega)
  have h56 : (ptsToUninit (ab 0 + 264#64) 24 ∗ ptsToUninit (ab 0 + 288#64) 32) ⊢ |==> ptsToUninit (ab 0 + 264#64) 56 :=
    bupd_join_u (bupd_intro _) (bupd_intro _) (by bv_omega)
  refine smWpBlk_bupd_70 ?_ (sm_blk70_err L (verByte := verByte) (pm := pm) 4 hc hpa hsa herrNz hsretLen htry)
  sep_rw [bupd_u64 (ab 1) (ab 0 + 136#64), h16, h152, h24, h56]
  refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_blk54_err
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {errBox curPtr' : BitVec 64} {curLen' : Nat} {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa)
    (herrNz : errBox ≠ 0#64) (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗ ptsToU64 (ab 1) .full (ab 0 + 136#64) ∗
      SliceRefOwn (ab 0 + 136#64) curPtr' curLen' ∗ SmProtoFieldsOwn m.Block (ab 0) pm ∗
      ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ ProstDecodeErr0Own m.Block errBox ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 54
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 errBox, .int .w64 (verByte.zeroExtend 64)] := by
  prog_steps_block
  sep_rw [prostDecodeErrorBox4_of_err0 m.Block errBox]
  have h152 : (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 136#64) 16) ⊢ |==> ptsToUninit (ab 0) 152 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  refine smWpBlk_bupd_70 ?_ (sm_blk70_err L (verByte := verByte) (pm := pm) 4 hc hpa hsa herrNz hsretLen htry)
  sep_rw [bupd_u64 (ab 1) (ab 0 + 136#64), sliceRef_to_uninit (ab 0 + 136#64) curPtr' curLen', h152]
  refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_tryFrom_err_of_decode_none {bs : List (BitVec 8)} {verByte : BitVec 8}
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hnone : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = none) :
    SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
  have hlt : ¬ (bs.length < 8 + 1) := by omega
  unfold SignalMessage.tryFrom
  simp only [show macLength = 8 from rfl, hlt, ↓reduceIte, ← hver, hv3, hv4, hnone]
  rfl

private theorem sm_cur_err_reclaim (ab0 : BitVec 64) (ab1 : BitVec 64) (hab1 : ab1 = ab0 + 328#64) :
    (ptsToU64 ab1 .full (ab0 + 136#64) ∗ ptsToUninit (ab0 + 136#64) 16 ∗ ptsToUninit ab0 136) ⊢
      |==> (ptsToUninit ab0 152 ∗ ptsToUninit ab1 8) := by
  have _ := hab1
  have h1 : (ptsToUninit ab0 136 ∗ ptsToUninit (ab0 + 136#64) 16) ⊢ |==> ptsToUninit ab0 152 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  sep_rw [bupd_u64 ab1 (ab0 + 136#64), h1]
  refine Entails.trans ?_ (bupd_intro _); sep_frame

private abbrev SmLoopSlice (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
  ptsTo (slicePtr + 1#64) dqSlice ((bs.take (bs.length - 8)).drop 1) ∗
  ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - 8)) dqSlice (bs.drop (bs.length - 8))

private theorem pure_frame_pre {p : Prop} {P R F : SepProp} (hp : p) (h : P ⊢ R ∗ F) :
    P ⊢ (⌜p⌝ ∗ R) ∗ F :=
  Entails.trans h (sepConj_mono_left F (pure_sepConj_intro_left hp Entails.rfl))

private theorem sm_blk55_loop
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {verByte : BitVec 8} {pm : ProtoSignalMessage} {s : L.ops.State}
    {curPtr : BitVec 64} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pm)
    (hbnd : SmFieldsBounded bs.length pm) (hInv : L.ops.Inv s 0)
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (hsretLen : sretBs.length = 120) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗ ProstBufCursorOwn (ab 1) (ab 0 + 136#64) curPtr [] ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 55
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64)] := by
  prog_steps_block
  sep_rw [L.exit_ok hInv]
  refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hpa, hsa⟩ => ?_
  sep_rw [smProtoFieldsL_to_own L (ab 0) s pm]
  have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs :=
    (slice_split_proto hbs9 hc.slice_bd).symm
  sep_rw [hre]
  refine smWpBlk_bupd_70 ?_ (sm_blk70_ok L hc hbs_max hbs9 hver hv3 hv4 hdec hbnd
    (Nat.le_trans hokP hpa) (Nat.le_trans hokS hsa) hsretLen)
  sep_rw [cursor_to_uninit (ab 1) (ab 0 + 136#64) curPtr []]
  have h152 : (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 136#64) 16) ⊢ |==> ptsToUninit (ab 0) 152 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  sep_rw [h152]; refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_blk10_step
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {verByte : BitVec 8} {pm : ProtoSignalMessage} {s : L.ops.State}
    {cur sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hcur_le : cur.length ≤ ((bs.take (bs.length - 8)).drop 1).length)
    (hdec : decodeLoop cur.length pm cur = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1))
    (hbnd : SmFieldsBounded bs.length pm) (hInv : L.ops.Inv s cur.length)
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (hsretLen : sretBs.length = 120)
    (hCont11 : cur ≠ [] →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - cur.length)) cur ∗
        SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 11
          [.int .w64 (BitVec.ofNat 64 cur.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (ab 0 + 144#64),
           .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 136#64), .int .w64 (ab 0 + 336#64), .v128 q8]) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - cur.length)) cur ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
         .int .w64 (ab 0 + 336#64), .v128 q8] := by
  let protoBs := (bs.take (bs.length - 8)).drop 1
  let curPtr := (slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - cur.length)
  sep_rw [cursor_unpack (ab 1) (ab 0 + 136#64) curPtr cur]
  refine pure_sepConj_elim_left fun ⟨hb1, hb2, hb3⟩ => ?_
  prog_enter; prog_steps 2; rw [← hc.ab1_eq]; prog_steps_block
  have hcurLt : cur.length < 2 ^ 64 := by
    have hp : ((bs.take (bs.length - 8)).drop 1).length = bs.length - 9 := by simp; omega
    have := hc.bs_lt; omega
  cases cur with
  | nil =>
    prog_branch_true by rfl
    have hdec' : protoSignalCodec.decode protoBs = some pm := hdec.symm
    sep_rw [cursor_repack (ab 1) (ab 0 + 136#64) curPtr [] hb1 hb2 hb3]
    refine Entails.trans ?_ (sm_blk55_loop L (curPtr := curPtr) hc hbs_max hbs9 hver hv3 hv4 hdec' hbnd hInv hokP hokS hsretLen)
    sep_frame
  | cons b t =>
    prog_branch_false by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurLt] at ht
      simp at ht
    sep_rw [cursor_repack (ab 1) (ab 0 + 136#64) curPtr (b :: t) hb1 hb2 hb3]
    refine Entails.trans ?_ (hCont11 (by simp))
    sep_frame

private theorem sm_arm_skip
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {wt : WireType} {tag curLen : Nat} {verByte : BitVec 8}
    {pm : ProtoSignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (htag29 : tag < 2 ^ 29) (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ ((bs.take (bs.length - 8)).drop 1).length)
    (hrest_drop : rest = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 120)
    (hstep : match skipField (2 * rest.length + 2) recursionLimit tag wt rest with
      | none => protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = none
      | some nextBs => decodeLoop nextBs.length pm nextBs = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1))
    (hCont10 : ∀ nextBs q8', skipField (2 * rest.length + 2) recursionLimit tag wt rest = some nextBs →
      q8'.truncate 64 = q8.truncate 64 →
      nextBs.length ≤ ((bs.take (bs.length - 8)).drop 1).length →
      nextBs = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - nextBs.length) →
      L.ops.Inv s nextBs.length →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - nextBs.length)) nextBs ∗
        SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
           .int .w64 (ab 0 + 336#64), .v128 q8']) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - rest.length)) rest ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 9
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 (BitVec.ofNat 64 tag),
         .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
         .int .w64 (ab 0 + 336#64), .v128 q8] := by
  let protoBs := (bs.take (bs.length - 8)).drop 1
  have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
  have hp32 : protoBs.length < 2 ^ 32 := by have := hc.bs_lt; omega
  have hpBd : (slicePtr + 1#64).toNat + protoBs.length ≤ 2 ^ 64 := by
    have h1 := hc.slice_bd; have h2 : (slicePtr + 1#64).toNat = slicePtr.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  prog_enter; prog_steps 4; rw [← hc.ab1_eq]
  dsimp only [SmLoopSlice]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [BitVec.ofNat 64 wt.toNat, BitVec.ofNat 64 tag, ab 1, 0x64#64]) rfl
    (smExt_skip L dqSlice (wt, tag, ab 1, ab 0 + 136#64, slicePtr + 1#64, protoBs, rest, curLen, s)) rfl rfl
  · dsimp only [abiGprPre, smSkipS, deserSubSkipFieldSpec]
    apply pure_frame_pre
    · exact ⟨by bv_omega, by bv_omega, rfl, rfl, htag29, hrest_lt, hrest_le, hrest_drop, hp32, hpBd, hInv⟩
    · sep_frame; exact Entails.rfl
  · intro errBox; dsimp only [abiGprPost, smSkipS, deserSubSkipFieldSpec]
    cases hsk : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
    | none =>
      rw [hsk] at hstep
      refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨herrNz, hpa, hsa⟩ => ?_
      prog_steps_block
      prog_branch_true by rw [bne_iff_ne]; exact herrNz
      have htry := sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hstep
      have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs :=
        (slice_split_proto hbs9 hc.slice_bd).symm
      sep_rw [smProtoFieldsL_to_own L (ab 0) s pm, prostDecodeErrorBox4_of_err0 m.Block errBox]
      prog_steps_block
      refine smWpBlk_bupd_70 ?_ (sm_blk70_err L (verByte := verByte) (pm := pm) 4 hc
        (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa) herrNz hsretLen htry)
      sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]
      refine Entails.trans ?_ (bupd_intro _); rw [← hre]; dsimp only [SmLoopSlice]; sep_frame
    | some nextBs =>
      rw [hsk] at hstep
      refine sepPure2_pull fun ⟨hr0, hn_le, hn_drop⟩ => ?_
      prog_steps_block
      prog_branch_false by rw [hr0]; decide
      have hn_lt : nextBs.length ≤ rest.length := (skipField_some_suffix _ _ _ _ _ _ hsk).1
      have hInv' : L.ops.Inv s nextBs.length := L.inv_shrink hInv (by omega)
      refine Entails.trans ?_ (hCont10 nextBs _ hsk (by assumption) hn_le hn_drop hInv')
      dsimp only [SmLoopSlice]; sep_frame

private theorem sm_arm_u32
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {wt : WireType} {curLen : Nat} {verByte : BitVec 8}
    {pm : ProtoSignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (isPrev : Bool)
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hq8 : q8.truncate 64 = 1#64) (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ ((bs.take (bs.length - 8)).drop 1).length)
    (hrest_drop : rest = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 120)
    (hstep : match mergeUint32 wt rest with
      | none => protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = none
      | some (v, nextBs) =>
        let pm' := if isPrev then { pm with previousCounter := some v } else { pm with counter := some v }
        decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1))
    (hCont10 : ∀ v nextBs q8', mergeUint32 wt rest = some (v, nextBs) →
      q8'.truncate 64 = 1#64 →
      nextBs.length ≤ ((bs.take (bs.length - 8)).drop 1).length →
      nextBs = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - nextBs.length) →
      L.ops.Inv s nextBs.length →
      let pm' := if isPrev then { pm with previousCounter := some v } else { pm with counter := some v }
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - nextBs.length)) nextBs ∗
        SmProtoFieldsL L (ab 0) s pm' ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
           .int .w64 (ab 0 + 336#64), .v128 q8']) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - rest.length)) rest ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab)
        (if isPrev then 26 else 45)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64,
         .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
  let protoBs := (bs.take (bs.length - 8)).drop 1
  have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
  have hp32 : protoBs.length < 2 ^ 32 := by have := hc.bs_lt; omega
  have hpBd : (slicePtr + 1#64).toNat + protoBs.length ≤ 2 ^ 64 := by
    have h1 := hc.slice_bd; have h2 : (slicePtr + 1#64).toNat = slicePtr.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs :=
    (slice_split_proto hbs9 hc.slice_bd).symm
  cases isPrev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep hCont10 ⊢
    dsimp only [SmProtoFieldsL]
    sep_rw [optU32_to_u32_pair (ab 0 + 248#64) pm.counter]
    refine sepEx_pull fun curV => sepPure2_pull fun ⟨_, hbd248⟩ => ?_
    have h252 : (ab 0 + 248#64) + 4#64 = ab 0 + 252#64 := by bv_omega
    have hbd252 : (ab 0 + 252#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 252) (sz := 4) (by have := hc.ab0; omega)
    have hStep47 : ∀ v0 : BitVec 32,
        (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
          ProstBufCursorOwn (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          L.ops.OptVecSlot 0 s (ab 0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab 0 + 176#64) pm.ciphertext ∗
          L.ops.OptVecSlot 2 s (ab 0 + 200#64) pm.pqRatchet ∗ L.ops.OptVecSlot 3 s (ab 0 + 224#64) pm.addresses ∗
          ptsToU32 (ab 0 + 248#64) .full 1#32 ∗ ptsToU32 (ab 0 + 252#64) .full v0 ∗
          OptU32WordAt (ab 0 + 256#64) .full pm.previousCounter ∗
          ptsToUninit (ab 0 + 264#64) 56 ∗ ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 47
          [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64,
           .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
      intro v0; prog_enter; prog_steps 4; rw [← hc.ab1_eq]; dsimp only [SmLoopSlice]
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 wt.toNat, ab 0 + 252#64, ab 1]) rfl
        (smExt_int32 L dqSlice (wt, ab 0 + 252#64, ab 1, ab 0 + 136#64, slicePtr + 1#64, v0, protoBs, rest, curLen, s)) rfl rfl
      · dsimp only [abiGprPre, smInt32S, deserSubInt32MergeSpec]
        apply pure_frame_pre
        · exact ⟨by bv_omega, rfl, rfl, hbd252, hrest_lt, hrest_le, hrest_drop, hp32, hpBd, hInv⟩
        · sep_frame; exact Entails.rfl
      · intro errBox; dsimp only [abiGprPost, smInt32S, deserSubInt32MergeSpec]
        cases hm32 : mergeUint32 wt rest with
        | none =>
          rw [hm32] at hstep
          refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp128, hs128, hpOut, hsOut⟩ => ?_
          prog_steps_block
          sep_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
          refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
          sep_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
          refine pure_sepConj_elim_left fun herrNz => ?_
          prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
          have h56s : ptsToUninit (ab 0 + 264#64) 56 = (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 48) :=
            uninit_split2 (m := 8) (n := 48)
          sep_rw [h56s]; prog_steps_block; prog_steps_block
          have htry := sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hstep
          have hcntPack := pack_optU32_some_at (slot := ab 0 + 248#64) (v := v0) hbd248
          rw [h252] at hcntPack
          sep_rw [hcntPack]
          have hpmOwn : (L.ops.OptVecSlot 0 s (ab 0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab 0 + 176#64) pm.ciphertext ∗
              L.ops.OptVecSlot 2 s (ab 0 + 200#64) pm.pqRatchet ∗ L.ops.OptVecSlot 3 s (ab 0 + 224#64) pm.addresses ∗
              OptU32WordAt (ab 0 + 248#64) .full (some v0) ∗ OptU32WordAt (ab 0 + 256#64) .full pm.previousCounter) ⊢
              SmProtoFieldsOwn m.Block (ab 0) { pm with counter := some v0 } :=
            smProtoFieldsL_to_own L (ab 0) s { pm with counter := some v0 }
          sep_rw [hpmOwn]
          have hErr0 : ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ⊢ ProstDecodeErr0Own m.Block errBox :=
            Entails.trans (pure_sepConj_intro_left hkn Entails.rfl)
              (sepExists_intro (fun kb' => ⌜DefsLayout.ProstKindNonOwning kb'⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' 0 []) kb)
          sep_rw [hErr0]
          refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := { pm with counter := some v0 }) hc
            hp128 hs128 (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hsretLen htry)
          sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]
          refine Entails.trans ?_ (bupd_intro _); rw [← hre]; dsimp only [SmLoopSlice, Val.encodeLE, Val.as64, ptsToU64]; sep_frame
        | some vn =>
          obtain ⟨v, nextBs⟩ := vn; rw [hm32] at hstep
          refine sepPure2_pull fun ⟨hr0, hn_le, hn_drop⟩ => ?_
          prog_steps_block
          prog_branch_true by rw [hr0]; rfl
          have hn_lt := (mergeUint32_some_suffix hm32).1
          have hInv' : L.ops.Inv s nextBs.length := L.inv_shrink hInv (by omega)
          have hcntPack := pack_optU32_some_at (slot := ab 0 + 248#64) (v := v) hbd248
          rw [h252] at hcntPack; sep_rw [hcntPack]
          refine Entails.trans ?_ (hCont10 v nextBs _ hm32 (by rwa [← hq8]) hn_le hn_drop hInv')
          dsimp only [SmProtoFieldsL, SmLoopSlice]; sep_frame
    prog_steps_block
    cases hcnt : pm.counter with
    | some cv =>
      prog_branch_true by simp [optU32Tag]
      rw [h252]; exact Entails.trans (by dsimp only [optU32Tag]; sep_frame) (hStep47 curV)
    | none =>
      prog_branch_false by simp [optU32Tag]
      have hjoin := ptsToU32_pair_eq_u64 (ab 0 + 248#64) (optU32Tag none) curV
      sep_rw [hjoin]
      prog_enter; prog_steps 2; rw [hq8]
      prog_steps_block
      have hsp := ptsToU64_split_u32 (ab 0 + 248#64) 1#64
      rw [h252] at hsp
      simp only [Val.encodeLE, Val.as64]
      sep_rw [show ptsTo (ab 0 + 248#64) .full (leBytes64 1#64) = ptsToU64 (ab 0 + 248#64) .full 1#64 from rfl, hsp]
      exact Entails.trans (by sep_frame) (hStep47 0#32)
  | true =>
    simp only [↓reduceIte] at hstep hCont10 ⊢
    dsimp only [SmProtoFieldsL]
    sep_rw [optU32_to_u32_pair (ab 0 + 256#64) pm.previousCounter]
    refine sepEx_pull fun curV => sepPure2_pull fun ⟨_, hbd256⟩ => ?_
    have h260 : (ab 0 + 256#64) + 4#64 = ab 0 + 260#64 := by bv_omega
    have hbd260 : (ab 0 + 260#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 260) (sz := 4) (by have := hc.ab0; omega)
    have hStep28 : ∀ v0 : BitVec 32,
        (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
          ProstBufCursorOwn (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          L.ops.OptVecSlot 0 s (ab 0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab 0 + 176#64) pm.ciphertext ∗
          L.ops.OptVecSlot 2 s (ab 0 + 200#64) pm.pqRatchet ∗ L.ops.OptVecSlot 3 s (ab 0 + 224#64) pm.addresses ∗
          OptU32WordAt (ab 0 + 248#64) .full pm.counter ∗
          ptsToU32 (ab 0 + 256#64) .full 1#32 ∗ ptsToU32 (ab 0 + 260#64) .full v0 ∗
          ptsToUninit (ab 0 + 264#64) 56 ∗ ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 28
          [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64,
           .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
      intro v0; prog_enter; prog_steps 4; rw [← hc.ab1_eq]; dsimp only [SmLoopSlice]
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 wt.toNat, ab 0 + 260#64, ab 1]) rfl
        (smExt_int32 L dqSlice (wt, ab 0 + 260#64, ab 1, ab 0 + 136#64, slicePtr + 1#64, v0, protoBs, rest, curLen, s)) rfl rfl
      · dsimp only [abiGprPre, smInt32S, deserSubInt32MergeSpec]
        apply pure_frame_pre
        · exact ⟨by bv_omega, rfl, rfl, hbd260, hrest_lt, hrest_le, hrest_drop, hp32, hpBd, hInv⟩
        · sep_frame; exact Entails.rfl
      · intro errBox; dsimp only [abiGprPost, smInt32S, deserSubInt32MergeSpec]
        cases hm32 : mergeUint32 wt rest with
        | none =>
          rw [hm32] at hstep
          refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp128, hs128, hpOut, hsOut⟩ => ?_
          prog_steps_block
          sep_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
          refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
          sep_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
          refine pure_sepConj_elim_left fun herrNz => ?_
          prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
          have h56s : ptsToUninit (ab 0 + 264#64) 56 = (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 48) :=
            uninit_split2 (m := 8) (n := 48)
          sep_rw [h56s]; prog_steps_block; prog_steps_block
          have htry := sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hstep
          have hprvPack := pack_optU32_some_at (slot := ab 0 + 256#64) (v := v0) hbd256
          rw [h260] at hprvPack
          sep_rw [hprvPack]
          have hpmOwn : (L.ops.OptVecSlot 0 s (ab 0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab 0 + 176#64) pm.ciphertext ∗
              L.ops.OptVecSlot 2 s (ab 0 + 200#64) pm.pqRatchet ∗ L.ops.OptVecSlot 3 s (ab 0 + 224#64) pm.addresses ∗
              OptU32WordAt (ab 0 + 248#64) .full pm.counter ∗ OptU32WordAt (ab 0 + 256#64) .full (some v0)) ⊢
              SmProtoFieldsOwn m.Block (ab 0) { pm with previousCounter := some v0 } :=
            smProtoFieldsL_to_own L (ab 0) s { pm with previousCounter := some v0 }
          sep_rw [hpmOwn]
          have hErr0 : ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ⊢ ProstDecodeErr0Own m.Block errBox :=
            Entails.trans (pure_sepConj_intro_left hkn Entails.rfl)
              (sepExists_intro (fun kb' => ⌜DefsLayout.ProstKindNonOwning kb'⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' 0 []) kb)
          sep_rw [hErr0]
          refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := { pm with previousCounter := some v0 }) hc
            hp128 hs128 (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hsretLen htry)
          sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]
          refine Entails.trans ?_ (bupd_intro _); rw [← hre]; dsimp only [SmLoopSlice, Val.encodeLE, Val.as64, ptsToU64]; sep_frame
        | some vn =>
          obtain ⟨v, nextBs⟩ := vn; rw [hm32] at hstep
          refine sepPure2_pull fun ⟨hr0, hn_le, hn_drop⟩ => ?_
          prog_steps_block
          prog_branch_true by rw [hr0]; rfl
          have hn_lt := (mergeUint32_some_suffix hm32).1
          have hInv' : L.ops.Inv s nextBs.length := L.inv_shrink hInv (by omega)
          have hprvPack := pack_optU32_some_at (slot := ab 0 + 256#64) (v := v) hbd256
          rw [h260] at hprvPack; sep_rw [hprvPack]
          refine Entails.trans ?_ (hCont10 v nextBs _ hm32 (by rwa [← hq8]) hn_le hn_drop hInv')
          dsimp only [SmProtoFieldsL, SmLoopSlice]; sep_frame
    prog_steps_block
    cases hprv : pm.previousCounter with
    | some pv =>
      prog_branch_true by simp [optU32Tag]
      rw [h260]; exact Entails.trans (by dsimp only [optU32Tag]; sep_frame) (hStep28 curV)
    | none =>
      prog_branch_false by simp [optU32Tag]
      have hjoin := ptsToU32_pair_eq_u64 (ab 0 + 256#64) (optU32Tag none) curV
      sep_rw [hjoin]
      prog_enter; prog_steps 2; rw [hq8]
      prog_steps_block
      have hsp := ptsToU64_split_u32 (ab 0 + 256#64) 1#64
      rw [h260] at hsp
      simp only [Val.encodeLE, Val.as64]
      sep_rw [show ptsTo (ab 0 + 256#64) .full (leBytes64 1#64) = ptsToU64 (ab 0 + 256#64) .full 1#64 from rfl, hsp]
      exact Entails.trans (by sep_frame) (hStep28 0#32)

private abbrev smVecBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 37 | ⟨1, _⟩ => 41 | ⟨2, _⟩ => 49 | ⟨3, _⟩ => 33

private abbrev smVecErrBlk : Fin 4 → BlockId
  | ⟨0, _⟩ => 40 | ⟨1, _⟩ => 44 | ⟨2, _⟩ => 52 | ⟨3, _⟩ => 36

private abbrev smVecSlot (ab0 : BitVec 64) : Fin 4 → BitVec 64
  | ⟨0, _⟩ => ab0 + 152#64 | ⟨1, _⟩ => ab0 + 176#64 | ⟨2, _⟩ => ab0 + 200#64 | ⟨3, _⟩ => ab0 + 224#64

private abbrev smVecGet (pm : ProtoSignalMessage) : Fin 4 → Option (List (BitVec 8))
  | ⟨0, _⟩ => pm.ratchetKey | ⟨1, _⟩ => pm.ciphertext | ⟨2, _⟩ => pm.pqRatchet | ⟨3, _⟩ => pm.addresses

private abbrev smVecSet (pm : ProtoSignalMessage) (v : Option (List (BitVec 8))) : Fin 4 → ProtoSignalMessage
  | ⟨0, _⟩ => { pm with ratchetKey := v } | ⟨1, _⟩ => { pm with ciphertext := v }
  | ⟨2, _⟩ => { pm with pqRatchet := v } | ⟨3, _⟩ => { pm with addresses := v }

private abbrev smVecRest
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (pm : ProtoSignalMessage) : Fin 4 → SepProp
  | ⟨0, _⟩ => L.ops.OptVecSlot 1 s (ab0 + 176#64) pm.ciphertext ∗ L.ops.OptVecSlot 2 s (ab0 + 200#64) pm.pqRatchet ∗
      L.ops.OptVecSlot 3 s (ab0 + 224#64) pm.addresses ∗ OptU32WordAt (ab0 + 248#64) .full pm.counter ∗ OptU32WordAt (ab0 + 256#64) .full pm.previousCounter
  | ⟨1, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 2 s (ab0 + 200#64) pm.pqRatchet ∗
      L.ops.OptVecSlot 3 s (ab0 + 224#64) pm.addresses ∗ OptU32WordAt (ab0 + 248#64) .full pm.counter ∗ OptU32WordAt (ab0 + 256#64) .full pm.previousCounter
  | ⟨2, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab0 + 176#64) pm.ciphertext ∗
      L.ops.OptVecSlot 3 s (ab0 + 224#64) pm.addresses ∗ OptU32WordAt (ab0 + 248#64) .full pm.counter ∗ OptU32WordAt (ab0 + 256#64) .full pm.previousCounter
  | ⟨3, _⟩ => L.ops.OptVecSlot 0 s (ab0 + 152#64) pm.ratchetKey ∗ L.ops.OptVecSlot 1 s (ab0 + 176#64) pm.ciphertext ∗
      L.ops.OptVecSlot 2 s (ab0 + 200#64) pm.pqRatchet ∗ OptU32WordAt (ab0 + 248#64) .full pm.counter ∗ OptU32WordAt (ab0 + 256#64) .full pm.previousCounter

private theorem smProtoFieldsL_split
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (pm : ProtoSignalMessage) (idx : Fin 4) :
    SmProtoFieldsL L ab0 s pm ⊢
      L.ops.OptVecSlot idx s (smVecSlot ab0 idx) (smVecGet pm idx) ∗ smVecRest L ab0 s pm idx := by
  fin_cases idx <;> dsimp only [SmProtoFieldsL, smVecSlot, smVecGet, smVecRest] <;> sep_perm

private theorem smProtoFieldsL_unsplit
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (ab0 : BitVec 64) (s s' : L.ops.State) (pm : ProtoSignalMessage) (v : Option (List (BitVec 8))) (idx : Fin 4)
    (hEq : ∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) :
    (L.ops.OptVecSlot idx s' (smVecSlot ab0 idx) v ∗ smVecRest L ab0 s pm idx) ⊢
      SmProtoFieldsL L ab0 s' (smVecSet pm v idx) := by
  fin_cases idx <;> dsimp only [SmProtoFieldsL, smVecSlot, smVecSet, smVecRest]
  · rw [hEq 1 (by decide), hEq 2 (by decide), hEq 3 (by decide)]; sep_perm
  · rw [hEq 0 (by decide), hEq 2 (by decide), hEq 3 (by decide)]; sep_perm
  · rw [hEq 0 (by decide), hEq 1 (by decide), hEq 3 (by decide)]; sep_perm
  · rw [hEq 0 (by decide), hEq 1 (by decide), hEq 2 (by decide)]; sep_perm

private theorem smVecRest_err_to_own
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (ab0 : BitVec 64) (s : L.ops.State) (pm : ProtoSignalMessage) (oldBs : List (BitVec 8)) (idx : Fin 4) :
    (RustVecU8Own m.Block (smVecSlot ab0 idx) .full oldBs ∗ smVecRest L ab0 s pm idx) ⊢
      SmProtoFieldsOwn m.Block ab0 (smVecSet pm (some oldBs) idx) := by
  fin_cases idx <;> dsimp only [SmProtoFieldsOwn, smVecSlot, smVecSet, smVecRest]
  · sep_rw [optVec_to_some (block := m.Block) (slot := ab0 + 152#64) (bs := oldBs),
      L.optVecSlot_to_own 1 s (ab0 + 176#64) pm.ciphertext, L.optVecSlot_to_own 2 s (ab0 + 200#64) pm.pqRatchet,
      L.optVecSlot_to_own 3 s (ab0 + 224#64) pm.addresses]; sep_perm
  · sep_rw [optVec_to_some (block := m.Block) (slot := ab0 + 176#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 152#64) pm.ratchetKey, L.optVecSlot_to_own 2 s (ab0 + 200#64) pm.pqRatchet,
      L.optVecSlot_to_own 3 s (ab0 + 224#64) pm.addresses]; sep_perm
  · sep_rw [optVec_to_some (block := m.Block) (slot := ab0 + 200#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 152#64) pm.ratchetKey, L.optVecSlot_to_own 1 s (ab0 + 176#64) pm.ciphertext,
      L.optVecSlot_to_own 3 s (ab0 + 224#64) pm.addresses]; sep_perm
  · sep_rw [optVec_to_some (block := m.Block) (slot := ab0 + 224#64) (bs := oldBs),
      L.optVecSlot_to_own 0 s (ab0 + 152#64) pm.ratchetKey, L.optVecSlot_to_own 1 s (ab0 + 176#64) pm.ciphertext,
      L.optVecSlot_to_own 2 s (ab0 + 200#64) pm.pqRatchet]; sep_perm

private theorem sm_vec_err_to_69
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (idx : Fin 4) {errBox : BitVec 64} {verByte : BitVec 8} {pa sa : Nat}
    {pm : ProtoSignalMessage} {s : L.ops.State} {oldBs sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs9 : 9 ≤ bs.length)
    (hp128 : mallocPhysCost 128 ≤ pa) (hs128 : mallocSlotsCost 128 ≤ sa)
    (hpOut : physOut ≤ pa - mallocPhysCost 128) (hsOut : slotsOut ≤ sa - mallocSlotsCost 128)
    (hsretLen : sretBs.length = 120)
    (htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ptsToU64 (ab 1) .full (ab 0 + 136#64) ∗ ptsToUninit (ab 0 + 136#64) 16 ∗
      RustVecU8Own m.Block (smVecSlot (ab 0) idx) .full oldBs ∗ smVecRest L (ab 0) s pm idx ∗
      ptsToUninit (ab 0 + 264#64) 56 ∗ ptsTo sretPtr .full sretBs ∗
      ProstDecodeErr0Own m.Block errBox ∗ SmLoopSlice slicePtr dqSlice bs ∗ m.Heap pa sa) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab)
        (smVecErrBlk idx)
        [.int .w64 errBox, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64)] := by
  have h56s : ptsToUninit (ab 0 + 264#64) 56 = (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 48) :=
    uninit_split2 (m := 8) (n := 48)
  have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs :=
    (slice_split_proto hbs9 hc.slice_bd).symm
  sep_rw [h56s, smVecRest_err_to_own L (ab 0) s pm oldBs idx, hre]
  fin_cases idx
  · prog_steps_block; prog_steps_block
    refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := smVecSet pm (some oldBs) 0) hc
      hp128 hs128 hpOut hsOut hsretLen htry)
    sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; sep_frame
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := smVecSet pm (some oldBs) 1) hc
      hp128 hs128 hpOut hsOut hsretLen htry)
    sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; sep_frame
  · prog_steps_block; prog_steps_block; prog_steps_block
    refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := smVecSet pm (some oldBs) 2) hc
      hp128 hs128 hpOut hsOut hsretLen htry)
    sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; sep_frame
  · prog_steps_block; prog_steps_block
    refine smWpBlk_bupd_pre ?_ (sm_blk69 L (errBox := errBox) (verByte := verByte) (pm := smVecSet pm (some oldBs) 3) hc
      hp128 hs128 hpOut hsOut hsretLen htry)
    sep_rw [sm_cur_err_reclaim (ab 0) (ab 1) hc.ab1_eq]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Val.encodeLE, Val.as64, ptsToU64]; sep_frame

private theorem sm_vec_zero_pack
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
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

private theorem sm_arm_vec
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (idx : Fin 4) {wt : WireType} {curLen : Nat} {verByte : BitVec 8}
    {pm : ProtoSignalMessage} {s : L.ops.State} {rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs9 : 9 ≤ bs.length) (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hver : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hrest_lt : rest.length < curLen)
    (hrest_le : rest.length ≤ ((bs.take (bs.length - 8)).drop 1).length)
    (hrest_drop : rest = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - rest.length))
    (hInv : L.ops.Inv s curLen) (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 120)
    (hstep : match mergeBytes wt rest with
      | none => protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = none
      | some (valBs, nextBs) =>
        decodeLoop nextBs.length (smVecSet pm (some valBs) idx) nextBs =
          protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1))
    (hCont10 : ∀ valBs nextBs s' q8', mergeBytes wt rest = some (valBs, nextBs) →
      q8'.truncate 64 = q8.truncate 64 →
      nextBs.length ≤ ((bs.take (bs.length - 8)).drop 1).length →
      nextBs = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - nextBs.length) →
      L.ops.Inv s' nextBs.length →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - nextBs.length)) nextBs ∗
        SmProtoFieldsL L (ab 0) s' (smVecSet pm (some valBs) idx) ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s') ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
           .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
           .int .w64 (ab 0 + 336#64), .v128 q8']) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - rest.length)) rest ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab)
        (smVecBlk idx)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64,
         .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
  let protoBs := (bs.take (bs.length - 8)).drop 1
  have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
  have hpLe : protoBs.length ≤ bsLen := by omega
  have hpBd : (slicePtr + 1#64).toNat + protoBs.length ≤ 2 ^ 64 := by
    have h1 := hc.slice_bd; have h2 : (slicePtr + 1#64).toNat = slicePtr.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  sep_rw [smProtoFieldsL_split L (ab 0) s pm idx]
  have hCallBlk : ∀ (oldBs : List (BitVec 8)),
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        L.ops.VecSlot idx s (smVecSlot (ab 0) idx) oldBs ∗ smVecRest L (ab 0) s pm idx ∗
        ptsToUninit (ab 0 + 264#64) 56 ∗ ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab)
        (match idx with | ⟨0, _⟩ => 39 | ⟨1, _⟩ => 43 | ⟨2, _⟩ => 51 | ⟨3, _⟩ => 35)
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64,
         .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
    intro oldBs
    have hToOpt := fun s' valBs => L.vecSlot_to_opt_some idx s' (smVecSlot (ab 0) idx) valBs
    have hUnsplit := fun s' valBs hEq => smProtoFieldsL_unsplit L (ab 0) s s' pm (some valBs) idx hEq
    have hErr69 := fun errBox pa sa hp128 hs128 hpOut hsOut htry =>
      sm_vec_err_to_69 L idx (dqSlice := dqSlice) (physOut := physOut) (slotsOut := slotsOut)
        (errBox := errBox) (verByte := verByte) (pa := pa) (sa := sa) (pm := pm) (s := s) (oldBs := oldBs)
        hc hbs9 hp128 hs128 hpOut hsOut hsretLen htry
    fin_cases idx <;> (
      dsimp only [smVecSlot, smVecErrBlk] at hToOpt hUnsplit hErr69 ⊢
      prog_enter
      prog_steps 3; rw [← hc.ab1_eq]
      dsimp only [SmLoopSlice]
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (xs := [BitVec.ofNat 64 wt.toNat, _, ab 1]) rfl
        (smExt_bytes L dqSlice (_, wt, _, ab 1, ab 0 + 136#64, slicePtr + 1#64, oldBs, protoBs, rest, curLen, s)) rfl rfl
      · dsimp only [abiGprPre, smBytesS, deserSubBytesMergeVecSpec]
        apply pure_frame_pre
        · exact ⟨by bv_omega, rfl, rfl, hrest_lt, hrest_le, hrest_drop, hpLe, hbsLen32, hpBd, hInv⟩
        · sep_frame; exact Entails.rfl
      · intro errBox; dsimp only [abiGprPost, smBytesS, deserSubBytesMergeVecSpec]
        cases hmb : mergeBytes wt rest with
        | none =>
          rw [hmb] at hstep
          refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp128, hs128, hpOut, hsOut⟩ => ?_
          prog_steps_block
          sep_rw [show ProstDecodeErr0Own m.Block errBox = _ from rfl]
          refine sepEx_pull fun kb => sepPure2_pull fun hkn => ?_
          sep_rw [prostDecodeErrorInner_peek_nz m.Block errBox kb 0 []]
          refine pure_sepConj_elim_left fun herrNz => ?_
          prog_branch_false by rw [beq_eq_false_iff_ne]; exact herrNz
          have hErr0 : ProstDecodeErrorInnerOwn m.Block errBox kb 0 [] ⊢ ProstDecodeErr0Own m.Block errBox :=
            Entails.trans (pure_sepConj_intro_left hkn Entails.rfl)
              (sepExists_intro (fun kb' => ⌜DefsLayout.ProstKindNonOwning kb'⌝ ∗ ProstDecodeErrorInnerOwn m.Block errBox kb' 0 []) kb)
          sep_rw [hErr0]
          have htry := sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hstep
          refine Entails.trans ?_ (hErr69 errBox pa sa hp128 hs128 (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) htry)
          dsimp only [smVecSlot, SmLoopSlice]; sep_frame
        | some vn =>
          obtain ⟨valBs, nextBs⟩ := vn; rw [hmb] at hstep
          refine sepEx_pull fun s' => sepPure2_pull fun ⟨hr0, hInv', hEq, hn_le, hn_drop⟩ => ?_
          prog_steps_block
          prog_branch_true by rw [hr0]; rfl
          sep_rw [hToOpt s' valBs, hUnsplit s' valBs hEq]
          refine Entails.trans ?_ (hCont10 valBs nextBs s' _ hmb (by assumption) hn_le hn_drop hInv')
          dsimp only [SmLoopSlice]; sep_frame)
  cases hcurF : smVecGet pm idx with
  | some oldBs =>
    sep_rw [L.optVecSlot_some_unpack idx s (smVecSlot (ab 0) idx) oldBs]
    refine sepEx_pull fun cap => sepPure2_pull fun ⟨hcap63, hcapEq⟩ => ?_
    have hRep := L.vecSlot_repack idx s (smVecSlot (ab 0) idx) cap oldBs hcapEq
    fin_cases idx <;> (
      dsimp only [smVecBlk, smVecSlot] at hCallBlk hRep ⊢
      prog_steps_block
      prog_branch_true by rw [l1_not_beq_zero, bne_iff_ne]; bv_omega
      sep_rw [hRep]
      refine Entails.trans ?_ (hCallBlk oldBs); sep_frame)
  | none =>
    sep_rw [L.optVecSlot_none_unpack idx s (smVecSlot (ab 0) idx)]
    refine sepEx_pull fun t1 => sepEx_pull fun t2 => sepPure2_pull fun ⟨hcap0, hbdS, ht1, ht2⟩ => ?_
    have hPack := sm_vec_zero_pack L idx s (smVecSlot (ab 0) idx) hcap0 hbdS
    fin_cases idx <;> (
      dsimp only [smVecBlk, smVecSlot] at hCallBlk hbdS hPack ⊢
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hPack
      prog_steps_block
      prog_branch_false by decide
      prog_steps_block
      sep_rw [hPack]
      refine Entails.trans ?_ (hCallBlk []); sep_frame)

private theorem sm_blk19_dispatch
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {key : BitVec 64} {verByte : BitVec 8}
    {pm : ProtoSignalMessage} {s : L.ops.State} {cur rest sretBs : List (BitVec 8)} {q8 : BitVec 128}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs9 : 9 ≤ bs.length) (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hver : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hq8 : q8.truncate 64 = 1#64) (hcur_pos : 1 ≤ cur.length)
    (hdv : decodeVarint cur = some (key, rest))
    (hrest_lt : rest.length < cur.length)
    (hrest_le : rest.length ≤ ((bs.take (bs.length - 8)).drop 1).length)
    (hrest_drop : rest = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - rest.length))
    (hdec : decodeLoop cur.length pm cur = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1))
    (hbnd : SmFieldsBounded bs.length pm) (hInv : L.ops.Inv s cur.length)
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS) (hsretLen : sretBs.length = 120)
    (hIH : ∀ pm' s' nextBs q8', nextBs.length < cur.length →
      nextBs.length ≤ ((bs.take (bs.length - 8)).drop 1).length →
      nextBs = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - nextBs.length) →
      decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) →
      SmFieldsBounded bs.length pm' → L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 →
      nextBs ≠ [] →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - nextBs.length)) nextBs ∗
        SmProtoFieldsL L (ab 0) s' pm' ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s') ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 11
          [.int .w64 (BitVec.ofNat 64 nextBs.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (ab 0 + 144#64),
           .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 136#64), .int .w64 (ab 0 + 336#64), .v128 q8']) :
    (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
      ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
        ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - rest.length)) rest ∗
      SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
      ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 19
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
         .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 key,
         .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
  let protoBs := (bs.take (bs.length - 8)).drop 1
  have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
  have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs :=
    (slice_split_proto hbs9 hc.slice_bd).symm
  have h152b : (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 136#64) 16) ⊢ |==> ptsToUninit (ab 0) 152 :=
    bupd_join_u (bupd_intro _) (bupd_intro _)
  have hCurCons : ∃ b0 rest0, cur = b0 :: rest0 := by
    cases cur with
    | nil => simp at hcur_pos
    | cons b0 rest0 => exact ⟨b0, rest0, rfl⟩
  rcases hCurCons with ⟨b0, rest0, hcurEq⟩
  have hcurLen : cur.length = rest0.length + 1 := by simp [hcurEq]
  have hErrTo59 : ∀ (tagW : BitVec 64) (k : Nat),
      k < 11 → tagW = speTagBaseWord + BitVec.ofNat 64 k → decodeKey cur = none →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 59
        [.int .w64 tagW, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 slicePtr, .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 336#64)] := by
    intro tagW k hk htag hdkNone
    have hnone : protoSignalCodec.decode protoBs = none := by
      rw [← hdec, hcurEq]; dsimp only [List.length_cons, decodeLoop]; rw [← hcurEq, hdkNone]
    have htry := sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hnone
    sep_rw [L.exit_err_from hcur_pos hInv]
    refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hp72, hs72, hpOut, hsOut⟩ => ?_
    sep_rw [smProtoFieldsL_to_own L (ab 0) s pm, hre]
    refine smWpBlk_bupd_pre ?_ (sm_blk59 L (verByte := verByte) (pm := pm) hc hk htag hp72 hs72
      (Nat.le_trans herrP hpOut) (Nat.le_trans herrS hsOut) hsretLen htry)
    sep_rw [cursor_to_uninit (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest, h152b]
    refine Entails.trans ?_ (bupd_intro _); sep_frame
  have h56_8840 : ptsToUninit (ab 0 + 264#64) 56 =
      (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 40) := by
    rw [uninit_split2 (a := ab 0 + 264#64) (a' := ab 0 + 272#64) (m := 8) (n := 48),
      uninit_split2 (a := ab 0 + 272#64) (a' := ab 0 + 280#64) (m := 8) (n := 40)]
  have h56_rec : ∀ w : BitVec 64,
      (ptsToUninit (ab 0 + 264#64) 8 ∗ ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (.int .w64 w)) ∗
        ptsToUninit (ab 0 + 280#64) 40) ⊢ |==> ptsToUninit (ab 0 + 264#64) 56 := fun w => by
    have h48 : (ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w64 (.int .w64 w)) ∗ ptsToUninit (ab 0 + 280#64) 40) ⊢
        |==> ptsToUninit (ab 0 + 272#64) 48 := bupd_join_u (bupd_u (by simp [Val.encodeLE, Val.as64])) (bupd_intro _)
    exact bupd_join_u (bupd_intro _) h48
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
        exact hErrTo59 _ 5 (by omega) (by decide) hdkNone
      · have htagPos : 1 ≤ key.toNat / 8 := by omega
        prog_branch_false by
          rw [beq_eq_false_iff_ne, htag32]; intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.toNat / 8 < 2 ^ 32 by omega)] at ht; omega
        have hdkSome := decodeKey_of_valid hdv hk32 hwtSome htagPos
        have hLoopEq : match mergeField pm (key.toNat / 8) wt rest with
            | none => protoSignalCodec.decode protoBs = none
            | some (pm', nextBs) => decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode protoBs := by
          have h1 := hdec; rw [hcurEq] at h1; dsimp only [List.length_cons, decodeLoop] at h1
          rw [← hcurEq, hdkSome] at h1; dsimp only at h1
          cases hmf : mergeField pm (key.toNat / 8) wt rest with
          | none => rw [hmf] at h1; exact h1.symm
          | some pr =>
            obtain ⟨pm', nextBs⟩ := pr; rw [hmf] at h1; dsimp only at h1
            have hn_le_rest := (sm_mergeField_suffix_only hmf).1
            rw [← h1]; exact sm_decodeLoop_fuel_irrel nextBs.length rest0.length pm' nextBs (Nat.le_refl _) (by omega)
        have hwtEq : key &&& 7#64 = BitVec.ofNat 64 wt.toNat := by
          apply BitVec.eq_of_toNat_eq; rw [hand7, hwtNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.toNat % 8 < 2 ^ 64 by omega)]
        rw [hwtEq, htag64]
        let tag := key.toNat / 8
        have hLoopTag : match mergeField pm tag wt rest with
            | none => protoSignalCodec.decode protoBs = none
            | some (pm', nextBs) => decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode protoBs := hLoopEq
        have ht29 : tag < 2 ^ 29 := htag29
        have htagTr : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by bv_omega
        have hrest_bs : rest.length ≤ bs.length := by
          have : ((bs.take (bs.length - 8)).drop 1).length = bs.length - 9 := by simp; omega
          omega
        have hContStep : ∀ pm' s' nextBs q8',
            mergeField pm tag wt rest = some (pm', nextBs) →
            nextBs.length ≤ protoBs.length →
            nextBs = protoBs.drop (protoBs.length - nextBs.length) →
            L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 →
            (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
              ProstBufCursorOwn (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
              SmProtoFieldsL L (ab 0) s' pm' ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
              ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s') ⊢
            smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 10
              [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr,
               .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (verByte.zeroExtend 64),
               .int .w64 (ab 0 + 336#64), .v128 q8'] := by
          intro pm' s' nextBs q8' hmf hn_le hn_drop hInv' hq8'
          have hdec' : decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode protoBs := by
            rw [hmf] at hLoopEq; exact hLoopEq
          have hn_lt : nextBs.length < cur.length := Nat.lt_of_le_of_lt (sm_mergeField_suffix_only hmf).1 hrest_lt
          have hbnd' := sm_mergeField_bounded hbnd hrest_bs hmf
          exact sm_blk10_step L hc hbs_max hbs9 hver hv3 hv4 hn_le hdec' hbnd' hInv' hokP hokS hsretLen
            (fun hne => hIH pm' s' nextBs q8' hn_lt hn_le hn_drop hdec' hbnd' hInv' hq8' hne)
        prog_steps_block
        by_cases hgt3 : 3 < tag
        · prog_branch_true by
            rw [htagTr, l1_sgt_iff, BitVec.slt, decide_eq_true_eq,
              BitVec.toInt_eq_toNat_of_lt (by decide),
              BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)]; omega)]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 32)]; omega
          prog_steps_block
          by_cases ht4 : tag = 4
          · prog_branch_true by rw [htagTr, ht4]; rfl
            refine sm_arm_vec L 1 hc hbs9 hbsLen hbsLen32 hver hv3 hv4 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
              (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                hContStep _ s' nextBs q8' (by rw [ht4]; dsimp only [mergeField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
            rw [ht4] at hLoopTag; dsimp only [mergeField] at hLoopTag
            cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
          · prog_branch_false by
              rw [htagTr, l1_sub_eq_zero_iff, beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)] at ht; omega
            prog_steps_block
            by_cases ht5 : tag = 5
            · prog_branch_true by rw [htagTr, ht5]; rfl
              refine sm_arm_vec L 2 hc hbs9 hbsLen hbsLen32 hver hv3 hv4 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                  hContStep _ s' nextBs q8' (by rw [ht5]; dsimp only [mergeField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
              rw [ht5] at hLoopTag; dsimp only [mergeField] at hLoopTag
              cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
            · prog_branch_false by
                rw [htagTr, l1_sub_eq_zero_iff, beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)] at ht; omega
              prog_steps_block
              by_cases ht6 : tag = 6
              · prog_branch_false by rw [htagTr, ht6]; rfl
                refine sm_arm_vec L 3 hc hbs9 hbsLen hbsLen32 hver hv3 hv4 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                  (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                    hContStep _ s' nextBs q8' (by rw [ht6]; dsimp only [mergeField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
                rw [ht6] at hLoopTag; dsimp only [mergeField] at hLoopTag
                cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
              · prog_branch_true by
                  rw [htagTr, l1_sub_eq_zero_iff, l1_not_beq_zero, bne_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)] at ht; omega
                have hge7 : ∃ n, tag = n + 7 := ⟨tag - 7, by omega⟩
                rcases hge7 with ⟨n7, hn7⟩
                refine sm_arm_skip L hc hbs9 hver hv3 hv4 htag29 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                  (fun nextBs q8' hsk hq8' hn_le hn_drop hInv' =>
                    hContStep pm s nextBs q8' (by
                      rw [show key.toNat / 8 = n7 + 7 from hn7] at hsk
                      rw [hn7]; dsimp only [mergeField]; rw [hsk]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
                rw [show key.toNat / 8 = n7 + 7 from hn7]
                rw [hn7] at hLoopTag; dsimp only [mergeField] at hLoopTag
                cases hsk : skipField (2 * rest.length + 2) recursionLimit (n7 + 7) wt rest <;> (rw [hsk] at hLoopTag; exact hLoopTag)
        · prog_branch_false by
            rw [htagTr, l1_sgt_iff, BitVec.slt, decide_eq_false_iff_not,
              BitVec.toInt_eq_toNat_of_lt (by decide),
              BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)]; omega)]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 32)]; omega
          prog_steps_block
          by_cases ht1 : tag = 1
          · prog_branch_true by rw [htagTr, ht1]; rfl
            refine sm_arm_vec L 0 hc hbs9 hbsLen hbsLen32 hver hv3 hv4 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
              (fun valBs nextBs s' q8' hmb hq8' hn_le hn_drop hInv' =>
                hContStep _ s' nextBs q8' (by rw [ht1]; dsimp only [mergeField]; rw [hmb]; rfl) hn_le hn_drop hInv' (by rwa [← hq8]))
            rw [ht1] at hLoopTag; dsimp only [mergeField] at hLoopTag
            cases hmb : mergeBytes wt rest <;> (rw [hmb] at hLoopTag; exact hLoopTag)
          · prog_branch_false by
              rw [htagTr, l1_sub_eq_zero_iff, beq_eq_false_iff_ne]; intro h; have ht := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tag < 2 ^ 32 by omega)] at ht; omega
            prog_steps_block
            by_cases ht2 : tag = 2
            · prog_branch_true by rw [htagTr, ht2]; rfl
              refine sm_arm_u32 L false hc hbs9 hver hv3 hv4 hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht2]; dsimp only [mergeField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht2] at hLoopTag; dsimp only [mergeField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
            · have ht3 : tag = 3 := by omega
              prog_branch_false by rw [htagTr, ht3]; decide
              prog_steps_block
              prog_branch_false by rw [htagTr, ht3]; rfl
              refine sm_arm_u32 L true hc hbs9 hver hv3 hv4 hq8 hrest_lt hrest_le hrest_drop hInv herrP herrS hsretLen ?_
                (fun v nextBs q8' hm32 hq8' hn_le hn_drop hInv' =>
                  hContStep _ s nextBs q8' (by rw [ht3]; dsimp only [mergeField]; rw [hm32]; rfl) hn_le hn_drop hInv' hq8')
              rw [ht3] at hLoopTag; dsimp only [mergeField] at hLoopTag
              cases hm32 : mergeUint32 wt rest <;> (rw [hm32] at hLoopTag; exact hLoopTag)
    · prog_branch_true by
        rw [BitVec.ule, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, hand7]; omega
      have hdkNone := decodeKey_none_of_wt_ge6 hdv hk32 (by omega)
      sep_rw [h56_8840]; prog_steps_block
      refine smWpBlk_bupd_pre ?_ (hErrTo59 _ 3 (by omega) (by decide) hdkNone)
      sep_rw [h56_rec (key &&& 7#64)]; refine Entails.trans ?_ (bupd_intro _); sep_frame
  · have hlsrNe : (key >>> 32 != 0#64) = true := by
      rw [bne_iff_ne]; intro h; exact hk32 ((lsr32_eq_zero_iff key).mp (beq_iff_eq.mpr h))
    prog_branch_true by exact hlsrNe
    have hdkNone := decodeKey_none_of_ge32 hdv (by omega)
    sep_rw [h56_8840]; prog_steps_block
    refine smWpBlk_bupd_pre ?_ (hErrTo59 _ 4 (by omega) (by decide) hdkNone)
    sep_rw [h56_rec key]; refine Entails.trans ?_ (bupd_intro _); sep_frame

private theorem sm_loop_11
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {verByte : BitVec 8} {sretBs : List (BitVec 8)}
    (hc : SmCtx ab sretPtr slicePtr bs) (hbs_max : bs.length ≤ MAX_MALLOC_REQ)
    (hbs9 : 9 ≤ bs.length) (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hver : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS) (hsretLen : sretBs.length = 120) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (pm : ProtoSignalMessage) (s : L.ops.State) (q8 : BitVec 128),
      cur.length = n → cur ≠ [] →
      cur.length ≤ ((bs.take (bs.length - 8)).drop 1).length →
      cur = ((bs.take (bs.length - 8)).drop 1).drop (((bs.take (bs.length - 8)).drop 1).length - cur.length) →
      decodeLoop cur.length pm cur = protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) →
      SmFieldsBounded bs.length pm → L.ops.Inv s cur.length → q8.truncate 64 = 1#64 →
      (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
        ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 (((bs.take (bs.length - 8)).drop 1).length - cur.length)) cur ∗
        SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
        ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ⊢
        smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 11
          [.int .w64 (BitVec.ofNat 64 cur.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (ab 0 + 144#64),
           .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 136#64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cur pm s q8 hcurN hcurNe hcur_le hcur_drop hdec hbnd hInv hq8
    let protoBs := (bs.take (bs.length - 8)).drop 1
    let curPtr := (slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - cur.length)
    have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
    have hp32 : protoBs.length < 2 ^ 32 := by have := hc.bs_lt; omega
    have hp64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hp32 (by decide)
    have hpBd : (slicePtr + 1#64).toNat + protoBs.length ≤ 2 ^ 64 := by have := hc.slice_bd; bv_omega
    have hre : SmLoopSlice slicePtr dqSlice bs = ptsTo slicePtr dqSlice bs := (slice_split_proto hbs9 hc.slice_bd).symm
    have hIH : ∀ pm' s' nextBs q8', nextBs.length < cur.length →
        nextBs.length ≤ protoBs.length → nextBs = protoBs.drop (protoBs.length - nextBs.length) →
        decodeLoop nextBs.length pm' nextBs = protoSignalCodec.decode protoBs →
        SmFieldsBounded bs.length pm' → L.ops.Inv s' nextBs.length → q8'.truncate 64 = 1#64 → nextBs ≠ [] →
        (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
          ProstBufCursorOwn (ab 1) (ab 0 + 136#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          SmProtoFieldsL L (ab 0) s' pm' ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
          ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s') ⊢
          smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 11
            [.int .w64 (BitVec.ofNat 64 nextBs.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0 + 152#64), .int .w64 1#64, .int .w64 (ab 0 + 144#64),
             .int .w64 (verByte.zeroExtend 64), .int .w64 (ab 0 + 136#64), .int .w64 (ab 0 + 336#64), .v128 q8'] :=
      fun pm' s' nextBs q8' hlt hle hdrop hdec' hbnd' hInv' hq8' hne' =>
        ih nextBs.length (by omega) nextBs pm' s' q8' rfl hne' hle hdrop hdec' hbnd' hInv' hq8'
    cases cur with
    | nil => exact absurd rfl hcurNe
    | cons b0 curTail =>
      change (b0 :: curTail).length ≤ protoBs.length at hcur_le
      change b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length) at hcur_drop
      have hcurPos : 1 ≤ (b0 :: curTail).length := by simp
      have hcur64 : (b0 :: curTail).length < 2 ^ 64 := by omega
      have hdecNone_of_dv : decodeVarint (b0 :: curTail) = none →
          SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
        intro hdvN
        have hdkN : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdvN]
        have hloopN : protoSignalCodec.decode protoBs = none := by
          rw [← hdec, show (b0 :: curTail).length = curTail.length + 1 from rfl]; simp [decodeLoop, hdkN]
        exact sm_tryFrom_err_of_decode_none hbs9 hver hv3 hv4 hloopN
      have hcurBd_of : ∀ k, k ≤ protoBs.length →
          ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - k)).toNat + k ≤ 2 ^ 64 := fun k hk => by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : protoBs.length - k < 2 ^ 64)]
        have hmod := Nat.mod_le ((slicePtr + 1#64).toNat + (protoBs.length - k)) (2 ^ 64)
        omega
      have hcat1 : protoBs = protoBs.take (protoBs.length - (b0 :: curTail).length) ++ (b0 :: curTail) := by
        conv_lhs => rw [← List.take_append_drop (protoBs.length - (b0 :: curTail).length) protoBs]
        exact congrArg (List.take (protoBs.length - (b0 :: curTail).length) protoBs ++ ·) hcur_drop.symm
      have hsplit0 : ptsTo (slicePtr + 1#64) dqSlice protoBs =
          (ptsTo (slicePtr + 1#64) dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
           ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) := by
        have hcat : protoBs = (protoBs.take (protoBs.length - (b0 :: curTail).length) ++ [b0]) ++ curTail := by
          rw [List.append_assoc, List.singleton_append]; exact hcat1
        conv_lhs => rw [hcat]
        have htakeL : (protoBs.take (protoBs.length - (b0 :: curTail).length)).length =
            protoBs.length - (b0 :: curTail).length := by rw [List.length_take, Nat.min_eq_left (by omega)]
        rw [ptsTo_append (by rw [← List.length_append, ← hcat]; exact hp64.le),
          ptsTo_append (by simp only [List.length_singleton, htakeL]; omega)]
        simp only [List.length_append, List.length_singleton, htakeL, ptsToU8, curPtr, BitVec.ofNat_add, BitVec.add_assoc, sepConj_assoc]
      sep_rw [cursor_unpack (ab 1) (ab 0 + 136#64) curPtr (b0 :: curTail)]
      refine pure_sepConj_elim_left fun ⟨hb1, hb2, hb3⟩ => ?_
      dsimp only [SmLoopSlice]; sep_rw [hsplit0]
      prog_steps_block
      sep_rw [hsplit0.symm]
      by_cases hb7 : (b0.signExtend 64 &&& 0x8000000000000000#64 != 0#64) = true
      · prog_branch_true by exact hb7
        -- Shared helper for B15 (fast slice varint decode)
        have hBlk15 : (11 ≤ (b0 :: curTail).length ∨ ((b0 :: curTail).getLast hcurNe).getLsbD 7 = false) →
            (SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
              ptsToU64 (ab 1) .full (ab 0 + 136#64) ∗ ptsToU64 (ab 0 + 136#64) .full curPtr ∗
              ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
              SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
              ptsTo sretPtr .full sretBs ∗
              ptsToU8 slicePtr dqSlice (bs.headD 0) ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - 8)) dqSlice (bs.drop (bs.length - 8)) ∗
              L.ops.LoopHeap s) ⊢
              smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 15
                [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 (b0 :: curTail).length), .int .w64 sretPtr,
                 .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr, .int .w64 (ab 0 + 152#64),
                 .int .w64 1#64, .int .w64 (ab 0 + 144#64), .int .w64 (verByte.zeroExtend 64),
                 .int .w64 (ab 0 + 136#64), .int .w64 (ab 0 + 336#64), .v128 q8] := by
          intro hcond
          have h56s : ptsToUninit (ab 0 + 264#64) 56 = (ptsToUninit (ab 0 + 264#64) 24 ∗ ptsToUninit (ab 0 + 288#64) 32) :=
            uninit_split2 (a := ab 0 + 264#64) (a' := ab 0 + 288#64) (m := 24) (n := 32)
          sep_rw [h56s]; prog_steps_block
          apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
            (xs := [ab 0 + 264#64, curPtr, BitVec.ofNat 64 (b0 :: curTail).length]) rfl
            (smExt_vslice L dqSlice (ab 0 + 264#64, slicePtr + 1#64, protoBs, b0 :: curTail, s)) rfl rfl
          · dsimp only [abiGprPre, smVSliceS, deserSubDecodeVarintSliceSpec]
            apply pure_frame_pre ⟨rfl, rfl, rfl, ⟨hcurNe, hcond⟩, hcur_le, hcur_drop, hp32,
              add_off_bd (by have := hc.ab0; omega), hpBd, hInv⟩
            sep_frame; exact Entails.rfl
          · dsimp only [abiGprPost, smVSliceS, deserSubDecodeVarintSliceSpec]
            cases hdv : decodeVarint (b0 :: curTail) with
            | none =>
              refine sepEx_pull fun boxPtr => sepEx_pull fun pad8 => sepEx_pull fun pa => sepEx_pull fun sa =>
                sepPure2_pull fun ⟨hpad8, hboxNz, hpa, hsa⟩ => ?_
              sep_rw [ptsToU64_split_u32 (ab 0 + 264#64) 1#64]
              prog_steps_block
              prog_branch_true by decide
              sep_rw [(ptsToU64_split_u32 (ab 0 + 264#64) 1#64).symm, smProtoFieldsL_to_own L (ab 0) s pm]
              have hre' : (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗
                  ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - 8)) dqSlice (bs.drop (bs.length - 8))) =
                  ptsTo slicePtr dqSlice bs := hre
              sep_rw [hre']
              refine Entails.trans ?_ (sm_blk61_err L (curPtr := curPtr) (curLenW := BitVec.ofNat 64 (b0 :: curTail).length)
                (pm := pm) hc (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa)
                hboxNz hpad8 hsretLen (hdecNone_of_dv hdv))
              sep_frame
            | some vr =>
              rcases vr with ⟨key, rest⟩; dsimp only
              have ⟨hk1, hkle, hsub, hptr, hlt, hle, hdrop⟩ :=
                slice_varint_cursor_advance (protoPtr := slicePtr + 1#64) hdv hcur_le hcur_drop hp32
              sep_rw [ptsToU64_split_u32 (ab 0 + 264#64) 0#64]
              prog_steps_block
              prog_branch_false by decide
              prog_steps_block
              prog_branch_false by
                rw [l1_not_ule_eq, BitVec.ult, decide_eq_false_iff_not]
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
                  Nat.mod_eq_of_lt (show (b0 :: curTail).length - rest.length < 2 ^ 64 by omega)]
                omega
              prog_enter; prog_steps 5
              have h56_rec : (ptsToU32 (ab 0 + 264#64) .full 0#32 ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
                  ptsToU64 (ab 0 + 272#64) .full key ∗
                  ptsToU64 (ab 0 + 280#64) .full (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
                  ptsToUninit (ab 0 + 288#64) 32) ⊢ |==> ptsToUninit (ab 0 + 264#64) 56 := by
                have h8 : (ptsToU32 (ab 0 + 264#64) .full 0#32 ∗ ptsToU32 (ab 0 + 268#64) .full 0#32) ⊢
                    |==> ptsToUninit (ab 0 + 264#64) 8 :=
                  bupd_join_u (bupd_u32 (ab 0 + 264#64) 0#32) (bupd_u32 (ab 0 + 268#64) 0#32) (ha := by bv_omega)
                have h40 : (ptsToU64 (ab 0 + 280#64) .full (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
                    ptsToUninit (ab 0 + 288#64) 32) ⊢ |==> ptsToUninit (ab 0 + 280#64) 40 :=
                  bupd_join_u (bupd_u64 (ab 0 + 280#64) _) (bupd_intro (ptsToUninit (ab 0 + 288#64) 32)) (ha := by bv_omega)
                have h48 : (ptsToU64 (ab 0 + 272#64) .full key ∗
                    ptsToU64 (ab 0 + 280#64) .full (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
                    ptsToUninit (ab 0 + 288#64) 32) ⊢ |==> ptsToUninit (ab 0 + 272#64) 48 :=
                  bupd_join_u (bupd_u64 (ab 0 + 272#64) key) h40 (ha := by bv_omega)
                exact Entails.trans (by sep_perm) (bupd_join_u h8 h48 (ha := by bv_omega))
              refine smWpBlk_bupd_pre (Q := SmRo4f0 pl ∗ ptsToUninit (ab 0) 136 ∗
                  ptsToU64 (ab 1) .full (ab 0 + 136#64) ∗ ptsToU64 (ab 0 + 136#64) .full curPtr ∗
                  ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
                  SmProtoFieldsL L (ab 0) s pm ∗ ptsToUninit (ab 0 + 264#64) 56 ∗
                  ptsTo sretPtr .full sretBs ∗ SmLoopSlice slicePtr dqSlice bs ∗ L.ops.LoopHeap s) ?_ ?_
              · sep_rw [h56_rec]; refine Entails.trans ?_ (bupd_intro _); dsimp only [SmLoopSlice]; sep_frame
              · prog_steps_block
                have hb3' := hcurBd_of rest.length hle
                dsimp only [curPtr] at *
                simp only [Val.encodeLE, Val.as64, hptr, hsub]
                change (ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 rest.length) ∗
                  ptsToU64 (ab 0 + 136#64) .full ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) ∗ _) ⊢ _
                rw [show ab 0 + 144#64 = ab 0 + 136#64 + 8#64 by bv_omega]
                sep_rw [cursor_repack (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - rest.length)) rest hb1 hb2 hb3']
                refine Entails.trans ?_ (sm_blk19_dispatch L hc hbs_max hbs9 hbsLen hbsLen32 hver hv3 hv4 (by rwa [← hq8]) hcurPos hdv
                  hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
                sep_frame
        -- B13: check curLen > 10
        prog_steps_block
        by_cases hgt10 : BitVec.ult 10#64 (BitVec.ofNat 64 (b0 :: curTail).length) = true
        · prog_branch_true by rw [l1_ugt_eq]; exact hgt10
          refine Entails.trans ?_ (hBlk15 (Or.inl (gt10_to_ge11 hcur64 hgt10))); sep_frame
        · prog_branch_false by rw [l1_ugt_eq]; exact Bool.eq_false_iff.mpr hgt10
          -- B14: load last byte of cur
          have hsplitLast : ptsTo (slicePtr + 1#64) dqSlice protoBs =
              (ptsTo (slicePtr + 1#64) dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
               ptsTo curPtr dqSlice (b0 :: curTail).dropLast ∗
               ptsToU8 ((curPtr + BitVec.ofNat 64 (b0 :: curTail).length) + 0xffffffffffffffff#64) dqSlice ((b0 :: curTail).getLast hcurNe)) := by
            conv_lhs => rw [hcat1]
            have htakeL : (protoBs.take (protoBs.length - (b0 :: curTail).length)).length =
                protoBs.length - (b0 :: curTail).length := by rw [List.length_take, Nat.min_eq_left (by omega)]
            rw [ptsTo_append (by rw [← List.length_append, ← hcat1]; exact hp64.le), htakeL]
            change (ptsTo (slicePtr + 1#64) dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
              ptsTo curPtr dqSlice (b0 :: curTail)) = _
            have hb3' : curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64 := hb3
            rw [ptsTo_split_last_byte hcurNe hcur64 hb3']
          sep_rw [hsplitLast]
          prog_steps_block
          sep_rw [hsplitLast.symm]
          by_cases hlast : ((((b0 :: curTail).getLast hcurNe).signExtend 32).zeroExtend 64 &&& 0x80000000#64 != 0#64) = true
          · prog_branch_true by exact hlast
            -- B53: decodeVarintSlow
            sep_rw [cursor_repack (ab 1) (ab 0 + 136#64) curPtr (b0 :: curTail) hb1 hb2 hb3]
            prog_enter; prog_steps 2; rw [← hc.ab1_eq]
            apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (xs := [ab 1]) rfl
              (smExt_slow L dqSlice (ab 1, ab 0 + 136#64, slicePtr + 1#64, protoBs, b0 :: curTail, s)) rfl rfl
            · dsimp only [abiGprPre, smSlowS, deserSubDecodeVarintSlowSpec]
              apply pure_frame_pre ⟨rfl, hcurPos, hcur_le, hcur_drop, hp32, hpBd, hInv⟩
              sep_frame; exact Entails.rfl
            · intro r0 r1; dsimp only [abiGprPost, smSlowS, deserSubDecodeVarintSlowSpec]
              cases hdv : decodeVarint (b0 :: curTail) with
              | none =>
                refine sepEx_pull fun pa => sepEx_pull fun sa => sepPure2_pull fun ⟨hr0, hr1, hpa, hsa⟩ => ?_
                subst hr0; prog_steps_block
                sep_rw [smProtoFieldsL_to_own L (ab 0) s pm]
                have hre' : (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗
                    ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - 8)) dqSlice (bs.drop (bs.length - 8))) =
                    ptsTo slicePtr dqSlice bs := hre
                sep_rw [hre']
                refine Entails.trans ?_ (sm_blk54_err L
                  (curPtr' := curPtr + BitVec.ofNat 64 (min 10 (b0 :: curTail).length))
                  (curLen' := (b0 :: curTail).length - min 10 (b0 :: curTail).length)
                  (pm := pm) hc (Nat.le_trans herrP hpa) (Nat.le_trans herrS hsa)
                  hr1 hsretLen (hdecNone_of_dv hdv))
                sep_frame
              | some vr =>
                rcases vr with ⟨key, rest⟩; dsimp only
                refine sepPure2_pull fun ⟨hr0, hr1, hle, hdrop⟩ => ?_
                subst hr0; subst hr1; prog_steps_block
                have ⟨_, _, _, _, hlt, _, _⟩ :=
                  slice_varint_cursor_advance (protoPtr := slicePtr + 1#64) hdv hcur_le hcur_drop hp32
                refine Entails.trans ?_ (sm_blk19_dispatch L hc hbs_max hbs9 hbsLen hbsLen32 hver hv3 hv4 (by rwa [← hq8]) hcurPos hdv
                  hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
                dsimp only [SmLoopSlice]; sep_frame
          · prog_branch_false by exact Bool.eq_false_iff.mpr hlast
            refine Entails.trans ?_ (hBlk15 (Or.inr (bit7_false_of_sext32 hlast))); sep_frame
      · -- B12 → B18 → B19 (fast 1-byte varint)
        prog_branch_false by exact Bool.eq_false_iff.mpr hb7
        have ⟨hdv, hptr, hsub, hlt, hle, hdrop⟩ :=
          fast1_cursor_advance (protoPtr := slicePtr + 1#64) hcur_le hcur_drop hp32 (bit7_false_of_sext64 hb7)
        prog_steps_block; prog_steps_block
        have hb3' := hcurBd_of curTail.length hle
        dsimp only [curPtr]
        rw [hptr, hsub]
        change (ptsToU64 (ab 0 + 136#64 + 8#64) .full (BitVec.ofNat 64 curTail.length) ∗
          ptsToU64 (ab 0 + 136#64) .full ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - curTail.length)) ∗ _) ⊢ _
        sep_rw [cursor_repack (ab 1) (ab 0 + 136#64) ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - curTail.length)) curTail hb1 hb2 hb3']
        refine Entails.trans ?_ (sm_blk19_dispatch L hc hbs_max hbs9 hbsLen hbsLen32 hver hv3 hv4 hq8 hcurPos hdv
          hlt hle hdrop hdec hbnd hInv hokP hokS herrP herrS hsretLen hIH)
        dsimp only [SmLoopSlice]; sep_frame

end DecodeLoop

/-! ## 5. Entry Prologue (`B0..B8, B55`) & Whole-Function Polymorphic V5 Seam -/

section EntryAndTop

private theorem sm_mat_empty_fields (block : BitVec 64 → Nat → SepProp) {ab0 : BitVec 64} {R Q : SepProp}
    (hab0 : ab0.toNat + 320 ≤ 2 ^ 64)
    (hMat : ∀ a n F, (∀ bs, bs.length = n → (ptsTo a .full bs ∗ F) ⊢ Q) → (ptsToUninit a n ∗ F) ⊢ Q)
    (h : (SmProtoFieldsOwn block ab0 emptyProtoSignalMessage ∗ R) ⊢ Q) :
    (ptsToU64 (ab0 + 152#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 160#64) 16 ∗
     ptsToU64 (ab0 + 176#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 184#64) 16 ∗
     ptsToU64 (ab0 + 200#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 208#64) 16 ∗
     ptsToU64 (ab0 + 224#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab0 + 232#64) 16 ∗
     ptsToU32 (ab0 + 248#64) .full 0#32 ∗ ptsToUninit (ab0 + 252#64) 4 ∗
     ptsToU32 (ab0 + 256#64) .full 0#32 ∗ ptsToUninit (ab0 + 260#64) 4 ∗ R) ⊢ Q := by
  refine Entails.trans (by sep_perm) (hMat (ab0 + 160#64) 16 _ fun rkT hrkT => ?_)
  refine Entails.trans (by sep_perm) (hMat (ab0 + 184#64) 16 _ fun ctT hctT => ?_)
  refine Entails.trans (by sep_perm) (hMat (ab0 + 208#64) 16 _ fun pqT hpqT => ?_)
  refine Entails.trans (by sep_perm) (hMat (ab0 + 232#64) 16 _ fun adT hadT => ?_)
  refine Entails.trans (by sep_perm) (hMat (ab0 + 252#64) 4 _ fun cntT hcntT => ?_)
  refine Entails.trans (by sep_perm) (hMat (ab0 + 260#64) 4 _ fun prvT hprvT => ?_)
  have hpack := pack_sm_empty_proto_fields block hab0 hrkT hctT hpqT hadT hcntT hprvT
  refine Entails.trans ?_ h; sep_rw [hpack]; sep_frame

private theorem smWpBlk_uninit_70 {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {args : List Val}
    (a : BitVec 64) (n : Nat) (F : SepProp)
    (h : ∀ bs, bs.length = n → (ptsTo a .full bs ∗ F) ⊢ smWpBlk (onExit := onExit) ext ab post 70 args) :
    (ptsToUninit a n ∗ F) ⊢ smWpBlk (onExit := onExit) ext ab post 70 args := by
  rcases smL2_blk70 with ⟨params, rest, term, hBlk⟩
  have hElim : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.pure (.allocaAddr 0 152) [] :: .load .w64 0 :: rest) args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext 70
          (wpBlockTerm (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } smL2 ab post post (fun o _ => onExit o))
          post post term env')) :=
    ProofLib.Core.V5.instElimUninitWpOpsPure _ _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Core.V5.instElimUninitWpOpsLoad _ _ _ _ _ _ _ _ _ _)
  have hEmit := (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak_erased
    (ProofLib.V4.LeakEvent.blockEntry 70)
  refine ProofLib.Core.V5.wpBlockTerm_elim_uninit
    (A := progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    a n F hBlk (hElim := hElim) fun bs hbs => ?_
  refine Entails.trans (h bs hbs) (Entails.trans (ProofLib.V4.wpBlockTerm_elim
    (progArch arm64V4Arch .erased smProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } smL2 ab post post (fun o _ => onExit o) 70 args) ?_)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk, hEmit]; dsimp only
  change (emp ∗ _) ⊢ _; sep_perm

private abbrev SmAllRo (pl : LinkPlacement) : SepProp :=
  SmRo4f0 pl ∗
  ptsTo (pl.atomAddr cst16_off500Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom))) ∗
  ptsTo (pl.atomAddr cst16_off510Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom))) ∗
  ptsTo (pl.atomAddr cst16_off520Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom))) ∗
  ptsTo (pl.atomAddr cst8_offa8Atom.id) .discarded (leBytes64 1#64)

private theorem sm_blk0_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
    {bs sretBs : List (BitVec 8)} {physAvail slotsAvail physOut slotsOut : Nat}
    (hc : SmCtx ab sretPtr slicePtr bs)
    (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hpa_post : smPostPhys bs.length + physOut ≤ physAvail) (hsa_post : smPostSlots + slotsOut ≤ slotsAvail)
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hsretLen : sretBs.length = 120)
    (hEnter : 10 ≤ bs.length →
      (m.Heap physAvail slotsAvail ∗ SmProtoFieldsOwn m.Block (ab 0) emptyProtoSignalMessage) ⊢
        ∃ₛ s0 : L.ops.State, ⌜L.ops.Inv s0 (bs.length - 9)⌝ ∗
          SmProtoFieldsL L (ab 0) s0 emptyProtoSignalMessage ∗ L.ops.LoopHeap s0) :
    (SmAllRo pl ∗ ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗
      ptsTo sretPtr .full sretBs ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ⊢
      smWpBlk (onExit := onExit) (smExt L dqSlice) ab (smPost m sretPtr slicePtr dqSlice bs physOut slotsOut ab) 0
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] := by
  have hbs_max : bs.length ≤ MAX_MALLOC_REQ := (vecIntoBoxed_cost_bounds (Nat.le_refl bs.length) hc.bs_lt).1
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hc.bs_lt (by decide)
  have hpa_out : physOut ≤ physAvail := by omega
  have hsa_out : slotsOut ≤ slotsAvail := by omega
  have hsym : ∀ k, (progArch arm64V4Arch .erased smProg (smExt L dqSlice) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (smExt L dqSlice) k = smSymAddr pl k := fun _ => rfl
  dsimp only [SmAllRo]
  prog_steps_block
  by_cases hbs9 : 9 ≤ bs.length
  · prog_branch_true by
      rw [l1_ugt_eq, BitVec.ult, decide_eq_true_eq]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64]; omega
    -- B2: load version byte at slicePtr
    let verByte : BitVec 8 := bs.headD 0
    have hsp := slice_split_proto (dq := dqSlice) hbs9 hc.slice_bd
    sep_rw [hsp]
    prog_steps_block
    by_cases hv3 : verByte >>> 4 < preKyberVersion
    · have hge30 : BitVec.ule 0x30#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte)) = false := by
        clear *- hv3; revert hv3; dsimp [preKyberVersion]; generalize verByte = b; revert b; decide
      prog_branch_false by exact hge30
      -- B3 → B6 → B82 (LegacyCiphertextVersion)
      have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.legacyCiphertextVersion (verByte >>> 4)) := by
        have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
        unfold SignalMessage.tryFrom; dsimp only [verByte] at hv3 ⊢; simp only [hnlt, hv3, ↓reduceIte]; rfl
      sep_rw [ro16_as_u128 (pl.atomAddr cst16_off510Atom.id) (ro16SpeTag cst16_off510Atom)]
      prog_enter; prog_steps 1; simp only [hsym]; dsimp only [smSymAddr]; prog_steps_block
      sep_rw [hsp.symm]
      refine smWpBlk_bupd_pre (Q := ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
          ptsTo (sretPtr + 0x11#64) .full ((sretBs.drop 17).take 39) ∗
          ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ?_ ?_
      · sep_rw [sret120_split_err1 hsretLen]; refine Entails.trans ?_ (bupd_intro _); sep_cancel
      · refine Entails.trans ?_ (sm_blk6 (tag := ro16SpeTag cst16_off510Atom)
            (tail39 := (sretBs.drop 17).take 39) (tail64 := sretBs.drop 56)
            (err := .legacyCiphertextVersion (verByte >>> 4)) _ hc hpa_out hsa_out
            htry ro16_510_ok.1 ro16_510_ok.2 (smNonDup_legacyVer _)
            (by rw [List.length_take, List.length_drop, hsretLen]; decide)
            (by rw [List.length_drop, hsretLen]))
        sep_frame
    · have hge30 : BitVec.ule 0x30#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte)) = true := by
        clear *- hv3; revert hv3; dsimp [preKyberVersion]; generalize verByte = b; revert b; decide
      prog_branch_true by exact hge30
      -- B4: check verByte ≤ 0x4f
      prog_steps_block
      by_cases hv4 : currentVersion < verByte >>> 4
      · have hle4f : (!((79#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte)) &&
            !BitVec.truncate 32 (BitVec.zeroExtend 64 verByte) - 79#32 == 0#32)) = false := by
          clear *- hv4; revert hv4; dsimp [currentVersion]; generalize verByte = b; revert b; decide
        prog_branch_false by exact hle4f
        -- B5 → B6 → B82 (UnrecognizedCiphertextVersion)
        have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.unrecognizedCiphertextVersion (verByte >>> 4)) := by
          have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
          unfold SignalMessage.tryFrom; dsimp only [verByte] at hv3 hv4 ⊢; simp only [hnlt, hv3, hv4, ↓reduceIte]; rfl
        sep_rw [ro16_as_u128 (pl.atomAddr cst16_off500Atom.id) (ro16SpeTag cst16_off500Atom)]
        prog_enter; prog_steps 1; simp only [hsym]; dsimp only [smSymAddr]; prog_steps_block
        sep_rw [hsp.symm]
        refine smWpBlk_bupd_pre (Q := ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 1) 8 ∗
            ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
            ptsTo (sretPtr + 0x11#64) .full ((sretBs.drop 17).take 39) ∗
            ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56) ∗
            ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ?_ ?_
        · sep_rw [sret120_split_err1 hsretLen]; refine Entails.trans ?_ (bupd_intro _); sep_cancel
        · refine Entails.trans ?_ (sm_blk6 (tag := ro16SpeTag cst16_off500Atom)
              (tail39 := (sretBs.drop 17).take 39) (tail64 := sretBs.drop 56)
              (err := .unrecognizedCiphertextVersion (verByte >>> 4)) _ hc hpa_out hsa_out
              htry ro16_500_ok.1 ro16_500_ok.2 (smNonDup_unrecVer _)
              (by rw [List.length_take, List.length_drop, hsretLen]; decide)
              (by rw [List.length_drop, hsretLen]))
          sep_frame
      · have hle4f : (!((79#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte)) &&
            !BitVec.truncate 32 (BitVec.zeroExtend 64 verByte) - 79#32 == 0#32)) = true := by
          clear *- hv4; revert hv4; dsimp [currentVersion]; generalize verByte = b; revert b; decide
        prog_branch_true by exact hle4f
        -- B7: initialize cursor + 6 empty proto fields
        have hsub9 : BitVec.ofNat 64 bs.length - 9#64 = BitVec.ofNat 64 (bs.length - 9) := bv64_sub9_eq hbs9 hc.bs_lt
        sep_rw [ab0_split_b7 (ab 0)]
        prog_enter; prog_steps 17; rw [← hc.ab1_eq]; prog_steps_block
        by_cases hbsEq9 : bs.length = 9
        · prog_branch_true by rw [hbsEq9]; decide
          -- B55 → B70 (empty protobuf payload!)
          prog_steps_block
          have hpEmpty : (bs.take (bs.length - 8)).drop 1 = [] := by
            have hl : ((bs.take (bs.length - 8)).drop 1).length = 0 := by simp; omega
            exact List.eq_nil_of_length_eq_zero hl
          have hdecEmpty : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some emptyProtoSignalMessage := by
            rw [hpEmpty]; rfl
          have h152 : (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
              ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w64 (.int .w64 (slicePtr + 1#64))) ∗
              ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length - 9#64)))) ⊢
              |==> ptsToUninit (ab 0) 152 := by
            have h136 : (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 8) ⊢ |==> ptsToUninit (ab 0) 136 :=
              bupd_join_u (bupd_intro _) (bupd_intro _)
            have h16 : (ptsToU64 (ab 0 + 136#64) .full (slicePtr + 1#64) ∗
                ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 bs.length - 9#64)) ⊢ |==> ptsToUninit (ab 0 + 136#64) 16 :=
              bupd_join_u (bupd_u64 _ _) (bupd_u64 _ _) (ha := by bv_omega)
            exact Entails.trans (by simp only [Val.encodeLE, Val.as64]; dsimp only [ptsToU64]; sep_perm)
              (bupd_join_u h136 h16 (ha := by bv_omega))
          refine smWpBlk_bupd_70 (Q := SmRo4f0 pl ∗ ptsToUninit (ab 0) 152 ∗ ptsToUninit (ab 1) 8 ∗
              ptsToU64 (ab 0 + 152#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
              ptsToU64 (ab 0 + 176#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 184#64) 16 ∗
              ptsToU64 (ab 0 + 200#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
              ptsToU64 (ab 0 + 224#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (ab 0 + 232#64) 16 ∗
              ptsToU32 (ab 0 + 248#64) .full 0#32 ∗ ptsToUninit (ab 0 + 252#64) 4 ∗
              ptsToU32 (ab 0 + 256#64) .full 0#32 ∗ ptsToUninit (ab 0 + 260#64) 4 ∗
              ptsToUninit (ab 0 + 264#64) 56 ∗ ptsTo sretPtr .full sretBs ∗
              ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ?_ ?_
          · sep_rw [hsp.symm, h152, bupd_u64 (ab 1) (ab 0 + 136#64)]
            simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte]
            refine Entails.trans ?_ (bupd_intro _); dsimp only [ptsToU64, ptsToU32]; sep_cancel
          · refine Entails.trans (by sep_perm)
              (sm_mat_empty_fields m.Block hc.ab0 (fun a n F => smWpBlk_uninit_70 a n F) ?_)
            refine Entails.trans ?_ (sm_blk70_ok L hc hbs_max hbs9 rfl hv3 hv4 hdecEmpty
              (smFieldsBounded_empty bs.length) hpa_post hsa_post hsretLen)
            sep_frame
        · have hbs10 : 10 ≤ bs.length := by omega
          prog_branch_false by
            rw [l1_sub_eq_zero_iff, beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64] at ht; omega
          -- B8 → B11 (enter decode loop)
          prog_enter; prog_steps 1; simp only [hsym]; dsimp only [smSymAddr]
          refine Entails.trans (by sep_perm)
            (sm_mat_empty_fields m.Block hc.ab0
              (fun a n F h => (ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad ..).elim_uninit a n F h) ?_)
          sep_rw [hEnter hbs10]
          refine sepEx_pull fun s0 => sepPure2_pull fun hInv0 => ?_
          have h136 : (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 8) = ptsToUninit (ab 0) 136 :=
            (uninit_split2 (a := ab 0) (a' := ab 0 + 128#64) (m := 128) (n := 8)).symm
          sep_rw [h136]
          prog_steps_block
          let protoBs := (bs.take (bs.length - 8)).drop 1
          have hpLen : protoBs.length = bs.length - 9 := by simp [protoBs]; omega
          have hpNe : protoBs ≠ [] := by intro h; have := congrArg List.length h; simp [hpLen] at this; omega
          have hcurBd : (slicePtr + 1#64).toNat + protoBs.length ≤ 2 ^ 64 := by have := hc.slice_bd; bv_omega
          have hcur0 : (slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - protoBs.length) = slicePtr + 1#64 := by
            simp
          have hcurBd' : ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - protoBs.length)).toNat + protoBs.length ≤ 2 ^ 64 := by
            rw [hcur0]; exact hcurBd
          have hb1 : (ab 1).toNat + 8 ≤ 2 ^ 64 := hc.ab1
          have hb2 : (ab 0 + 136#64).toNat + 16 ≤ 2 ^ 64 := add_off_bd (by have := hc.ab0; omega)
          simp only [hsub9, ← hpLen]
          have hrep := cursor_repack (ab 1) (ab 0 + 136#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 (protoBs.length - protoBs.length)) protoBs hb1 hb2 hcurBd'
          conv_lhs at hrep => rw [hcur0, show ab 0 + 136#64 + 8#64 = ab 0 + 144#64 by bv_omega]
          sep_rw [hrep]
          have hInv0' : L.ops.Inv s0 protoBs.length := by rw [hpLen]; exact hInv0
          refine Entails.trans ?_ (sm_loop_11 L hc hbs_max hbs9 hbsLen hbsLen32 rfl hv3 hv4 hokP hokS herrP herrS hsretLen
            protoBs.length protoBs emptyProtoSignalMessage s0 (BitVec.zeroExtend 128 1#64) rfl hpNe
            (Nat.le_refl _) (by rw [Nat.sub_self, List.drop_zero]) rfl
            (smFieldsBounded_empty bs.length) hInv0' (by decide))
          dsimp only [SmLoopSlice]; sep_cancel
  · prog_branch_false by
      rw [l1_ugt_eq, BitVec.ult, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64]; omega
    -- B1 → B82 (CiphertextMessageTooShort)
    have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.ciphertextMessageTooShort bs.length) := by
      have hlt9 : bs.length < macLength + 1 := by dsimp [macLength]; omega
      unfold SignalMessage.tryFrom; simp only [hlt9, ↓reduceIte]; rfl
    prog_enter; prog_steps 1
    refine bupd_store_wrap ?_
    have h16 : (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8) = ptsToUninit sretPtr 16 :=
      (uninit_split2 (a := sretPtr) (a' := sretPtr + 8#64) (m := 8) (n := 8)).symm
    sep_rw [sret120_split_err8 hsretLen, h16]
    refine Entails.trans ?_ (bupd_intro _)
    sep_rw [ro16_as_u128 (pl.atomAddr cst16_off520Atom.id) (ro16SpeTag cst16_off520Atom)]
    prog_steps 2; simp only [hsym]; dsimp only [smSymAddr]; prog_steps_block
    refine Entails.trans ?_ (sm_blk82 (tag := ro16SpeTag cst16_off520Atom)
        (payloadK := leBytes64 (BitVec.ofNat 64 bs.length))
        (tailRest := (sretBs.drop 24).take 32) (tail64 := sretBs.drop 56)
        (err := .ciphertextMessageTooShort bs.length) hc hpa_out hsa_out
        htry ro16_520_ok.1 ro16_520_ok.2 (smNonDup_tooShort _) (by simp [leBytes64, hsretLen]) (by simp [hsretLen]))
    simp only [leBytes64, List.length_cons, List.length_nil]
    rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 8 = sretPtr + 0x18#64 by bv_omega]
    sep_cancel

end EntryAndTop

/-- Polymorphic whole-function ProofLib V5 verification of `SignalMessage::try_from`
(`smTryFromAtom`), parameterized over an arbitrary `ProtoDeser4LoopIface` (instantiated with
`ofStandard` in `CodecsWireMsg7` and `ofDeser4` in `PoolAlloc4h5`). -/
public theorem signal_message_try_from_v5_core_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physOut slotsOut : Nat) (extraPre : Prop)
    (hbsLen : bs.length ≤ bsLen) (hbsLen32 : bsLen < 2 ^ 32)
    (hpa_post : smPostPhys bs.length + physOut ≤ physAvail)
    (hsa_post : smPostSlots + slotsOut ≤ slotsAvail)
    (hokP : smPostPhys bs.length + physOut ≤ okP) (hokS : smPostSlots + slotsOut ≤ okS)
    (herrP : physOut ≤ errP) (herrS : slotsOut ≤ errS)
    (hEnter : 10 ≤ bs.length → ∀ ab0 : BitVec 64,
      (m.Heap physAvail slotsAvail ∗ SmProtoFieldsOwn m.Block ab0 emptyProtoSignalMessage) ⊢
        ∃ₛ s0 : L.ops.State, ⌜L.ops.Inv s0 (bs.length - 9)⌝ ∗
          SmProtoFieldsL L ab0 s0 emptyProtoSignalMessage ∗ L.ops.LoopHeap s0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx {
      stackNeed := smTryFromStackNeed m
      pre := fun rb =>
        ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        ∃ₛ pa sa : Nat,
          ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          (match SignalMessage.tryFrom protoSignalCodec bs with
           | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
           | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
    } := by
  have hExt := smExt_sound L dqSlice hwire hpl hcore hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd
  have hLinked := smLinked_of_ext m (smExt L dqSlice) (by simp [smExt, Arm64EnvCtx.empty]) (by simp [smExt, Arm64EnvCtx.empty])
    hExt hpl hcodecs
  have hRoAll : ctx ⊢ SmAllRo pl := by
    have h4f0 : ctx ⊢ SmRo4f0 pl := ro_cst16_4f0_pts hpl hcodecs
    have h500 := ro_cst16_500_pts hcodecs
    have h510 := ro_cst16_510_pts hcodecs
    have h520 := ro_cst16_520_pts hcodecs
    have ha8 := ro_cst8_offa8_pts hpl hmerged
    have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (AtomSep.pers_dup ctx)
    dsimp only [SmAllRo]
    exact Entails.trans hdup (sepConj_mono h4f0
      (Entails.trans hdup (sepConj_mono h500
        (Entails.trans hdup (sepConj_mono h510
          (Entails.trans hdup (sepConj_mono h520 ha8)))))))
  let baseSpec : AbiSpec := {
    stackNeed := smTryFromStackNeed m
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
        slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
    post := fun _ _ =>
      ∃ₛ pa sa : Nat,
        ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        (match SignalMessage.tryFrom protoSignalCodec bs with
         | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
         | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
  }
  have hSymAddr : (smExt L dqSlice).symAddr 99 = pl.atomAddr smTryFromAtom.id := by
    simp [smExt, Arm64EnvCtx.empty, smSymAddr]
  rw [← hSymAddr]
  refine abiCallOk_of_wpProgCall_sret (sym := 99) (ccId := 0) (nArgs := 2) (tp := 0#64)
    (abiSpec := baseSpec) hLinked (by simp [smExt, Arm64EnvCtx.empty, smCallConvs]; rfl)
    (by dsimp only [baseSpec]; unfold smTryFromStackNeed; rw [sm_stack_99_eq m]; exact Nat.le_refl _)
    (fun sret xs => baseSpec.pre { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 })
    (fun sret xs => baseSpec.post { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 } {})
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretVal xs hLen
  match xs, hLen with
  | [ptrVal, lenVal], _ =>
    dsimp only [baseSpec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (sepConj_mono_left _ hRoAll) ?_
    refine Entails.trans (by sep_perm : (SmAllRo pl ∗ _) ⊢
      ⌜sretVal = sretPtr ∧ ptrVal = slicePtr ∧ lenVal = BitVec.ofNat 64 bs.length ∧
        extraPre ∧ bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
        slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, _, hbs32, hsretAl, hsretBd, hsliceBd⟩ => ?_
    subst sretVal ptrVal lenVal
    prog_materialize sretPtr; intro sretBs hsretLen
    prog_inline
    intro ab hab
    have hab1_eq := sm_ab1_eq hab
    rw [midAllocaRes_sm ab]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hab0 => pure_sepConj_elim_left fun hab1 => ?_
    let hc : SmCtx ab sretPtr slicePtr bs := ⟨hab0, hab1, hab1_eq, hbs32, hsretAl, hsretBd, hsliceBd⟩
    refine Entails.trans ?_ (sm_blk0_entry L hc hbsLen hbsLen32 hpa_post hsa_post hokP hokS herrP herrS hsretLen
      (fun h10 => hEnter h10 (ab 0)))
    sep_cancel

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
