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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SessionRecordDeserDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2b
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# `SessionRecord::deserialize` Top-Level Proofs (`P055`, `Protocol.SessionRecord6`)

Completes the `0-sorry` proof of `SessionRecord::deserialize` (`P055`, `378` insns) via
**ProofLib V5** Tier 0 `MidProg` (`GeneratedLean.VDec.ProtoV5SessionRecordDeserDecomp`):
- `session_record_deserialize_unified_atom_ok`: parameterized over any `RecordDeserEnv`;
- `session_record_deserialize_gen_atom_ok` & `session_record_deserialize_gen_sym_ok`:
  parameterized over `RecordDeserCodecs`;
- `session_record_deserialize_atom_ok` & `session_record_deserialize_sym_ok`:
  stateless specialization for `ProtocolSessionRecordCodecs` with `AbiSpec` `100%` `rfl`-identical
  to `Cli.StoresSpecs.sessionRecordDeserializeSpec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac StackBelow SepProp SepPersistent Entails Reaches
  MachineRegs regsOwn emp ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit
  ptsTo_append ptsToUninit_add
  pure_sepConj_intro_left sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right pers_eq_self
)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (
  AllocaId BlockId SymId CallConvId Val V4CallSpec CallConv CallConvTable
  wpBlockTerm wpFnTerm wpOps wpTerm envGetList
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch
  FrameChunksAbLayout frameChunksAb frameChunkAllocaOff
  callConvToCallSig? aapcs64CallConv
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidProg MidFn progArch wpProgCall midAllocaRes
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first aapcs64GprVals matchGprList
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2
  bupd_pair
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord ProstKindNonOwning ProstStackEntry
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt ofNat64_toNat
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSubmessageLoop mergeLengthDelimited
  mergeSessionStructureField skipUnknownAt
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  ssMergeFieldPhys ssMergeFieldSlots
  mergeBytes_some_drop skipField_some_drop mergeLengthDelimited_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz
  prostDecodeErrLe_to_box4 prostPushBudget_of_errLe prostKindNonOwning_of_word
  ptsTo_split_at_drop drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack ofNat64_eq_zero_iff bv64_ofNat_sub
  ptsTo_cons_u8 ptsTo_last_u8 signExtend32_bit31_false
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (pack_empty_vec_u8)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeSym sessionRecordDeserializeAtom
  SessionRecordDeserResultOwn sessDec mergeRecordField
  grow24Phys grow24Slots recordFieldPhys recordFieldSlots
  recordDecodePhys recordDecodeSlots ProtocolSessionRecordCodecs
  reloc_sessionRecordRaw rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (mul24_shl_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (vecU8Slice_to_raw vecU8Slice_of_raw)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (pack_empty_session_structure)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessionRecordDeserializeSpec sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots recordDecodeGenPhys recordDecodeGenSlots
  cst16_off250_extract cst16_off250_le128 cst16_off260_extract cst16_off260_le128
  pack_deser_err_result
)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  grow24_file_cap_bounds uSsMergeField99Spec uGrow24FreshSpec uGrow24ReallocSpec
  RecordDeserEnv ofCodecs_Heap ofCodecs_floorP ofCodecs_floorS
  ofCodecs_recordDecodeP_eq ofCodecs_recordDecodeS_eq
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubBytesMergeSpec uSubSkipFieldSpec
  genLoopCost genDelimitedCost
)
open LibsignalBinary.Generated.Protocol (
  cst16_off250Atom cst16_off250AtomId cst16_off260Atom cst16_off260AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_165AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_166AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtomId
)
open GeneratedLean.VDec.ProtoV5SessionRecordDeserDecomp (
  sessionRecordDeser_cc sessionRecordDeser_ccTable sessionRecordDeser_hints
  sessionRecordDeser_l1 sessionRecordDeser_l2 sessionRecordDeser_lowerSoundWith
)

attribute [local irreducible] sessDeserSubStack chainMergeSubStack

/-! ## 1. `P055` V5 `MidProg` Setup, Linking Bridge, Helpers, & Shared Context -/

private def p055EntrySym : SymId := 99

private def p055SymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match sym with
  | 0  => pl.atomAddr cst16_off250AtomId
  | 1  => pl.atomAddr rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
  | 2  => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId
  | 3  => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std"
  | 4  => pl.atomAddr rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId
  | 5  => pl.atomAddr rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId
  | 6  => pl.symAddr "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"
  | 7  => pl.symAddr "memcpy"
  | 8  => pl.symAddr "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"
  | 9  => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId
  | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_165AtomId
  | 11 => pl.symAddr "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"
  | 12 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  | 13 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 14 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtomId
  | 15 => pl.atomAddr cst16_off260AtomId
  | 16 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId
  | 17 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_166AtomId
  | 18 => pl.symAddr "_RNvCs4UbzI4zCyis_5bytes13panic_advance"
  | 99 => pl.atomAddr sessionRecordDeserializeAtom.id
  | _  => 0#64

private def p055StackOf (mcs : Nat) (sym : SymId) : Nat :=
  if sym == p055EntrySym then 1904 + mcs else mcs

private def p055AbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout sessionRecordDeser_hints.frameSize sessionRecordDeser_hints.chunks

private def p055Prog : MidProg :=
  MidProg.empty.add p055EntrySym { fn := sessionRecordDeser_l2, cc := 0, abPred := p055AbPred }

private def p055Ext (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (mcs : Nat) : Arm64EnvCtx :=
  { symAddr := p055SymAddr pl
    callConvs := sessionRecordDeser_ccTable
    calls := fun sym ccId spec =>
      ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
        sessionRecordDeser_ccTable.lookup ccId = some cc →
        callConvToCallSig? cc (p055StackOf mcs sym) .sysv = some sig →
        ctx ⊢ FnSpecAt onExit (p055SymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)
    callsInd := fun _ _ _ => False }

private theorem p055Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (mcs : Nat) :
    Arm64ExtSound onExit ctx (p055Ext onExit pl ctx mcs) (p055StackOf mcs) .sysv :=
  fun _ _ _ _ _ hCall hLk hSig => hCall _ _ hLk hSig

private theorem p055_hints_frameSize : sessionRecordDeser_hints.frameSize = 1904 := rfl

private theorem p055_hints_chunks :
    sessionRecordDeser_hints.chunks =
      [.localAlloca 0 1808, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved] := rfl

private theorem p055_hints_callees :
    sessionRecordDeser_hints.callees = [
      { sym := 1, target := .atom rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 2, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 3, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std" false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
      { sym := 4, target := .atom rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv },
      { sym := 5, target := .atom rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId 0, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv },
      { sym := 6, target := .sym "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr" false, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv },
      { sym := 7, target := .sym "memcpy" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 8, target := .sym "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from" false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv },
      { sym := 11, target := .sym "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push" false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv },
      { sym := 12, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId 0, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
      { sym := 13, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 14, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv },
      { sym := 18, target := .sym "_RNvCs4UbzI4zCyis_5bytes13panic_advance" false, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv },
    ] := rfl

private theorem p055_hints_syms :
    sessionRecordDeser_hints.syms = [
      { sym := 9, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId 0, addend := 0 },
      { sym := 10, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_165AtomId 0, addend := 0 },
      { sym := 16, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId 0, addend := 0 },
      { sym := 17, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_166AtomId 0, addend := 0 },
    ] := rfl

private theorem p055_hints_dataRefs :
    sessionRecordDeser_hints.dataRefs = [
      { sym := 0, target := .atom cst16_off250AtomId 0, addend := 0, symAddend := 0 },
      { sym := 15, target := .atom cst16_off260AtomId 0, addend := 0, symAddend := 0 },
    ] := rfl

private theorem p055Prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) :
    Arm64ProgLinked onExit ctx p055Prog (p055Ext onExit pl ctx mcs) (p055StackOf mcs) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionRecordDeserializeAtom.id off))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (p055Ext_sound (onExit := onExit) (pl := pl) (ctx := ctx) mcs))
    rfl fun envCtx hSym _ _ hEnv => ?_
  have hLower := sessionRecordDeser_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => p055StackOf mcs d.sym) hcode hven
    (fun d hd => by
      rw [p055_hints_callees] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_refl mcs)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hTgt : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = p055SymAddr pl desc.sym := by
        rw [p055_hints_callees] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by dsimp only [p055SymAddr]; simp⟩
      obtain ⟨hFl, hWeak, hAddr⟩ := hTgt
      rw [hFl] at hSig
      refine ⟨hWeak, ?_⟩
      rw [hAddr]
      exact hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
    (fun desc hMem => by
      rw [hSym, p055_hints_syms] at *
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl <;>
        (dsimp only [p055Ext, p055SymAddr]; simp))
    (fun desc hMem => by
      rw [hSym, p055_hints_dataRefs] at *
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;>
        (dsimp only [p055Ext, p055SymAddr]; simp))
  change ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx envCtx
    sessionRecordDeser_cc (1904 + mcs) .sysv p055AbPred sessionRecordDeser_l2
  rwa [p055_hints_frameSize] at hLower

private theorem p055_l2_allocas :
    sessionRecordDeser_l2.allocas = [{ size := 1808, align := 16 }] :=
  (ProofLib.V4.L2.raiseFn_meta .erased sessionRecordDeser_l1 ProofLib.V4.L2.L2Hints.default).2.2

private theorem p055_l2_entry : sessionRecordDeser_l2.entry = 0 :=
  (ProofLib.V4.L2.raiseFn_meta .erased sessionRecordDeser_l1 ProofLib.V4.L2.L2Hints.default).2.1

private theorem p055_ab0_mod16 {ab : AllocaId → BitVec 64} (hab : p055AbPred ab) :
    (ab 0).toNat % 16 = 0 := by
  obtain ⟨sp0, hsp0, rfl⟩ := hab
  have hAb : frameChunksAb sp0 sessionRecordDeser_hints.frameSize sessionRecordDeser_hints.chunks 0 =
      sp0 + 18446744073709549712#64 := by
    unfold frameChunksAb
    rw [p055_hints_frameSize, p055_hints_chunks]
    rfl
  rw [hAb]
  have hLt := sp0.isLt
  rw [BitVec.toNat_add, show (18446744073709549712#64 : BitVec 64).toNat = 18446744073709549712 from rfl]
  omega

/-- Lift a Tier-0 `MidProg` `wpBlockTerm` proof at block `0` of `sessionRecordDeser_l2`
    to `AbiCallOk`, exposing `p055AbPred ab` (`(ab 0).toNat % 16 = 0`) and `(ab 0).toNat + 1808 ≤ 2^64`. -/
private theorem p055_lift_v5_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (len : Nat) (purePre : Prop) (preBody postBody : SepProp)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hok : ∀ (ab : AllocaId → BitVec 64), p055AbPred ab → (ab 0).toNat + 1808 ≤ 2 ^ 64 → purePre →
      (□ ctx ∗ (preBody ∗ ptsToUninit (ab 0) 1808)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx (sessDeserSubStack m))
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (p055Ext onExit pl ctx (sessDeserSubStack m)) { tlsBase := 0#64 }
          sessionRecordDeser_l2 ab
          (fun rets => |==> (ptsToUninit (ab 0) 1808 ∗ matchGprList 0 rets fun _ => postBody))
          (fun rets => |==> (ptsToUninit (ab 0) 1808 ∗ matchGprList 0 rets fun _ => postBody))
          (fun o _ => onExit o)
          0 [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 len)]) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      { stackNeed := sessDeserStackNeed m
        pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ purePre⌝ ∗ preBody
        post := fun _ _ => postBody } := by
  have hLinked := p055Prog_linked (onExit := onExit) (ctx := ctx) (sessDeserSubStack m) hpl hsess
  have hStk : p055StackOf (sessDeserSubStack m) p055EntrySym ≤ sessDeserStackNeed m := by
    dsimp only [p055StackOf, p055EntrySym]; exact Nat.le_of_eq (sessDeserSubStack_bounds m).1
  refine abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := p055EntrySym) (ccId := 0) (nArgs := 2)
    hLinked rfl hStk
    (fun s xs => ⌜s = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 len] ∧ purePre⌝ ∗ preBody)
    (fun _ _ => postBody)
    (fun rb => by
      change (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ purePre⌝ ∗ preBody) ⊢
        (⌜rb.x8 = sretPtr ∧ [rb.x0, rb.x1] = [slicePtr, BitVec.ofNat 64 len] ∧ purePre⌝ ∗ preBody)
      ipm enter as [pure hP, hpre]
      obtain ⟨hx8, hx0, hx1, hp⟩ := hP
      ipm goal split
      · exact ⟨hx8, by rw [hx0, hx1], hp⟩
      · ipm goal exact hpre)
    (fun _ _ => Entails.rfl)
    (fun s xs hLen => by
      match xs, hLen with
      | [a0, a1], _ =>
        prog_inline
        intro ab hab
        dsimp only [List.map]
        rw [p055_l2_allocas]
        dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep]
        rw [sepConj_emp]
        ipm enter as [[pers hctx, [pure hP, hpre]], [pure hbnd, ha0]]
        obtain ⟨rfl, hEq, hp⟩ := hP
        cases hEq
        ipm exit
        have hMono : ∀ rets : List Val,
            |==> (ptsToUninit (ab 0) 1808 ∗ matchGprList 0 rets fun _ => postBody) ⊢
            |==> ((⌜(ab 0).toNat + 1808 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1808) ∗
              matchGprList 0 rets fun _ => postBody) := fun rets => by
          ipm enter as h
          ipm update [hu, hpost] from hyp h
          ipm update intro
          ipm goal split right [hpost]
          · ipm goal split; · exact hbnd
            ipm goal exact hu
          · ipm goal exact hpost
        change _ ⊢ wpBlockTerm _ _ _ _ sessionRecordDeser_l2 ab _ _ _ sessionRecordDeser_l2.entry _
        rw [p055_l2_entry]
        refine Entails.trans ?_ (ProofLib.Arm64.V5.wpBlockTerm_mono_sep hMono hMono rfl)
        refine Entails.trans ?_ (hok ab hab hbnd hp)
        ipm enter as [pers hctx, [hpre, ha0]]
        ipm goal split left []
        · ipm goal exact hctx
        · ipm frame)

-- Generic GPR external call adapter for `p055Ext`
private def p055Regs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64 }

private theorem p055Ext_call_of_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {sym : SymId} {ccId : CallConvId}
    {nArgs nRets : Nat} {abiSpec : AbiSpec}
    (hSymNe : sym ≠ p055EntrySym)
    (hCc : sessionRecordDeser_ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigC : callConvToCallSig? (aapcs64CallConv nArgs nRets 0 0 false) mcs .sysv =
      some (CallSig.c nArgs nRets mcs .sysv) := by rfl)
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (p055Regs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ abiSpec.post (p055Regs (aapcs64GprVals nArgs rb)) (p055Regs (aapcs64GprVals nRets rb')))
    (hOk : AbiCallOk onExit (p055SymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (p055Ext onExit pl ctx mcs).calls sym ccId
      (mkV4GprSpec ccId nArgs nRets
        (fun xs => abiSpec.pre (p055Regs xs))
        (fun xs rs => abiSpec.post (p055Regs xs) (p055Regs rs))) := by
  intro cc sig hLk hSig
  rw [hCc] at hLk; cases hLk
  have hStkEq : p055StackOf mcs sym = mcs := by
    dsimp only [p055StackOf]; simp [hSymNe]
  rw [hStkEq, hSigC] at hSig; cases hSig
  exact FnSpecAt.ofAbiCallOk hStack hPre hPost hOk hA hR

private def valsAsBv64 (vs : List Val) : List (BitVec 64) :=
  vs.map fun | .int .w64 v => v | _ => 0#64

private theorem p055_ipm_call0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hNone : p055Prog.fns sym = none)
    (hExt : (p055Ext onExit pl ctx mcs).calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn)) :
    (⌜envGetList env argVars = (valsAsBv64 (envGetList env argVars)).map (Val.int .w64) ∧
       (valsAsBv64 (envGetList env argVars)).length = nArgs⌝ ∗
     preFn (valsAsBv64 (envGetList env argVars)) ∗
     (postFn (valsAsBv64 (envGetList env argVars)) [] -∗
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k)) ⊢
    wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  ipm enter as [pure hA, [hpre, hw]]
  rcases hA with ⟨hArgs, hLen⟩
  have hcore :
      (preFn (valsAsBv64 (envGetList env argVars)) ∗
       (postFn (valsAsBv64 (envGetList env argVars)) [] -∗
        wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest env k)) ⊢
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
    wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen Entails.rfl (by
      ipm enter as [hp, hw']; ipm have hq from hyp hw' with [hyp hp]; ipm goal exact hq)
  ipm goal apply by hcore; ipm frame

private theorem p055_ipm_call1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hNone : p055Prog.fns sym = none)
    (hExt : (p055Ext onExit pl ctx mcs).calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn)) :
    (⌜envGetList env argVars = (valsAsBv64 (envGetList env argVars)).map (Val.int .w64) ∧
       (valsAsBv64 (envGetList env argVars)).length = nArgs⌝ ∗
     preFn (valsAsBv64 (envGetList env argVars)) ∗
     (∀ₛ r0 : BitVec 64, postFn (valsAsBv64 (envGetList env argVars)) [r0] -∗
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 r0 :: env) k)) ⊢
    wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  ipm enter as [pure hA, [hpre, hw]]
  rcases hA with ⟨hArgs, hLen⟩
  have hcore :
      (preFn (valsAsBv64 (envGetList env argVars)) ∗
       (∀ₛ r0 : BitVec 64, postFn (valsAsBv64 (envGetList env argVars)) [r0] -∗
        wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest (.int .w64 r0 :: env) k)) ⊢
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
    wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen Entails.rfl (fun r0 => by
      ipm enter as [hp, hw']; ipm have hq from hyp hw' with [val r0, hyp hp]; ipm goal exact hq)
  ipm goal apply by hcore; ipm frame

private theorem p055_ipm_call2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hNone : p055Prog.fns sym = none)
    (hExt : (p055Ext onExit pl ctx mcs).calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn)) :
    (⌜envGetList env argVars = (valsAsBv64 (envGetList env argVars)).map (Val.int .w64) ∧
       (valsAsBv64 (envGetList env argVars)).length = nArgs⌝ ∗
     preFn (valsAsBv64 (envGetList env argVars)) ∗
     (∀ₛ r0 : BitVec 64, ∀ₛ r1 : BitVec 64, postFn (valsAsBv64 (envGetList env argVars)) [r0, r1] -∗
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  ipm enter as [pure hA, [hpre, hw]]
  rcases hA with ⟨hArgs, hLen⟩
  have hcore :
      (preFn (valsAsBv64 (envGetList env argVars)) ∗
       (∀ₛ r0 : BitVec 64, ∀ₛ r1 : BitVec 64, postFn (valsAsBv64 (envGetList env argVars)) [r0, r1] -∗
        wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
    wpProgOps_call_ext_gpr2 hNone hExt hArgs hLen Entails.rfl (fun r0 r1 => by
      ipm enter as [hp, hw']; ipm have hq from hyp hw' with [val r0, val r1, hyp hp]; ipm goal exact hq)
  ipm goal apply by hcore; ipm frame

private theorem bv64_add_off_le {p : BitVec 64} {off len tot : Nat}
    (hp : p.toNat + tot ≤ 2 ^ 64) (h : off + len ≤ tot) :
    (p + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases h0 : len = 0
  · subst h0; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have := p.isLt
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem p055_ab0_1040_props {ab : AllocaId → BitVec 64}
    (hab : p055AbPred ab) (hbnd : (ab 0).toNat + 1808 ≤ 2 ^ 64) :
    ab 0 + 1040#64 ≠ 0#64 ∧ (ab 0 + 1040#64).toNat % 8 = 0 ∧
    (ab 0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 1040#64).toNat + 24 ≤ 2 ^ 64 ∧
    (ab 0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := by
  have hmod := p055_ab0_mod16 hab
  have hadd : (ab 0 + 1040#64).toNat = (ab 0).toNat + 1040 := by
    rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun hz => by have := congrArg BitVec.toNat hz; rw [hadd] at this; simp at this,
    by omega, by omega, by omega, by omega⟩

-- Compact pure & SL helpers for `P055` V5 proofs
private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  rw [hq, ← ptsToUninit_add h]

local macro "close_uninit_split" : tactic => `(tactic| (
  repeat rw [← sepConj_assoc]
  repeat rw [uninit_join_eq (by bv_omega) (by omega)]))

private theorem u_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add h)

private theorem u_join (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add h).symm

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem forget_u64 (p v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  forget_ptsTo (AtomSep.Pure.leBytes64_length v)

private theorem forget_u64_pair (p v0 v1 : BitVec 64) :
    (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1)) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by forget_u64 p v0
  ipm update u1 consuming h1 by forget_u64 (p + 8#64) v1
  ipm update intro
  ipm goal apply by u_join p 8 8
  ipm frame

private theorem forget_vec_hdr (p capVal ptr lenVal : BitVec 64) :
    (ptsTo p .full (leBytes64 capVal) ∗ ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
     ptsTo (p + 16#64) .full (leBytes64 lenVal)) ⊢ |==> ptsToUninit p 24 := by
  ipm enter as [h0, [h1, h2]]
  ipm update u0 consuming h0 by forget_u64 p capVal
  ipm update u1 consuming h1 by forget_u64 (p + 8#64) ptr
  ipm update u2 consuming h2 by forget_u64 (p + 16#64) lenVal
  ipm update intro
  ipm goal apply by Entails.of_eq (by close_uninit_split :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit p 24)
  ipm frame

private theorem forget_vec_buf (p : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hbnd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit p cap := by
  ipm enter as [hbs, hu]
  ipm update u0 consuming hbs by forget_ptsTo rfl
  ipm update intro
  rw [show cap = bs.length + (cap - bs.length) by omega]
  ipm goal apply by u_join p bs.length (cap - bs.length) (by omega)
  ipm frame

private theorem forget_sliceRef (p d : BitVec 64) (len : Nat) :
    SliceRefOwn p d len ⊢ |==> ptsToUninit p 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  ipm enter as [h0, h1]
  ipm goal apply by forget_u64_pair p d (BitVec.ofNat 64 len)
  ipm frame

private theorem forget_cursor (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢ |==> (ptsTo bp .full (leBytes64 sl) ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  ipm enter as [pure _, [hbp, [h0, h1]]]
  ipm update hu consuming [h0, h1] by forget_u64_pair sl d (BitVec.ofNat 64 cur.length)
  ipm update intro
  ipm frame

private theorem ptsTo_join_u64 (p w : BitVec 64) (bs : List (BitVec 8)) (h : bs.length + 8 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full bs) = ptsTo p .full (leBytes64 w ++ bs) := by
  rw [ptsTo_append (by simp; omega)]; simp only [AtomSep.Pure.leBytes64_length]

private theorem ptsTo_u128_eq_pair64 (p lo hi : BitVec 64) :
    (ptsTo p .full (leBytes64 lo) ∗ ptsTo (p + 8#64) .full (leBytes64 hi)) =
      ptsTo p .full (leBytes128 (hi ++ lo)) := by
  rw [ProofLib.Core.V5.leBytes128_append64, ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes64_length]

private theorem ptsToU64_lo_split (p : BitVec 64) (v : BitVec 32) (hv : v = 0#32 ∨ v = 1#32) :
    ptsTo p .full (leBytes64 (v.zeroExtend 64)) =
      (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rcases hv with rfl | rfl
  · rw [show leBytes64 ((0#32).zeroExtend 64) = leBytes32 0#32 ++ leBytes32 0#32 by decide +kernel,
        ptsTo_append (by decide +kernel)]; rfl
  · rw [show leBytes64 ((1#32).zeroExtend 64) = leBytes32 1#32 ++ leBytes32 0#32 by decide +kernel,
        ptsTo_append (by decide +kernel)]; rfl

private theorem pack_kind_wt (p : BitVec 64) (b0 b1 : BitVec 8) {pad38 : List (BitVec 8)}
    (hpad38 : pad38.length = 38) :
    (ptsTo p .full (leBytes64 (speTagBaseWord + 6#64)) ∗
     ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗
     ptsTo (p + 10#64) .full pad38) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  have ht40 : ([b0, b1] ++ pad38).length = 40 := by simp [hpad38]
  have hno := prostKindNonOwning_of_word ([b0, b1] ++ pad38) ht40 (k := 6) (by decide +kernel) rfl
  ipm enter as [h0, [h1, [h2, h3]]]
  ipm goal exists (leBytes64 (speTagBaseWord + 6#64) ++ ([b0, b1] ++ pad38))
  ipm goal split; · exact ⟨by simp [hpad38], hno⟩
  rw [← ptsTo_join_u64 p _ ([b0, b1] ++ pad38) (by omega)]
  have htail : ptsTo (p + 8#64) .full ([b0, b1] ++ pad38) =
      (ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) := by
    change ptsTo (p + 8#64) .full ([b0] ++ ([b1] ++ pad38)) = _
    rw [ptsTo_append (by simp [hpad38]), ptsTo_append (by simp [hpad38])]
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  rw [htail]; ipm frame

private theorem unpack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp else ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap) := by
  simp only [RustVecU8Own, ptsToU64, ↓reduceIte]; exact Entails.rfl

private theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1

private theorem cur_tail_bound {p : BitVec 64} {bs cur : List (BitVec 8)}
    (hbnd : p.toNat + bs.length ≤ 2 ^ 64) (hle : cur.length ≤ bs.length) :
    (p + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64 :=
  bv64_add_off_le hbnd (by omega)

private theorem cursor_sub_len_eq (cur curNext : List (BitVec 8))
    (hle : curNext.length ≤ cur.length) (h64 : cur.length < 2 ^ 64) :
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - curNext.length) =
      BitVec.ofNat 64 curNext.length := by
  rw [bv64_ofNat_sub (by omega) h64, show cur.length - (cur.length - curNext.length) = curNext.length by omega]

private theorem ptsTo_focus_cur_head (p : BitVec 64) (dq : Dfrac) (bs rest : List (BitVec 8))
    (b0 : BitVec 8) (hbnd : p.toNat + bs.length ≤ 2 ^ 64)
    (hle : (b0 :: rest).length ≤ bs.length) (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take (bs.length - (b0 :: rest).length)) ∗
       ptsToU8 (p + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) dq b0 ∗
       ptsTo (p + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) + 1#64) dq rest) := by
  rw [ptsTo_split_at_drop hbnd hle hdrop, ptsTo_cons_u8 (cur_tail_bound hbnd hle)]

private theorem ptsTo_focus_cur_last (p : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (hne : cur ≠ []) (hle : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length)) (h64 : bs.length < 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take (bs.length - 1)) ∗
       ptsToU8 ((p + BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length) - 1#64)
         dq (cur.getLast hne)) := by
  have hbs_ne : bs ≠ [] := fun h => by
    subst h; cases cur <;> simp at hne hle
  have hlast_eq : bs.getLast hbs_ne = cur.getLast hne := by
    have h1 := congrArg (fun l => l.getLast?) hdrop
    rw [List.getLast?_eq_some_getLast hne, List.getLast?_drop] at h1
    have hpos : bs.length - cur.length < bs.length := by have := List.length_pos_of_ne_nil hne; omega
    simp [Nat.not_le_of_lt hpos, List.getLast?_eq_some_getLast hbs_ne] at h1
    exact h1.symm
  rw [← hlast_eq, ptsTo_last_u8 hbs_ne h64]
  congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length - cur.length + cur.length = bs.length by omega]

private theorem sext8_zext32_bit31_eq (b : BitVec 8) :
    (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) != 0#64) = b.getLsbD 7 := by
  have hbit : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
      BitVec.msb_eq_getLsbD_last]
    rfl
  have hmask : ∀ i : Nat, i < 64 → (2147483648#64).getLsbD i = decide (i = 31) := by
    intro i hi
    have hpow : (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) := rfl
    rw [hpow, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp only [hi, decide_true, Bool.true_and, eq_comm]
  cases hb : b.getLsbD 7
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask i hi]
    by_cases h31 : i = 31
    · subst h31; rw [hbit, hb]; rfl
    · simp only [h31, decide_false, Bool.and_false]
  · simp only [bne_iff_ne, ne_eq]
    intro h0
    have h31 := congrArg (fun v : BitVec 64 => v.getLsbD 31) h0
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask 31 (by omega), hbit, hb] at h31
    simp at h31

private theorem decodeSubmessageLoop_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur : List (BitVec 8)}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    decodeSubmessageLoop step rem (fuel + 1) s cur = none := by
  simp only [decodeSubmessageLoop, hnle, ↓reduceIte, hdk]

private theorem genLoopCost_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    {s : α} {cur : List (BitVec 8)} (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    genLoopCost step cost errC rem (fuel + 1) s cur = errC := by
  simp only [genLoopCost, hnle, ↓reduceIte, hdk]

private theorem decodeSubmessageLoop_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    decodeSubmessageLoop step rem (fuel + 1) s cur =
      match step s tag wt cur1 with
      | none => none
      | some (s', cur2) => decodeSubmessageLoop step rem fuel s' cur2 := by
  simp only [decodeSubmessageLoop, hnle, ↓reduceIte, hdk]
  cases step s tag wt cur1 <;> rfl

private theorem genLoopCost_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    genLoopCost step cost errC rem (fuel + 1) s cur =
      errC + cost s tag wt cur1 +
        match step s tag wt cur1 with
        | none => 0
        | some (s', cur2) => genLoopCost step cost errC rem fuel s' cur2 := by
  simp only [genLoopCost, hnle, ↓reduceIte, hdk]
  cases step s tag wt cur1 <;> rfl

private theorem genLoopCost_err_le {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    (s : α) (cur : List (BitVec 8)) (hnle : ¬ cur.length ≤ rem) :
    errC ≤ genLoopCost step cost errC rem (fuel + 1) s cur := by
  simp only [genLoopCost, hnle, ↓reduceIte]
  cases decodeKey cur with
  | none => exact Nat.le_refl _
  | some p => rcases p with ⟨⟨_, _⟩, _⟩; dsimp only; omega

private theorem cst250_bytes_eq :
    cst16_off250Atom.bytes = leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide +kernel
private theorem cst260_bytes_eq :
    cst16_off260Atom.bytes = leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) := by decide +kernel

private theorem ptsTo_u128_cst250_eq_pair64 (p : BitVec 64) :
    ptsTo p .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) =
      (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 vecNoneNicheWord)) := by
  rw [cst16_off250_le128, ← ptsToU64_pair_eq]; rfl

private theorem p055_pack_cursor {ab0 dataPtr : BitVec 64} {cur : List (BitVec 8)}
    (h1776 : (ab0 + 1776#64).toNat + 8 ≤ 2 ^ 64) (h1024 : (ab0 + 1024#64).toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsTo (ab0 + 1776#64) .full (leBytes64 (ab0 + 1024#64)) ∗
     ptsTo (ab0 + 1024#64) .full (leBytes64 dataPtr) ∗
     ptsTo (ab0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
    ProstBufCursorOwn (ab0 + 1776#64) (ab0 + 1024#64) dataPtr cur := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  rw [show (ab0 + 1024#64) + 8#64 = ab0 + 1032#64 by bv_omega]
  ipm enter as [a, [b, d]]; ipm goal split; · exact ⟨h1776, h1024, hbnd⟩
  ipm frame

private theorem p055_forget_slice16 (ab0 w0 w1 : BitVec 64) :
    (ptsTo (ab0 + 1024#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1032#64) .full (leBytes64 w1)) ⊢
      |==> ptsToUninit (ab0 + 1024#64) 16 := by
  rw [show ab0 + 1032#64 = (ab0 + 1024#64) + 8#64 by bv_omega]
  exact forget_u64_pair (ab0 + 1024#64) w0 w1

private theorem p055_forget_u368_24 (ab0 w0 w1 : BitVec 64) {bs8 : List (BitVec 8)} (h8 : bs8.length = 8) :
    (ptsTo (ab0 + 1408#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1416#64) .full (leBytes64 w1) ∗
     ptsTo (ab0 + 1424#64) .full bs8 ∗ ptsToUninit (ab0 + 1432#64) 344) ⊢
      |==> ptsToUninit (ab0 + 1408#64) 368 := by
  ipm enter as [h0, [h1, [h2, h3]]]
  ipm update u0 consuming h0 by forget_u64 _ _
  ipm update u1 consuming h1 by forget_u64 _ _
  ipm update u2 consuming h2 by forget_ptsTo h8
  ipm update intro
  ipm goal apply by Entails.of_eq (by close_uninit_split :
    (ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 8 ∗
      ptsToUninit (ab0 + 1424#64) 8 ∗ ptsToUninit (ab0 + 1432#64) 344) = ptsToUninit (ab0 + 1408#64) 368)
  ipm frame

private theorem p055_pack_opt_none (blk : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (t336 : List (BitVec 8)) (hp344 : p.toNat + 344 ≤ 2 ^ 64) (ht : t336.length = 336) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full t336) ⊢
      OptSessionStructureOwn blk p .full none := by
  dsimp only [OptSessionStructureOwn, ptsToU64]
  ipm enter as [a, b]; ipm goal exists t336; ipm goal split; · exact ⟨hp344, ht⟩
  ipm frame

private theorem p055_pack_rec_some (blk : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData) (h1040 : (ab0 + 1040#64).toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own blk (ab0 + 1040#64) .full prev ∗ SessionStructureOwn blk (ab0 + 1064#64) .full sd) ⊢
    SessionRecordRawOwn blk (ab0 + 1040#64) .full prev (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (ab0 + 1040#64) + 0x18#64 = ab0 + 1064#64 by bv_omega]
  ipm enter as [x0, x1]; ipm goal split; · exact h1040
  ipm frame

private theorem p055_pack_ss_from_li (blk : BitVec 64 → Nat → SepProp) (p cBuf : BitVec 64)
    (cCap : Nat) (sd : ProtoSessionData)
    (hp344 : p.toNat + 344 ≤ 2 ^ 64) (hcLe : sd.localIdentityPublic.length ≤ cCap)
    (hc63 : cCap < 2 ^ 63) (hcNe : cBuf ≠ 0#64) (hcBnd : cBuf.toNat + cCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cCap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 cBuf) ∗
     ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
     (if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
       ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗
       blk cBuf cCap) ∗
     SessionTail320Own blk (p + 0x18#64) .full sd) ⊢
      SessionStructureOwn blk p .full sd := by
  ipm enter as [x0, [x1, [x2, [x3, x4]]]]
  rw [sessionStructure_eq_head_tail320]
  ipm goal split; · exact hp344
  ipm goal split right [x4]
  · have hli := pack_rustVecU8Src (block := blk) (ptr := p) (bufPtr := cBuf)
      (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic) ⟨by omega, hcLe, hc63, hcNe, hcBnd⟩
    simp only [↓reduceIte, ptsToU64] at hli; ipm goal apply by hli; ipm frame
  · ipm goal exact x4

private theorem p055_tail336_eq (p cBuf : BitVec 64) (len : Nat) (t320 : List (BitVec 8))
    (ht320 : t320.length = 320) :
    ptsTo p .full (leBytes64 cBuf ++ leBytes64 (BitVec.ofNat 64 len) ++ t320) =
      (ptsTo p .full (leBytes64 cBuf) ∗
       ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 len)) ∗
       ptsTo (p + 16#64) .full t320) := by
  rw [ptsTo_append (by simp [ht320]), ptsTo_append (by simp)]
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, Nat.reduceAdd, sepConj_assoc]

private theorem p055_pack_rec_ok (blk : BitVec 64 → Nat → SepProp) (p pBuf : BitVec 64)
    (pCap : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hp368 : p.toNat + 368 ≤ 2 ^ 64) (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63)
    (hp24c : 24 * pCap < 2 ^ 63) (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0)
    (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 pBuf) ∗
     ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
     (if pCap = 0 then emp else RustVecU8SliceOwn blk pBuf .full prev ∗
       ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
       blk pBuf (24 * pCap)) ∗
     OptSessionStructureOwn blk (p + 0x18#64) .full curr) ⊢
    SessionRecordRawOwn blk p .full prev curr := by
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  ipm enter as [s0, [s8, [s16, [hpR, hc]]]]
  ipm goal split; · exact hp368
  ipm goal split right [hc]
  · ipm goal exists pCap, pBuf; simp only [↓reduceIte]
    ipm goal split; · exact ⟨by omega, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
    ipm frame
  · ipm goal exact hc

section P055StkBounds
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
private theorem stk_mf : 512 + chainMergeSubStack 99 m ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.1
private theorem stk_skip : 96 * (100 + 1) + 192 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.1
private theorem stk_bytes :
    224 + (176 + AutoArm64W1S7Defs.uAllocStack m.mallocStackNeed m.reallocStackNeed m.freeStackNeed) ≤ sessDeserSubStack m := by
  have h := (sessDeserSubStack_bounds m).2.2.2.2.1
  dsimp [CodecsProstSpecs.prostBytesMergeSubStack, AutoArm64W1S7Defs.uAllocStack] at h ⊢; exact h
private theorem stk_slice : 80 + 32 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.1
private theorem stk_slow : 96 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.2.1
private theorem stk_from : 32 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.1
private theorem stk_push : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.1
private theorem stk_growF : 112 + m.mallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.1
private theorem stk_growR : 112 + Nat.max 64 m.reallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.1
private theorem stk_dropSS : 128 + m.freeStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem stk_dropErr : 32 + m.freeStackNeed ≤ sessDeserSubStack m := by
  have := (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
private theorem stk_free : m.freeStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.2.2
end P055StkBounds

private abbrev p055TailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : SepProp :=
  ∃ₛ pa sa : Nat,
    ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
    SessionRecordDeserResultOwn m.Block sretPtr (sessDec bs) ∗
    ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

private abbrev p055RetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : List Val → SepProp := fun rets =>
  |==> (ptsToUninit (ab 0) 1808 ∗
    matchGprList 0 rets fun _ => p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut)

private abbrev p055Wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physOut slotsOut : Nat) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx (sessDeserSubStack m))
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
    (p055Ext onExit pl ctx (sessDeserSubStack m)) { tlsBase := 0#64 }
    sessionRecordDeser_l2 ab
    (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
    (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
    (fun o _ => onExit o) blk args

private structure P055Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {physOut slotsOut : Nat} (R : RecordDeserEnv onExit pl ctx m physOut slotsOut) where
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  ab : AllocaId → BitVec 64
  hab : p055AbPred ab
  hab_bnd : (ab 0).toNat + 1808 ≤ 2 ^ 64
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64
  hbs_fc : bs.length ≤ FILE_CAP
  hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64

section P055CtxHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private abbrev P055Ctx.wp (blk : BlockId) (args : List Val) : SepProp :=
  p055Wp (ctx := ctx) m c.ab c.sretPtr c.slicePtr c.dqSlice c.bs physOut slotsOut blk args

private abbrev P055Ctx.wp27 : SepProp :=
  c.wp 27 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
    .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord]

private abbrev P055Ctx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
    (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

private abbrev P055Ctx.loopState (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur cur ∗
    ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private abbrev P055Ctx.sliceState (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗
    ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
    ptsTo (c.ab 0 + 1024#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
    ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗
    ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private abbrev P055Ctx.errBase (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
  ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
  SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
  ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
  ptsToUninit (c.ab 0 + 1784#64) 24 ∗
  ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs

private abbrev P055Ctx.errRawBase (raw368 : List (BitVec 8)) (mid : SepProp) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
  ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
  ptsTo (c.ab 0 + 1040#64) .full raw368 ∗ mid ∗
  ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
  ptsToUninit (c.ab 0 + 1784#64) 24 ∗
  ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs

private abbrev P055Ctx.tag2State (pCap : Nat) (pBuf : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (valBs bs2 : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
    ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 pBuf) ∗
    ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
    RustVecU8SliceOwn m.Block pBuf .full prev ∗
    ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
    m.Block pBuf (24 * pCap) ∗
    OptSessionStructureOwn m.Block ((c.ab 0 + 1040#64) + 0x18#64) .full curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur bs2 ∗
    RustVecU8Own m.Block (c.ab 0 + 1784#64) .full valBs ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private theorem P055Ctx.hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by
  have := c.hbs_fc; unfold FILE_CAP at this; unfold PROTO_LEN_CAP; omega
private theorem P055Ctx.hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 c.hbs_cap
private theorem P055Ctx.ab0_off {off len : Nat} (hle : off + len ≤ 1808) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := bv64_add_off_le c.hab_bnd hle
end P055CtxHelpers

private theorem p055_prog_fns_none {sym : SymId} (hne : sym ≠ p055EntrySym) :
    p055Prog.fns sym = none := by
  unfold p055Prog
  rw [MidProg.lookup_add_ne _ _ hne, MidProg.lookup_empty]

-- Generic V5 external-call tactics for IPM mode
set_option hygiene false in
local macro "v5_call0" sym:num cc:num nArgs:num abi:term:max hok:term:max " stack " hst:term:max : tactic => `(tactic| (
  ipm goal apply by p055_ipm_call0 (p055_prog_fns_none (sym := $sym) (by decide +kernel))
    (p055Ext_call_of_abi (sym := $sym) (ccId := $cc) (nArgs := $nArgs) (nRets := 0) (abiSpec := $abi)
      (by decide +kernel) rfl (by rfl) $hst (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) $hok)
  ipm goal split; · exact ⟨rfl, rfl⟩
  simp only [valsAsBv64, envGetList, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.map]))

set_option hygiene false in
local macro "v5_call1" sym:num cc:num nArgs:num abi:term:max hok:term:max " stack " hst:term:max : tactic => `(tactic| (
  ipm goal apply by p055_ipm_call1 (p055_prog_fns_none (sym := $sym) (by decide +kernel))
    (p055Ext_call_of_abi (sym := $sym) (ccId := $cc) (nArgs := $nArgs) (nRets := 1) (abiSpec := $abi)
      (by decide +kernel) rfl (by rfl) $hst (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) $hok)
  ipm goal split; · exact ⟨rfl, rfl⟩
  simp only [valsAsBv64, envGetList, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.map]))

set_option hygiene false in
local macro "v5_call2" sym:num cc:num nArgs:num abi:term:max hok:term:max " stack " hst:term:max : tactic => `(tactic| (
  ipm goal apply by p055_ipm_call2 (p055_prog_fns_none (sym := $sym) (by decide +kernel))
    (p055Ext_call_of_abi (sym := $sym) (ccId := $cc) (nArgs := $nArgs) (nRets := 2) (abiSpec := $abi)
      (by decide +kernel) rfl (by rfl) $hst (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) $hok)
  ipm goal split; · exact ⟨rfl, rfl⟩
  simp only [valsAsBv64, envGetList, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.map]))

set_option hygiene false in
local macro "p055_memcpy" hpl:term:max hrt:term:max bs:ident hlen:term:max
    hdst:term:max hsrc:term:max hd:ident hs:ident : tactic => do
  let hdP ← `(ipmPat| $hd:ident)
  let hsP ← `(ipmPat| $hs:ident)
  `(tactic| (
    v5_call1 7 2 3 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs $hpl $hrt)
      stack (Nat.zero_le _)
    simp only [memcpyUninitSpec, p055Regs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ipm goal split left [$hd, $hs]
    · ipm goal split; · exact ⟨by change ($bs).length = _; exact $hlen, $hdst, $hsrc⟩
      ipm frame
    ipm intro pure _rmc, [$hdP, [$hsP, pure _hmc]]))

set_option hygiene false in
local macro "p055_free_block" ptr:term:max sz:term:max pa:term:max sa:term:max hne:term:max
    hu:ident hblk:ident : tactic => `(tactic| (
  v5_call0 13 1 3 (freeBlockNoRefundSpec m.Heap m.Block $ptr $sz $pa $sa m.freeStackNeed)
    (dealloc_no_refund_in_runtime_ctx m $ptr $sz $pa $sa c.hpl c.hrt c.hm)
    stack (by dsimp only [freeBlockNoRefundSpec]; exact stk_free m)
  dsimp only [freeBlockNoRefundSpec, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [$hu, $hblk, hheap]
  · ipm goal split; · exact ⟨rfl, $hne⟩
    ipm frame
  ipm intro hheap))

set_option hygiene false in
local macro "p055_call_err_from" kb:term:max pa:term:max sa:term:max hb48:term:max hlen48:term:max : tactic => `(tactic| (
  v5_call1 8 7 1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full $kb $pa $sa (32 + m.mallocStackNeed))
    (R.hext_m.prost_err_from_ok (c.ab 0 + 1408#64) .full $kb $pa $sa)
    stack (by dsimp only [prostDecodeErrorFromCallSpec]; exact stk_from m)
  dsimp only [prostDecodeErrorFromCallSpec, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [h48, hheap]
  · ipm goal split; · exact ⟨rfl, $hb48, $hlen48, by omega, by omega⟩
    ipm frame
  ipm intro pure errBox, [h48, [herr, hheap]]))

local macro "p055_unfold" : tactic => `(tactic|
  try dsimp only [P055Ctx.wp, P055Ctx.wp27, p055Wp, P055Ctx.loopState, P055Ctx.sliceState,
    P055Ctx.errBase, P055Ctx.errRawBase, P055Ctx.tag2State])

local macro "p055_apply" e:term : tactic => `(tactic| (ipm goal apply by $e; p055_unfold; ipm frame))

private theorem p055_wpOps_br {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List ProofLib.V4.VarId} {env : List Val} :
    jump tgt (envGetList env argVars) ⊢
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) [] env (fun env' =>
        wpTerm (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) blkId jump post tailPost (.br tgt argVars) env') := by
  dsimp only [wpOps, wpTerm]; exact Entails.rfl

local macro "p055_br" : tactic => `(tactic| (
  ipm goal apply by p055_wpOps_br
  simp only [envGetList, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]))

private theorem ipm_if_split {Δp Δs : AtomSep.IPM.Env SepProp} {c : Prop} [Decidable c] {A B : SepProp}
    (ht : c → AtomSep.IPM.EnvsEntails Δp Δs A)
    (hf : ¬ c → AtomSep.IPM.EnvsEntails Δp Δs B) :
    AtomSep.IPM.EnvsEntails Δp Δs (if c then A else B) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

local macro "p055_branch" h:ident : tactic => `(tactic|
  refine ipm_if_split (fun $h => ?_) (fun $h => ?_))

-- Linear per-block `ElimBupd` for `sessionRecordDeser_l2` (avoids full `L2.raiseFn` reduction inside `decide +kernel`).
private def p055OpsAbsorbsBupd : List ProofLib.V4.Op → Bool → Bool
  | [], t => t
  | .pure _ _ :: rest, t => p055OpsAbsorbsBupd rest t
  | .undef _ :: rest, t => p055OpsAbsorbsBupd rest t
  | .load _ _ :: _, _ => true
  | .store _ _ _ :: _, _ => true
  | .call _ _ _ :: _, _ => true
  | _, _ => false

private class P055BupdBlk (blkId : BlockId) : Prop where
  elim : ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
      {post tailPost : List Val → SepProp}
      (_hPost : ∀ vs, (|==> post vs) ⊢ post vs)
      (args : List Val),
    (|==> wpBlockTerm (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      sessionRecordDeser_l2 ab post tailPost (fun o _ => onExit o) blkId args) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      sessionRecordDeser_l2 ab post tailPost (fun o _ => onExit o) blkId args

private theorem p055_wpOps_elim_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    {t : Bool} (hk : t = true → ∀ env, (|==> k env) ⊢ k env) :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val),
      p055OpsAbsorbsBupd ops t = true →
      (|==> wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) ops env k) ⊢
      wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) ops env k := by
  let A' := progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o)
  intro ops; induction ops with
  | nil => intro env ht; simp only [p055OpsAbsorbsBupd] at ht; simp only [wpOps]; exact hk ht env
  | cons op rest ihO =>
    intro env ht
    cases op with
    | pure pop avs =>
      simp only [p055OpsAbsorbsBupd] at ht
      dsimp only [wpOps, ProofLib.V4.wpOp]
      cases pop with
      | bin bop w =>
        dsimp only
        split
        · rw [A'.emitLeak_erased]; change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
          exact ihO _ ht
        · exact ihO _ ht
      | _ => exact ihO _ ht
    | undef ty =>
      simp only [p055OpsAbsorbsBupd] at ht
      exact (@ProofLib.Arm64.V5.instElimBupdArm64MidWpOpsUndef _ _ _ _ _ ty rest env _
        (fun v => ⟨ihO _ ht⟩)).elim_bupd
    | load w av =>
      exact (ProofLib.Arm64.V5.instElimBupdArm64MidWpOpsLoad _ _ _ _ _ w av rest env _).elim_bupd
    | store w av vv =>
      exact (ProofLib.Core.V5.instElimBupdWpOpsStore A' _ _ _ _ w av vv rest env _).elim_bupd
    | call sym cc avs =>
      exact (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall p055Prog _ _ _ _ sym cc avs rest env _).elim_bupd
    | _ => simp [p055OpsAbsorbsBupd] at ht

private theorem p055_bupd_of_blk_direct (blkId : BlockId) (blk : ProofLib.V4.V4Block)
    (hBlk : sessionRecordDeser_l2.blocks[blkId]? = some blk)
    (hOps : p055OpsAbsorbsBupd blk.ops false = true) :
    P055BupdBlk blkId := by
  refine ⟨fun {_onExit _pl _ctx _mcs _ab _post _tailPost} _hPost args => ?_⟩
  let A' := progArch arm64V4Arch .erased p055Prog (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } (fun o _ => _onExit o)
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim A' .erased (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } sessionRecordDeser_l2 _ab _post _tailPost (fun o _ => _onExit o) blkId args)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A' .erased (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } sessionRecordDeser_l2 _ab _post _tailPost (fun o _ => _onExit o) blkId args)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk]
  change (|==> (A'.emitLeak .erased _ ∗ _)) ⊢ (A'.emitLeak .erased _ ∗ _)
  rw [A'.emitLeak_erased]; change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact p055_wpOps_elim_bupd (fun h => by cases h) blk.ops args.reverse hOps

private theorem p055_bupd_of_blk_term (blkId : BlockId) (blk : ProofLib.V4.V4Block)
    (hBlk : sessionRecordDeser_l2.blocks[blkId]? = some blk)
    (hOps : p055OpsAbsorbsBupd blk.ops true = true)
    (hTerm : match blk.term with
      | .ret _ => True
      | .br tgt _ => P055BupdBlk tgt
      | .condBr _ tb _ fb _ => P055BupdBlk tb ∧ P055BupdBlk fb
      | _ => False) :
    P055BupdBlk blkId := by
  refine ⟨fun {_onExit _pl _ctx _mcs _ab _post _tailPost} hPost args => ?_⟩
  let A' := progArch arm64V4Arch .erased p055Prog (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } (fun o _ => _onExit o)
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim A' .erased (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } sessionRecordDeser_l2 _ab _post _tailPost (fun o _ => _onExit o) blkId args)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A' .erased (p055Ext _onExit _pl _ctx _mcs) { tlsBase := 0#64 } sessionRecordDeser_l2 _ab _post _tailPost (fun o _ => _onExit o) blkId args)
  dsimp only [ProofLib.V4.wpBlockStep]; rw [hBlk]
  change (|==> (A'.emitLeak .erased _ ∗ _)) ⊢ (A'.emitLeak .erased _ ∗ _)
  rw [A'.emitLeak_erased]; change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  refine p055_wpOps_elim_bupd (fun _ env => ?_) blk.ops args.reverse hOps
  cases hT : blk.term with
  | ret rvs => simp only [wpTerm]; exact hPost _
  | br tgt avs =>
    rw [hT] at hTerm; simp only [wpTerm]; exact hTerm.elim hPost _
  | condBr cv tb tavs fb favs =>
    rw [hT] at hTerm; dsimp only [wpTerm]
    change (|==> (A'.emitLeak .erased _ ∗ _)) ⊢ (A'.emitLeak .erased _ ∗ _)
    rw [A'.emitLeak_erased]; change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    split
    · exact hTerm.1.elim hPost _
    · exact hTerm.2.elim hPost _
  | _ => rw [hT] at hTerm; exact False.elim hTerm

private meta def p055NatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def p055BlkEqName (ns : Lean.Name) (k : Nat) : Lean.CoreM Lean.Name := do
  return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"p055BlkEq_{k}")

local elab "declare_p055_blk_cache " "[" ids:num,* "]" : command => do
  let ns ← Lean.getCurrNamespace
  let fnE := Lean.mkConst ``GeneratedLean.VDec.ProtoV5SessionRecordDeserDecomp.sessionRecordDeser_l2
  for idStx in ids.getElems do
    let k := idStx.getNat
    let thmName ← Lean.Elab.Command.liftCoreM (p055BlkEqName ns k)
    Lean.Elab.Command.liftTermElabM do
      let some (_, hBlk) ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
        (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnE (Lean.mkNatLit k) false)
        | throwError "declare_p055_blk_cache: failed for block {k}"
      let ty ← Lean.Meta.inferType hBlk
      Lean.addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := hBlk })

declare_p055_blk_cache [0, 10, 11, 12, 13, 14, 15, 16, 21, 22, 24, 26, 27, 34, 35, 44, 45, 46, 47, 48, 60, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 84, 86, 89, 90, 93]

private meta def p055LookupBlkEq? (bid : Nat) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let thmName ← p055BlkEqName (← Lean.getCurrNamespace) bid
  if let some ci := (← Lean.getEnv).find? thmName then
    if ci.type.isAppOfArity ``Eq 3 then
      let rhs := ci.type.getArg! 2
      if rhs.isAppOfArity ``Option.some 2 then
        return some (rhs.appArg!, Lean.mkConst thmName)
  return none

private meta partial def patchP055L2Gets (ns : Lean.Name)
    (seen : Std.HashMap Lean.Expr Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Std.HashMap Lean.Expr Lean.Expr × Lean.Expr) := do
  if let some cached := seen[e]? then
    return (seen, cached)
  if e.isAppOfArity ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock 9 then
    let args := e.getAppArgs
    if let some k := p055NatLit? args[3]! then
      let thmName ← p055BlkEqName ns k
      if (← Lean.getEnv).contains thmName then
        let e' := Lean.mkConst thmName
        return (seen.insert e e', e')
  else if e.isAppOfArity ``ProofLib.V4.L2.raiseFn_entry_block_eq_of_raiseBlock 8 then
    let blk0Name ← p055BlkEqName ns 0
    if (← Lean.getEnv).contains blk0Name then
      let e' := Lean.mkConst blk0Name
      return (seen.insert e e', e')
  match e with
  | .app f a =>
    let (s1, f') ← patchP055L2Gets ns seen f
    let (s2, a') ← patchP055L2Gets ns s1 a
    let e' := if f' == f && a' == a then e else .app f' a'
    return (s2.insert e e', e')
  | .lam n t b bi =>
    let (s1, b') ← patchP055L2Gets ns seen b
    let e' := if b' == b then e else .lam n t b' bi
    return (s1.insert e e', e')
  | .letE n t v b nd =>
    let (s1, v') ← patchP055L2Gets ns seen v
    let (s2, b') ← patchP055L2Gets ns s1 b
    let e' := if v' == v && b' == b then e else .letE n t v' b' nd
    return (s2.insert e e', e')
  | .mdata d b =>
    let (s1, b') ← patchP055L2Gets ns seen b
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
    let (_, prf') ← g0.withContext do patchP055L2Gets ns {} prf
    g0.assign prf'
    Lean.Elab.Tactic.setGoals (remGs ++ gs)

private meta partial def mkP055BupdBlk (fuel : Nat) (bid : Nat) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then throwError "p055_bupd_blk%: fuel exhausted at block {bid}"
  let fnE := Lean.mkConst ``GeneratedLean.VDec.ProtoV5SessionRecordDeserDecomp.sessionRecordDeser_l2
  let bidE := Lean.mkNatLit bid
  let (blk, hBlk) ← match ← p055LookupBlkEq? bid with
    | some p => pure p
    | none =>
      let some p ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
        (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnE bidE false)
        | throwError "p055_bupd_blk%: reduceL2RaiseFnBlockProof? failed for block {bid}"
      pure p
  let blkW ← Lean.Meta.whnfR blk
  let (``ProofLib.V4.V4Block.mk, #[_, opsE, termE]) := blkW.getAppFnArgs
    | throwError "p055_bupd_blk%: expected V4Block.mk at block {bid}"
  let checkDirect ← Lean.Meta.whnf (Lean.mkApp2 (Lean.mkConst ``p055OpsAbsorbsBupd) opsE (Lean.mkConst ``Bool.false))
  if checkDirect.isConstOf ``Bool.true then
    let hOps ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
    return Lean.mkAppN (Lean.mkConst ``p055_bupd_of_blk_direct) #[bidE, blk, hBlk, hOps]
  let hOps ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let termW ← Lean.Meta.whnfR termE
  let hTerm ← match termW.getAppFnArgs with
    | (``ProofLib.V4.Term.ret, _) => pure (Lean.mkConst ``True.intro)
    | (``ProofLib.V4.Term.br, #[tgt, _]) =>
      let some tgtN := (← Lean.Meta.whnf tgt).rawNatLit?
        | throwError "p055_bupd_blk%: non-literal br target at block {bid}"
      mkP055BupdBlk (fuel - 1) tgtN
    | (``ProofLib.V4.Term.condBr, #[_, tb, _, fb, _]) =>
      let some tbN := (← Lean.Meta.whnf tb).rawNatLit?
        | throwError "p055_bupd_blk%: non-literal condBr tb at block {bid}"
      let some fbN := (← Lean.Meta.whnf fb).rawNatLit?
        | throwError "p055_bupd_blk%: non-literal condBr fb at block {bid}"
      let hT ← mkP055BupdBlk (fuel - 1) tbN
      let hF ← mkP055BupdBlk (fuel - 1) fbN
      Lean.Meta.mkAppM ``And.intro #[hT, hF]
    | _ => throwError "p055_bupd_blk%: unsupported term at block {bid}: {termW}"
  return Lean.mkAppN (Lean.mkConst ``p055_bupd_of_blk_term) #[bidE, blk, hBlk, hOps, hTerm]

local elab "p055_bupd_blk%" bid:num : term => mkP055BupdBlk 8 bid.getNat

private local instance : P055BupdBlk 10 := p055_bupd_blk% 10
private local instance : P055BupdBlk 16 := p055_bupd_blk% 16
private local instance : P055BupdBlk 27 := p055_bupd_blk% 27
private local instance : P055BupdBlk 35 := p055_bupd_blk% 35
private local instance : P055BupdBlk 45 := p055_bupd_blk% 45
private local instance : P055BupdBlk 60 := p055_bupd_blk% 60
private local instance : P055BupdBlk 63 := p055_bupd_blk% 63
private local instance : P055BupdBlk 64 := p055_bupd_blk% 64
private local instance : P055BupdBlk 65 := p055_bupd_blk% 65
private local instance : P055BupdBlk 66 := p055_bupd_blk% 66
private local instance : P055BupdBlk 67 := p055_bupd_blk% 67
private local instance : P055BupdBlk 69 := p055_bupd_blk% 69
private local instance : P055BupdBlk 70 := p055_bupd_blk% 70
private local instance : P055BupdBlk 71 := p055_bupd_blk% 71
private local instance : P055BupdBlk 73 := p055_bupd_blk% 73
private local instance : P055BupdBlk 74 := p055_bupd_blk% 74
private local instance : P055BupdBlk 76 := p055_bupd_blk% 76
private local instance : P055BupdBlk 78 := p055_bupd_blk% 78
private local instance : P055BupdBlk 80 := p055_bupd_blk% 80
private local instance : P055BupdBlk 83 := p055_bupd_blk% 83
private local instance : P055BupdBlk 85 := p055_bupd_blk% 85
private local instance : P055BupdBlk 86 := p055_bupd_blk% 86
private local instance : P055BupdBlk 88 := p055_bupd_blk% 88
private local instance : P055BupdBlk 89 := p055_bupd_blk% 89
private local instance : P055BupdBlk 90 := p055_bupd_blk% 90
private local instance : P055BupdBlk 93 := p055_bupd_blk% 93
private local instance : P055BupdBlk 94 := p055_bupd_blk% 94

private local instance instElimBupdP055Wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physOut slotsOut : Nat) (blkId : BlockId) [h : P055BupdBlk blkId] (args : List Val) :
    AtomSep.IPM.ElimBupd (wpBlockTerm
      (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx (sessDeserSubStack m)) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx (sessDeserSubStack m)) { tlsBase := 0#64 }
      sessionRecordDeser_l2 ab
      (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
      (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
      (fun o _ => onExit o) blkId args) :=
  ⟨h.elim (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) args⟩

private theorem p055_mat_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) :
    (ptsToUninit addr len ∗
      (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗
        wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
          (fun o _ => onExit o) (.call sym cc argVars :: rest) env k)) ⊢
    wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  let hE := ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall p055Prog (p055Ext onExit pl ctx mcs)
    { tlsBase := 0#64 } ab (fun o _ => onExit o) sym cc argVars rest env k
  exact @AtomSep.IPM.ElimUninit.elim_uninit SepProp AtomSep.IPM.instIpmLogicAtomSep _ hE addr len _
    fun bs hbs => by
      change (ptsTo addr .full bs ∗ _) ⊢ _
      ipm enter as [hp, hw]; ipm have hq from hyp hw with [val bs, proof hbs, hyp hp]; ipm goal exact hq

private theorem p055_mat_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) :
    (ptsToUninit addr len ∗
      (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗
        wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
          (fun o _ => onExit o) (.load w addrVar :: rest) env k)) ⊢
    wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.load w addrVar :: rest) env k := by
  let hE := ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad p055Prog (p055Ext onExit pl ctx mcs)
    { tlsBase := 0#64 } ab (fun o _ => onExit o) w addrVar rest env k
  exact @AtomSep.IPM.ElimUninit.elim_uninit SepProp AtomSep.IPM.instIpmLogicAtomSep _ hE addr len _
    fun bs hbs => by
      change (ptsTo addr .full bs ∗ _) ⊢ _
      ipm enter as [hp, hw]; ipm have hq from hyp hw with [val bs, proof hbs, hyp hp]; ipm goal exact hq

local macro "p055_mat_c" h:ident addr:term:max len:term:max " as " bs:ident hbs:ident : tactic => do
  let hP ← `(ipmPat| $h:ident)
  `(tactic| (
    ipm goal apply by p055_mat_call $addr $len
    ipm goal split left [$h]; · ipm goal exact $h
    ipm intro pure $bs, pure $hbs, $hP))

local macro "p055_mat_l" h:ident addr:term:max len:term:max " as " bs:ident hbs:ident : tactic => do
  let hP ← `(ipmPat| $h:ident)
  `(tactic| (
    ipm goal apply by p055_mat_load $addr $len
    ipm goal split left [$h]; · ipm goal exact $h
    ipm intro pure $bs, pure $hbs, $hP))

/-! ## 2. Success Exit (`b60..b62 -> b84`), Error Cleanup (`b74..b83 -> b84`), & Error Pushes -/

private theorem p055_b60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ab : AllocaId → BitVec 64) (hab_bnd : (ab 0).toNat + 1808 ≤ 2 ^ 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (cWord : BitVec 64) (tail336 : List (BitVec 8))
    (F_extra : SepProp) (paCur saCur physOut slotsOut : Nat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hres : sessDec bs = some (prev, curr))
    (htail336 : tail336.length = 336) (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hcurr_word : curr.elim (cWord = vecNoneNicheWord)
      (fun _ => ∃ cCap : Nat, cCap < 2 ^ 63 ∧ cWord = BitVec.ofNat 64 cCap))
    (hpack_res : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
      (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 pBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (sretPtr + 24#64) .full (leBytes64 cWord) ∗
        ptsTo (sretPtr + 32#64) .full mid336 ∗ F_extra) ⊢
      SessionRecordDeserResultOwn m.Block sretPtr (some (prev, curr))) :
    (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
      ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336 ∗
      ptsToUninit (ab 0 + 1024#64) 784 ∗
      ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
    p055Wp (ctx := ctx) m ab sretPtr slicePtr dqSlice bs physOut slotsOut
      60 [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 pCap),
        .int .w64 (BitVec.ofNat 64 prev.length), .int .w64 cWord] := by
  have h16 := bv64_add_off_le hab_bnd (off := 16) (len := 336) (by omega)
  have h352 := bv64_add_off_le hab_bnd (off := 352) (len := 336) (by omega)
  have h688 := bv64_add_off_le hab_bnd (off := 688) (len := 336) (by omega)
  have hsret32 := bv64_add_off_le hsret368 (off := 32) (len := 336) (by omega)
  have hfinish : ∀ (P352 : SepProp),
      ((curr = none ∧ P352 = ptsToUninit (ab 0 + 352#64) 336) ∨ P352 = ptsTo (ab 0 + 352#64) .full tail336) →
      (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
        P352 ∗ ptsTo (ab 0 + 688#64) .full tail336 ∗
        ptsToUninit (ab 0 + 1024#64) 784 ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
      p055Wp (ctx := ctx) m ab sretPtr slicePtr dqSlice bs physOut slotsOut
        62 [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 pCap),
          .int .w64 (BitVec.ofNat 64 prev.length), .int .w64 cWord] := fun P352 hP352 => by
    ipm enter as [pers hctx, [ha0, [ha16, [ha352, [ha688, [ha1024, [hsret, [hslice, [hheap, hF]]]]]]]]]
    ipm have [hs0, [hs8, [hs16, [hs24, hs32]]]] consuming hsret by Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit sretPtr 368 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 8 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 336))
    v5_ipm_do prog_steps_block
    have hcopy : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
        (ptsTo (ab 0 + 352#64) .full mid336) ⊢
          (ptsTo (ab 0 + 352#64) .full mid336) := fun _ _ _ => Entails.rfl
    clear hcopy
    rcases hP352 with ⟨hnone, rfl⟩ | rfl
    · p055_mat_c ha352 (ab 0 + 352#64) 336 as mid336 hmid
      p055_memcpy hpl hrt mid336 hmid hsret32 h352 hs32 ha352
      v5_ipm_do (prog_enter; prog_steps_block)
      dsimp only [p055RetPost]
      ipm update ua16 consuming ha16 by forget_ptsTo htail336
      ipm update ua352 consuming ha352 by forget_ptsTo hmid
      ipm update ua688 consuming ha688 by forget_ptsTo htail336
      ipm update intro
      ipm have hab0 consuming [ha0, ua16, ua352, ua688, ha1024] by Entails.of_eq (by close_uninit_split :
        (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 336 ∗ ptsToUninit (ab 0 + 352#64) 336 ∗
          ptsToUninit (ab 0 + 688#64) 336 ∗ ptsToUninit (ab 0 + 1024#64) 784) = ptsToUninit (ab 0) 1808)
      dsimp only [p055TailPost, matchGprList]; rw [hres]
      ipm goal split left [hab0]; · ipm goal exact hab0
      ipm goal exists paCur, saCur; ipm goal split; · exact ⟨hpa_out, hsa_out⟩
      ipm goal split right [hslice, hheap]
      · ipm goal apply by hpack_res mid336 hmid (Or.inl hnone); ipm frame
      · ipm frame
    · p055_memcpy hpl hrt tail336 htail336 hsret32 h352 hs32 ha352
      v5_ipm_do (prog_enter; prog_steps_block)
      dsimp only [p055RetPost]
      ipm update ua16 consuming ha16 by forget_ptsTo htail336
      ipm update ua352 consuming ha352 by forget_ptsTo htail336
      ipm update ua688 consuming ha688 by forget_ptsTo htail336
      ipm update intro
      ipm have hab0 consuming [ha0, ua16, ua352, ua688, ha1024] by Entails.of_eq (by close_uninit_split :
        (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 336 ∗ ptsToUninit (ab 0 + 352#64) 336 ∗
          ptsToUninit (ab 0 + 688#64) 336 ∗ ptsToUninit (ab 0 + 1024#64) 784) = ptsToUninit (ab 0) 1808)
      dsimp only [p055TailPost, matchGprList]; rw [hres]
      ipm goal split left [hab0]; · ipm goal exact hab0
      ipm goal exists paCur, saCur; ipm goal split; · exact ⟨hpa_out, hsa_out⟩
      ipm goal split right [hslice, hheap]
      · ipm goal apply by hpack_res tail336 htail336 (Or.inr rfl); ipm frame
      · ipm frame
  ipm enter as [pers hctx, [ha0, [ha16, [ha352, [ha688, [ha1024, [hsret, [hslice, [hheap, hF]]]]]]]]]
  v5_ipm_do prog_steps_block
  p055_memcpy hpl hrt tail336 htail336 h688 h16 ha688 ha16
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch
  · cases curr with
    | none =>
      ipm goal apply by hfinish (ptsToUninit (ab 0 + 352#64) 336) (Or.inl ⟨rfl, rfl⟩)
      ipm frame
    | some _ =>
      exfalso; rcases hcurr_word with ⟨cCap, hc63, rfl⟩
      exact ofNat64_add_one_ne_zero hc63 (by bv_solve)
  · v5_ipm_do prog_steps_block
    p055_memcpy hpl hrt tail336 htail336 h352 h688 ha352 ha688
    p055_br
    ipm goal apply by hfinish (ptsTo (ab 0 + 352#64) .full tail336) (Or.inr rfl)
    ipm frame

section P055Proofs1
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_b86_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = some (prev, curr)) (hflP : R.floorP ≤ paCur) (hflS : R.floorS ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗ R.Heap paCur saCur)) ⊢
    c.wp 86 [.int .w64 c.sretPtr] := by
  have h16 := c.ab0_off (off := 16) (len := 336) (by omega)
  have h1072 := c.ab0_off (off := 1072) (len := 336) (by omega)
  have hsret24_344 := bv64_add_off_le c.hsret368 (off := 24) (len := 344) (by omega)
  p055_unfold
  ipm enter as [pers hctx, [[ha0, [ha16, [ha1024, [hrec, [ha1776, [ha1784, [hsret, hslice]]]]]]], [ha1408, hheap]]]
  ipm have exists paE, exists saE, [pure hpaE, hheap] consuming hheap by R.exit_ok hflP hflS
  obtain ⟨hpaE, hsaE⟩ := hpaE
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  ipm have [pure _h368, [hprev, hcurr]] from hyp hrec
  ipm have exists pCap, exists pBuf, [pure hpPure, [hpCap, [hpBuf, [hpLen, hpRest]]]] from hyp hprev
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  ipm have [ha16, [ha352, ha688]] consuming ha16 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 16#64) 1008 = (ptsToUninit (c.ab 0 + 16#64) 336 ∗
      ptsToUninit (c.ab 0 + 352#64) 336 ∗ ptsToUninit (c.ab 0 + 688#64) 336))
  rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 0x428#64 by bv_omega]
  let hpR_prop : SepProp :=
    if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap)
  let b86Fixed : SepProp :=
    ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 352#64) 336 ∗ ptsToUninit (c.ab 0 + 688#64) 336 ∗
    ptsToUninit (c.ab 0 + 1024#64) 16 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
    ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗ ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ m.Heap paE saE ∗ hpR_prop
  have hfinish : ∀ (cWord : BitVec 64) (tail336 : List (BitVec 8)) (F_curr : SepProp),
      tail336.length = 336 →
      curr.elim (cWord = vecNoneNicheWord) (fun _ => ∃ cCap : Nat, cCap < 2 ^ 63 ∧ cWord = BitVec.ofNat 64 cCap) →
      (∀ mid336, mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
        (ptsTo (c.sretPtr + 0x18#64) .full (leBytes64 cWord) ∗ ptsTo (c.sretPtr + 32#64) .full mid336 ∗ F_curr) ⊢
        OptSessionStructureOwn m.Block (c.sretPtr + 0x18#64) .full curr) →
      (□ ctx ∗ (b86Fixed ∗ ptsToUninit (c.ab 0 + 16#64) 336 ∗
        ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 pBuf) ∗
        ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (c.ab 0 + 0x428#64) .full (leBytes64 cWord) ∗
        ptsTo (c.ab 0 + 1072#64) .full tail336 ∗ F_curr)) ⊢ c.wp 86 [.int .w64 c.sretPtr] := fun cWord tail336 F_curr htail336 hcw hpackC => by
    dsimp only [P055Ctx.wp]
    ipm enter as [pers hctx, [hfix, [ha16, [hpCap, [hpBuf, [hpLen, [hcW, [htMem, hFc]]]]]]]]
    v5_ipm_do prog_steps_block
    p055_memcpy c.hpl c.hrt tail336 htail336 h16 h1072 ha16 htMem
    v5_ipm_do prog_steps_block
    p055_branch hne
    swap; · exfalso; exact ofNat64_add_one_ne_zero hp63 (by bv_solve)
    dsimp only [b86Fixed]
    ipm have [ha0, [ha352, [ha688, [ha1024, [ha1408, [ha1776, [ha1784, [hsret, [hslice, [hheap, hpR]]]]]]]]]] from hyp hfix
    ipm update ua0 consuming ha0 by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
    rw [show c.ab 0 + 0x418#64 = (c.ab 0 + 1040#64) + 8#64 by bv_omega,
        show c.ab 0 + 0x420#64 = (c.ab 0 + 1040#64) + 16#64 by bv_omega]
    ipm update u1040 consuming [hpCap, hpBuf, hpLen] by forget_vec_hdr (c.ab 0 + 1040#64) _ _ _
    ipm update u1064 consuming hcW by forget_u64 _ _
    ipm update u1072 consuming htMem by forget_ptsTo htail336
    ipm update u1776 consuming ha1776 by forget_u64 _ _
    ipm have ua1024 consuming [ha1024, u1040, u1064, u1072, ha1408, u1776, ha1784] by Entails.of_eq (by close_uninit_split :
      (ptsToUninit (c.ab 0 + 1024#64) 16 ∗ ptsToUninit (c.ab 0 + 1040#64) 24 ∗
        ptsToUninit (c.ab 0 + 0x428#64) 8 ∗ ptsToUninit (c.ab 0 + 1072#64) 336 ∗
        ptsToUninit (c.ab 0 + 1408#64) 368 ∗ ptsToUninit (c.ab 0 + 1776#64) 8 ∗
        ptsToUninit (c.ab 0 + 1784#64) 24) = ptsToUninit (c.ab 0 + 1024#64) 784)
    ipm goal apply by p055_b60_ok m c.hpl c.hrt c.ab c.hab_bnd c.sretPtr c.slicePtr c.dqSlice c.bs prev curr
      pCap pBuf cWord tail336 (hpR_prop ∗ F_curr) paE saE physOut slotsOut c.hsret368 hres htail336 hpaE hsaE hcw
      (fun mid336 hmid hcm => by
        ipm enter as [s0, [s8, [s16, [s24, [s32, [hpR, hFc]]]]]]
        rw [show c.sretPtr + 24#64 = c.sretPtr + 0x18#64 by bv_omega]
        ipm have hcOwn consuming [s24, s32, hFc] by hpackC mid336 hmid hcm
        dsimp only [SessionRecordDeserResultOwn]
        ipm goal apply by p055_pack_rec_ok m.Block c.sretPtr pBuf pCap prev curr c.hsret368 hpLe hp63 hp24c hpNe hpAl hpBnd
        dsimp only [hpR_prop]; ipm frame)
    ipm frame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    ipm have exists tail336, [pure htPure, [hcTag, hcTail]] from hyp hcurr
    obtain ⟨_, htail336⟩ := htPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega]
    ipm goal apply by hfinish vecNoneNicheWord tail336 emp htail336 rfl fun mid336 hmid _ => by
      ipm enter as [s24, [s32, hemp]]; ipm ctx clear [hemp]
      rw [show c.sretPtr + 32#64 = (c.sretPtr + 0x18#64) + 8#64 by bv_omega]
      ipm goal apply by p055_pack_opt_none m.Block (c.sretPtr + 0x18#64) mid336 hsret24_344 hmid; ipm frame
    dsimp only [b86Fixed, hpR_prop]; simp only [↓reduceIte]; ipm frame
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    ipm have [pure _hc344, [hcli, hctail]] consuming hcurr by
      Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x428#64) .full sd)
    ipm have exists cCap, exists cBuf, [pure hcPure, [hcCap, [hcBuf, [hcLen, hcRest]]]] consuming hcli by
      unpack_vec_u8 m.Block (c.ab 0 + 0x428#64) sd.localIdentityPublic
    obtain ⟨_, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 16#64 = c.ab 0 + 1080#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 0x18#64 = c.ab 0 + 1088#64 by bv_omega]
    ipm have exists t320, [pure ht320, [ht320Mem, htailBack]] consuming hctail by
      reloc_sessionTail320 m.Block .full sd (c.ab 0 + 1088#64) (c.sretPtr + 48#64)
        (bv64_add_off_le c.hsret368 (off := 48) (len := 320) (by omega))
    let tail336 := leBytes64 cBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length) ++ t320
    have htail336 : tail336.length = 336 := by dsimp only [tail336]; simp [ht320]
    ipm have h1072Mem consuming [hcBuf, hcLen, ht320Mem] by Entails.of_eq (by
      have h := (p055_tail336_eq (c.ab 0 + 1072#64) cBuf sd.localIdentityPublic.length t320 ht320).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
    ipm goal apply by hfinish (BitVec.ofNat 64 cCap) tail336
      ((if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
          ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗ m.Block cBuf cCap) ∗
       (ptsTo (c.sretPtr + 48#64) .full t320 -∗ SessionTail320Own m.Block (c.sretPtr + 48#64) .full sd))
      htail336 ⟨cCap, hc63, rfl⟩ fun mid336 _ hmid_eq => by
        rcases hmid_eq with hno | rfl; · cases hno
        ipm enter as [s24, [s32, [hcR, htb]]]
        ipm have [s32a, [s40a, s48a]] consuming s32 by Entails.of_eq (by
          have h := p055_tail336_eq (c.sretPtr + 32#64) cBuf sd.localIdentityPublic.length t320 ht320
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
        ipm have hstail from hyp htb with [hyp s48a]
        dsimp only [OptSessionStructureOwn]
        rw [show c.sretPtr + 32#64 = (c.sretPtr + 0x18#64) + 8#64 by bv_omega,
            show c.sretPtr + 40#64 = (c.sretPtr + 0x18#64) + 16#64 by bv_omega,
            show c.sretPtr + 48#64 = (c.sretPtr + 0x18#64) + 0x18#64 by bv_omega]
        ipm goal apply by p055_pack_ss_from_li m.Block (c.sretPtr + 0x18#64) cBuf cCap sd hsret24_344 hcLe hc63 hcNe hcBnd
        ipm frame
    dsimp only [b86Fixed, hpR_prop]; simp only [↓reduceIte]; ipm frame

private theorem p055_b83_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errRawBase raw368 (ptsToUninit (c.ab 0 + 1408#64) 368) ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 83 [.int .w64 c.sretPtr, .int .w64 errBox] := by
  p055_unfold
  ipm enter as [pers hctx, [[ha0, [ha16, [ha1024, [ha1040, [ha1408, [ha1776, [ha1784, [hsret, hslice]]]]]]]], [herr, hheap]]]
  ipm have herr consuming herr by prostDecodeErrLe_to_box4 m.Block 4 errBox
  ipm have [hs0, [hs16, [hs24, [hs32, hs56]]]] consuming hsret by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit c.sretPtr 368 = (ptsToUninit c.sretPtr 16 ∗ ptsToUninit (c.sretPtr + 16#64) 8 ∗
      ptsToUninit (c.sretPtr + 24#64) 8 ∗ ptsToUninit (c.sretPtr + 32#64) 24 ∗ ptsToUninit (c.sretPtr + 56#64) 312))
  v5_ipm_do prog_steps_block
  p055_mat_c hs32 (c.sretPtr + 32#64) 24 as u24 hu24
  p055_mat_c hs56 (c.sretPtr + 56#64) 312 as t312 ht312
  v5_call0 14 3 1 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errBox 4 paCur saCur m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok m errBox 4 paCur saCur c.hpl c.halloc c.hrt c.hm)
    stack (by dsimp only [dropGlueDecodeErrorBoxSpec]; exact stk_dropErr m)
  simp only [dropGlueDecodeErrorBoxSpec, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [herr, hheap]
  · ipm goal split; · exact trivial
    ipm frame
  ipm intro hheap
  ipm have h260 borrowing hctx by Entails.trans c.hro (cst16_off260_extract c.hpl)
  rw [cst260_bytes_eq]
  v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
  dsimp only [p055RetPost]
  ipm update ua0 consuming ha0 by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
  ipm update ua1040 consuming ha1040 by forget_ptsTo hraw368
  ipm update ua1776 consuming ha1776 by forget_u64 _ _
  ipm update intro
  ipm have hab0 consuming [ua0, ha16, ha1024, ua1040, ha1408, ua1776, ha1784] by Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      ptsToUninit (c.ab 0 + 1040#64) 368 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsToUninit (c.ab 0 + 1776#64) 8 ∗ ptsToUninit (c.ab 0 + 1784#64) 24) = ptsToUninit (c.ab 0) 1808)
  dsimp only [p055TailPost, matchGprList]; rw [hres]
  ipm goal split left [hab0]; · ipm goal exact hab0
  ipm goal exists paCur, saCur; ipm goal split; · exact ⟨hpa_out, hsa_out⟩
  ipm goal split right [hslice, hheap]
  · ipm goal apply by pack_deser_err_result m.Block c.sretPtr (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)
      u24 t312 c.hsret368 hu24 ht312
    rw [← cst16_off260_le128, ← ptsToU64_pair_eq (c.sretPtr + 16#64) _ 40#64]
    dsimp only [ptsToU64]
    rw [show (c.sretPtr + 16#64) + 8#64 = c.sretPtr + 24#64 by bv_omega]
    ipm frame
  · ipm frame

private theorem p055_b79_loop_ok (errBox pBuf : BitVec 64) (paCur saCur : Nat) :
    ∀ (vs : List (List (BitVec 8))) (curPtr : BitVec 64) (F_done : SepProp),
      vs ≠ [] → 24 * vs.length < 2 ^ 63 → curPtr.toNat + 24 * vs.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsToUninit curPtr (24 * vs.length) ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 81 [.int .w64 c.sretPtr, .int .w64 errBox, .int .w64 pBuf]) →
      (□ ctx ∗ (RustVecU8SliceOwn m.Block curPtr .full vs ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 79 [.int .w64 c.sretPtr, .int .w64 errBox, .int .w64 pBuf,
          .int .w64 (BitVec.ofNat 64 vs.length), .int .w64 (curPtr + 8#64)] := by
  intro vs; induction vs with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons v rest ih =>
    intro curPtr F_done _ hlen24 hcur_bnd hdone81
    dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hsl, [hheap, hF]]]
    simp only [RustVecU8SliceOwn, RustVecU8Own, ptsToU64, ↓reduceIte]
    ipm have [hhead, hslRest] from hyp hsl
    ipm have exists vCap, exists vBuf, [pure hvPure, [hvCap, [hvBuf, [hvLen, hvRest]]]] from hyp hhead
    obtain ⟨_hv24, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
    have hb78 : (□ ctx ∗ (ptsToUninit curPtr 24 ∗ RustVecU8SliceOwn m.Block (curPtr + 24#64) .full rest ∗
        m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 78 [.int .w64 c.sretPtr, .int .w64 errBox, .int .w64 pBuf,
          .int .w64 (BitVec.ofNat 64 (v :: rest).length), .int .w64 (curPtr + 8#64)] := by
      dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hu24, [hslR, [hheap, hF]]]]
      v5_ipm_do prog_steps_block
      p055_branch hrem1
      · have hrest_nil : rest = [] := by
          have : (v :: rest).length = 1 := by
            have := congrArg BitVec.toNat (by bv_solve : BitVec.ofNat 64 (v :: rest).length = 1#64)
            rw [ofNat64_toNat (by omega)] at this; exact this
          cases rest with | nil => rfl | cons _ _ => simp at this
        subst hrest_nil; dsimp only [RustVecU8SliceOwn]; ipm ctx clear [hslR]
        ipm goal apply by hdone81; ipm frame
      · have hlen_cons : (v :: rest).length = rest.length + 1 := rfl
        have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil; exact hrem1 (by simp)
        have hsub1 : BitVec.ofNat 64 (v :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
          rw [hlen_cons, BitVec.ofNat_add]; bv_omega
        rw [hsub1, show curPtr + 32#64 = (curPtr + 24#64) + 8#64 by bv_omega]
        ipm goal apply by ih (curPtr + 24#64) (ptsToUninit curPtr 24 ∗ F_done) hrest_ne
          (by rw [hlen_cons] at hlen24; omega)
          (bv64_add_off_le (tot := 24 * (v :: rest).length) hcur_bnd (off := 24) (by rw [hlen_cons]; omega)) ?_
        · ipm frame
        · ipm enter as [pers hctx, [huRest, [hheap, [hu24, hF]]]]
          ipm have huAll consuming [hu24, huRest] by u_join curPtr 24 (24 * rest.length)
          rw [show 24 + 24 * rest.length = 24 * (v :: rest).length by rw [hlen_cons]; omega]
          ipm goal apply by hdone81; ipm frame
    v5_ipm_do prog_steps_block
    p055_branch hv0
    on_goal 1 =>
      have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by bv_solve)
      subst hvc0; simp only [↓reduceIte]; ipm ctx clear [hvRest]
    on_goal 2 =>
      have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; exact hv0 (by decide +kernel)
      simp only [hvc_ne, ↓reduceIte]; ipm have [hvBs, [hvU, hvBlk]] from hyp hvRest
      ipm update hvCapU consuming [hvBs, hvU] by forget_vec_buf vBuf v vCap hvLe hvBnd
      v5_ipm_do prog_steps_block
      p055_free_block vBuf vCap paCur saCur hvNe hvCapU hvBlk
      p055_br
    all_goals
      ipm update hu24 consuming [hvCap, hvBuf, hvLen] by forget_vec_hdr curPtr _ _ _
      ipm goal apply by hb78; ipm frame

private theorem p055_b76_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (prev : List (List (BitVec 8))) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errRawBase raw368 (RustVecVecU8Own m.Block (c.ab 0 + 1408#64) .full prev ∗
        ptsToUninit (c.ab 0 + 0x598#64) 344) ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 76 [.int .w64 c.sretPtr, .int .w64 errBox] := by
  p055_unfold
  ipm enter as [pers hctx, [[ha0, [ha16, [ha1024, [ha1040, [[hprev, ha598], [ha1776, [ha1784, [hsret, hslice]]]]]]]], [herr, hheap]]]
  simp only [RustVecVecU8Own, ptsToU64, ↓reduceIte]
  ipm have exists pCap, exists pBuf, [pure hpPure, [hpCap, [hpBuf, [hpLen, hpRest]]]] from hyp hprev
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, _hpAl, hpBnd⟩ := hpPure
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 0x588#64 by bv_omega,
      show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 0x590#64 by bv_omega]
  let Ftail : SepProp :=
    c.errRawBase raw368 (ptsTo (c.ab 0 + 1408#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.ab 0 + 0x588#64) .full (leBytes64 pBuf) ∗
      ptsTo (c.ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
      ptsToUninit (c.ab 0 + 0x598#64) 344) ∗ ProstDecodeErrLeOwn m.Block 4 errBox
  have hb81 : (□ ctx ∗ (Ftail ∗ (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
      m.Heap paCur saCur)) ⊢ c.wp 81 [.int .w64 c.sretPtr, .int .w64 errBox, .int .w64 pBuf] := by
    dsimp only [Ftail]; p055_unfold
    ipm enter as [pers hctx, [[[ha0, [ha16, [ha1024, [ha1040, [[hpCap, [hpBuf, [hpLen, ha598]]], [ha1776, [ha1784, [hsret, hslice]]]]]]]], herr], [hpU, hheap]]]
    v5_ipm_do prog_steps_block
    p055_branch hcap0
    on_goal 1 =>
      have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by bv_solve)
      subst hp0; simp only [↓reduceIte]; ipm ctx clear [hpU]
    on_goal 2 =>
      have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; exact hcap0 (by decide +kernel)
      simp only [hp_ne0, ↓reduceIte]; ipm have [hpU, hpBlk] from hyp hpU
      v5_ipm_do prog_steps_block
      have hmul24 : (BitVec.ofNat 64 pCap + (BitVec.ofNat 64 pCap <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * pCap) :=
        BitVec.eq_of_toNat_eq (by rw [mul24_shl_eq (by omega), ofNat64_toNat (by omega)])
      rw [hmul24]
      p055_free_block pBuf (24 * pCap) paCur saCur hpNe hpU hpBlk
      p055_br
    all_goals
      rw [show c.ab 0 + 0x588#64 = (c.ab 0 + 1408#64) + 8#64 by bv_omega,
          show c.ab 0 + 0x590#64 = (c.ab 0 + 1408#64) + 16#64 by bv_omega]
      ipm update u1408 consuming [hpCap, hpBuf, hpLen] by forget_vec_hdr (c.ab 0 + 1408#64) _ _ _
      ipm have ha1408 consuming [u1408, ha598] by Entails.of_eq (by close_uninit_split :
        (ptsToUninit (c.ab 0 + 1408#64) 24 ∗ ptsToUninit (c.ab 0 + 0x598#64) 344) =
          ptsToUninit (c.ab 0 + 1408#64) 368)
      p055_apply (p055_b83_ok c errBox raw368 paCur saCur hraw368 hres hpa_out hsa_out)
  v5_ipm_do prog_steps_block
  p055_branch hlen0
  · have hp_nil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by bv_solve))
    subst hp_nil
    by_cases hc0 : pCap = 0
    on_goal 1 => subst hc0; simp only [↓reduceIte, List.length_nil]; ipm ctx clear [hpRest]
    on_goal 2 =>
      simp only [hc0, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      ipm have [hslEmpty, [hpU, hpBlk]] from hyp hpRest; dsimp only [RustVecU8SliceOwn]; ipm ctx clear [hslEmpty]
    all_goals (ipm goal apply by hb81; dsimp only [Ftail]; p055_unfold; simp only [↓reduceIte, List.length_nil, emp_sepConj]; (try simp only [hc0, ↓reduceIte]); ipm frame)
  · have hp_pos : 0 < prev.length := by by_contra h0; exact hlen0 (by simp [show prev.length = 0 by omega])
    have hpc_ne0 : pCap ≠ 0 := by omega
    simp only [hpc_ne0, ↓reduceIte]; ipm have [hsliceP, [hpU, hpBlk]] from hyp hpRest
    v5_ipm_do (prog_enter; prog_pure_n 2); p055_br
    ipm goal apply by p055_b79_loop_ok c errBox pBuf paCur saCur prev pBuf
      (Ftail ∗ ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
        m.Block pBuf (24 * pCap)) (List.ne_nil_of_length_pos hp_pos) (by omega) (by omega) ?_
    · dsimp only [Ftail]; p055_unfold; ipm frame
    · ipm enter as [pers hctx, [huPrev, [hheap, [hFt, [hpU, hpBlk]]]]]
      ipm have hpUAll consuming [huPrev, hpU] by Entails.of_eq (by
        rw [← ptsToUninit_add (by omega), show 24 * prev.length + 24 * (pCap - prev.length) = 24 * pCap by omega] :
        (ptsToUninit pBuf (24 * prev.length) ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length))) =
          ptsToUninit pBuf (24 * pCap))
      ipm goal apply by hb81; simp only [hpc_ne0, ↓reduceIte]; ipm frame

private theorem p055_b74_ok
    (errBox : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 74 [.int .w64 c.sretPtr, .int .w64 errBox] := by
  have h1040 := c.ab0_off (off := 1040) (len := 368) (by omega)
  have h1408 := c.ab0_off (off := 1408) (len := 368) (by omega)
  p055_unfold
  ipm enter as [pers hctx, [[ha0, [ha16, [ha1024, [hrec, [ha1776, [ha1784, [hsret, hslice]]]]]]], [ha1408, [herr, hheap]]]]
  ipm have exists raw368, [pure hraw368, [ha1040, hrecBack]] consuming hrec by
    reloc_sessionRecordRaw m.Block .full prev curr (c.ab 0 + 1040#64) (c.ab 0 + 1408#64) h1408
  v5_ipm_do prog_steps_block
  p055_memcpy c.hpl c.hrt raw368 hraw368 h1408 h1040 ha1408 ha1040
  ipm have hrec1408 from hyp hrecBack with [hyp ha1408]
  dsimp only [SessionRecordRawOwn]; ipm have [pure _h1408, [hprev, hcurr]] from hyp hrec1408
  rw [show (c.ab 0 + 1408#64) + 0x18#64 = c.ab 0 + 0x598#64 by bv_omega]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    ipm have exists cTail, [pure hcPure, [hcTag, hcTail]] from hyp hcurr
    obtain ⟨_, hcTailLen⟩ := hcPure
    v5_ipm_do prog_steps_block
    p055_branch hcond; swap; · exfalso; exact hcond (by decide +kernel)
    ipm update u598 consuming hcTag by forget_u64 _ _
    ipm update u5a0 consuming hcTail by forget_ptsTo hcTailLen
    ipm have ha598 consuming [u598, u5a0] by u_join (c.ab 0 + 0x598#64) 8 336
    p055_apply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out)
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    ipm have [pure _hc344, [hcli, hctail]] consuming hcurr by
      Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x598#64) .full sd)
    ipm have exists cCap, exists cBuf, [pure hcPure, [hcCap, [hcBuf, [hcLen, hcRest]]]] consuming hcli by
      unpack_vec_u8 m.Block (c.ab 0 + 0x598#64) sd.localIdentityPublic
    obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    v5_ipm_do prog_steps_block
    p055_branch hcond; · exfalso; exact ofNat64_add_one_ne_zero hc63 (by bv_solve)
    ipm have hss consuming [hcCap, hcBuf, hcLen, hcRest, hctail] by
      p055_pack_ss_from_li m.Block (c.ab 0 + 0x598#64) cBuf cCap sd
        (c.ab0_off (off := 1432) (len := 344) (by omega)) hcLe hc63 hcNe hcBnd
    v5_ipm_do prog_steps_block
    v5_call0 12 3 1 (dropGlueSessionStructureSpec m.Heap m.Block (c.ab 0 + 1432#64) sd paCur saCur m.freeStackNeed)
      (drop_glue_session_structure_atom_ok m (c.ab 0 + 1432#64) sd paCur saCur c.hpl c.halloc c.hrt c.hm)
      stack (by dsimp only [dropGlueSessionStructureSpec]; exact stk_dropSS m)
    dsimp only [dropGlueSessionStructureSpec, p055Regs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ipm goal split left [hss, hheap]
    · ipm goal split; · exact (by bv_omega)
      ipm frame
    ipm intro [ha598, hheap]; p055_br
    p055_apply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out)

private theorem p055_b68_ok
    (errBox msgPtr msgLen fldPtr fldLen : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 errBox) ∗ ptsToUninit (c.ab 0 + 1416#64) 360 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 68 [.int .w64 (c.ab 0 + 1408#64), .int .w64 msgPtr, .int .w64 c.sretPtr,
      .int .w64 msgLen, .int .w64 fldPtr, .int .w64 fldLen] := by
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hbase, [h1408, [h1416, [herr, hheap]]]]]
  dsimp only [ProstDecodeErrLeOwn]; ipm have exists kindBytes, exists cap, exists es, [pure hePure, herr] from hyp herr
  obtain ⟨hno, hcap_le, hlen_le⟩ := hePure
  have hbud := prostPushBudget_of_errLe (cap := cap) (len := es.length) (physAvail := paCur) (slotsAvail := saCur)
    hcap_le (fun h0 => hlen_le.1 (List.eq_nil_of_length_eq_zero h0))
    (fun hne => hlen_le.2 (fun h => hne (by simp [h]))) (by split <;> omega) (by split <;> omega)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fldPtr, fldLen⟩
  v5_ipm_do prog_enter
  v5_call0 11 8 5
    (prostDecodeErrorPushCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur
      (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    (R.hext_m.prost_err_push_ok (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur)
    stack (by dsimp only [prostDecodeErrorPushCallSpec]; exact stk_push m)
  dsimp only [prostDecodeErrorPushCallSpec, entry, ptsToU64, p055Regs, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [h1408, herr, hheap]
  · ipm goal split; · exact ⟨rfl, rfl, rfl, rfl, rfl, hbud.1⟩
    ipm frame
  ipm intro [h1408, [herr, hheap]]
  v5_ipm_do prog_steps_block
  ipm have herr consuming herr by prostDecodeErrLe_after_push m.Block 4 errBox kindBytes cap es entry hno (by omega) hbud.2.1
  ipm update u1408 consuming h1408 by forget_u64 _ _
  ipm have ha1408 consuming [u1408, h1416] by Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 360) =
      ptsToUninit (c.ab 0 + 1408#64) 368)
  ipm goal apply by p055_b74_ok c errBox prev curr (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
    hres (by have := hbud.2.2.1; split at this <;> omega) (by have := hbud.2.2.2; split at this <;> omega)
  ipm frame

private theorem p055_b67_94_ok (is94 : Bool) (errBox : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is94 then 94 else 67) [.int .w64 errBox, .int .w64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hbase, [ha1408, [herr, hheap]]]]
  ipm have [h1408, h1416] consuming ha1408 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 =
      (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 360))
  cases is94 <;> (
    v5_ipm_do prog_steps_block
    ipm goal apply by p055_b68_ok c errBox _ _ _ _ prev curr paCur saCur hres hpa_push hsa_push
    ipm frame)

private theorem p055_b66_72_ok (is66 : Bool) (kindWord : BitVec 64) (uOff : Nat) (pre40 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (huOff : uOff ≤ 40) (hpre : pre40.length = uOff)
    (hno : ∀ suf : List (BitVec 8), suf.length = 40 - uOff → ProstKindNonOwning (leBytes64 kindWord ++ (pre40 ++ suf)))
    (hres : sessDec c.bs = none)
    (hpa_from : (if is66 then physOut + mallocPhysCost 72 + mallocPhysCost 128 else physOut + mallocPhysCost 72) ≤ paCur)
    (hsa_from : (if is66 then slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 else slotsOut + mallocSlotsCost 72) ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsTo (c.ab 0 + 1416#64) .full pre40 ∗
      ptsToUninit (c.ab 0 + 1416#64 + BitVec.ofNat 64 uOff) (40 - uOff) ∗
      ptsToUninit (c.ab 0 + 1456#64) 320 ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is66 then 66 else 72) [.int .w64 kindWord, .int .w64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hbase, [h1408, [hpreM, [huSuf, [h1456, hheap]]]]]]
  have hpa72 : mallocPhysCost 72 ≤ paCur := by split at hpa_from <;> omega
  have hsa72 : mallocSlotsCost 72 ≤ saCur := by split at hsa_from <;> omega
  cases is66 <;> (
    v5_ipm_do prog_steps_block
    p055_mat_c huSuf (c.ab 0 + 1416#64 + BitVec.ofNat 64 uOff) (40 - uOff) as suf hsuf
    have ht40 : (pre40 ++ suf).length = 40 := by simp [hpre, hsuf]; omega
    have hlen48 : (leBytes64 kindWord ++ (pre40 ++ suf)).length = 48 := by simp [ht40]
    have hj40 : (ptsTo (c.ab 0 + 1416#64) .full pre40 ∗
        ptsTo (c.ab 0 + 1416#64 + BitVec.ofNat 64 uOff) .full suf) =
        ptsTo (c.ab 0 + 1416#64) .full (pre40 ++ suf) := by
      rw [ptsTo_append (by omega), hpre]
    ipm have h1416 consuming [hpreM, huSuf] by Entails.of_eq hj40
    have hj := ptsTo_join_u64 (c.ab 0 + 1408#64) kindWord (pre40 ++ suf) (by omega)
    rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega] at hj
    ipm have h48 consuming [H, h1416] by Entails.of_eq hj
    p055_call_err_from (leBytes64 kindWord ++ (pre40 ++ suf)) paCur saCur
      (c.ab0_off (off := 1408) (len := 48) (by omega)) hlen48
    p055_br
    ipm update u48 consuming h48 by forget_ptsTo hlen48
    rw [show c.ab 0 + 1456#64 = (c.ab 0 + 1408#64) + 48#64 by bv_omega]
    ipm have ha1408 consuming [u48, h1456] by u_join (c.ab 0 + 1408#64) 48 320)
  · v5_ipm_do (prog_enter; prog_steps_block 2)
    dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, Val.asInt, ProofLib.V4.argAt,
      ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte]
    rw [BitVec.zero_or]
    ipm have herr consuming herr by prostDecodeErrLe_of_inner0 m.Block 4 errBox _ (hno suf hsuf)
    ipm goal apply by p055_b74_ok c errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      hres (by simp at hpa_from; omega) (by simp at hsa_from; omega)
    ipm frame
  · ipm have herr consuming herr by prostDecodeErrLe_of_inner0 m.Block 3 errBox _ (hno suf hsuf)
    ipm goal apply by p055_b67_94_ok c false errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      hres (by simp at hpa_from; omega) (by simp at hsa_from; omega)
    ipm frame

private theorem p055_b85_88_ok (is85 : Bool) (errBox : BitVec 64) (pad8 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hpad8 : pad8.length = 8) (hres : sessDec c.bs = none)
    (hpa : (if is85 then physOut + mallocPhysCost 128 else physOut) ≤ paCur)
    (hsa : (if is85 then slotsOut + mallocSlotsCost 128 else slotsOut) ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsTo (c.ab 0 + 1408#64) .full (leBytes64 1#64) ∗
      ptsTo (c.ab 0 + 1416#64) .full (leBytes64 errBox) ∗ ptsTo (c.ab 0 + 1424#64) .full pad8 ∗
      ptsToUninit (c.ab 0 + 1432#64) 344 ∗
      ProstDecodeErrLeOwn m.Block (if is85 then 3 else 4) errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is85 then 85 else 88) [.int .w64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [hbase, [h1408, [h1416, [h1424, [h1432, [herr, hheap]]]]]]]
  cases is85 <;> (
    v5_ipm_do prog_steps_block
    ipm update ha1408 consuming [h1408, h1416, h1424, h1432] by p055_forget_u368_24 (c.ab 0) 1#64 errBox hpad8)
  · ipm goal apply by p055_b74_ok c errBox prev curr paCur saCur hres hpa hsa; ipm frame
  · ipm goal apply by p055_b67_94_ok c false errBox prev curr paCur saCur hres hpa hsa; ipm frame

end P055Proofs1

/-! ## 3. Outer Tag-2 (`previous_sessions: Vec<Vec<u8>>`) Merge & Grow (`b21..b25`, `b90`, `b92..b94`) -/

section P055Proofs2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_tag2_b25_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (valBs bs2 : List (BitVec 8)) (newCap : Nat) (newBuf : BitVec 64) (pa2 sa2 : Nat)
    (hlt_n : prev.length < newCap) (hn63 : newCap < 2 ^ 63) (hn24 : 24 * newCap < 2 ^ 63)
    (hnNe : newBuf ≠ 0#64) (hnAl : newBuf.toNat % 8 = 0) (hnBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hk27 : c.loopState (prev ++ [valBs]) curr bs2 pa2 sa2 ⊢ c.wp27) :
    c.tag2State newCap newBuf prev curr valBs bs2 pa2 sa2 ⊢
    c.wp 25 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
      .int .w64 (BitVec.ofNat 64 prev.length), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  let elemEnd := newBuf + BitVec.ofNat 64 (24 * prev.length)
  have helem_mul : newBuf + BitVec.ofNat 64 prev.length * 24#64 = elemEnd := by
    dsimp only [elemEnd]; bv_omega
  have helem24 : elemEnd.toNat + 24 ≤ 2 ^ 64 := bv64_add_off_le hnBnd (by omega)
  p055_unfold
  ipm enter as [pers hctx, [ha0, [ha16, [hpCap, [hpBuf, [hpLen, [hslP, [hpU, [hpBlk, [hcurr, [ha1408, [hcur, [hval, [hsret, [hslice, hheap]]]]]]]]]]]]]]]
  ipm have hval' consuming hval by unpack_vec_u8 m.Block (c.ab 0 + 1784#64) valBs
  ipm have exists vCap, hval' from hyp hval'
  ipm have exists vBuf, [pure hvPure, [hvCap, [hvBuf, [hvLen, hvRest]]]] from hyp hval'
  obtain ⟨_, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
  ipm have [he24, hpU'] consuming hpU by
    Entails.trans (Entails.of_eq (show
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (newCap - prev.length)) =
        ptsToUninit elemEnd (24 + 24 * (newCap - (prev.length + 1))) by
      dsimp only [elemEnd]
      rw [show 24 * (newCap - prev.length) = 24 + 24 * (newCap - (prev.length + 1)) by omega]))
      (u_split elemEnd 24 (24 * (newCap - (prev.length + 1))))
  ipm have hpU2 consuming hpU' by Entails.of_eq (show
    ptsToUninit (elemEnd + 24#64) (24 * (newCap - (prev.length + 1))) =
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev.length + 1))) (24 * (newCap - (prev.length + 1))) by
    rw [show elemEnd + 24#64 = newBuf + BitVec.ofNat 64 (24 * (prev.length + 1)) by dsimp only [elemEnd]; bv_omega])
  ipm have [he0, he16] consuming he24 by u_split elemEnd 16 8
  ipm have hvPair consuming [hvCap, hvBuf] by
    Entails.of_eq (ptsTo_u128_eq_pair64 (c.ab 0 + 1784#64) (BitVec.ofNat 64 vCap) vBuf)
  rw [show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega,
      show c.ab 0 + 0x418#64 = c.ab 0 + 1048#64 by bv_omega,
      show c.ab 0 + 0x420#64 = c.ab 0 + 1056#64 by bv_omega]
  rw [← helem_mul]
  v5_ipm_do prog_steps_block
  rw [helem_mul]
  ipm update uv0 consuming hvPair by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
  ipm update uv16 consuming hvLen by forget_u64 _ _
  rw [show c.ab 0 + 1800#64 = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
  ipm have ha1784 consuming [uv0, uv16] by u_join (c.ab 0 + 1784#64) 16 8
  ipm have [ec, eb] consuming H11 by
    Entails.of_eq (ptsTo_u128_eq_pair64 elemEnd (BitVec.ofNat 64 vCap) vBuf).symm
  have hpv := pack_rustVecU8Src (block := m.Block) (ptr := elemEnd) (bufPtr := vBuf)
    (dq := .full) (cap := vCap) (bs := valBs) ⟨helem24, hvLe, hv63, hvNe, hvBnd⟩
  simp only [↓reduceIte, ptsToU64] at hpv
  ipm have heVec consuming [ec, eb, H1, hvRest] by hpv
  ipm have heSlice consuming heVec by
    (show RustVecU8Own m.Block elemEnd .full valBs ⊢ RustVecU8SliceOwn m.Block elemEnd .full [valBs] by
      dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]; exact Entails.rfl)
  ipm have hslAll consuming [hslP, heSlice] by
    Entails.of_eq (rustVecU8SliceOwn_append m.Block .full prev [valBs] newBuf (by omega)).symm
  have hnc_ne : newCap ≠ 0 := by omega
  have hpr := p055_pack_rec_ok m.Block (c.ab 0 + 1040#64) newBuf newCap (prev ++ [valBs]) curr
    h1040_368 (by simp; omega) hn63 hn24 hnNe hnAl hnBnd
  simp only [hnc_ne, ↓reduceIte, List.length_append, List.length_singleton, sepConj_assoc,
    show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 1048#64 by bv_omega,
    show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 1056#64 by bv_omega] at hpr
  rw [show BitVec.ofNat 64 prev.length + 1#64 = BitVec.ofNat 64 (prev.length + 1) by simp [BitVec.ofNat_add]]
  ipm have hrecOut consuming [hpCap, hpBuf, H, hslAll, hpU2, hpBlk, hcurr] by hpr
  p055_apply hk27

private theorem p055_tag2_realloc_b24
    (bs2 valBs : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (pa1 sa1 : Nat)
    (heq_len : prev.length = pCap) (hc_pos : 0 < pCap) (hprev_cap : prev.length ≤ FILE_CAP)
    (hpNe : pBuf ≠ 0#64) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hpa1 : R.grow24P pCap ≤ pa1) (hsa1 : R.grow24S pCap ≤ sa1)
    (hk_loop : c.loopState (prev ++ [valBs]) curr bs2 (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) ⊢ c.wp27) :
    c.tag2State pCap pBuf prev curr valBs bs2 pa1 sa1 ⊢
    c.wp 24 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
      .int .w64 (BitVec.ofNat 64 prev.length), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨h1040_nz, h1040_al, h1040_16, _, _⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  have hpc_fc : pCap ≤ FILE_CAP := heq_len ▸ hprev_cap
  obtain ⟨hgt_n, hn63, hn24, _⟩ := grow24_file_cap_bounds hpc_fc
  p055_unfold
  ipm enter as [pers hctx, [ha0, [ha16, [hpCap, [hpBuf, [hpLen, [hslP, [hpU, [hpBlk, [hcurr, [ha1408, [hcur, [hval, [hsret, [hslice, hheap]]]]]]]]]]]]]]]
  ipm have hraw consuming hslP by vecU8Slice_to_raw m.Block .full prev pBuf (by rw [heq_len]; exact hpBnd)
  ipm have exists rawPrev, [pure hraw_len, [hrawPrev, hrawBack]] from hyp hraw
  v5_ipm_do prog_steps_block
  v5_call0 3 3 1
    (uGrow24ReallocSpec R.Heap m.Block m.reallocStackNeed (R.grow24P pCap) (R.grow24S pCap)
      (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    (R.grow_24_realloc_ok (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    stack (by dsimp only [uGrow24ReallocSpec]; exact stk_growR m)
  dsimp only [uGrow24ReallocSpec, ptsToU64, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [hpCap, hpBuf, hrawPrev, hpU, hpBlk, hheap]
  · ipm goal split; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, hc_pos, hpc_fc, hpNe, by omega, hpa1, hsa1⟩
    rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
        show 24 * pCap - rawPrev.length = 24 * (pCap - prev.length) by omega,
        show rawPrev.length = 24 * prev.length from hraw_len]
    ipm frame
  ipm intro exists newBuf, [pure hnbPure, [hpCap, [hpBuf, [hrawNew, [hpU, [hpBlk, hheap]]]]]]
  obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure
  p055_br
  rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega]
  ipm have hslNew consuming [hrawNew, hrawBack] by
    vecU8Slice_of_raw m.Block .full prev newBuf rawPrev (by rw [heq_len]; omega)
  rw [hraw_len, show 24 * rawVecGrowOne24Cap pCap - 24 * prev.length = 24 * (rawVecGrowOne24Cap pCap - prev.length) by omega]
  p055_apply (p055_tag2_b25_ok c prev curr valBs bs2 (rawVecGrowOne24Cap pCap) newBuf
    (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) (by omega) hn63 hn24 hnewNe (by omega) hnewBnd hk_loop)

private theorem p055_tag2_b21_ok (wt : WireType)
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hprev_cap : prev.length ≤ FILE_CAP)
    (hbs1_le : bs1.length ≤ c.bs.length) (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hpa_in : R.recordFieldP (prev, curr) 2 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 2 wt bs1 ≤ saCur)
    (herr : mergeRecordField (prev, curr) 2 wt bs1 = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) 2 wt bs1 ∧
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) 2 wt bs1)
    (hk_b27 : ∀ (valBs bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 2 wt bs1 = some ((prev ++ [valBs], curr), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      paCur - R.recordFieldP (prev, curr) 2 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 2 wt bs1 ≤ saNext →
      c.loopState (prev ++ [valBs]) curr bs2 paNext saNext ⊢ c.wp27) :
    c.loopState prev curr bs1 paCur saCur ⊢
    c.wp 21 [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 c.sretPtr,
      .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨h1040_nz, h1040_al, h1040_16, _, _⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  v5_ipm_do prog_steps_block
  p055_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat] at hne_ld
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr (by simp [mergeRecordField, mergeBytes, hwt_ne])
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in hpa_n hsa_n
    obtain ⟨hb72p, hb72s⟩ := R.bytes_ge_err72 wt bs1
    ipm have hex consuming hheap by R.exit_err_from_heap (paCur := paCur) (saCur := saCur)
      (by clear *- hsumP hb72p hpa_in hpa_n; omega) (by clear *- hsumS hb72s hsa_in hsa_n; omega)
    ipm have exists paE, hex from hyp hex
    ipm have exists saE, [pure hpaE, hheap] from hyp hex; obtain ⟨hpaE, hsaE⟩ := hpaE
    ipm update [ha1776, ha1024] consuming hcur by forget_cursor _ _ _ _
    ipm have [h1408, [h1416, [h1417, [h1418, h1456]]]] consuming ha1408 by Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0 + 1408#64) 368 =
        (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 1 ∗
         ptsToUninit (c.ab 0 + 1417#64) 1 ∗ ptsToUninit (c.ab 0 + 1418#64) 38 ∗ ptsToUninit (c.ab 0 + 1456#64) 320))
    v5_ipm_do prog_steps_block
    p055_mat_c h1418 (c.ab 0 + 1418#64) 38 as t38 ht38
    rw [show c.ab 0 + 1416#64 = (c.ab 0 + 1408#64) + 8#64 by bv_omega,
        show c.ab 0 + 1417#64 = (c.ab 0 + 1408#64) + 9#64 by bv_omega,
        show c.ab 0 + 1418#64 = (c.ab 0 + 1408#64) + 10#64 by bv_omega]
    ipm have hkb consuming [H, H11, H1, h1418] by
      pack_kind_wt (c.ab 0 + 1408#64) (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)) 2#8 ht38
    ipm have exists kb, [pure hkbP, h48] from hyp hkb
    p055_call_err_from kb paE saE (c.ab0_off (off := 1408) (len := 48) (by omega)) hkbP.1
    p055_br
    ipm have herr consuming herr by prostDecodeErrLe_of_inner0 m.Block 3 errBox kb hkbP.2
    ipm update u48 consuming h48 by forget_ptsTo hkbP.1
    rw [show c.ab 0 + 1456#64 = (c.ab 0 + 1408#64) + 48#64 by bv_omega]
    ipm have ha1408 consuming [u48, h1456] by u_join (c.ab 0 + 1408#64) 48 320
    p055_apply (p055_b67_94_ok c true errBox prev curr (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72)
      hres_n (by omega) (by omega))
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in
    ipm have [h1784, [h1792, h1800]] consuming ha1784 by Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0 + 1784#64) 24 =
        (ptsToUninit (c.ab 0 + 1784#64) 8 ∗ ptsToUninit (c.ab 0 + 1792#64) 8 ∗ ptsToUninit (c.ab 0 + 1800#64) 8))
    v5_ipm_do prog_steps_block
    have hv0_pack := pack_empty_vec_u8 m.Block (c.ab 0 + 1784#64) (c.ab0_off (off := 1784) (len := 24) (by omega))
    simp only [ptsToU64, show (c.ab 0 + 1784#64) + 8#64 = c.ab 0 + 1792#64 by bv_omega,
      show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega] at hv0_pack
    ipm have hvec0 consuming [H11, H1, H] by hv0_pack
    v5_call1 2 2 3
      (uSubBytesMergeSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        R.errPushP R.errPushS R.bytesP R.bytesS .lengthDelimited
        (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      (R.sub_bytes_merge_ok .lengthDelimited (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
        c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      stack (by dsimp only [uSubBytesMergeSpec]; exact stk_bytes m)
    dsimp only [uSubBytesMergeSpec, p055Regs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ipm goal split left [hvec0, hcur, hslice, hheap]
    · ipm goal split; · exact ⟨rfl, rfl, rfl, hbs1_le, hbs1_drop, c.hbs_cap, c.hbnd, by omega, by omega⟩
      ipm frame
    ipm intro pure r_bm, hbmPost
    v5_ipm_do prog_steps_block
    cases hm_b : mergeBytes .lengthDelimited bs1 with
    | none =>
      dsimp only
      obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr (by simp [mergeRecordField, hm_b])
      simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_n hsa_n
      ipm have [hvecE, [hbp, [hslU, [hslice, [herr, hheap]]]]] from hyp hbmPost
      ipm have herr consuming herr by prostDecodeErrLe_of_err0 m.Block 3 r_bm
      ipm have [pure herr_nz, herr] consuming herr by prostDecodeErrLe_peek_nz m.Block 3 r_bm
      p055_branch hnz
      swap; · exfalso; simp at hnz; exact herr_nz hnz
      ipm have hex consuming hheap by R.exit_err_from_tier (t := 0)
        (errPIn := paCur - R.bytesP .lengthDelimited bs1 + R.errPushP)
        (errSIn := saCur - R.bytesS .lengthDelimited bs1 + R.errPushS)
        (by decide +kernel) (by clear *- hpa_in hpa_n; omega) (by clear *- hsa_in hsa_n; omega)
      ipm have exists paE, hex from hyp hex
      ipm have exists saE, [pure hpaE, hheap] from hyp hex; obtain ⟨hpaE, hsaE⟩ := hpaE
      ipm have hvecE' consuming hvecE by unpack_vec_u8 m.Block (c.ab 0 + 1784#64) []
      ipm have exists vCap, hvecE' from hyp hvecE'
      ipm have exists vBuf, [pure hvPure, [hvCap, [hvBuf, [hvLen, hvRest]]]] from hyp hvecE'
      obtain ⟨_, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
      rw [show (c.ab 0 + 1784#64) + 8#64 = c.ab 0 + 1792#64 by bv_omega,
          show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega]
      v5_ipm_do prog_steps_block
      p055_branch hv0
      on_goal 1 =>
        have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hv0)
        subst hvc0; simp only [↓reduceIte]; ipm ctx clear [hvRest]
      on_goal 2 =>
        have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; simp at hv0
        simp only [hvc_ne, ↓reduceIte]; ipm have [hvBs, [hvU, hvBlk]] from hyp hvRest
        ipm update hvCapU consuming [hvBs, hvU] by forget_vec_buf vBuf [] vCap hvLe hvBnd
        v5_ipm_do prog_steps_block
        p055_free_block vBuf vCap paE saE hvNe hvCapU hvBlk
        v5_ipm_do prog_steps_block
      all_goals
        rw [show c.ab 0 + 1792#64 = (c.ab 0 + 1784#64) + 8#64 by bv_omega,
            show c.ab 0 + 1800#64 = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
        ipm update ha1784 consuming [hvCap, hvBuf, hvLen] by forget_vec_hdr (c.ab 0 + 1784#64) _ _ _
        p055_apply (p055_b67_94_ok c true r_bm prev curr paE saE hres_n hpaE hsaE)
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only
      have hmrf_s : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2) := by
        simp [mergeRecordField, hm_b]
      ipm have [pure hbmPure, [hval, [hcur, [hslice, hheap]]]] from hyp hbmPost
      obtain ⟨hr0, hbs2_le, hbs2_drop⟩ := hbmPure; subst r_bm
      let pa1 := paCur - R.bytesP .lengthDelimited bs1; let sa1 := saCur - R.bytesS .lengthDelimited bs1
      p055_branch hne0; · exfalso; simp at hne0
      simp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64, ↓reduceIte]
      ipm have [pure _h368, [hprevV, hcurr]] from hyp hrec
      ipm have exists pCap, hprevV from hyp hprevV
      ipm have exists pBuf, [pure hpPure, [hpCap, [hpBuf, [hpLen, hpRest]]]] from hyp hprevV
      obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
      rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 1048#64 by bv_omega,
          show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 1056#64 by bv_omega]
      v5_ipm_do prog_steps_block
      p055_branch hcap_ne
      · have hne_len : prev.length ≠ pCap := fun h => by
          subst h; simp at hcap_ne
        have hpc_ne : pCap ≠ 0 := by omega
        simp only [hpc_ne, ↓reduceIte]; ipm have [hslP, [hpU, hpBlk]] from hyp hpRest
        rw [show c.ab 0 + 1048#64 = c.ab 0 + 0x418#64 by bv_omega,
            show c.ab 0 + 1056#64 = c.ab 0 + 0x420#64 by bv_omega]
        p055_apply (p055_tag2_b25_ok c prev curr valBs bs2 pCap pBuf pa1 sa1 (by omega) hp63 hp24c hpNe hpAl hpBnd
          (hk_b27 valBs bs2 pa1 sa1 hmrf_s hbs2_le hbs2_drop
            (by simp only [pa1, RecordDeserEnv.recordFieldP]; omega)
            (by simp only [sa1, RecordDeserEnv.recordFieldS]; omega)))
      · have heq_len : prev.length = pCap := by
          have hbv : BitVec.ofNat 64 prev.length = BitVec.ofNat 64 pCap := by simpa using hcap_ne
          have := congrArg BitVec.toNat hbv
          rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this; exact this
        by_cases hc0 : pCap = 0
        · subst hc0; simp only [↓reduceIte]; ipm ctx clear [hpRest]
          have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero heq_len; subst hprev_nil
          simp only [List.length_nil] at hpa_in hsa_in
          v5_ipm_do prog_steps_block
          v5_call0 3 3 1
            (uGrow24FreshSpec R.Heap m.Block m.mallocStackNeed (R.grow24P 0) (R.grow24S 0) (c.ab 0 + 1040#64) pBuf pa1 sa1)
            (R.grow_24_fresh_ok (c.ab 0 + 1040#64) pBuf pa1 sa1)
            stack (by dsimp only [uGrow24FreshSpec]; exact stk_growF m)
          dsimp only [uGrow24FreshSpec, ptsToU64, p055Regs, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          ipm goal split left [hpCap, hpBuf, hheap]
          · ipm goal split; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩
            rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 1048#64 by bv_omega]; ipm frame
          ipm intro exists newBuf, [pure hnbPure, [hpCap, [hpBuf, [hpU, [hpBlk, hheap]]]]]
          obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure
          p055_br
          rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
              show c.ab 0 + 1056#64 = c.ab 0 + 0x420#64 by bv_omega]
          ipm goal apply by p055_tag2_b25_ok c [] curr valBs bs2 4 newBuf (pa1 - R.grow24P 0) (sa1 - R.grow24S 0)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) hnewNe (by omega) hnewBnd
            (hk_b27 valBs bs2 (pa1 - R.grow24P 0) (sa1 - R.grow24S 0) hmrf_s hbs2_le hbs2_drop
              (by simp only [pa1, RecordDeserEnv.recordFieldP, List.length_nil]; omega)
              (by simp only [sa1, RecordDeserEnv.recordFieldS, List.length_nil]; omega))
          p055_unfold; dsimp only [RustVecU8SliceOwn]
          simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          ipm frame
        · simp only [hc0, ↓reduceIte]; ipm have [hslP, [hpU, hpBlk]] from hyp hpRest
          rw [show c.ab 0 + 1048#64 = c.ab 0 + 0x418#64 by bv_omega,
              show c.ab 0 + 1056#64 = c.ab 0 + 0x420#64 by bv_omega]
          p055_apply (p055_tag2_realloc_b24 c bs2 valBs prev curr pCap pBuf pa1 sa1
            heq_len (by omega) hprev_cap hpNe hpBnd
            (by rw [← heq_len]; dsimp [pa1]; omega) (by rw [← heq_len]; dsimp [sa1]; omega)
            (hk_b27 valBs bs2 (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) hmrf_s hbs2_le hbs2_drop
              (by simp only [pa1, RecordDeserEnv.recordFieldP]; rw [heq_len]; omega)
              (by simp only [sa1, RecordDeserEnv.recordFieldS]; rw [heq_len]; omega)))

end P055Proofs2

-- BitVec & V5 shared macros for varint / key decoding across Sections 4, 5, 6

private theorem bv64_msb_false_of_and {x : BitVec 64}
    (h : ¬((x &&& 9223372036854775808#64 != 0#64) = true)) : x.getLsbD 63 = false := by
  have hmask : ∀ i : Nat, i < 64 → (9223372036854775808#64 : BitVec 64).getLsbD i = decide (i = 63) := by
    intro i hi
    have heq : (9223372036854775808#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63) := rfl
    rw [heq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp only [hi, decide_true, Bool.true_and, eq_comm]
  have h0 : x &&& 9223372036854775808#64 = 0#64 := by
    cases hne : (x &&& 9223372036854775808#64 != 0#64)
    · exact bne_eq_false_iff_eq.mp hne
    · exact False.elim (h hne)
  have hAt := congrArg (fun v : BitVec 64 => v.getLsbD 63) h0
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask 63 (by omega)] at hAt
  simpa using hAt

private theorem bv64_zext32_trunc32 (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt; omega

private theorem p055_wpOps_undef {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64} {ty : ProofLib.V4.Ty}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ v : Val, v.ty = ty →
      P ⊢ wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) (.undef ty :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased
    (A := progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o)) h

set_option hygiene false in
local macro "p055_pack_cur" h0:ident h1:ident hbndV:ident : tactic => `(tactic| (
  ipm have hcur consuming [hbp, $h0, $h1] by
    p055_pack_cursor (c.ab0_off (off := 1776) (len := 8) (by omega))
      (c.ab0_off (off := 1024) (len := 16) (by omega)) $hbndV))

set_option hygiene false in
local macro "p055_tier0_err" tier:num boxV:ident : tactic => `(tactic| (
  ipm have hex consuming hheap by R.exit_err_from_tier (t := 0)
    (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
    (by decide +kernel) (by omega) (by omega)
  ipm have exists paE, hex from hyp hex
  ipm have exists saE, [pure hpaE, hheap] from hyp hex
  obtain ⟨hpaE, hsaE⟩ := hpaE
  ipm have herr consuming herr by prostDecodeErrLe_of_err0 m.Block $tier $boxV))

-- Shared proof for prost's `decode_varint_slice` into `ab0+1408` (`b41`, `b31`, `b6`).
set_option hygiene false in
local macro "p055_lo_step" v32:term:max hv:term:max : tactic => `(tactic| (
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega,
      show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 1424#64 by bv_omega]
  dsimp only [ptsToU64]
  ipm have [h1408lo, h1408hi] consuming h1408 by Entails.of_eq (ptsToU64_lo_split (c.ab 0 + 1408#64) $v32 $hv)
  v5_ipm_do prog_steps_block
  ipm have h1408 consuming [h1408lo, h1408hi] by Entails.of_eq (ptsToU64_lo_split (c.ab 0 + 1408#64) $v32 $hv).symm))

set_option hygiene false in
local macro "p055_varint_slice" curV:ident hne:ident hle:ident hdrop:ident
    is85:ident tier:num currV:term:max hcont_some:tactic : tactic => `(tactic| (
  ipm have [h1408_24, h1432] consuming ha1408 by u_split (c.ab 0 + 1408#64) 24 344
  rw [show (c.ab 0 + 1408#64) + BitVec.ofNat 64 24 = c.ab 0 + 1432#64 by bv_omega]
  v5_ipm_do prog_steps_block
  v5_call0 1 1 3
    (uSubDecodeVarintSliceSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
      (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    (R.sub_decode_varint_slice_ok (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    stack (by dsimp only [uSubDecodeVarintSliceSpec]; exact stk_slice m)
  dsimp only [uSubDecodeVarintSliceSpec, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [h1408_24, hslice, hheap]
  · ipm goal split; · exact ⟨rfl, rfl, rfl, ⟨$hne, hcond⟩, $hle, $hdrop, c.hbs_cap,
      c.ab0_off (off := 1408) (len := 24) (by omega), c.hbnd, herrP_le, herrS_le⟩
    ipm frame
  ipm intro hdvPost
  cases hdv : decodeVarint $curV with
  | none =>
    dsimp only
    ipm have exists errBox, hdvPost from hyp hdvPost
    ipm have exists pad8, [pure hePure, [h1408, [h1416, [h1424, [herr, [hslice, hheap]]]]]] from hyp hdvPost
    obtain ⟨hpad8, _⟩ := hePure
    p055_lo_step 1#32 (Or.inr rfl)
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
    p055_branch hb0; swap; · exfalso; revert hb0; decide +kernel
    p055_tier0_err $tier errBox
    ipm update ha1024 consuming [hs0, hs1] by p055_forget_slice16 (c.ab 0) _ _
    p055_apply (p055_b85_88_ok c $is85 errBox pad8 prev $currV paE saE hpad8 hres_n
      (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega)
      (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega))
  | some p =>
    rcases p with ⟨vOut, curNext⟩; dsimp only
    ipm have [h1408, [h1416, [h1424, [hslice, hheap]]]] from hyp hdvPost
    obtain ⟨_, hcurN_lt, hcurN_drop1⟩ := decodeVarint_len_drop hdv
    have hcurN_le : curNext.length ≤ c.bs.length := by omega
    have hcurN_drop : curNext = c.bs.drop (c.bs.length - curNext.length) :=
      (drop_chain $hle $hdrop (by omega) hcurN_drop1).2
    p055_lo_step 0#32 (Or.inl rfl)
    p055_branch hb0; · exfalso; revert hb0; decide +kernel
    v5_ipm_do (prog_enter; refine p055_wpOps_undef (fun _ _ => ?_); prog_steps_block)
    p055_branch hcc
    · exfalso
      have hlt : (BitVec.ofNat 64 ($curV).length).toNat <
          (BitVec.ofNat 64 (($curV).length - curNext.length)).toNat := BitVec.ult_iff_lt.mp hcc
      rw [ofNat64_toNat (by have := c.hbs64; omega), ofNat64_toNat (by have := c.hbs64; omega)] at hlt
      omega
    · v5_ipm_do (prog_steps_block; prog_steps_block)
      rw [show (c.slicePtr + BitVec.ofNat 64 (c.bs.length - ($curV).length)) +
            BitVec.ofNat 64 (($curV).length - curNext.length) =
            c.slicePtr + BitVec.ofNat 64 (c.bs.length - curNext.length) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega,
          cursor_sub_len_eq $curV curNext (by omega) (by have := c.hbs64; omega)]
      ipm update ha1408 consuming [h1408, h1416, h1424, h1432] by
        p055_forget_u368_24 (c.ab 0) _ _ (AtomSep.Pure.leBytes64_length _)
      have hcurN_bnd := cur_tail_bound c.hbnd (cur := curNext) (by omega)
      $hcont_some))

-- Shared proof for prost's 3-path varint decoder (`b36`, `b17`, `b2`).
set_option hygiene false in
local macro "p055_varint_3path" hjoin:ident hne:ident hle:ident hdrop:ident hbndC:ident
    herr_slow:tactic hcont_slow:tactic hcont_fast:tactic : tactic => `(tactic| (
  have hhead := ptsTo_focus_cur_head c.slicePtr c.dqSlice c.bs rest b0 c.hbnd $hle $hdrop
  ipm have [hpreB, [hb0, hpostB]] consuming hslice by Entails.of_eq hhead
  v5_ipm_do prog_steps_block
  ipm have hslice consuming [hpreB, hb0, hpostB] by Entails.of_eq hhead.symm
  p055_branch hmsb
  · v5_ipm_do prog_steps_block
    p055_branch hhi10
    · have hge11 : 11 ≤ (b0 :: rest).length := by
        have h' : (10#64 : BitVec 64).toNat < (BitVec.ofNat 64 (b0 :: rest).length).toNat :=
          BitVec.ult_iff_lt.mp hhi10
        rw [show (10#64 : BitVec 64).toNat = 10 from rfl,
            ofNat64_toNat (by have := c.hbs64; omega)] at h'; omega
      p055_apply ($hjoin (Or.inl hge11))
    · have hlast := ptsTo_focus_cur_last c.slicePtr c.dqSlice c.bs (b0 :: rest) $hne $hle $hdrop c.hbs64
      ipm have [hpreL, hlastB] consuming hslice by Entails.of_eq hlast
      v5_ipm_do prog_steps_block
      ipm have hslice consuming [hpreL, hlastB] by Entails.of_eq hlast.symm
      p055_branch hlast31
      · p055_pack_cur hs0 hs1 $hbndC
        v5_ipm_do prog_steps_block
        v5_call2 6 6 1
          (uSubDecodeVarintSlowSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
            (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          (R.sub_decode_varint_slow_ok (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          stack (by dsimp only [uSubDecodeVarintSlowSpec]; exact stk_slow m)
        dsimp only [uSubDecodeVarintSlowSpec, p055Regs, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        ipm goal split left [hcur, hslice, hheap]
        · ipm goal split; · exact ⟨rfl, $hle, $hdrop, c.hbs_cap, c.hbnd, herrP_le, herrS_le⟩
          ipm frame
        ipm intro pure v0; ipm intro pure v1; ipm intro hslowPost
        cases hdv : decodeVarint (b0 :: rest) with
        | none =>
          dsimp only
          ipm have [pure hsP, [hbp, [hsl, [hslice, [herr, hheap]]]]] from hyp hslowPost
          obtain ⟨hv0, hv1_nz⟩ := hsP; subst hv0
          (v5_ipm_do prog_steps_block); $herr_slow:tactic
        | some p =>
          rcases p with ⟨vOut, curNext⟩; dsimp only
          ipm have [pure hsP, [hcurN, [hslice, hheap]]] from hyp hslowPost
          obtain ⟨hv0, hv1, hcurN_le, hcurN_drop⟩ := hsP; subst hv0; rw [hv1]
          obtain ⟨_, hcurN_lt, _⟩ := decodeVarint_len_drop hdv
          (v5_ipm_do prog_steps_block); $hcont_slow:tactic
      · have hb7 : ((b0 :: rest).getLast $hne).getLsbD 7 = false := by
          rw [← sext8_zext32_bit31_eq]; exact Bool.eq_false_iff.mpr hlast31
        p055_apply ($hjoin (Or.inr hb7))
  · have hdv := decodeVarint_fast1 (rest := rest) (bv64_msb_false_of_and hmsb)
    have hr_le : rest.length ≤ c.bs.length := by have hle' := $hle; simp only [List.length_cons] at hle'; omega
    have hr_drop : rest = c.bs.drop (c.bs.length - rest.length) := (drop_chain $hle $hdrop (by simp) (by simp)).2
    have hr_bnd := cur_tail_bound c.hbnd (cur := rest) (by omega)
    v5_ipm_do (prog_steps_block; prog_steps_block)
    rw [show (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length)) + 1#64 =
          c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length) by
          rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          congr 2; have hle' := $hle; simp only [List.length_cons] at hle' ⊢; omega,
        show BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length by
          simp only [List.length_cons, BitVec.ofNat_add]; bv_omega]; $hcont_fast:tactic))

-- Shared error-exit helpers for `b66`/`b72` word errors and `decodeKey` validation.
set_option hygiene false in
local macro "p055_err_word_u64" is66:ident wVal:term:max kindNum:num currVal:term:max : tactic => `(tactic| (
  ipm have hex consuming hheap by R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega)
  ipm have exists paE, hex from hyp hex
  ipm have exists saE, [pure hpaE, hheap] from hyp hex
  obtain ⟨hpaE, hsaE⟩ := hpaE
  ipm update [ha1776, ha1024] consuming hcur by forget_cursor _ _ _ _
  ipm have [h1408, [h1416, [h1424, h1456]]] consuming ha1408 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsToUninit (c.ab 0 + 1416#64) 8 ∗ ptsToUninit (c.ab 0 + 1424#64) 32 ∗
      ptsToUninit (c.ab 0 + 1456#64) 320))
  v5_ipm_do prog_steps_block
  rw [show c.ab 0 + 1424#64 = c.ab 0 + 1416#64 + BitVec.ofNat 64 8 by bv_omega]
  p055_apply (p055_b66_72_ok c $is66 _ 8 (leBytes64 $wVal) prev $currVal paE saE (by omega)
    (AtomSep.Pure.leBytes64_length _)
    (fun suf hsuf => prostKindNonOwning_of_word (leBytes64 $wVal ++ suf) (by simp [hsuf]) (k := $kindNum) (by decide +kernel) rfl)
    hres_n
    (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega)
    (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega))))

set_option hygiene false in
local macro "p055_err_word_t40" is66:ident kindNum:num currVal:term:max : tactic => `(tactic| (
  ipm have hex consuming hheap by R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega)
  ipm have exists paE, hex from hyp hex
  ipm have exists saE, [pure hpaE, hheap] from hyp hex
  obtain ⟨hpaE, hsaE⟩ := hpaE
  ipm have [h1408, [h1416, h1456]] consuming ha1408 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsToUninit (c.ab 0 + 1416#64) 40 ∗ ptsToUninit (c.ab 0 + 1456#64) 320))
  ipm goal apply by p055_b66_72_ok c $is66 _ 0 [] prev $currVal paE saE (by omega) rfl
    (fun suf hsuf => prostKindNonOwning_of_word suf hsuf (k := $kindNum) (by decide +kernel) rfl)
    hres_n
    (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega)
    (by (try simp only [Bool.false_eq_true]); simp only [↓reduceIte]; omega)
  rw [show c.ab 0 + 1416#64 + BitVec.ofNat 64 0 = c.ab 0 + 1416#64 by bv_omega,
      show 40 - 0 = 40 from rfl, AtomSep.ptsTo_nil]
  p055_unfold; ipm frame))

-- Shared 3-branch `decodeKey` validation for `b45` (inner) and `b10` (outer).
set_option hygiene false in
local macro "p055_decode_key" is66:ident currVal:term:max err_ctx:tactic : tactic => `(tactic| (
  v5_ipm_do prog_steps_block
  p055_branch hhi
  on_goal 1 => (
    have hdk_n : decodeKey cur = none := decodeKey_none_of_hi32 hdv hhi
    $err_ctx
    p055_err_word_u64 $is66 key 4 $currVal)
  v5_ipm_do prog_steps_block
  p055_branch hcs
  on_goal 1 => (
    have hge6 : 6#64 ≤ key &&& 0x7#64 := BitVec.ule_iff_le.mp hcs
    have hdk_n : decodeKey cur = none := decodeKey_none_of_wt_ge6 hdv (Bool.eq_false_iff.mpr hhi) hge6
    $err_ctx
    p055_err_word_u64 $is66 (key &&& 0x7#64) 3 $currVal)
  have hlt6 : key &&& 0x7#64 < 6#64 := by
    have hnot : ¬((6#64 : BitVec 64) ≤ key &&& 0x7#64) := fun hle => hcs (BitVec.ule_iff_le.mpr hle)
    change (key &&& 0x7#64).toNat < (6#64 : BitVec 64).toNat
    change ¬((6#64 : BitVec 64).toNat ≤ (key &&& 0x7#64).toNat) at hnot; omega
  v5_ipm_do prog_steps_block
  p055_branch ht0
  on_goal 1 => (
    have ht0' : (key.truncate 32 >>> 3 == 0#32) = true := by
      simpa [bv64_zext32_trunc32] using ht0
    have hdk_n : decodeKey cur = none := decodeKey_none_of_tag0 hdv (Bool.eq_false_iff.mpr hhi) hlt6 ht0'
    $err_ctx
    ipm update [ha1776, ha1024] consuming hcur by forget_cursor _ _ _ _
    v5_ipm_do prog_steps_block
    p055_err_word_t40 $is66 5 $currVal)))

/-! ## 4. Inner `SessionStructure` Submessage Loop (`b36..b53`, `b63..b65`, `b96`) -/

section P055Proofs3
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private abbrev P055InnerOk (prev : List (List (BitVec 8))) (targetRem fuel : Nat)
    (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat) : Prop :=
  cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
  ssMaxVecLen sd + cur.length ≤ FILE_CAP →
  genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP ≤ paCur →
  genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS ≤ saCur →
  (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
    sessDec c.bs = none ∧
    R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP) ∧
    R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS)) →
  (∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
    decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = some (sd', cur') →
    cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
    ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
    paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur ≤ paNext →
    saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur ≤ saNext →
    c.loopState prev (some sd') cur' paNext saNext ⊢ c.wp27) →
  c.loopState prev (some sd) cur paCur saCur ⊢
  c.wp 36 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
    .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 1040#64),
    .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord]

private theorem p055_inner_key_b45_ok
    (prev : List (List (BitVec 8))) (targetRem fuel : Nat)
    (sd : ProtoSessionData) (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hnle_tr : ¬ cur.length ≤ targetRem) (hlt_f : cur.length < fuel + 1)
    (hcur_le : cur.length ≤ c.bs.length) (_hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hss_fc : ssMaxVecLen sd + cur.length ≤ FILE_CAP)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP ≤ paCur)
    (hsa_in : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP) ∧
      R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS))
    (hk_b27 : ∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
      decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = some (sd', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
      paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur ≤ paNext →
      saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur ≤ saNext →
      c.loopState prev (some sd') cur' paNext saNext ⊢ c.wp27)
    (ih : ∀ sd' cur2 paN saN, P055InnerOk c prev targetRem fuel sd' cur2 paN saN) :
    c.loopState prev (some sd) cur1 paCur saCur ⊢
    c.wp 45 [.int .w64 key, .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
      .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  p055_decode_key true (some sd) (
    have hloop_n := decodeSubmessageLoop_none_of_dk (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk_n
    have hcostP := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk_n
    have hcostS := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk_n
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out hloop_n
    rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n)
  have ht0_f : (key.truncate 32 >>> 3 == 0#32) = false :=
    Bool.eq_false_iff.mpr (by simpa [bv64_zext32_trunc32] using ht0)
  obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
    decodeKey_some_of_valid hdv (Bool.eq_false_iff.mpr hhi) hlt6 ht0_f
  set tag := key.toNat / 8
  have hloop_eq := decodeSubmessageLoop_step_eq (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk
  have hcostP_eq := genLoopCost_step_eq (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk
  have hcostS_eq := genLoopCost_step_eq (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk
  rw [hcostP_eq] at hpa_in; rw [hcostS_eq] at hsa_in
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; ipm have [pure h1040_368, [hprevVec, hss]] from hyp hrec
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  have hsplit_bs := ptsTo_split_at_drop (dataPtr := c.slicePtr) (dq := c.dqSlice) c.hbnd hcur1_le hcur1_drop
  ipm have [hpreBs, hcur1Bs] consuming hslice by Entails.of_eq hsplit_bs
  v5_ipm_do prog_steps_block
  v5_call1 5 5 5
    (uSsMergeField99Spec R.Heap m.Block R.ErrHeap (512 + chainMergeSubStack 99 m) R.ssP R.ssS
      tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
    (R.merge_field_ok tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
    stack (by dsimp only [uSsMergeField99Spec]; exact stk_mf m)
  dsimp only [uSsMergeField99Spec, p055Regs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [hss, hcur, hcur1Bs, hheap]
  · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
      rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide +kernel
    have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
      rw [bv64_zext32_trunc32, htag_eq]
    ipm goal split; · exact ⟨rfl, htag_tr, hwt_tr, rfl, by decide +kernel, htag_pos, htag_29, by omega, by omega, by omega, by omega⟩
    ipm frame
  ipm intro pure r_mf, hmfPost
  v5_ipm_do prog_steps_block
  cases hmf : mergeSessionStructureField 99 sd tag wt cur1 with
  | none =>
    dsimp only
    ipm have exists sdErr, [hssErr, [hbp, [hslU, [hcur1Bs, [herr, hheap]]]]] from hyp hmfPost
    ipm have hslice consuming [hpreBs, hcur1Bs] by Entails.of_eq hsplit_bs.symm
    ipm have [pure herr_nz, herr] consuming herr by prostDecodeErrLe_peek_nz m.Block 3 r_mf
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out (by rw [hloop_eq, hmf])
    rw [hmf, Nat.add_zero] at hpa_in hsa_in; rw [hcostP_eq, hmf, Nat.add_zero] at hpa_n; rw [hcostS_eq, hmf, Nat.add_zero] at hsa_n
    p055_branch hz; · exfalso; exact herr_nz (by simpa using hz)
    v5_ipm_do prog_steps_block
    ipm have hex consuming hheap by R.exit_err_from_tier (t := 2) (errPIn := paCur - R.ssP sd tag wt cur1)
      (errSIn := saCur - R.ssS sd tag wt cur1) (by decide +kernel) (by omega) (by omega)
    ipm have exists paE, hex from hyp hex
    ipm have exists saE, [pure hpaE, hheap] from hyp hex; obtain ⟨hpaE, hsaE⟩ := hpaE
    ipm have hrec consuming [hprevVec, hssErr] by p055_pack_rec_some m.Block (c.ab 0) prev sdErr h1040_368
    dsimp only [ptsToU64]
    p055_apply (p055_b67_94_ok c false r_mf prev (some sdErr) paE saE hres_n hpaE hsaE)
  | some q =>
    rcases q with ⟨sd', cur2⟩; dsimp only
    ipm have [pure hr0, [hss', [hcur2, [hcur1Bs, hheap]]]] from hyp hmfPost; subst hr0
    obtain ⟨⟨k2, hk2_le, hcur2_drop1⟩, hss2⟩ := mergeSessionStructureField_some_drop hmf
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hcur2_drop1, List.length_drop]; omega
    have hcur2_le : cur2.length ≤ c.bs.length := by omega
    have hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length) := by
      have hcur2_d : cur2 = cur1.drop (cur1.length - cur2.length) := by
        have := congrArg List.length hcur2_drop1; simp only [List.length_drop] at this
        rwa [show cur1.length - cur2.length = k2 by omega]
      exact (drop_chain hcur1_le hcur1_drop hcur2_le1 hcur2_d).2
    ipm have hslice consuming [hpreBs, hcur1Bs] by Entails.of_eq hsplit_bs.symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show c.bs.length - cur1.length + (cur1.length - cur2.length) = c.bs.length - cur2.length by omega]
    p055_branch hz; swap; · exfalso; simp at hz
    ipm have hrec consuming [hprevVec, hss'] by p055_pack_rec_some m.Block (c.ab 0) prev sd' h1040_368
    p055_apply (ih sd' cur2 (paCur - R.ssP sd tag wt cur1) (saCur - R.ssS sd tag wt cur1)
      (by omega) hcur2_le hcur2_drop (by omega)
      (by rw [hmf] at hpa_in; dsimp only at hpa_in; omega) (by rw [hmf] at hsa_in; dsimp only at hsa_in; omega)
      (fun hn => by
        obtain ⟨hr, hp, hs⟩ := herr_out (by rw [hloop_eq, hmf]; exact hn)
        rw [hcostP_eq, hmf] at hp; rw [hcostS_eq, hmf] at hs; dsimp only at hp hs; exact ⟨hr, by omega, by omega⟩)
      (fun sd'' cur'' paM saM hs'' hle'' hdr'' hss'' hpaM hsaM =>
        hk_b27 sd'' cur'' paM saM (by rw [hloop_eq, hmf]; exact hs'') hle'' hdr'' (by omega)
          (by rw [hcostP_eq, hmf]; dsimp only; omega) (by rw [hcostS_eq, hmf]; dsimp only; omega)))

private theorem p055_ss_slice_b41_ok (prev : List (List (BitVec 8))) (targetRem : Nat)
    (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hcur_ne : cur ≠ []) (hcur_le : cur.length ≤ c.bs.length)
    (hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hcond : 11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false)
    (herrP_le : R.errP ≤ paCur) (herrS_le : R.errS ≤ saCur)
    (herr_dv : decodeVarint cur = none →
      sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS))
    (hk45 : ∀ key cur1, decodeVarint cur = some (key, cur1) → cur1.length < cur.length →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      c.loopState prev (some sd) cur1 paCur saCur ⊢
      c.wp 45 [.int .w64 key, .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
        .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 1040#64),
        .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord]) :
    c.sliceState prev (some sd) cur paCur saCur ⊢
    c.wp 41 [.int .w64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)),
      .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
      .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 (BitVec.ofNat 64 cur.length),
      .int .w64 8#64, .int .w64 vecNoneNicheWord, .int .w64 (c.ab 0 + 1024#64)] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hbp, [hs0, [hs1, [ha1784, [hsret, [hslice, hheap]]]]]]]]]]]
  p055_varint_slice cur hcur_ne hcur_le hcur_drop true 3 (some sd) (
    p055_pack_cur H1 H hcurN_bnd; p055_apply (hk45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop))

private theorem p055_inner_loop_b36_ok (prev : List (List (BitVec 8))) (targetRem : Nat) (htarget : targetRem ≤ c.bs.length) :
    ∀ fuel sd cur paCur saCur, P055InnerOk c prev targetRem fuel sd cur paCur saCur := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro sd cur paCur saCur hlt_f hcur_le hcur_drop hss_fc hpa_in hsa_in herr_out hk_b27
    p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur; obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    v5_ipm_do prog_steps_block
    p055_branch hls
    · have hle_tr : cur.length ≤ targetRem := by
        have h' : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 targetRem).toNat :=
          BitVec.ule_iff_le.mp hls
        rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h'; exact h'
      v5_ipm_do prog_steps_block
      p055_branch heq
      · have heq_tr : cur.length = targetRem := by
          have hbv : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem := by simpa using heq
          have := congrArg BitVec.toNat hbv
          rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this; exact this
        simp only [genLoopCost, heq_tr, Nat.le_refl, ↓reduceIte] at hpa_in hsa_in
        p055_pack_cur hs0 hs1 hcur_bnd
        p055_apply (hk_b27 sd cur paCur saCur (by simp [decodeSubmessageLoop, heq_tr]) hcur_le hcur_drop
          (Nat.le_refl _) (by simp [genLoopCost, heq_tr]) (by simp [genLoopCost, heq_tr]))
      · have hne_tr : cur.length ≠ targetRem := fun h => by subst h; simp at heq
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out (by simp [decodeSubmessageLoop, hle_tr, hne_tr])
        simp only [genLoopCost, hle_tr, hne_tr, ↓reduceIte] at hpa_in hpa_n hsa_in hsa_n
        v5_ipm_do (prog_steps_block; prog_steps_block)
        ipm update ha1024 consuming [hs0, hs1] by p055_forget_slice16 (c.ab 0) _ _
        p055_err_word_t40 true 8 (some sd)
    · have hnle_tr : ¬ cur.length ≤ targetRem := fun hle => hls (by
        rw [BitVec.ule_iff_le]
        change (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 targetRem).toNat
        rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)]; exact hle)
      have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
      have herrP_le : R.errP ≤ paCur :=
        Nat.le_trans (genLoopCost_err_le (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur hnle_tr) (by omega)
      have herrS_le : R.errS ≤ saCur :=
        Nat.le_trans (genLoopCost_err_le (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur hnle_tr) (by omega)
      have herr_dv : decodeVarint cur = none →
          sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS) := fun hdv => by
        have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
        have hloop_n := decodeSubmessageLoop_none_of_dk (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk_n
        have hcostP := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk_n
        have hcostS := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk_n
        obtain ⟨hr, hp, hs⟩ := herr_out hloop_n; rw [hcostP] at hp; rw [hcostS] at hs; exact ⟨hr, hp, hs⟩
      have hkey45 := fun key cur1 hdv h1 h2 h3 =>
        p055_inner_key_b45_ok c prev targetRem fuel sd cur cur1 key paCur saCur
          hnle_tr hlt_f hcur_le hcur_drop hss_fc hdv h1 h2 h3 hpa_in hsa_in herr_out hk_b27 ih
      have hjoin_b41 := fun hcond =>
        p055_ss_slice_b41_ok c prev targetRem sd cur paCur saCur hcur_ne hcur_le hcur_drop hcond herrP_le herrS_le herr_dv hkey45
      rcases cur with _ | ⟨b0, rest⟩; · exact absurd rfl hcur_ne
      p055_varint_3path hjoin_b41 hcur_ne hcur_le hcur_drop hcur_bnd (
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
        v5_ipm_do prog_steps_block
        p055_tier0_err 3 v1; ipm update ha1024 consuming hsl by forget_sliceRef _ _ _; dsimp only [ptsToU64]
        p055_apply (p055_b67_94_ok c false v1 prev (some sd) paE saE hres_n hpaE hsaE)
      ) (p055_apply (hkey45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop)) (
        p055_pack_cur H1 H hr_bnd; p055_apply (hkey45 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop))

end P055Proofs3

/-! ## 5. Tag `1` (`current_session: Option<SessionStructure>`) Handler (`b15..b20`, `b29..b35`, `b56..b58`) -/

section P055Proofs4
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private structure P055Tag1 (wt : WireType) where
  bs1 : List (BitVec 8)
  prev : List (List (BitVec 8))
  curr : Option ProtoSessionData
  paCur : Nat
  saCur : Nat
  hbs1_le : bs1.length ≤ c.bs.length
  hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length)
  hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP
  hpa_in : R.recordFieldP (prev, curr) 1 wt bs1 ≤ paCur
  hsa_in : R.recordFieldS (prev, curr) 1 wt bs1 ≤ saCur
  herr : mergeRecordField (prev, curr) 1 wt bs1 = none →
    sessDec c.bs = none ∧
    R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 wt bs1 ∧
    R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 wt bs1
  hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
    mergeRecordField (prev, curr) 1 wt bs1 = some ((prev, some sd'), bs2) →
    bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
    ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
    paCur - R.recordFieldP (prev, curr) 1 wt bs1 ≤ paNext →
    saCur - R.recordFieldS (prev, curr) 1 wt bs1 ≤ saNext →
    c.loopState prev (some sd') bs2 paNext saNext ⊢ c.wp27

private theorem p055_tag1_len_b35_ok (t1 : P055Tag1 c .lengthDelimited)
    (cur2 : List (BitVec 8)) (subLen : BitVec 64)
    (hdv : decodeVarint t1.bs1 = some (subLen, cur2))
    (hcur2_lt : cur2.length < t1.bs1.length) (hcur2_le : cur2.length ≤ c.bs.length)
    (hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length)) :
    c.loopState t1.prev (some (t1.curr.getD emptySessionData)) cur2 t1.paCur t1.saCur ⊢
    c.wp 35 [.int .w64 subLen, .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64),
      .int .w64 (c.ab 0 + 1040#64), .int .w64 1#64, .int .w64 24#64,
      .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, _, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  dsimp only at hdv hcur2_lt hcur2_le hcur2_drop ⊢
  set sd0 := curr.getD emptySessionData
  simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in herr
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
  ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur; obtain ⟨_, _, hcur2_bnd⟩ := hcurP
  rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
  v5_ipm_do prog_steps_block
  p055_branch hcc
  · have hlt_sl : cur2.length < subLen.toNat := by
      have h' : (BitVec.ofNat 64 cur2.length).toNat < subLen.toNat := BitVec.ult_iff_lt.mp hcc
      rwa [ofNat64_toNat (by omega)] at h'
    have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hlt_sl]
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP := by
      simp [genDelimitedCost, hdv, hlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS := by
      simp [genDelimitedCost, hdv, hlt_sl]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    v5_ipm_do prog_steps_block
    ipm update ha1024 consuming [hs0, hs1] by p055_forget_slice16 (c.ab 0) _ _
    p055_err_word_t40 true 7 (some sd0)
  · have hle_sl : subLen.toNat ≤ cur2.length := by
      by_contra hlt
      apply hcc
      rw [BitVec.ult_iff_lt]
      change (BitVec.ofNat 64 cur2.length).toNat < subLen.toNat
      rw [ofNat64_toNat (by omega)]; omega
    have hnlt_sl : ¬ cur2.length < subLen.toNat := by omega
    have hmrf_eq : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 =
        (decodeSubmessageLoop (mergeSessionStructureField 99) (cur2.length - subLen.toNat)
          (cur2.length + 1) sd0 cur2).map fun (sd', r) => ((prev, some sd'), r) := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sl, sd0]
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 =
        R.errP + genLoopCost (mergeSessionStructureField 99) R.ssP R.errP (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 =
        R.errS + genLoopCost (mergeSessionStructureField 99) R.ssS R.errS (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    rw [show BitVec.ofNat 64 cur2.length - subLen = BitVec.ofNat 64 (cur2.length - subLen.toNat) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
      have hsub64 : subLen.toNat < 2 ^ 64 := subLen.isLt
      omega]
    p055_pack_cur hs0 hs1 hcur2_bnd
    p055_apply (p055_inner_loop_b36_ok c prev (cur2.length - subLen.toNat) (by omega)
      (cur2.length + 1) sd0 cur2 paCur saCur (by omega) hcur2_le hcur2_drop (by omega)
      (by rw [hdcP] at hpa_in; omega) (by rw [hdcS] at hsa_in; omega)
      (fun hn => by
        obtain ⟨hr, hp, hs⟩ := herr (by rw [hmrf_eq, hn]; rfl)
        rw [hdcP] at hp; rw [hdcS] at hs; exact ⟨hr, by omega, by omega⟩)
      (fun sd' bs2 paN saN hs' hle' hdr' hss' hpaN hsaN =>
        hk_b27 sd' bs2 paN saN (by rw [hmrf_eq, hs']; rfl) hle' hdr' (by omega)
          (by simp only [RecordDeserEnv.recordFieldP]; rw [hdcP]; omega)
          (by simp only [RecordDeserEnv.recordFieldS]; rw [hdcS]; omega)))

private theorem p055_tag1_slice_b31_ok (t1Ld : P055Tag1 c .lengthDelimited)
    (hbs1_ne : t1Ld.bs1 ≠ []) (hcond : 11 ≤ t1Ld.bs1.length ∨ (t1Ld.bs1.getLast hbs1_ne).getLsbD 7 = false)
    (herrP_le : R.errP ≤ t1Ld.paCur) (herrS_le : R.errS ≤ t1Ld.saCur)
    (herr_dv : decodeVarint t1Ld.bs1 = none →
      sessDec c.bs = none ∧ R.floorP ≤ t1Ld.paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ t1Ld.saCur - (R.errS + R.errPushS)) :
    c.sliceState t1Ld.prev (some (t1Ld.curr.getD emptySessionData)) t1Ld.bs1 t1Ld.paCur t1Ld.saCur ⊢
    c.wp 31 [.int .w64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - t1Ld.bs1.length)),
      .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1024#64),
      .int .w64 (c.ab 0 + 1040#64), .int .w64 1#64, .int .w64 24#64,
      .int .w64 (BitVec.ofNat 64 t1Ld.bs1.length), .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1Ld with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  dsimp only at hbs1_ne hcond herrP_le herrS_le herr_dv ⊢
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hbp, [hs0, [hs1, [ha1784, [hsret, [hslice, hheap]]]]]]]]]]]
  p055_varint_slice bs1 hbs1_ne hbs1_le hbs1_drop true 3 (some (curr.getD emptySessionData)) (
    p055_pack_cur H1 H hcurN_bnd
    p055_apply (p055_tag1_len_b35_ok c
      ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
      curNext vOut hdv hcurN_lt hcurN_le hcurN_drop))

private theorem p055_tag1_b17_ok {wt : WireType} (t1 : P055Tag1 c wt) :
    c.loopState t1.prev (some (t1.curr.getD emptySessionData)) t1.bs1 t1.paCur t1.saCur ⊢
    c.wp 17 [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 c.sretPtr,
      .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  set sd0 := curr.getD emptySessionData
  have hpa_in' := hpa_in; have hsa_in' := hsa_in; have herr' := herr
  simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in herr
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  v5_ipm_do prog_steps_block
  p055_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat] at hne_ld
    have hmrf_n : mergeRecordField (prev, curr) 1 wt bs1 = none := by simp [mergeRecordField, mergeLengthDelimited, hwt_ne]
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP wt sd0 bs1 = R.errP := by simp [genDelimitedCost, hwt_ne]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS wt sd0 bs1 = R.errS := by simp [genDelimitedCost, hwt_ne]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    ipm have hex consuming hheap by R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega)
    ipm have exists paE, hex from hyp hex
    ipm have exists saE, [pure hpaE, hheap] from hyp hex; obtain ⟨hpaE, hsaE⟩ := hpaE
    ipm update [ha1776, ha1024] consuming hcur by forget_cursor _ _ _ _
    ipm have [h1408, [h1416, [h1418, h1456]]] consuming ha1408 by Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
        ptsToUninit (c.ab 0 + 1416#64) 2 ∗
        ptsToUninit (c.ab 0 + 1418#64) 38 ∗ ptsToUninit (c.ab 0 + 1456#64) 320))
    v5_ipm_do prog_steps_block
    let bWt := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)
    have hb89_eq : Val.encodeLE .w16 (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 bWt) 2#16)) = [bWt, 2#8] := by
      dsimp only [bWt]; cases wt <;> rfl
    rw [show c.ab 0 + 1418#64 = c.ab 0 + 1416#64 + BitVec.ofNat 64 2 by bv_omega, hb89_eq]
    p055_apply (p055_b66_72_ok c true _ 2 [bWt, 2#8] prev (some sd0) paE saE (by omega) rfl
      (fun suf hsuf => prostKindNonOwning_of_word ([bWt, 2#8] ++ suf) (by simp [hsuf]) (k := 6) (by decide +kernel) rfl)
      hres_n (by simp only [↓reduceIte]; omega) (by simp only [↓reduceIte]; omega))
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur; obtain ⟨_, _, hbs1_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    v5_ipm_do prog_steps_block
    p055_branch hlen0
    · have hbs1_nil : bs1 = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hlen0))
      subst hbs1_nil
      obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr rfl
      have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 [] = R.errP := rfl
      have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 [] = R.errS := rfl
      rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
      v5_ipm_do prog_steps_block
      ipm update ha1024 consuming [hs0, hs1] by p055_forget_slice16 (c.ab 0) _ _
      p055_err_word_t40 true 1 (some sd0)
    · have hbs1_ne : bs1 ≠ [] := fun h => by subst h; simp at hlen0
      have herrP_le : R.errP ≤ paCur := by unfold genDelimitedCost at hpa_in; omega
      have herrS_le : R.errS ≤ saCur := by unfold genDelimitedCost at hsa_in; omega
      let t1Ld : P055Tag1 c .lengthDelimited :=
        ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in', hsa_in', herr', hk_b27⟩
      have herr_dv : decodeVarint bs1 = none →
          sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS) := fun hdv => by
        obtain ⟨hr, hp, hs⟩ := herr (by simp [mergeRecordField, mergeLengthDelimited, hdv])
        rw [show genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP by simp [genDelimitedCost, hdv]] at hp
        rw [show genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS by simp [genDelimitedCost, hdv]] at hs
        exact ⟨hr, hp, hs⟩
      have hjoin_b31 := fun hcond => p055_tag1_slice_b31_ok c t1Ld hbs1_ne hcond herrP_le herrS_le herr_dv
      rcases bs1 with _ | ⟨b0, rest⟩; · exact absurd rfl hbs1_ne
      p055_varint_3path hjoin_b31 hbs1_ne hbs1_le hbs1_drop hbs1_bnd (
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
        v5_ipm_do prog_steps_block
        p055_branch hz1; · exfalso; exact hv1_nz (by simpa using hz1)
        v5_ipm_do prog_steps_block
        p055_tier0_err 3 v1; ipm update ha1024 consuming hsl by forget_sliceRef _ _ _; dsimp only [ptsToU64]
        p055_apply (p055_b67_94_ok c false v1 prev (some sd0) paE saE hres_n hpaE hsaE)
      ) (
        p055_apply (p055_tag1_len_b35_ok c t1Ld curNext vOut hdv hcurN_lt hcurN_le hcurN_drop)
      ) (
        p055_pack_cur H1 H hr_bnd
        p055_apply (p055_tag1_len_b35_ok c t1Ld rest (b0.signExtend 64) hdv (Nat.lt_succ_self _) hr_le hr_drop))

private theorem p055_split336 (a : BitVec 64) :
    ptsToUninit (a + 1072#64) 336 ⊢
      ptsToUninit (a + 1072#64) 8 ∗ ptsToUninit (a + 1080#64) 16 ∗
      ptsToUninit (a + 1096#64) 8 ∗ ptsToUninit (a + 1104#64) 16 ∗
      ptsToUninit (a + 1120#64) 8 ∗ ptsToUninit (a + 1128#64) 16 ∗
      ptsToUninit (a + 1144#64) 8 ∗ ptsToUninit (a + 1152#64) 16 ∗
      ptsToUninit (a + 1168#64) 8 ∗ ptsToUninit (a + 1176#64) 16 ∗
      ptsToUninit (a + 1192#64) 8 ∗ ptsToUninit (a + 1200#64) 16 ∗
      ptsToUninit (a + 1216#64) 96 ∗ ptsToUninit (a + 1312#64) 8 ∗
      ptsToUninit (a + 1320#64) 40 ∗ ptsToUninit (a + 1360#64) 8 ∗
      ptsToUninit (a + 1368#64) 24 ∗ ptsToUninit (a + 1392#64) 16 := by
  apply Entails.of_eq; symm; close_uninit_split

private theorem p055_pack_empty_ss_w128 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tail96 tail40 tail24 : List (BitVec 8))
    (hp344 : p.toNat + 344 ≤ 2 ^ 64) (ht96 : tail96.length = 96)
    (ht40 : tail40.length = 40) (ht24 : tail24.length = 24) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 16#64) .full (leBytes128 0#128) ∗ ptsTo (p + 32#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 40#64) .full (leBytes128 0#128) ∗ ptsTo (p + 56#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (leBytes64 8#64) ∗
     ptsTo (p + 88#64) .full (leBytes128 0#128) ∗ ptsTo (p + 104#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 112#64) .full (leBytes128 0#128) ∗ ptsTo (p + 128#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 136#64) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
     ptsTo (p + 152#64) .full tail96 ∗ ptsTo (p + 248#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 256#64) .full tail40 ∗ ptsTo (p + 296#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 304#64) .full tail24 ∗ ptsTo (p + 328#64) .full (leBytes128 0#128)) ⊢
    SessionStructureOwn block p .full emptySessionData := by
  have hz : ∀ q : BitVec 64, ptsTo q .full (leBytes128 0#128) =
      (ptsTo q .full (leBytes64 0#64) ∗ ptsTo (q + 8#64) .full (leBytes64 0#64)) :=
    fun q => (ptsTo_u128_eq_pair64 q 0#64 0#64).symm
  rw [hz (p + 16#64), hz (p + 40#64), hz (p + 64#64), hz (p + 88#64), hz (p + 112#64),
      hz (p + 328#64), ptsTo_u128_cst250_eq_pair64 (p + 136#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h := pack_empty_session_structure block p tail96 tail40 tail24 hp344 ht96 ht40 ht24
  simp only [ptsToU64] at h
  exact Entails.trans (by sep_perm) h

private theorem p055_b16_init_ok (wt : WireType) (prev : List (List (BitVec 8))) (Frame : SepProp)
    (hk17 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
        SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some emptySessionData) ∗ Frame)) ⊢
      c.wp 17 [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 c.sretPtr,
        .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
        .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      RustVecVecU8Own m.Block (c.ab 0 + 1040#64) .full prev ∗
      ptsTo (c.ab 0 + 1064#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsToUninit (c.ab 0 + 1072#64) 336 ∗ Frame)) ⊢
    c.wp 16 [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 c.sretPtr,
      .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [ha0, [hprevVec, [hcTag, [u1072, hfr]]]]]
  ipm have [u1072, [u1080, [u1096, [u1104, [u1120, [u1128, [u1144, [u1152, [u1168,
    [u1176, [u1192, [u1200, [u1216, [u1312, [u1320, [u1360, [u1368, u1392]]]]]]]]]]]]]]]]] consuming u1072 by
    p055_split336 (c.ab 0)
  v5_ipm_do (prog_enter; prog_pure_n 1)
  p055_mat_l u1216 (c.ab 0 + 1216#64) 96 as t96 ht96
  p055_mat_l u1320 (c.ab 0 + 1320#64) 40 as t40 ht40
  p055_mat_l u1368 (c.ab 0 + 1368#64) 24 as t24 ht24
  v5_ipm_do prog_steps_block
  have h1200_eq : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0))))) =
      leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide +kernel
  rw [h1200_eq]
  have hpack_ss := p055_pack_empty_ss_w128 m.Block (c.ab 0 + 1064#64) t96 t40 t24
    (c.ab0_off (off := 1064) (len := 344) (by omega)) ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  ipm goal apply by hk17
  ipm goal split left []; · ipm frame
  ipm goal split left [ha0]; · ipm goal exact ha0
  ipm goal split right [hfr]; swap; · ipm goal exact hfr
  ipm goal apply by p055_pack_rec_some m.Block (c.ab 0) prev emptySessionData h1040_368
  ipm goal split left [hprevVec]; · ipm goal exact hprevVec
  ipm goal apply by hpack_ss; ipm frame

private theorem p055_tag1_b15_ok {wt : WireType} (t1 : P055Tag1 c wt) :
    c.loopState t1.prev t1.curr t1.bs1 t1.paCur t1.saCur ⊢
    c.wp 15 [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 c.sretPtr,
      .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
      .int .w64 1#64, .int .w64 24#64, .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; ipm have [pure _h368, [hprevVec, hcurr]] from hyp hrec
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  cases curr with
  | some sd =>
    ipm have [pure hs344, [hli, htail]] consuming hcurr by
      Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 1064#64) .full sd)
    ipm have hli' consuming hli by unpack_vec_u8 m.Block (c.ab 0 + 1064#64) sd.localIdentityPublic
    ipm have exists c0, hli' from hyp hli'
    ipm have exists b0, [pure hc0P, [hc0Cap, [hc0Buf, [hc0Len, hc0Rest]]]] from hyp hli'
    obtain ⟨_, hc0_le, hc0_63, hc0_ne, hc0_bnd⟩ := hc0P
    v5_ipm_do prog_steps_block
    p055_branch hne_m1
    · ipm have hss consuming [hc0Cap, hc0Buf, hc0Len, hc0Rest, htail] by
        p055_pack_ss_from_li m.Block (c.ab 0 + 1064#64) b0 c0 sd hs344 hc0_le hc0_63 hc0_ne hc0_bnd
      ipm have hrec consuming [hprevVec, hss] by p055_pack_rec_some m.Block (c.ab 0) prev sd h1040_368
      p055_apply (p055_tag1_b17_ok c ⟨bs1, prev, some sd, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩)
    · exfalso; exact hne_m1 (by simp [ofNat64_add_one_ne_zero hc0_63])
  | none =>
    dsimp only [ptsToU64]; ipm have exists tail336, [pure htP, [hcTag, hcTail]] from hyp hcurr
    obtain ⟨_, htail336⟩ := htP
    v5_ipm_do prog_steps_block
    p055_branch hne_m1; · exfalso; revert hne_m1; decide +kernel
    rw [show (c.ab 0 + 1064#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega]
    ipm update u1072 consuming hcTail by forget_ptsTo htail336
    ipm goal apply by p055_b16_init_ok c wt prev
      (ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur bs1 ∗
       ptsToUninit (c.ab 0 + 1784#64) 24 ∗ ptsToUninit c.sretPtr 368 ∗
       ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur) (by
      dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [ha0, [hrec, [ha16, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
      p055_apply (p055_tag1_b17_ok c ⟨bs1, prev, none, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩))
    ipm frame

end P055Proofs4

set_option hygiene false in
local macro "p055_b0_prologue_pre" abVal:term:max : tactic => `(tactic| (
  ipm have [u0, [u8, [u16, [u1024, [u1032, [u1040, [u1056, [u1072, [u1776, u1784]]]]]]]]] consuming hab0 by
    Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit ($abVal) 1808 = (ptsToUninit ($abVal) 8 ∗ ptsToUninit ($abVal + 8#64) 8 ∗
        ptsToUninit ($abVal + 16#64) 1008 ∗ ptsToUninit ($abVal + 1024#64) 8 ∗ ptsToUninit ($abVal + 1032#64) 8 ∗
        ptsToUninit ($abVal + 1040#64) 16 ∗ ptsToUninit ($abVal + 1056#64) 16 ∗
        ptsToUninit ($abVal + 1072#64) 704 ∗ ptsToUninit ($abVal + 1776#64) 8 ∗ ptsToUninit ($abVal + 1784#64) 24))
  v5_ipm_do (prog_enter; prog_pure_n 12)))

private theorem p055_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice [] physAvail slotsAvail codecPhys codecSlots) := by
  refine p055_lift_v5_mod16 m sretPtr slicePtr 0
    (sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + 0 ≤ 2 ^ 64 ∧ 0 ≤ FILE_CAP ∧
      codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail)
    (ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice [] ∗ m.Heap physAvail slotsAvail)
    (p055TailPost m sretPtr slicePtr dqSlice [] (physAvail - codecPhys) (slotsAvail - codecSlots))
    hpl hsess fun ab hab hab_bnd ⟨hsret368, _, _, _, _⟩ => ?_
  ipm enter as [pers hctx, [[hsret, [hslice, hheap]], hab0]]
  p055_b0_prologue_pre (ab 0)
  ipm have [u16, [u352, u688]] consuming u16 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (ab 0 + 16#64) 1008 = (ptsToUninit (ab 0 + 16#64) 336 ∗
      ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336))
  p055_mat_l u16 (ab 0 + 16#64) 336 as uA huA
  ipm have h250 borrowing hctx by Entails.trans hro (cst16_off250_extract hpl)
  rw [cst250_bytes_eq]
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_enter; prog_steps_block 9)
  ipm update ua1776 consuming H by forget_u64 _ _
  ipm update ua0 consuming H11 by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
  ipm update ua1024 consuming [H11111, H1111] by p055_forget_slice16 (ab 0) _ _
  ipm update ua1040 consuming H111 by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
  ipm update ua1056 consuming H1 by forget_ptsTo (AtomSep.Pure.leBytes128_length _)
  ipm have ua1024All consuming [ua1024, ua1040, ua1056, u1072, ua1776, u1784] by Entails.of_eq (by close_uninit_split :
    (ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1040#64) 16 ∗ ptsToUninit (ab 0 + 1056#64) 16 ∗
      ptsToUninit (ab 0 + 1072#64) 704 ∗ ptsToUninit (ab 0 + 1776#64) 8 ∗ ptsToUninit (ab 0 + 1784#64) 24) =
    ptsToUninit (ab 0 + 1024#64) 784)
  ipm goal apply by p055_b60_ok m hpl hrt ab hab_bnd sretPtr slicePtr dqSlice [] [] none 0 8#64 vecNoneNicheWord uA emp
    physAvail slotsAvail (physAvail - codecPhys) (slotsAvail - codecSlots)
    hsret368 rfl huA (Nat.sub_le _ _) (Nat.sub_le _ _) rfl (fun mid336 hmid _ => by
      ipm enter as [s0, [s8, [s16, [s24, [s32, hemp]]]]]; ipm ctx clear [hemp]
      dsimp only [SessionRecordDeserResultOwn]
      rw [show sretPtr + 24#64 = sretPtr + 0x18#64 by bv_omega,
          show sretPtr + 32#64 = (sretPtr + 0x18#64) + 8#64 by bv_omega]
      ipm have hcurr consuming [s24, s32] by
        p055_pack_opt_none m.Block (sretPtr + 0x18#64) mid336
          (bv64_add_off_le hsret368 (off := 24) (len := 344) (by omega)) hmid
      ipm goal apply by p055_pack_rec_ok m.Block sretPtr 8#64 0 [] none hsret368 (Nat.le_refl _) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      simp only [↓reduceIte, List.length_nil]; ipm frame)
  ipm frame

/-! ## 6. Outer `RecordStructure` Loop (`b2..b14`, `b26..b28`, `b54..b55`, `b69..b71`) & Non-Empty Entry -/

section P055Proofs5
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private abbrev P055OuterInv (fuel : Nat) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  cur.length ≤ c.bs.length ∧ cur = c.bs.drop (c.bs.length - cur.length) ∧
  prev.length + cur.length ≤ FILE_CAP ∧ ssMaxVecLen (curr.getD emptySessionData) + cur.length ≤ FILE_CAP ∧
  genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ≤ pa ∧
  genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ≤ sa ∧
  R.floorP ≤ pa - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ∧
  R.floorS ≤ sa - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ∧
  (decodeSubmessageLoop mergeRecordField 0 fuel (prev, curr) cur).map Prod.fst = sessDec c.bs

private abbrev P055OuterJoin (fuel curLen : Nat) : Prop :=
  ∀ prev' curr' cur' pa' sa', cur'.length < curLen →
    P055OuterInv c fuel prev' curr' cur' pa' sa' →
    c.loopState prev' curr' cur' pa' sa' ⊢ c.wp27

private theorem mergeRecordField_len_le {prev prev' : List (List (BitVec 8))}
    {curr curr' : Option ProtoSessionData} {tag : Nat} {wt : WireType} {cur1 bs2 : List (BitVec 8)}
    (ht : tag = 1 ∨ tag = 2) (h : mergeRecordField (prev, curr) tag wt cur1 = some ((prev', curr'), bs2)) :
    bs2.length ≤ cur1.length := by
  rcases ht with rfl | rfl <;> simp only [mergeRecordField] at h
  · cases hm : mergeLengthDelimited (mergeSessionStructureField 99) wt (curr.getD emptySessionData) cur1 with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, hd⟩ := mergeLengthDelimited_some_drop (fun _ _ _ _ _ _ hs => (mergeSessionStructureField_some_drop hs).1) hm
      rw [← h.2, hd, List.length_drop]; omega
  · cases hm : mergeBytes wt cur1 with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, hd⟩ := mergeBytes_some_drop hm
      rw [← h.2, hd, List.length_drop]; omega

private theorem p055_outer_key_b10_ok
    (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hnle0 : ¬ cur.length ≤ 0) (hinv : P055OuterInv c (fuel + 1) prev curr cur paCur saCur)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hjoin_b27 : P055OuterJoin c fuel cur.length) :
    c.loopState prev curr cur1 paCur saCur ⊢
    c.wp 10 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64), .int .w64 key,
      .int .w64 (c.ab 0 + 1040#64), .int .w64 1#64, .int .w64 24#64,
      .int .w64 8#64, .int .w64 vecNoneNicheWord] := by
  obtain ⟨_, _, hprev_fc, hss_fc, hpa_in, hsa_in, hfl_p, hfl_s, hdec_eq⟩ := hinv
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
  p055_decode_key false curr (
    have hres_n : sessDec c.bs = none := by
      rw [← hdec_eq, decodeSubmessageLoop_none_of_dk mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk_n]; rfl
    rw [genLoopCost_none_of_dk mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hpa_in hfl_p
    rw [genLoopCost_none_of_dk mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hsa_in hfl_s)
  have ht0_f : (key.truncate 32 >>> 3 == 0#32) = false :=
    Bool.eq_false_iff.mpr (by simpa [bv64_zext32_trunc32] using ht0)
  obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
    decodeKey_some_of_valid hdv (Bool.eq_false_iff.mpr hhi) hlt6 ht0_f
  set tag := key.toNat / 8
  have hloop_eq := decodeSubmessageLoop_step_eq mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk
  have hcostP_eq := genLoopCost_step_eq mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk
  have hcostS_eq := genLoopCost_step_eq mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk
  have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
    rw [bv64_zext32_trunc32, htag_eq]
  have hstep_ok : ∀ (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData) (cur2 : List (BitVec 8))
      (paN saN : Nat), mergeRecordField (prev, curr) tag wt cur1 = some ((prev', curr'), cur2) →
      cur2.length < cur.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      prev'.length + cur2.length ≤ FILE_CAP → ssMaxVecLen (curr'.getD emptySessionData) + cur2.length ≤ FILE_CAP →
      paCur - R.recordFieldP (prev, curr) tag wt cur1 ≤ paN →
      saCur - R.recordFieldS (prev, curr) tag wt cur1 ≤ saN →
      c.loopState prev' curr' cur2 paN saN ⊢ c.wp27 := fun prev' curr' cur2 paN saN hs' hlt2 hle2 hdr2 hp2 hss2 hpaN hsaN =>
    hjoin_b27 prev' curr' cur2 paN saN hlt2
      ⟨hle2, hdr2, hp2, hss2,
        by rw [hcostP_eq, hs'] at hpa_in; dsimp only at hpa_in; omega,
        by rw [hcostS_eq, hs'] at hsa_in; dsimp only at hsa_in; omega,
        by rw [hcostP_eq, hs'] at hfl_p; dsimp only at hfl_p; omega,
        by rw [hcostS_eq, hs'] at hfl_s; dsimp only at hfl_s; omega,
        by rw [← hdec_eq, hloop_eq, hs']⟩
  have hstep_err : mergeRecordField (prev, curr) tag wt cur1 = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) tag wt cur1 ∧
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) tag wt cur1 := fun hn =>
    ⟨by rw [← hdec_eq, hloop_eq, hn]; rfl,
     by rw [hcostP_eq, hn, Nat.add_zero] at hfl_p; omega,
     by rw [hcostS_eq, hn, Nat.add_zero] at hfl_s; omega⟩
  v5_ipm_do prog_steps_block
  p055_branch htag2
  · have ht2 : tag = 2 := by
      rw [htag_eq] at htag2
      have hbv : BitVec.ofNat 32 tag = 2#32 := by simpa using htag2
      have := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    rw [ht2] at hstep_ok hstep_err hcostP_eq hcostS_eq; rw [hwt_eq]
    p055_apply (p055_tag2_b21_ok c wt cur1 prev curr paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hcostP_eq] at hpa_in; omega) (by rw [hcostS_eq] at hsa_in; omega) hstep_err
      (fun valBs bs2 paN saN hs' hle2 hdr2 hpaN hsaN =>
        have := mergeRecordField_len_le (Or.inr rfl) hs'
        hstep_ok (prev ++ [valBs]) curr bs2 paN saN hs' (by omega) hle2 hdr2 (by simp; omega) (by omega) hpaN hsaN))
  · have hne2 : tag ≠ 2 := fun h => by
      rw [htag_eq, h] at htag2; simp at htag2
    v5_ipm_do prog_steps_block
    p055_branch htag1
    · have hne1 : tag ≠ 1 := fun h => by
        rw [htag_eq, h] at htag1; simp at htag1
      have hmrf_skip : mergeRecordField (prev, curr) tag wt cur1 = (skipUnknownAt 100 tag wt cur1).map fun r => ((prev, curr), r) := by
        unfold mergeRecordField; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have hrfP_skip : R.recordFieldP (prev, curr) tag wt cur1 = R.errP := by
        unfold RecordDeserEnv.recordFieldP; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have hrfS_skip : R.recordFieldS (prev, curr) tag wt cur1 = R.errS := by
        unfold RecordDeserEnv.recordFieldS; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have herrP_le : R.errP ≤ paCur := by rw [hcostP_eq] at hpa_in; omega
      have herrS_le : R.errS ≤ saCur := by rw [hcostS_eq] at hsa_in; omega
      v5_ipm_do prog_steps_block
      v5_call1 4 4 4
        (uSubSkipFieldSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
          wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
        (R.sub_skip_field_ok wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
        stack (by dsimp only [uSubSkipFieldSpec]; exact stk_skip m)
      dsimp only [uSubSkipFieldSpec, p055Regs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      ipm goal split left [hcur, hslice, hheap]
      · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide +kernel
        ipm goal split; · exact ⟨hwt_tr, htag_tr, rfl, by decide +kernel, htag_29, by decide +kernel, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, herrP_le, herrS_le⟩
        ipm frame
      ipm intro pure r_sk, hskPost
      v5_ipm_do prog_steps_block
      cases hsk : skipUnknownAt 100 tag wt cur1 with
      | none =>
        dsimp only; ipm have [pure hr_nz, [hbp, [ha1024, [hslice, [herr, hheap]]]]] from hyp hskPost
        obtain ⟨hres_n, hfl_p', hfl_s'⟩ := hstep_err (by rw [hmrf_skip, hsk]; rfl)
        rw [hrfP_skip] at hfl_p'; rw [hrfS_skip] at hfl_s'
        p055_branch hnz_sk; swap; · exfalso; exact hr_nz (by simpa using hnz_sk)
        v5_ipm_do prog_steps_block
        p055_tier0_err 4 r_sk; dsimp only [ptsToU64]
        p055_apply (p055_b74_ok c r_sk prev curr paE saE hres_n (by omega) (by omega))
      | some cur2 =>
        dsimp only; ipm have [pure hskP, [hcur2, [hslice, hheap]]] from hyp hskPost
        obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
        have hcur2_lt : cur2.length < cur.length := by
          obtain ⟨k2, _, h2⟩ := skipField_some_drop (2 * cur1.length + 2) 100 tag wt cur1 cur2 hsk
          rw [h2, List.length_drop]; omega
        p055_branch hnz_sk; · exfalso; simp at hnz_sk
        p055_apply (hstep_ok prev curr cur2 paCur saCur (by rw [hmrf_skip, hsk]; rfl) hcur2_lt
          hcur2_le hcur2_drop (by omega) (by omega) (Nat.sub_le _ _) (Nat.sub_le _ _))
    · have ht1 : tag = 1 := by
        rw [htag_eq] at htag1
        have hbv : BitVec.ofNat 32 tag = 1#32 := by simpa using htag1
        have := congrArg BitVec.toNat hbv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      rw [ht1] at hstep_ok hstep_err hcostP_eq hcostS_eq; rw [hwt_eq]
      p055_apply (p055_tag1_b15_ok c ⟨cur1, prev, curr, paCur, saCur, hcur1_le, hcur1_drop, (by omega),
        (by rw [hcostP_eq] at hpa_in; omega), (by rw [hcostS_eq] at hsa_in; omega), hstep_err,
        (fun sd' bs2 paN saN hs' hle2 hdr2 hss2 hpaN hsaN =>
          have := mergeRecordField_len_le (Or.inl rfl) hs'
          hstep_ok prev (some sd') bs2 paN saN hs' (by omega) hle2 hdr2 (by omega)
            (by dsimp only [Option.getD]; omega) hpaN hsaN)⟩)

private theorem p055_outer_loop_b2_ok :
    ∀ (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
      (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur ≠ [] → cur.length < fuel → P055OuterInv c fuel prev curr cur paCur saCur →
      c.loopState prev curr cur paCur saCur ⊢
      c.wp 2 [.int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
        .int .w64 1#64, .int .w64 24#64, .int .w64 (BitVec.ofNat 64 cur.length),
        .int .w64 8#64, .int .w64 vecNoneNicheWord, .int .w64 (c.ab 0 + 1032#64), .int .w64 (c.ab 0 + 1024#64)] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro prev curr cur paCur saCur hcur_ne hlt_f hinv
    have ⟨hcur_le, hcur_drop, hprev_fc, hss_fc, hpa_in, hsa_in, hfl_p, hfl_s, hdec_eq⟩ := hinv
    have hnle0 : ¬ cur.length ≤ 0 := by have := List.length_pos_of_ne_nil hcur_ne; omega
    have herrP_le : R.errP ≤ paCur := Nat.le_trans (genLoopCost_err_le _ _ _ 0 fuel _ cur hnle0) hpa_in
    have herrS_le : R.errS ≤ saCur := Nat.le_trans (genLoopCost_err_le _ _ _ 0 fuel _ cur hnle0) hsa_in
    have herr_dv : decodeVarint cur = none →
        sessDec c.bs = none ∧ R.floorP ≤ paCur - R.errP ∧ R.floorS ≤ saCur - R.errS := fun hdv => by
      have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
      refine ⟨by rw [← hdec_eq, decodeSubmessageLoop_none_of_dk mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk_n]; rfl, ?_, ?_⟩
      · rwa [genLoopCost_none_of_dk mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hfl_p
      · rwa [genLoopCost_none_of_dk mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hfl_s
    have hjoin_b27 : P055OuterJoin c fuel cur.length := by
      intro prev' curr' cur' pa' sa' hlt' hinv'
      p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
      dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
      ipm have [pure hcurP', [hbp, [hs0, hs1]]] from hyp hcur; obtain ⟨_, _, hcur'_bnd⟩ := hcurP'
      rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
      v5_ipm_do prog_steps_block
      p055_branch hnz
      · have hne' : cur' ≠ [] := fun h => by subst h; simp at hnz
        p055_pack_cur hs0 hs1 hcur'_bnd; p055_apply (ih prev' curr' cur' pa' sa' hne' (by omega) hinv')
      · obtain ⟨hle', _, _, _, _, _, hflp', hfls', hdec'⟩ := hinv'
        have hnil' : cur' = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hnz))
        subst hnil'
        have hres_ok : sessDec c.bs = some (prev', curr') := by rw [← hdec']; cases fuel with | zero => omega | succ _ => rfl
        have hcp0 : genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') [] = 0 := by cases fuel with | zero => omega | succ _ => rfl
        have hcs0 : genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') [] = 0 := by cases fuel with | zero => omega | succ _ => rfl
        rw [hcp0, Nat.sub_zero] at hflp'; rw [hcs0, Nat.sub_zero] at hfls'
        v5_ipm_do prog_steps_block
        ipm update ha1024 consuming [hs0, hs1] by p055_forget_slice16 (c.ab 0) _ _
        p055_apply (p055_b86_ok c prev' curr' pa' sa' hres_ok hflp' hfls')
    have hjoin_b10 := fun key cur1 hdv hlt1 hle1 hdrop1 =>
      p055_outer_key_b10_ok c fuel prev curr cur cur1 key paCur saCur hnle0 hinv hdv hlt1 hle1 hdrop1 hjoin_b27
    have hjoin_b6 : (11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false) →
        c.sliceState prev curr cur paCur saCur ⊢
        c.wp 6 [.int .w64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)),
          .int .w64 c.sretPtr, .int .w64 (c.ab 0 + 1808#64), .int .w64 (c.ab 0 + 1040#64),
          .int .w64 1#64, .int .w64 24#64, .int .w64 (BitVec.ofNat 64 cur.length),
          .int .w64 8#64, .int .w64 vecNoneNicheWord, .int .w64 (c.ab 0 + 1032#64), .int .w64 (c.ab 0 + 1024#64)] := fun hcond => by
      p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hbp, [hs0, [hs1, [ha1784, [hsret, [hslice, hheap]]]]]]]]]]]
      p055_varint_slice cur hcur_ne hcur_le hcur_drop false 4 curr (
        p055_pack_cur H1 H hcurN_bnd; p055_apply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop))
    p055_unfold; ipm enter as [pers hctx, [ha0, [ha16, [hrec, [ha1408, [hcur, [ha1784, [hsret, [hslice, hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur; obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    rcases cur with _ | ⟨b0, rest⟩; · exact absurd rfl hcur_ne
    p055_varint_3path hjoin_b6 hcur_ne hcur_le hcur_drop hcur_bnd (
      obtain ⟨hres_n, hflp_n, hfls_n⟩ := herr_dv hdv
      v5_ipm_do prog_steps_block
      p055_tier0_err 4 v1; ipm update ha1024 consuming hsl by forget_sliceRef _ _ _; dsimp only [ptsToU64]
      p055_apply (p055_b74_ok c v1 prev curr paE saE hres_n (by omega) (by omega))
    ) (p055_apply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop)) (
      p055_pack_cur H1 H hr_bnd; p055_apply (hjoin_b10 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop))

/-! ## 7. Non-Empty Entry & Public Exports (`P055`) -/

private local instance instElimBupdP055Store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {ab : AllocaId → BitVec 64}
    {w : ProofLib.V4.MemW} {av vv : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased p055Prog (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (p055Ext onExit pl ctx mcs) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store w av vv :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsStore _ _ _ _ _ w av vv rest env k

private theorem p055_nonempty_b0_ok (pa0 sa0 : Nat) (hbs_ne : c.bs ≠ [])
    (hpa0 : R.recordDecodeP c.bs ≤ pa0) (hsa0 : R.recordDecodeS c.bs ≤ sa0)
    (hflp : R.floorP ≤ pa0 - R.recordDecodeP c.bs) (hfls : R.floorS ≤ sa0 - R.recordDecodeS c.bs) :
    (□ ctx ∗ ((ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa0 sa0) ∗
      ptsToUninit (c.ab 0) 1808)) ⊢
    c.wp 0 [.int .w64 c.sretPtr, .int .w64 c.slicePtr, .int .w64 (BitVec.ofNat 64 c.bs.length)] := by
  have hbs64 := c.hbs64; have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab c.hab_bnd
  dsimp only [P055Ctx.wp]; ipm enter as [pers hctx, [[hsret, [hslice, hheap]], hab0]]
  p055_b0_prologue_pre (c.ab 0)
  ipm have [u1072, u1408] consuming u1072 by Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1072#64) 704 = (ptsToUninit (c.ab 0 + 1072#64) 336 ∗
      ptsToUninit (c.ab 0 + 1408#64) 368))
  p055_mat_l u1072 (c.ab 0 + 1072#64) 336 as t336 ht336
  ipm have h250 borrowing hctx by Entails.trans c.hro (cst16_off250_extract c.hpl)
  rw [cst250_bytes_eq]
  v5_ipm_do prog_steps_block
  ipm have h1056 consuming H1 by Entails.rfl
  ipm have ha0 consuming H11 by Entails.rfl
  ipm have h1040 consuming H111 by Entails.rfl
  ipm have h1032 consuming H1111 by Entails.rfl
  ipm have h1024 consuming H11111 by Entails.rfl
  p055_branch hlen0
  · exfalso; exact hbs_ne (List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs64).mp (by simpa using hlen0)))
  · v5_ipm_do prog_steps_block
    have h1040_w128 : (147573952589676412928#128 : BitVec 128) = (8#64 : BitVec 64) ++ (0#64 : BitVec 64) := by
      decide +kernel
    rw [h1040_w128]
    ipm have [u1040, u1048] consuming h1040 by
      Entails.of_eq (ptsTo_u128_eq_pair64 (c.ab 0 + 1040#64) 0#64 8#64).symm
    ipm have [u1056a, u1064a] consuming h1056 by
      Entails.of_eq (ptsTo_u128_cst250_eq_pair64 (c.ab 0 + 1056#64))
    rw [show (c.ab 0 + 1056#64) + 8#64 = c.ab 0 + 1064#64 by bv_omega,
        show c.ab 0 + 1064#64 = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega,
        show c.ab 0 + 1072#64 = ((c.ab 0 + 1040#64) + 0x18#64) + 8#64 by bv_omega]
    ipm have hcurr0 consuming [u1064a, u1072] by
      p055_pack_opt_none m.Block ((c.ab 0 + 1040#64) + 0x18#64) t336
        (by rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]; exact c.ab0_off (off := 1064) (len := 344) (by omega)) ht336
    have hpr0 := p055_pack_rec_ok m.Block (c.ab 0 + 1040#64) 8#64 0 [] none h1040_368
      (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [↓reduceIte, List.length_nil, emp_sepConj,
      show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 1056#64 by bv_omega] at hpr0
    ipm have hrec0 consuming [u1040, u1048, u1056a, hcurr0] by hpr0
    ipm have hcur0 consuming [H, h1024, h1032] by
      p055_pack_cursor (c.ab0_off (off := 1776) (len := 8) (by omega))
        (c.ab0_off (off := 1024) (len := 16) (by omega)) c.hbnd
    ipm goal apply by p055_outer_loop_b2_ok c (c.bs.length + 1) [] none c.bs pa0 sa0
      hbs_ne (by omega) ⟨Nat.le_refl _, by simp, by simp; exact c.hbs_fc,
        by change 0 + c.bs.length ≤ FILE_CAP; have := c.hbs_fc; omega,
        hpa0, hsa0, hflp, hfls, rfl⟩
    p055_unfold; dsimp only [P055Ctx.cur]; simp only [Nat.sub_self, BitVec.add_zero]; ipm frame

end P055Proofs5

public section

theorem session_record_deserialize_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hEnter : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)) (pc : BitVec 64) (P F : SepProp)
        (post : BitVec 64 → SepProp),
      bs = b0 :: rest → bs.length ≤ FILE_CAP →
      codecPhys ≤ physAvail → codecSlots ≤ slotsAvail →
      (P ⊢ m.Heap physAvail slotsAvail ∗ F) →
      (∀ (R : RecordDeserEnv onExit pl ctx m (physAvail - codecPhys) (slotsAvail - codecSlots))
         (pa0 sa0 : Nat),
        R.recordDecodeP bs ≤ pa0 → R.recordDecodeS bs ≤ sa0 →
        R.floorP ≤ pa0 - R.recordDecodeP bs → R.floorS ≤ sa0 - R.recordDecodeS bs →
        Reaches onExit pc (R.Heap pa0 sa0 ∗ F) post) →
      Reaches onExit pc P post)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  rcases bs with _ | ⟨b0, rest⟩
  · exact p055_empty_atom_ok m sretPtr slicePtr dqSlice physAvail slotsAvail codecPhys codecSlots
      hpl hsess hro hrt
  · apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    refine Reaches.mono_pre (P' :=
      ⌜rb0.x8 = sretPtr ∧ rb0.x0 = slicePtr ∧ rb0.x1 = BitVec.ofNat 64 (b0 :: rest).length ∧
        sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 ∧
        (b0 :: rest).length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (sessDeserStackNeed m) ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice (b0 :: rest) ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [sessionRecordDeserializeSpec, sessDeserStackNeed]; sep_perm) ?_
    refine Reaches.pure_left fun ⟨hsret_eq, hslice_eq, hlen_eq, hsret368, hbnd, hbs_fc, hpa_in, hsa_in⟩ => ?_
    refine hEnter b0 rest (pl.atomAddr sessionRecordDeserializeAtom.id) _ _ _ rfl hbs_fc hpa_in hsa_in
      (by sep_perm) fun R pa0 sa0 hpa0 hsa0 hflp hfls => ?_
    have hok := p055_lift_v5_mod16 m sretPtr slicePtr (b0 :: rest).length True
      (ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice (b0 :: rest) ∗ R.Heap pa0 sa0)
      (p055TailPost m sretPtr slicePtr dqSlice (b0 :: rest) (physAvail - codecPhys) (slotsAvail - codecSlots))
      hpl hsess fun ab hab hab_bnd _ =>
        let c : P055Ctx (ctx := ctx) m R :=
          { ab, hab, hab_bnd, sretPtr, slicePtr, dqSlice, bs := b0 :: rest, hsret368, hbs_fc, hbnd, hpl, halloc, hro, hrt, hm }
        p055_nonempty_b0_ok c pa0 sa0 (List.cons_ne_nil _ _) hpa0 hsa0 hflp hfls
    exact Reaches.mono_pre (by
      dsimp only; rw [pure_eq_emp ⟨hsret_eq, hslice_eq, hlen_eq, trivial⟩, emp_sepConj]; sep_perm)
      (hok rb0 (sessDeserStackNeed m) hsp0 (Nat.le_refl _))

section DeserGenExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
  {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
  (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
  (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
  (hb72_s : mallocSlotsCost 72 ≤ bSlots)
  (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail codecPhys codecSlots : Nat)
  (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
  (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
  (hpl : ProtocolPlacementCore pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include rc hb72_p hb72_s hcp hcs hpl halloc hsess hro hrt hm

theorem session_record_deserialize_gen_atom_ok :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_unified_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots
    (fun _ _ _ _ _ _ _ _ hpa_in hsa_in hex hk =>
      let R := RecordDeserEnv.ofCodecs m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      Reaches.mono_pre (by rw [ofCodecs_Heap]; exact hex)
        (hk R physAvail slotsAvail
          (by rw [ofCodecs_recordDecodeP_eq]; exact Nat.le_trans hcp hpa_in)
          (by rw [ofCodecs_recordDecodeS_eq]; exact Nat.le_trans hcs hsa_in)
          (by rw [ofCodecs_floorP, ofCodecs_recordDecodeP_eq]; exact Nat.sub_le_sub_left hcp physAvail)
          (by rw [ofCodecs_floorS, ofCodecs_recordDecodeS_eq]; exact Nat.sub_le_sub_left hcs slotsAvail)))
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_gen_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_gen_atom_ok m rc hb72_p hb72_s sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end DeserGenExports

theorem recordDecodeGenPhys_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys bs =
      recordDecodePhys bs := by
  have hf : recordFieldGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys =
      recordFieldPhys := by funext st tag wt b; rfl
  unfold recordDecodeGenPhys recordDecodePhys; rw [hf]

theorem recordDecodeGenSlots_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots bs =
      recordDecodeSlots bs := by
  have hf : recordFieldGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots =
      recordFieldSlots := by funext st tag wt b; rfl
  unfold recordDecodeGenSlots recordDecodeSlots; rw [hf]

section DeserExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail codecPhys codecSlots : Nat)
  (hcp : recordDecodePhys bs ≤ codecPhys)
  (hcs : recordDecodeSlots bs ≤ codecSlots)
  (hpl : ProtocolPlacementCore pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hcp hcs hpl halloc hsess hro hrt hm

theorem session_record_deserialize_atom_ok :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_gen_atom_ok m
    (RecordDeserCodecs.ofStateless codecs hpl.runtime hrt hm)
    (fun n => by unfold bytesFieldPhys varintErrPhys; omega)
    (by unfold bytesFieldSlots varintErrSlots; omega)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots
    (by rwa [recordDecodeGenPhys_stateless_eq])
    (by rwa [recordDecodeGenSlots_stateless_eq])
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_atom_ok m codecs sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end DeserExports

end

end LibsignalBinary.Proofs.Protocol.SessionRecord6
