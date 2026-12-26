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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolyDrop
import GeneratedLean.VDec.SpqrV5PolyEncFromPbDecomp

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb`)

ProofLib V5 proof of `poly_encoder_from_pb_tag64_unified_atom_ok`, `poly_encoder_from_pb_tag64_atom_ok`,
and `poly_encoder_from_pb_atom_ok` for `spqr::encoding::polynomial::PolyEncoder::from_pb`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_sepConj
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  optAllocCost unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Poly Point PolyEncoder ProtoPolynomialEncoder PolynomialError u16FromBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  gf16ListLeBytes gf16ListLeBytes_length
  PolyOwn PolySliceOwn PointOwn PointSliceOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGlueProtoPolyEncoderAtom polyEncoderFromPbAtom SpqrPolyExtDeps
  polyErrorByte PolyEncoderErrOwn PolyEncoderResOwn
  gf16ListLeBytes_nil gf16ListLeBytes_cons gf16ListLeBytes_append reclaim_flatVec_buf_gen
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropCodeCtx FlatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn
  cap_ofNat64_eq_zero_iff lsl1_cap_toNat
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16UnifiedSpec drop_glue_poly16_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyDrop (
  dropGlueProtoPolyEncoderUnifiedSpec drop_glue_proto_poly_encoder_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx SpqrFromPbDeps roData_cst16_off180
  encFromPbCallOffsets
  bytesToGF16Val bytesToGF16Val_length bytesToGF16Val_take_step
  decodePbPointsVal decodePbPolysVal polyEncoderFromPbVal polyEncoder_fromPb_eq_ok
  encFromPbPhysCost encFromPbSlotsCost PolyEncFromPbMaxOk
  encFromPbExactCost PolyEncFromPbExactMaxOk
  encFromPbExactCost_le_mallocPhys encFromPbExactCost_le_mallocSlots
  polyEncFromPbExactMaxOk_of_malloc
  PolyEncoderResTag64Own polyEncoderResTag64Own_entails_resOwn
  add_ofNat_bound bv_add_ofNat_add flatVecSliceOwn_append byteVecSliceOwn_append
  flatVecSliceOwn_reloc ZeroHdr24SliceOwn zeroHdr24SliceOwn_to_pointSliceOwn
  pair2_split rev16_pair_be16
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (polyEncoderFromPbStackNeed)
open LibsignalBinary.Generated.Spqr (cst16_off180Atom)
open ProofLib.V4 (
  Val AllocaId BlockId SymId CallConvId CallConv CallConvTable V4Fn V4CallSpec
  wpFnTerm wpBlockTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AtomBlockHint
  arm64V4Arch allocaRes allocaRes_singleton callConvToCallSig?
  checkArm64Atom checkArm64AtomHeader
  checkArm64AtomBlocksSliceNoTpidr checkArm64AtomBlocksSliceNoTpidr_append
  checkArm64Atom_of_header_and_blocksNoTpidr
  fnUsesTlsBase isLiveAtomOffset
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  FrameChunksAbLayout
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
)
open ProofLib.Arm64.V5
open ProofLib.Core.V5
open GeneratedLean.VDec.SpqrV5PolyEncFromPbDecomp (
  spqrPolyEncFromPb_cc spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_hints spqrPolyEncFromPb_l1
)

public section

export LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (polyEncoderFromPbStackNeed)

/-! ## 1. ABI Specifications (`Tag64` & Standard `PolyEncoderResOwn`) -/

/-- Allocator-parametric `Tag64` ABI contract for `PolyEncoder::from_pb`. -/
@[expose] def polyEncoderFromPbTag64UnifiedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbExactCost allocPhys pb
    let costS := encFromPbExactCost allocSlots pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      PolyEncFromPbExactMaxOk maxReq pb ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbExactCost allocPhys pb
    let costS := encFromPbExactCost allocSlots pb
    PolyEncoderResTag64Own block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

/-- Stronger ABI contract for `PolyEncoder::from_pb` preserving the 64-bit discriminant word. -/
@[expose] def polyEncoderFromPbTag64Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    PolyEncoderResTag64Own block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

/-- Rust internal ABI contract for `PolyEncoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyEncoderFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    PolyEncoderResOwn block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

#derive_abi_frames polyEncoderFromPbTag64Spec polyEncoderFromPbSpec

end

/-! ## 2. Dead-Block V5 Certificate & Lowering Bridge (PR #2406) -/

private def isDeadBlockId (i : Nat) : Bool :=
  i == 55 || i == 60 || i == 61 || i == 62 || i == 63 || i == 64

private def spqrPolyEncFromPb_hints_dead : Arm64AtomHints :=
  { spqrPolyEncFromPb_hints with
    callees := spqrPolyEncFromPb_hints.callees.map fun (d : Arm64AtomCalleeDesc) =>
      if d.sym == 5 then { d with stackNeed := 48 } else d,
    blocks := spqrPolyEncFromPb_hints.blocks.zipIdx.map fun ((b : Arm64AtomBlockHint), i) =>
      if isDeadBlockId i then { b with dead := true } else b }

private def spqrPolyEncFromPb_l1_dead : V4Fn :=
  { spqrPolyEncFromPb_l1 with
    blocks := spqrPolyEncFromPb_l1.blocks.zipIdx.map fun (b, i) =>
      if isDeadBlockId i then { b with ops := [], term := .unreachable } else b }

private def spqrPolyEncFromPb_l2_dead : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased spqrPolyEncFromPb_l1_dead {}

private theorem spqrPolyEncFromPb_dead_cc_eq :
    spqrPolyEncFromPb_ccTable.lookup spqrPolyEncFromPb_l1_dead.cc = some spqrPolyEncFromPb_cc := by
  decide

private theorem spqrPolyEncFromPb_dead_hdr_ok :
    checkArm64AtomHeader polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s0 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s1 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 8 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s2 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 16 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s3 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 24 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s4 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 32 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s5 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 40 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s6 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 48 8 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_blk_s7 :
    checkArm64AtomBlocksSliceNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 56 9 = true := by
  decide +kernel

private theorem spqrPolyEncFromPb_dead_atom_ok :
    checkArm64Atom polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead = true := by
  have hlen : spqrPolyEncFromPb_hints_dead.blocks.length = 65 := by decide
  have h01 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 8 8 spqrPolyEncFromPb_dead_blk_s0 spqrPolyEncFromPb_dead_blk_s1
  have h02 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 16 8 h01 spqrPolyEncFromPb_dead_blk_s2
  have h03 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 24 8 h02 spqrPolyEncFromPb_dead_blk_s3
  have h04 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 32 8 h03 spqrPolyEncFromPb_dead_blk_s4
  have h05 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 40 8 h04 spqrPolyEncFromPb_dead_blk_s5
  have h06 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 48 8 h05 spqrPolyEncFromPb_dead_blk_s6
  have h07 := checkArm64AtomBlocksSliceNoTpidr_append polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead 0 56 9 h06 spqrPolyEncFromPb_dead_blk_s7
  exact checkArm64Atom_of_header_and_blocksNoTpidr polyEncoderFromPbAtom spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead spqrPolyEncFromPb_dead_cc_eq spqrPolyEncFromPb_dead_hdr_ok (hlen.symm ▸ h07)

private theorem spqrPolyEncFromPb_dead_no_tls :
    fnUsesTlsBase spqrPolyEncFromPb_l1_dead = false := by
  decide +kernel

private def checkLiveOffsetsInEnc : Bool :=
  polyEncoderFromPbAtom.relocs.all fun r =>
    !(r.kind == .call26 || r.kind == .jump26) ||
    !(spqrPolyEncFromPb_hints_dead.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
    encFromPbCallOffsets.contains r.offset

private theorem checkLiveOffsetsInEnc_ok : checkLiveOffsetsInEnc = true := by
  decide +kernel

private theorem atomLiveVeneers_of_placement {pl : LinkPlacement} {ctx : SepProp}
    (hpl : SpqrPolyFromPbPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded polyEncoderFromPbAtom spqrPolyEncFromPb_hints_dead pl := by
  have h1 : emp ⊢ AtomLiveVeneersLoaded polyEncoderFromPbAtom spqrPolyEncFromPb_hints_dead pl := by
    apply atomLiveVeneersLoaded_of_relocs
    intro r hr hkind hlive
    have hall := checkLiveOffsetsInEnc_ok
    unfold checkLiveOffsetsInEnc at hall
    rw [List.all_eq_true] at hall
    have hr_ok := hall r hr
    have hk_bool : (r.kind == Arm64.Obj.RelocKind.call26 || r.kind == Arm64.Obj.RelocKind.jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have hl_bool : (spqrPolyEncFromPb_hints_dead.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
      rw [List.any_eq_true]
      rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
      exact ⟨b, hb, by simp [hnd, hlo, hhi]⟩
    simp only [hk_bool, hl_bool, Bool.not_true, Bool.false_or] at hr_ok
    exact hpl.ven_enc_from_pb r.offset (List.contains_iff_mem.mp hr_ok)
  exact Entails.trans (by rw [← sepConj_emp ctx]; exact AtomSep.sepConj_elim_right _ _) h1

/-! ### V4 Call Specs & External Environment -/

private def shimV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => emp
  post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝

private def allocV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (physAvail slotsAvail : Nat) :
    V4CallSpec SepProp where
  cc := 2
  pre := fun args => match args with
    | [.int .w64 sz, .int .w64 align] =>
        ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ maxReq ∧ align.toNat ≤ 16 ∧ align.toNat ≤ sz.toNat ∧
          allocPhys sz.toNat ≤ physAvail ∧ allocSlots sz.toNat ≤ slotsAvail⌝ ∗
        Heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 sz, _], [.int .w64 ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sz.toNat ∗ Block ptr sz.toNat ∗
        Heap (physAvail - allocPhys sz.toNat) (slotsAvail - allocSlots sz.toNat)
    | _, _ => ⌜False⌝

private def deallocV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 4
  pre := fun args => match args with
    | [.int .w64 p, _, _] =>
        ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr req ∗ Block ptr req ∗ Heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun _ rets => match rets with | [] => Heap physAvail slotsAvail | _ => ⌜False⌝

private def memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 6
  pre := fun args => match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 r] =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r = dst⌝
    | _, _ => ⌜False⌝

private def dropPoly16V4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (physAvail slotsAvail : Nat) :
    V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 p] =>
        ⌜p = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        FlatVecSliceOwn Block 2 2 basePtr bss ∗ Heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [] => ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail
    | _ => ⌜False⌝

private def dropProtoPbRealV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (physAvail slotsAvail : Nat) :
    V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 p] =>
        ⌜p = pbPtr⌝ ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [] => ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail
    | _ => ⌜False⌝

private def dropProtoPbTailV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (ab : AllocaId → BitVec 64) (pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    |==> (allocaRes spqrPolyEncFromPb_l1_dead.allocas ab ∗
      (dropProtoPbRealV4Spec Heap Block pbPtr pb physAvail slotsAvail).pre args)
  post := (dropProtoPbRealV4Spec Heap Block pbPtr pb physAvail slotsAvail).post

private def encFromPbSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 4 => pl.atomAddr cst16_off180Atom.id
  | 9 => pl.resolveTarget (.atom { unit := "spqr", idx := 463 } 0) 0
  | 11 => pl.resolveTarget (.atom { unit := "spqr", idx := 474 } 0) 0
  | 12 => pl.resolveTarget (.atom { unit := "spqr", idx := 475 } 0) 0
  | _ => 0#64

private def encFromPbEnvCtx (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := encFromPbSymAddr pl
  callConvs := spqrPolyEncFromPb_ccTable
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ spec = shimV4Spec) ∨
    (sym = 1 ∧ ccId = 2 ∧ ∃ pa sa, spec = allocV4Spec Heap Block maxReq allocPhys allocSlots pa sa) ∨
    (sym = 3 ∧ ccId = 4 ∧ ∃ ptr req pa sa, spec = deallocV4Spec Heap Block ptr req pa sa) ∨
    (sym = 5 ∧ ccId = 3 ∧ ∃ pbPtr pb pa sa, spec = dropProtoPbTailV4Spec Heap Block ab pbPtr pb pa sa) ∨
    (sym = 6 ∧ ccId = 3 ∧ ∃ basePtr bss pa sa, spec = dropPoly16V4Spec Heap Block basePtr bss pa sa) ∨
    (sym = 8 ∧ ccId = 6 ∧ ∃ dq srcBs, spec = memcpyUninitV4Spec dq srcBs)
  callsInd := fun _ _ _ => False

private def encFromPbCalleeStack (allocSN deallocSN : Nat) (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 1 => allocSN
  | 3 => deallocSN
  | 5 => 48 + deallocSN
  | 6 => 32 + deallocSN
  | _ => 0

private theorem spqrPolyEncFromPb_hints_dead_callees_eq :
    spqrPolyEncFromPb_hints_dead.callees = [
      { sym := 0, target := .sym rustNoAllocShimSym false, ccId := 1, stackNeed := 0 },
      { sym := 1, target := .sym rustAllocSym false, ccId := 2, stackNeed := 0 },
      { sym := 2, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_" false, ccId := 3, stackNeed := 0 },
      { sym := 3, target := .sym rustDeallocSym false, ccId := 4, stackNeed := 0 },
      { sym := 5, target := .atom { unit := "spqr", idx := 9 } 0, ccId := 3, stackNeed := 48 },
      { sym := 6, target := .atom { unit := "spqr", idx := 2 } 0, ccId := 3, stackNeed := 0 },
      { sym := 7, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, ccId := 5, stackNeed := 0 },
      { sym := 8, target := .sym "memcpy" false, ccId := 6, stackNeed := 0 },
      { sym := 10, target := .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, ccId := 5, stackNeed := 0 }
    ] := rfl

private theorem encFromPb_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (encFromPbEnvCtx pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots)
      spqrPolyEncFromPb_cc (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) .sysv
      (FrameChunksAbLayout 1024 spqrPolyEncFromPb_hints_dead.chunks) spqrPolyEncFromPb_l2_dead := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded polyEncoderFromPbAtom spqrPolyEncFromPb_hints_dead pl :=
    atomLiveVeneers_of_placement hpl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ spqrPolyEncFromPb_cc.preservedLocs := by
    intro l hl
    simp only [Arm64Loc.aapcs64Preserved, spqrPolyEncFromPb_cc, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (encFromPbEnvCtx pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots)
      spqrPolyEncFromPb_cc (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) .sysv
      (FrameChunksAbLayout 1024 spqrPolyEncFromPb_hints_dead.chunks) spqrPolyEncFromPb_l1_dead := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
      onExit polyEncoderFromPbAtom pl ctx spqrPolyEncFromPb_ccTable spqrPolyEncFromPb_cc
      spqrPolyEncFromPb_hints_dead spqrPolyEncFromPb_l1_dead
      (encFromPbEnvCtx pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots)
      (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
      (encFromPbCalleeStack D.A.allocStackNeed D.A.freeStackNeed)
      (hcc := rfl) (hPres := hPres) (hNoTls := spqrPolyEncFromPb_dead_no_tls)
      (hCode := hcode) (hVen := hven) (hChk := spqrPolyEncFromPb_dead_atom_ok)
      (hStackLe := ?_) (hTailStackLe := ?_) (hCalls := ?_) (hTailCalls := ?_)
      (hDataRefs := ?_) (hSyms := ?_)
    · intro d hd hle
      have hmax0 : spqrPolyEncFromPb_hints_dead.maxCalleeStack = 0 := rfl
      rw [hmax0] at hle
      rw [spqrPolyEncFromPb_hints_dead_callees_eq] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [encFromPbCalleeStack, Nat.max_def] at hle ⊢; split <;> omega)
    · intro d hd hle
      have hfs : spqrPolyEncFromPb_hints_dead.frameSize = 1024 := rfl
      have hmax0 : spqrPolyEncFromPb_hints_dead.maxCalleeStack = 0 := rfl
      rw [hfs] at hle ⊢; rw [hmax0] at hle
      rw [spqrPolyEncFromPb_hints_dead_callees_eq] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [encFromPbCalleeStack, Nat.max_def] at hle ⊢; split <;> omega)
    · intro ab desc calleeCc sig spec _ _ hdesc hcc hsig hcall
      rw [spqrPolyEncFromPb_hints_dead_callees_eq] at hdesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdesc
      rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- sym 0: rustNoAllocShimSym
        rcases hcall with ⟨_, _, rfl⟩ | h | h | h | h | h
        · refine ⟨rfl, ?_⟩
          simp only [spqrPolyEncFromPb_ccTable] at hcc
          cases hcc
          dsimp only [encFromPbCalleeStack] at hsig
          have hsigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj hsig.symm
          subst hsigEq
          have hres : pl.resolveTarget (.sym rustNoAllocShimSym false) 0 = pl.symAddr rustNoAllocShimSym := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hres]
          exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) D.shim_ok
        all_goals rcases h with ⟨h0, _⟩; cases h0
      · -- sym 1: rustAllocSym
        rcases hcall with h | ⟨_, _, pa, sa, rfl⟩ | h | h | h | h
        · rcases h with ⟨h0, _⟩; cases h0
        · refine ⟨rfl, ?_⟩
          simp only [spqrPolyEncFromPb_ccTable] at hcc
          cases hcc
          dsimp only [encFromPbCalleeStack] at hsig
          have hsigEq : sig = CallSig.c 2 1 D.A.allocStackNeed .sysv := Option.some.inj hsig.symm
          subst hsigEq
          have hres : pl.resolveTarget (.sym rustAllocSym false) 0 = pl.symAddr rustAllocSym := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hres]
          exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ _ =>
              pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
                pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
            (D.A.alloc_ok pa sa)
        all_goals rcases h with ⟨h0, _⟩; cases h0
      · -- sym 2: grow_one (never called)
        rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
      · -- sym 3: rustDeallocSym
        rcases hcall with h | h | ⟨_, _, ptr, req, pa, sa, rfl⟩ | h | h | h
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · refine ⟨rfl, ?_⟩
          simp only [spqrPolyEncFromPb_ccTable] at hcc
          cases hcc
          dsimp only [encFromPbCalleeStack] at hsig
          have hsigEq : sig = CallSig.c 3 0 D.A.freeStackNeed .sysv := Option.some.inj hsig.symm
          subst hsigEq
          have hres : pl.resolveTarget (.sym rustDeallocSym false) 0 = pl.symAddr rustDeallocSym := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hres]
          exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
            (D.A.dealloc_noRefund_ok ptr req pa sa)
        all_goals rcases h with ⟨h0, _⟩; cases h0
      · -- sym 5: dropGlueProtoPolyEncoderAtom (only tail-called, never Op.call!)
        exfalso
        rename_i hex
        have hno : ∀ b ∈ spqrPolyEncFromPb_l1_dead.blocks, ∀ op ∈ b.ops,
            match op with | .call 5 _ _ => False | _ => True := by
          have : spqrPolyEncFromPb_l1_dead.blocks.all (fun b =>
              b.ops.all (fun op => match op with | .call 5 _ _ => false | _ => true)) = true := by
            decide +kernel
          rw [List.all_eq_true] at this
          intro b hb op hop
          have h1 := List.all_eq_true.mp (this b hb) op hop
          cases op <;> simp_all
          case call sym cc args =>
            by_cases h5 : sym = 5
            · subst h5; simp at h1
            · simp [h5]
        rcases hex with ⟨b, hb, argVars, hop⟩
        exact hno b hb _ hop
      · -- sym 6: dropGluePoly16Atom
        rcases hcall with h | h | h | h | ⟨_, _, basePtr, bss, pa, sa, rfl⟩ | h
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · refine ⟨rfl, ?_⟩
          simp only [spqrPolyEncFromPb_ccTable] at hcc
          cases hcc
          dsimp only [encFromPbCalleeStack] at hsig
          have hsigEq : sig = CallSig.c 1 0 (32 + D.A.freeStackNeed) .sysv := Option.some.inj hsig.symm
          subst hsigEq
          have hres : pl.resolveTarget (.atom { unit := "spqr", idx := 2 } 0) 0 =
              pl.atomAddr dropGluePoly16Atom.id := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
          rw [hres]
          exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
            (drop_glue_poly16_unified_atom_ok D.A.Heap D.A.Block basePtr bss pa sa D.A.freeStackNeed
              hpl.drop_pl hcode_p16 D.A.dealloc_noRefund_ok)
        · rcases h with ⟨h0, _⟩; cases h0
      · -- sym 7: handle_error (never called)
        rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
      · -- sym 8: memcpy
        rcases hcall with h | h | h | h | h | ⟨_, _, dq, srcBs, rfl⟩
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · rcases h with ⟨h0, _⟩; cases h0
        · refine ⟨rfl, ?_⟩
          simp only [spqrPolyEncFromPb_ccTable] at hcc
          cases hcc
          dsimp only [encFromPbCalleeStack] at hsig
          have hsigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj hsig.symm
          subst hsigEq
          have hres : pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hres]
          exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
            (D.memcpy_ok dq srcBs)
      · -- sym 10: panic_bounds_check (never called)
        rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
    · -- hTailCalls: only sym 5 is ever tail-called!
      intro ab desc calleeCc sig spec _ htail hdesc hcc hsig hcall
      have hsym5 : desc.sym = 5 := by
        have honly5 : spqrPolyEncFromPb_l1_dead.blocks.all (fun b =>
            match b.term with | .tailCall s _ _ => s == 5 | _ => true) = true := by
          decide +kernel
        rw [List.all_eq_true] at honly5
        rcases htail with ⟨b, hb, argVars, ht⟩
        have h1 := honly5 b hb
        rw [ht] at h1
        simpa using h1
      rw [spqrPolyEncFromPb_hints_dead_callees_eq] at hdesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdesc
      rcases hdesc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hsym5; decide)
      rcases hcall with h | h | h | ⟨_, _, pbPtr, pb, pa, sa, rfl⟩ | h | h
      · rcases h with ⟨h0, _⟩; cases h0
      · rcases h with ⟨h0, _⟩; cases h0
      · rcases h with ⟨h0, _⟩; cases h0
      · refine ⟨dropProtoPbRealV4Spec D.A.Heap D.A.Block pbPtr pb pa sa,
          fun _ => Entails.rfl, fun _ _ => Entails.rfl, rfl, ?_⟩
        simp only [spqrPolyEncFromPb_ccTable] at hcc
        cases hcc
        dsimp only [encFromPbCalleeStack] at hsig
        have hsigEq : sig = CallSig.c 1 0 (48 + D.A.freeStackNeed) .sysv := Option.some.inj hsig.symm
        subst hsigEq
        have hres : pl.resolveTarget (.atom { unit := "spqr", idx := 9 } 0) 0 =
            pl.atomAddr dropGlueProtoPolyEncoderAtom.id := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
        rw [hres]
        exact fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
          (drop_glue_proto_poly_encoder_unified_atom_ok D.A.Heap D.A.Block pbPtr pb pa sa
            D.A.freeStackNeed hpl.drop_pl hcode_drop_pb D.A.dealloc_noRefund_ok)
      · rcases h with ⟨h0, _⟩; cases h0
      · rcases h with ⟨h0, _⟩; cases h0
    · -- hDataRefs
      intro ab desc _ hdesc
      dsimp only [spqrPolyEncFromPb_hints_dead, spqrPolyEncFromPb_hints] at hdesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdesc
      subst hdesc
      dsimp only [encFromPbEnvCtx, encFromPbSymAddr]
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
    · -- hSyms
      intro ab desc _ hdesc
      dsimp only [spqrPolyEncFromPb_hints_dead, spqrPolyEncFromPb_hints] at hdesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdesc
      rcases hdesc with rfl | rfl | rfl <;> rfl
  exact hL1.of_refines
    (fnHi := spqrPolyEncFromPb_l2_dead) (ctxRef := emp)
    (hPers := ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
    (hAlloc := (ProofLib.V4.L2.raiseFn_meta .erased spqrPolyEncFromPb_l1_dead {}).2.2)
    (hCtx := by rw [← sepConj_emp ctx]; exact AtomSep.sepConj_elim_right _ _)
    (hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
      spqrPolyEncFromPb_l1_dead {} (by intro _ _ h; cases h)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))

/-! ## 3. Pure Helpers & V5 Block/Call Combinators -/

private abbrev encWpBlk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
    {} spqrPolyEncFromPb_l2_dead ab post tailPost (fun out _ => onExit out) bid args

private def UninitSizes (p : BitVec 64) : List Nat → SepProp
  | [] => emp
  | sz :: rest => ptsToUninit p sz ∗ UninitSizes (p + BitVec.ofNat 64 sz) rest

private theorem uninit_to_sizes :
    ∀ (szs : List Nat) (p : BitVec 64), szs.sum < 2 ^ 64 → ptsToUninit p szs.sum = UninitSizes p szs
  | [], _, _ => by simp [UninitSizes, ptsToUninit_zero]
  | sz :: rest, p, h => by
    simp only [List.sum_cons] at h ⊢
    rw [ptsToUninit_add (addr := p) (m := sz) (n := rest.sum) (by omega), uninit_to_sizes rest _ (by omega)]; rfl

private theorem pointSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List Point) (basePtr : BitVec 64) :
    PointSliceOwn block basePtr .full (xs ++ ys) =
      (PointSliceOwn block basePtr .full xs ∗
        PointSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [pointSliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← pointSliceOwn_eq_flatVecSliceOwn, ← pointSliceOwn_eq_flatVecSliceOwn]

private theorem polySliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List Poly) (basePtr : BitVec 64) :
    PolySliceOwn block basePtr .full (xs ++ ys) =
      (PolySliceOwn block basePtr .full xs ∗
        PolySliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [polySliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← polySliceOwn_eq_flatVecSliceOwn, ← polySliceOwn_eq_flatVecSliceOwn]

private theorem fold_enc_err_own (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (hbnd : outPtr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full 2#64 ∗ ptsToU8 (outPtr + 8#64) .full 2#8 ∗
      ptsToUninit (outPtr + 9#64) (0x190 - 9)) ⊢
      PolyEncoderResTag64Own block outPtr (.error .serializationInvalid) := by
  dsimp only [PolyEncoderResTag64Own, PolyEncoderErrOwn, polyErrorByte]
  exact pure_sepConj_intro_left hbnd (by sep_cancel)

private theorem lsr1_eq_half {n : Nat} (hn : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 (2 * n)) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  simp

private theorem take_succ_split_enc {α : Type} {xs : List α} {i : Nat} {x : α} {tail : List α}
    (hi : i ≤ xs.length) (h : xs = xs.take i ++ (x :: tail)) :
    xs = xs.take (i + 1) ++ tail := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have htk : xs.take (i + 1) = xs.take i ++ [x] := by
    conv_lhs => rw [h]
    rw [show i + 1 = (xs.take i).length + 1 by omega, List.take_append,
      List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
  rw [htk, List.append_assoc]; exact h

private theorem rev16_v5_be16 (b0 b1 : BitVec 8) :
    let x := BitVec.truncate 32 (BitVec.zeroExtend 64 (b1 ++ b0))
    BitVec.truncate 16 (((x &&& 0x00ff00ff#32) <<< 8#32) ||| ((x >>> 8#32) &&& 0x00ff00ff#32)) =
      u16FromBeBytes b0 b1 := by
  dsimp only [u16FromBeBytes]; bv_solve

private theorem leBytes64_w64_slice {bs : List (BitVec 8)} {off : Nat} (hb : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hrl := readSlice_length hb
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (h : off + len ≤ bs.length) (hi : i < len) {hi' : i < (readSlice bs off len).length} :
    (readSlice bs off len)[i]'hi' = bs[off + i]'(by omega) := by
  simp only [readSlice, List.getElem_take, List.getElem_drop]

private theorem getElem_writeSlice {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) (hi : i < bs.length)
    {hi' : i < (writeSlice bs off patch).length} :
    (writeSlice bs off patch)[i]'hi' =
      if h1 : i < off then bs[i]
      else if h2 : i < off + patch.length then patch[i - off]'(by omega) else bs[i] := by
  dsimp only [writeSlice] at hi' ⊢
  have h1a := List.getElem_append (l₁ := bs.take off) (l₂ := patch ++ bs.drop (off + patch.length))
    (i := i) (by simp only [List.append_assoc] at hi'; exact hi')
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  have heq_app : (bs.take off ++ patch ++ bs.drop (off + patch.length))[i]'hi' =
      (bs.take off ++ (patch ++ bs.drop (off + patch.length)))[i]'(by
        simpa only [List.append_assoc] using hi') := by congr 1; exact List.append_assoc _ _ _
  rw [heq_app, h1a]; by_cases h1 : i < off
  · have h1' : i < (bs.take off).length := by omega
    simp only [h1, h1', ↓reduceDIte, List.getElem_take]
  · have h1' : ¬ i < (bs.take off).length := by omega
    simp only [h1, h1', ↓reduceDIte, List.getElem_append]; by_cases h2 : i < off + patch.length
    · have h2' : i - (bs.take off).length < patch.length := by omega
      simp only [h2, h2', ↓reduceDIte]; congr 1; omega
    · have h2' : ¬ i - (bs.take off).length < patch.length := by omega
      simp only [h2, h2', ↓reduceDIte, List.getElem_drop]; congr 1; omega

private theorem polys_hdr_shuffle_eq (capW bufPtr lenW : BitVec 64)
    (scratch32 oldSlot24 : List (BitVec 8))
    (hscr : scratch32.length = 32) (hold : oldSlot24.length = 24) :
    let hdrBs := leBytes64 capW ++ leBytes64 bufPtr ++ leBytes64 lenW
    let b8 := (readSlice hdrBs 8 1)[0]'(by
      rw [readSlice_length (show 8 + 1 ≤ (leBytes64 capW ++ leBytes64 bufPtr ++ leBytes64 lenW).length
        by simp)]; decide)
    let s1 := writeSlice scratch32 0 (leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0))
    let s2 := writeSlice s1 7 (leBytes64 (word64OfBytesLE (readSlice hdrBs 16 8) 0))
    let s3 := writeSlice s2 16 (leBytes64 (word64OfBytesLE (readSlice s2 0 8) 0))
    let s4 := writeSlice s3 23 (leBytes64 (word64OfBytesLE (readSlice s2 7 8) 0))
    let d1 := writeSlice oldSlot24 0 (leBytes64 capW)
    let d2 := writeSlice d1 8 [b8]
    let d3 := writeSlice d2 9 (leBytes64 (word64OfBytesLE (readSlice s4 16 8) 0))
    let d4 := writeSlice d3 16 (leBytes64 (word64OfBytesLE (readSlice s4 23 8) 0))
    s4.length = 32 ∧ d4 = hdrBs := by
  intro hdrBs b8 s1 s2 s3 s4 d1 d2 d3 d4
  have hhdr : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
  have hs1 : s1.length = 32 := (writeSlice_length (by rw [hscr]; simp)).trans hscr
  have hs2 : s2.length = 32 := (writeSlice_length (by rw [hs1]; simp)).trans hs1
  have hs3 : s3.length = 32 := (writeSlice_length (by rw [hs2]; simp)).trans hs2
  have hs4 : s4.length = 32 := (writeSlice_length (by rw [hs3]; simp)).trans hs3
  have hd1 : d1.length = 24 := (writeSlice_length (by rw [hold]; simp)).trans hold
  have hd2 : d2.length = 24 := (writeSlice_length (by rw [hd1]; simp)).trans hd1
  have hd3 : d3.length = 24 := (writeSlice_length (by rw [hd2]; simp)).trans hd2
  have hd4 : d4.length = 24 := (writeSlice_length (by rw [hd3]; simp)).trans hd3
  refine ⟨hs4, List.ext_getElem (hd4.trans hhdr.symm) fun i hi _ => ?_⟩
  have hlt : ∀ {bs patch : List (BitVec 8)} {off j : Nat}
      (hw : off + patch.length ≤ bs.length) (h : j < off) {hj' : j < (writeSlice bs off patch).length},
      (writeSlice bs off patch)[j]'hj' = bs[j]'(by omega) :=
    fun hw h _ => by rw [getElem_writeSlice hw (by omega)]; simp only [h, ↓reduceDIte]
  have hmid : ∀ {bs patch : List (BitVec 8)} {off j : Nat}
      (hw : off + patch.length ≤ bs.length) (h1 : ¬ j < off) (h2 : j < off + patch.length)
      {hj' : j < (writeSlice bs off patch).length},
      (writeSlice bs off patch)[j]'hj' = patch[j - off]'(by omega) :=
    fun hw h1 h2 _ => by rw [getElem_writeSlice hw (by omega)]; simp only [h1, h2, ↓reduceDIte]
  dsimp only [d4]; simp only [leBytes64_w64_slice (bs := s4) (off := 23) (by omega)]
  by_cases hi16 : i < 16
  · rw [hlt (by rw [readSlice_length (by omega)]; omega) hi16]
    dsimp only [d3]; simp only [leBytes64_w64_slice (bs := s4) (off := 16) (by omega)]
    by_cases hi9 : i < 9
    · rw [hlt (by rw [readSlice_length (by omega)]; omega) hi9]
      dsimp only [d2]; by_cases hi8 : i < 8
      · rw [hlt (by simp; omega) hi8]; dsimp only [d1]
        rw [hmid (by simp; omega) (by omega) (by simp; omega)]
        have hhdr_elem : hdrBs[i] = (leBytes64 capW)[i]'(by simp; exact hi8) := by
          dsimp only [hdrBs]; rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; exact hi8)]
        simp only [Nat.sub_zero, hhdr_elem]
      · rw [hmid (by simp; omega) hi8 (by simp; omega)]
        have hi_eq8 : i = 8 := by omega
        subst hi_eq8; dsimp only [b8]
        simpa using getElem_readSlice (bs := hdrBs) (off := 8) (len := 1) (i := 0) (by omega) (by decide)
    · rw [hmid (by rw [readSlice_length (by omega)]; omega) hi9
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      dsimp only [s4]; simp only [leBytes64_w64_slice (bs := s2) (off := 7) (by omega)]
      rw [hlt (by rw [readSlice_length (by omega)]; omega) (by omega)]
      dsimp only [s3]; simp only [leBytes64_w64_slice (bs := s2) (off := 0) (by omega)]
      rw [hmid (by rw [readSlice_length (by omega)]; omega) (by omega)
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      dsimp only [s2]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 16) (by omega)]
      rw [hlt (by rw [readSlice_length (by omega)]; omega) (by omega)]
      dsimp only [s1]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 9) (by omega)]
      rw [hmid (by rw [readSlice_length (by omega)]; omega) (by omega)
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      congr 1; omega
  · rw [hmid (by rw [readSlice_length (by omega)]; omega) hi16
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    dsimp only [s4]; simp only [leBytes64_w64_slice (bs := s2) (off := 7) (by omega)]
    rw [hmid (by rw [readSlice_length (by omega)]; omega) (by omega)
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    dsimp only [s2]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 16) (by omega)]
    rw [hmid (by rw [readSlice_length (by omega)]; omega) (by omega)
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    congr 1; omega

private def Cap1Buf (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 2 ≤ 2 ^ 64⌝ ∗ ptsToUninit p 2 ∗ block p 2

private theorem fold_cap1_poly (block : BitVec 64 → Nat → SepProp) (slot p : BitVec 64)
    (hslot : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slot .full 1#64 ∗ ptsToU64 (slot + 8#64) .full p ∗
      ptsToU64 (slot + 16#64) .full 0#64 ∗ Cap1Buf block p) ⊢
      PolyOwn block slot .full { coefficients := [] } := by
  unfold Cap1Buf PolyOwn SpqrFlatVecOwn; rw [gf16ListLeBytes_nil]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 2 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hp_ne, hp_al, hp_bnd⟩
  refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ p)
  simp only [List.length_nil, Nat.zero_div, Nat.zero_mul, Nat.sub_zero, Nat.one_mul,
    BitVec.add_zero, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hslot, trivial, Nat.zero_le 1, by decide, by decide,
    hp_ne, by omega, hp_bnd⟩ ?_
  rw [ptsTo_nil, emp_sepConj]; sep_cancel

private theorem cst16_storeQ_split (addr : BitVec 64) :
    ptsTo addr .full (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full 1#64) := by
  have hlen : (leBytes64 0#64 ++ leBytes64 1#64).length = 16 := rfl
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hlen]), List.drop_zero,
    List.take_of_length_le (by rw [hlen]), ptsTo_append (by simp)]
  rfl

private theorem reclaim_ab_all (ab0 : BitVec 64) :
    (ptsToUninit ab0 56 ∗ ptsToUninit (ab0 + 56#64) 8 ∗ ptsToUninit (ab0 + 64#64) 8 ∗
      ptsToUninit (ab0 + 72#64) 384 ∗ ptsToUninit (ab0 + 456#64) 24 ∗
      ptsToUninit (ab0 + 480#64) 384 ∗ ptsToUninit (ab0 + 864#64) 64) =
      ptsToUninit ab0 928 := by
  rw [show ab0 + 864#64 = (ab0 + 480#64) + 384#64 by bv_solve,
    ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
    show ab0 + 480#64 = (ab0 + 456#64) + 24#64 by bv_solve,
    ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64),
    show ab0 + 456#64 = (ab0 + 72#64) + 384#64 by bv_solve,
    ← ptsToUninit_add (by decide : 384 + 472 ≤ 2 ^ 64),
    show ab0 + 72#64 = (ab0 + 64#64) + 8#64 by bv_solve,
    ← ptsToUninit_add (by decide : 8 + 856 ≤ 2 ^ 64),
    show ab0 + 64#64 = (ab0 + 56#64) + 8#64 by bv_solve,
    ← ptsToUninit_add (by decide : 8 + 864 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 56 + 872 ≤ 2 ^ 64)]

private theorem bupd_u64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := ptsTo_uninit_of_full p (leBytes64 v)

private theorem fold_zslice16 (base : BitVec 64) (hbnd : base.toNat + 384 ≤ 2 ^ 64) :
    ∀ (n : Nat) (off : Nat), off + (n + 1) * 24 ≤ 384 →
      (ptsToU64 (base + BitVec.ofNat 64 off) .full 0#64 ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full 2#64 ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗
        ZeroHdr24SliceOwn (base + BitVec.ofNat 64 (off + 24)) n) ⊢
        ZeroHdr24SliceOwn (base + BitVec.ofNat 64 off) (n + 1) := by
  intro n off ho
  dsimp only [ZeroHdr24SliceOwn]
  simp only [bv_add_ofNat_add]
  exact pure_sepConj_intro_left (add_ofNat_bound (n1 := off) (n2 := 24) (by omega)) (by sep_cancel)

private theorem elim_bupd_ent {P Q : SepProp} [h : AtomSep.IPM.ElimBupd Q] (hP : P ⊢ Q) :
    (|==> P) ⊢ Q := by
  have he : (|==> Q) ⊢ Q := h.elim_bupd
  exact Entails.trans (bupd_mono hP) he

private theorem elim_uninit_ent {addr : BitVec 64} {len : Nat} {R Q : SepProp}
    [h : AtomSep.IPM.ElimUninit Q]
    (hBody : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ Q) :
    (ptsToUninit addr len ∗ R) ⊢ Q := by
  have hm := @AtomSep.IPM.instElimModalPtsToUninitAtomSep addr len Q h
  have he : (ptsToUninit addr len ∗ R) ⊢ Q := by
    have h1 : (∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗ R ⊢ Q := by
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
      rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hbs => hBody bs hbs
    exact Entails.trans (sepConj_mono_left R (Entails.rfl)) (hm.elim_modal h1)
  exact he

private theorem wpOps_store_bupd_elim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {aVar vVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.store w aVar vVar :: rest) env k) :
    (|==> P) ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.store w aVar vVar :: rest) env k := by
  refine Entails.trans (bupd_mono h) ?_
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, arm64V4Arch]
  have h1 : ∀ Q : SepProp, (|==> (emp ∗ |==> Q)) ⊢ emp ∗ |==> Q := fun Q => by
    rw [emp_sepConj, AtomSep.bupd_trans]; exact Entails.rfl
  exact h1 _

private theorem enc_wpOps_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {sym : ProofLib.V4.SymId} {cc : ProofLib.V4.CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls sym cc spec)
    (hPre : P ⊢ spec.pre (ProofLib.V4.envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (ProofLib.V4.envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
        {} ab (fun out _ => onExit out) rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
    (cfg := {}) (ab := ab) (onExit := fun out _ => onExit out) (F := F)
    (hCall := hC) (hPre := hPre) (hCont := hCont)

private theorem enc_call_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hRest : P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call 0 1 [] :: rest) env k := by
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 0 1 shimV4Spec :=
    Or.inl ⟨rfl, rfl, rfl⟩
  exact enc_wpOps_call (F := P) hC (by dsimp only [shimV4Spec]; rw [emp_sepConj]; exact Entails.rfl)
    fun retVals => by
      match retVals with
      | [] => dsimp only [shimV4Spec, List.reverse, List.append]; rw [emp_sepConj]; exact hRest
      | _ :: _ => dsimp only [shimV4Spec]; exact pure_sepConj_elim_left False.elim

private theorem enc_call_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {szVar alVar : ProofLib.V4.VarId}
    {sz align : BitVec 64} {pa sa : Nat} {P F : SepProp}
    (hArgs : ProofLib.V4.envGetList env [szVar, alVar] = [.int .w64 sz, .int .w64 align])
    (hSide : 1 ≤ sz.toNat ∧ sz.toNat ≤ maxReq ∧ align.toNat ≤ 16 ∧ align.toNat ≤ sz.toNat ∧
      allocPhys sz.toNat ≤ pa ∧ allocSlots sz.toNat ≤ sa)
    (hPre : P ⊢ Heap pa sa ∗ F)
    (hRest : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 → ptr.toNat + sz.toNat ≤ 2 ^ 64 →
      (ptsToUninit ptr sz.toNat ∗ Block ptr sz.toNat ∗
        Heap (pa - allocPhys sz.toNat) (sa - allocSlots sz.toNat) ∗ F) ⊢
        wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
          {} ab (fun out _ => onExit out) rest (.int .w64 ptr :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call 1 2 [szVar, alVar] :: rest) env k := by
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 1 2
      (allocV4Spec Heap Block maxReq allocPhys allocSlots pa sa) :=
    Or.inr (Or.inl ⟨rfl, rfl, pa, sa, rfl⟩)
  exact enc_wpOps_call (F := F) hC
    (by
      rw [hArgs]; dsimp only [allocV4Spec]
      exact Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left hSide Entails.rfl)))
    fun retVals => by
      rw [hArgs]
      rcases retVals with _ | ⟨v, _ | ⟨_, _⟩⟩
      · dsimp only [allocV4Spec]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w ptr =>
          cases w with
          | w64 =>
            dsimp only [allocV4Spec, List.reverse, List.append]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
                (ptsToUninit ptr sz.toNat ∗ Block ptr sz.toNat ∗
                  Heap (pa - allocPhys sz.toNat) (sa - allocSlots sz.toNat) ∗ F)) ?_
            exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => hRest ptr h1 h2 h3
          | _ => simp only [allocV4Spec]; exact pure_sepConj_elim_left False.elim
        | _ => simp only [allocV4Spec]; exact pure_sepConj_elim_left False.elim
      · simp only [allocV4Spec]; exact pure_sepConj_elim_left False.elim

private theorem enc_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {pVar szVar alVar : ProofLib.V4.VarId}
    {ptr sz al : BitVec 64} {req pa sa : Nat} {P F : SepProp}
    (hArgs : ProofLib.V4.envGetList env [pVar, szVar, alVar] = [.int .w64 ptr, .int .w64 sz, .int .w64 al])
    (hne : ptr ≠ 0#64)
    (hPre : P ⊢ ptsToUninit ptr req ∗ Block ptr req ∗ Heap pa sa ∗ F)
    (hRest : (Heap pa sa ∗ F) ⊢
      wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
        {} ab (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call 3 4 [pVar, szVar, alVar] :: rest) env k := by
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 3 4
      (deallocV4Spec Heap Block ptr req pa sa) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩))
  exact enc_wpOps_call (F := F) hC
    (by
      rw [hArgs]; dsimp only [deallocV4Spec]
      refine Entails.trans hPre ?_
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ Block ptr req ∗ Heap pa sa) ∗ F) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl))
    fun retVals => by
      rw [hArgs]
      match retVals with
      | [] => dsimp only [deallocV4Spec, List.reverse, List.append]; exact Entails.trans (by sep_perm) hRest
      | _ :: _ => dsimp only [deallocV4Spec]; exact pure_sepConj_elim_left False.elim

private theorem enc_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {dVar sVar nVar : ProofLib.V4.VarId}
    {dst src n : BitVec 64} {nNat : Nat} {dq : Dfrac} {srcBs : List (BitVec 8)} {P F : SepProp}
    (hArgs : ProofLib.V4.envGetList env [dVar, sVar, nVar] = [.int .w64 dst, .int .w64 src, .int .w64 n])
    (hN : n.toNat = nNat)
    (hSide : srcBs.length = nNat ∧ dst.toNat + nNat ≤ 2 ^ 64 ∧ src.toNat + nNat ≤ 2 ^ 64)
    (hPre : P ⊢ ptsToUninit dst nNat ∗ ptsTo src dq srcBs ∗ F)
    (hRest : ∀ r : BitVec 64, r = dst →
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
        wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
          {} ab (fun out _ => onExit out) rest (.int .w64 r :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call 8 6 [dVar, sVar, nVar] :: rest) env k := by
  subst hN
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 8 6
      (memcpyUninitV4Spec dq srcBs) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dq, srcBs, rfl⟩))))
  exact enc_wpOps_call (F := F) hC
    (by
      rw [hArgs]; dsimp only [memcpyUninitV4Spec]
      refine Entails.trans hPre ?_
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs) ∗ F) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left hSide Entails.rfl))
    fun retVals => by
      rw [hArgs]
      rcases retVals with _ | ⟨v, _ | ⟨_, _⟩⟩
      · dsimp only [memcpyUninitV4Spec]; exact pure_sepConj_elim_left False.elim
      · cases v with
        | int w r =>
          cases w with
          | w64 =>
            dsimp only [memcpyUninitV4Spec, List.reverse, List.append]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜r = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F)) ?_
            exact pure_sepConj_elim_left fun hr => hRest r hr
          | _ => simp only [memcpyUninitV4Spec]; exact pure_sepConj_elim_left False.elim
        | _ => simp only [memcpyUninitV4Spec]; exact pure_sepConj_elim_left False.elim
      · simp only [memcpyUninitV4Spec]; exact pure_sepConj_elim_left False.elim

private theorem enc_call_dropPoly16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {pVar : ProofLib.V4.VarId}
    {basePtr : BitVec 64} {bss : List (List (BitVec 8))} {pa sa : Nat} {P F : SepProp}
    (hArgs : ProofLib.V4.envGetList env [pVar] = [.int .w64 basePtr])
    (hSide : basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16)
    (hPre : P ⊢ FlatVecSliceOwn Block 2 2 basePtr bss ∗ Heap pa sa ∗ F)
    (hRest : (ptsToUninit basePtr 384 ∗ Heap pa sa ∗ F) ⊢
      wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
        {} ab (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.call 6 3 [pVar] :: rest) env k := by
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 6 3
      (dropPoly16V4Spec Heap Block basePtr bss pa sa) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, basePtr, bss, pa, sa, rfl⟩))))
  exact enc_wpOps_call (F := F) hC
    (by
      rw [hArgs]; dsimp only [dropPoly16V4Spec]
      refine Entails.trans hPre ?_
      refine Entails.trans (by sep_perm : _ ⊢ (FlatVecSliceOwn Block 2 2 basePtr bss ∗ Heap pa sa) ∗ F) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hSide.1, hSide.2⟩ Entails.rfl))
    fun retVals => by
      rw [hArgs]
      match retVals with
      | [] => dsimp only [dropPoly16V4Spec, List.reverse, List.append]; exact Entails.trans (by sep_perm) hRest
      | _ :: _ => dsimp only [dropPoly16V4Spec]; exact pure_sepConj_elim_left False.elim

/-! ## 4. Shared Exit Blocks (`B52`, `B51`, `B53`, `B58`, `B57`, `B56`, `B59`) -/

private theorem enc_b52_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    ((|==> (ptsToUninit (ab 0) 928 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)) ∗
      PolyEncoderResTag64Own Block outPtr res) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        52 [.int .w64 pbPtr] := by
  prog_enter; prog_steps_block
  have hC : (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab).calls 5 3
      (dropProtoPbTailV4Spec Heap Block ab pbPtr pb remP remS) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pbPtr, pb, remP, remS, rfl⟩)))
  exact ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := arm64V4Arch)
    (F := PolyEncoderResTag64Own Block outPtr res) hC
    (by
      change _ ⊢ (dropProtoPbTailV4Spec Heap Block ab pbPtr pb remP remS).pre _ ∗
        PolyEncoderResTag64Own Block outPtr res
      have hget : ProofLib.V4.envGetList
          [.int .w64 pbPtr, .int .w64 0#64, .int .w64 pbPtr] [0] = [.int .w64 pbPtr] := rfl
      rw [hget]
      dsimp only [dropProtoPbTailV4Spec, dropProtoPbRealV4Spec]
      have hall : spqrPolyEncFromPb_l1_dead.allocas = [{ size := 928, align := 16 }] := rfl
      rw [hall, allocaRes_singleton]
      dsimp only
      refine sepConj_mono_left _ (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 928 ∗ emp) ∗ (ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)) ?_
      refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl)) ?_
      exact sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    fun retVals => by
      change (dropProtoPbTailV4Spec Heap Block ab pbPtr pb remP remS).post _ retVals ∗
        PolyEncoderResTag64Own Block outPtr res ⊢ _
      match retVals with
      | [] =>
        dsimp only [dropProtoPbTailV4Spec, dropProtoPbRealV4Spec]
        refine Entails.trans ?_ (bupd_intro _)
        sep_rw [hHeapMono hp_ge hs_ge]; sep_perm
      | _ :: _ =>
        dsimp only [dropProtoPbTailV4Spec, dropProtoPbRealV4Spec]
        exact pure_sepConj_elim_left False.elim

private theorem enc_b52 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 928 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗
      PolyEncoderResTag64Own Block outPtr res ∗ Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        52 [.int .w64 pbPtr] := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 928 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS) ∗
      PolyEncoderResTag64Own Block outPtr res) ?_
  exact Entails.trans (sepConj_mono_left _ (bupd_intro _))
    (enc_b52_bupd Heap Block maxReq allocPhys allocSlots ab post outPtr pbPtr pb res
      physAvail slotsAvail remP remS hab_bnd hHeapMono hp_ge hs_ge)

private theorem enc_b51 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    (ptsToUninit (ab 0) 928 ∗ ptsToUninit outPtr 0x190 ∗
      ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        51 [.int .w64 outPtr, .int .w64 pbPtr] := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by bv_solve]
  rw [hout_split]
  prog_enter; prog_steps_block
  refine Entails.trans ?_ (enc_b52 Heap Block maxReq allocPhys allocSlots ab post
    outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail physAvail slotsAvail
    hab_bnd hHeapMono (Nat.sub_le _ _) (Nat.sub_le _ _))
  sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm

private theorem enc_b53 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (bss : List (List (BitVec 8)))
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hbss16 : bss.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
      ptsToUninit (ab 0 + 456#64) 24 ∗ FlatVecSliceOwn Block 2 2 (ab 0 + 480#64) bss ∗
      ptsToUninit (ab 0 + 864#64) 64 ∗
      ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        53 [.int .w64 2#64] := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by bv_solve]
  rw [hout_split]
  prog_enter; prog_steps_block
  refine enc_call_dropPoly16 (pa := remP) (sa := remS) rfl
    ⟨add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega), hbss16⟩
    (by sep_perm) ?_
  prog_steps_block
  refine Entails.trans ?_ (enc_b52_bupd Heap Block maxReq allocPhys allocSlots ab post
    outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail remP remS
    hab_bnd hHeapMono hp_ge hs_ge)
  have hu56 := bupd_u64_to_uninit (ab 0 + 56#64) outPtr
  have hu64 := bupd_u64_to_uninit (ab 0 + 64#64) pbPtr
  refine Entails.trans (by sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 56#64) .full outPtr ∗ ptsToU64 (ab 0 + 64#64) .full pbPtr ∗
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 24 ∗
        ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 64 ∗
        ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)) ∗
      PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid)) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono hu56 (sepConj_mono hu64 (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [← reclaim_ab_all (ab 0)]; sep_perm

private theorem enc_b58 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (bss : List (List (BitVec 8)))
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hbss16 : bss.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
      ptsToUninit (ab 0 + 456#64) 24 ∗ FlatVecSliceOwn Block 2 2 (ab 0 + 480#64) bss ∗
      ptsToUninit (ab 0 + 864#64) 64 ∗
      ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        58 [.int .w64 pbPtr] := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by bv_solve]
  rw [hout_split]
  prog_enter; prog_steps_block
  refine enc_call_dropPoly16 (pa := remP) (sa := remS) rfl
    ⟨add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega), hbss16⟩
    (by sep_perm) ?_
  prog_steps_block
  refine Entails.trans ?_ (enc_b52_bupd Heap Block maxReq allocPhys allocSlots ab post
    outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail remP remS
    hab_bnd hHeapMono hp_ge hs_ge)
  have hu56 := bupd_u64_to_uninit (ab 0 + 56#64) outPtr
  refine Entails.trans (by sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 24 ∗ ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 64 ∗
        ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)) ∗
      PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid)) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono hu56 (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← reclaim_ab_all (ab 0)]; sep_perm

private theorem enc_b57 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr tagW : BitVec 64) (pb : ProtoPolynomialEncoder) (enc : PolyEncoder)
    (hdrBs : List (BitVec 8)) (H pbRest : SepProp)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 384)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hfold_enc : ∀ pad1 : List (BitVec 8), pad1.length = 4 →
      (ptsToU64 outPtr .full tagW ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H ∗
        ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗ ptsTo (outPtr + 0x18c#64) .full pad1) ⊢
        PolyEncoderResTag64Own Block outPtr (.ok enc))
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (|==> (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsTo (ab 0 + 72#64) .full hdrBs ∗
      ptsToUninit (ab 0 + 456#64) 472 ∗
      ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ H ∗
      Heap remP remS)) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.ok enc) ∗ ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        57 [.int .w64 tagW, .int .w64 pbPtr] := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 384 ∗
        ptsToUninit (outPtr + 0x188#64) 4 ∗ ptsToUninit (outPtr + 0x18c#64) 4) := by
    change ptsToUninit outPtr (8 + (384 + (4 + 4))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 384#64 = outPtr + 0x188#64 by bv_solve,
      show outPtr + 0x188#64 + 4#64 = outPtr + 0x18c#64 by bv_solve]
  rw [hout_split]
  prog_enter; prog_steps_block 1
  refine elim_bupd_ent ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 0x18c#64) 4 ∗ _)
    (elim_uninit_ent fun pad1 hpad1 => ?_)
  prog_steps_block
  refine enc_call_memcpy (dq := .full) rfl rfl
    ⟨hhdr_len, add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 384) (by omega)⟩
    (by sep_perm) fun _ _ => ?_
  prog_steps_block
  refine Entails.trans ?_ (enc_b52_bupd Heap Block maxReq allocPhys allocSlots ab post
    outPtr pbPtr pb (.ok enc) physAvail slotsAvail remP remS hab_bnd hHeapMono hp_ge hs_ge)
  have hu56 := bupd_u64_to_uninit (ab 0 + 56#64) outPtr
  have hu72 : ptsTo (ab 0 + 72#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 72#64) 384 := by
    simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 72#64) hdrBs
  have hmerge : (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
      ptsToUninit (ab 0 + 456#64) 472) = ptsToUninit (ab 0) 928 := by
    rw [show ab 0 + 456#64 = (ab 0 + 72#64) + 384#64 by bv_solve,
      ← ptsToUninit_add (by decide : 384 + 472 ≤ 2 ^ 64),
      show ab 0 + 72#64 = (ab 0 + 64#64) + 8#64 by bv_solve,
      ← ptsToUninit_add (by decide : 8 + 856 ≤ 2 ^ 64),
      show ab 0 + 64#64 = (ab 0 + 56#64) + 8#64 by bv_solve,
      ← ptsToUninit_add (by decide : 8 + 864 ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 56 + 872 ≤ 2 ^ 64)]
  have hpb_enc : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
      ptsToU64 outPtr .full tagW ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H ∗
      ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗ ptsTo (outPtr + 0x18c#64) .full pad1) ⊢
      (ProtoPolyEncoderOwn Block pbPtr .full pb ∗ PolyEncoderResTag64Own Block outPtr (.ok enc)) := by
    sep_rw [hrepack_pb, hfold_enc pad1 hpad1]; sep_perm
  dsimp only [Val.encodeLE]
  refine Entails.trans (by sep_rw [hpb_enc]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 56#64) .full outPtr ∗ ptsTo (ab 0 + 72#64) .full hdrBs ∗
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 456#64) 472 ∗
        ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)) ∗
      PolyEncoderResTag64Own Block outPtr (.ok enc)) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono hu56 (sepConj_mono hu72 (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [← hmerge]; sep_perm

private theorem enc_b56 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (polys : List Poly)
    (pbRest : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpolys16 : polys.length = 16)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
      ptsToUninit (ab 0 + 456#64) 24 ∗ PolySliceOwn Block (ab 0 + 480#64) .full polys ∗
      ptsToUninit (ab 0 + 864#64) 64 ∗
      ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
      Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.ok { idx := pb.idx, s := .polys polys }) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        56 [] := by
  have hreloc : PolySliceOwn Block (ab 0 + 480#64) .full polys ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 384 ∧ (∀ dst : BitVec 64, dst.toNat + 384 ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ PolySliceOwn Block dst .full polys)⌝ ∗
        ptsTo (ab 0 + 480#64) .full hdrBs ∗ H := by
    rw [polySliceOwn_eq_flatVecSliceOwn]
    simpa [hpolys16, polySliceOwn_eq_flatVecSliceOwn] using
      flatVecSliceOwn_reloc (block := Block) (elemSize := 2) (elemAlign := 2)
        (polys.map fun p => gf16ListLeBytes p.coefficients) (ab 0 + 480#64)
        (by rw [List.length_map, hpolys16]; exact add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega))
  refine Entails.trans (by sep_perm : _ ⊢ PolySliceOwn Block (ab 0 + 480#64) .full polys ∗ _) ?_
  refine Entails.trans (sepConj_mono hreloc Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hhdr_len, hrec⟩ => ?_
  prog_enter; prog_steps_block
  refine enc_call_memcpy (dq := .full) rfl rfl
    ⟨hhdr_len, add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 384) (by omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega)⟩
    (by sep_perm) fun _ _ => ?_
  prog_steps_block
  have hu64 := bupd_u64_to_uninit (ab 0 + 64#64) pbPtr
  have hu480 : ptsTo (ab 0 + 480#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 480#64) 384 := by
    simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 480#64) hdrBs
  have hmerge472 : (ptsToUninit (ab 0 + 456#64) 24 ∗ ptsToUninit (ab 0 + 480#64) 384 ∗
      ptsToUninit (ab 0 + 864#64) 64) = ptsToUninit (ab 0 + 456#64) 472 := by
    rw [show ab 0 + 864#64 = (ab 0 + 480#64) + 384#64 by bv_solve,
      ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
      show ab 0 + 480#64 = (ab 0 + 456#64) + 24#64 by bv_solve,
      ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64)]
  refine Entails.trans ?_ (enc_b57 Heap Block maxReq allocPhys allocSlots ab post outPtr pbPtr 1#64 pb
      { idx := pb.idx, s := .polys polys } hdrBs H pbRest physAvail slotsAvail remP remS
      hab_bnd hout_bnd hhdr_len hrepack_pb
      (fun pad1 hpad1 => by
        dsimp only [PolyEncoderResTag64Own]
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗
          ptsTo (outPtr + 0x18c#64) .full pad1 ∗ (ptsToU64 outPtr .full 1#64 ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpolys16 ?_))
        have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega))
        sep_rw [hr]; sep_perm)
      hHeapMono hp_ge hs_ge)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 64#64) .full pbPtr ∗
    ptsTo (ab 0 + 480#64) .full hdrBs ∗ _) ?_
  refine Entails.trans (sepConj_mono hu64 (sepConj_mono hu480 (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [← hmerge472]; sep_perm

private theorem enc_b59 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (pts : List Point)
    (pbRest : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpts16 : pts.length = 16)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
      ptsToUninit (ab 0 + 456#64) 24 ∗ PointSliceOwn Block (ab 0 + 480#64) .full pts ∗
      ptsToUninit (ab 0 + 864#64) 64 ∗
      ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
      Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr (.ok { idx := pb.idx, s := .points pts }) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        59 [.int .w64 pbPtr] := by
  have hreloc : PointSliceOwn Block (ab 0 + 480#64) .full pts ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 384 ∧ (∀ dst : BitVec 64, dst.toNat + 384 ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ PointSliceOwn Block dst .full pts)⌝ ∗
        ptsTo (ab 0 + 480#64) .full hdrBs ∗ H := by
    rw [pointSliceOwn_eq_flatVecSliceOwn]
    simpa [hpts16, pointSliceOwn_eq_flatVecSliceOwn] using
      flatVecSliceOwn_reloc (block := Block) (elemSize := 2) (elemAlign := 2)
        (pts.map fun p => gf16ListLeBytes p.value) (ab 0 + 480#64)
        (by rw [List.length_map, hpts16]; exact add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega))
  refine Entails.trans (by sep_perm : _ ⊢ PointSliceOwn Block (ab 0 + 480#64) .full pts ∗ _) ?_
  refine Entails.trans (sepConj_mono hreloc Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hhdr_len, hrec⟩ => ?_
  prog_enter; prog_steps_block
  refine enc_call_memcpy (dq := .full) rfl rfl
    ⟨hhdr_len, add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 384) (by omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega)⟩
    (by sep_perm) fun _ _ => ?_
  prog_steps_block
  have hu480 : ptsTo (ab 0 + 480#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 480#64) 384 := by
    simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 480#64) hdrBs
  have hmerge472 : (ptsToUninit (ab 0 + 456#64) 24 ∗ ptsToUninit (ab 0 + 480#64) 384 ∗
      ptsToUninit (ab 0 + 864#64) 64) = ptsToUninit (ab 0 + 456#64) 472 := by
    rw [show ab 0 + 864#64 = (ab 0 + 480#64) + 384#64 by bv_solve,
      ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
      show ab 0 + 480#64 = (ab 0 + 456#64) + 24#64 by bv_solve,
      ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64)]
  refine Entails.trans ?_ (enc_b57 Heap Block maxReq allocPhys allocSlots ab post outPtr pbPtr 0#64 pb
      { idx := pb.idx, s := .points pts } hdrBs H pbRest physAvail slotsAvail remP remS
      hab_bnd hout_bnd hhdr_len hrepack_pb
      (fun pad1 hpad1 => by
        dsimp only [PolyEncoderResTag64Own]
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗
          ptsTo (outPtr + 0x18c#64) .full pad1 ∗ (ptsToU64 outPtr .full 0#64 ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpts16 ?_))
        have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega))
        sep_rw [hr]; sep_perm)
      hHeapMono hp_ge hs_ge)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 480#64) .full hdrBs ∗ _) ?_
  refine Entails.trans (sepConj_mono hu480 (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← hmerge472]; sep_perm

/-! ## 5. Points Arm (`B3`, `B11..B13→B10→B15`, `B17`, `B4..B20→B58/B59`) -/

private theorem ptsTo_v128_split (a lo hi : BitVec 64) (v : BitVec 128)
    (hv : Val.encodeLE .w128 (.v128 v) = leBytes64 lo ++ leBytes64 hi) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) =
      (ptsToU64 a .full lo ∗ ptsToU64 (a + 8#64) .full hi) := by
  rw [hv, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]; rfl

private theorem encodeLE_decodeLE_pair64 (lo hi : BitVec 64) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 lo ++ leBytes64 hi)) =
      leBytes64 lo ++ leBytes64 hi := by
  dsimp only [Val.encodeLE, Val.decodeLE]
  have hl : (leBytes64 lo ++ leBytes64 hi).length = 16 := by simp
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hl]), List.drop_zero,
    List.take_of_length_le (by rw [hl])]

private theorem b3_split_384 (base : BitVec 64) :
    ptsToUninit (base + 480#64) 384 =
      (ptsToUninit (base + 480#64) 16 ∗ ptsToUninit (base + 496#64) 16 ∗
       ptsToUninit (base + 512#64) 8 ∗ ptsToUninit (base + 520#64) 8 ∗
       ptsToUninit (base + 528#64) 16 ∗ ptsToUninit (base + 544#64) 8 ∗ ptsToUninit (base + 552#64) 8 ∗
       ptsToUninit (base + 560#64) 8 ∗ ptsToUninit (base + 568#64) 8 ∗
       ptsToUninit (base + 576#64) 16 ∗ ptsToUninit (base + 592#64) 8 ∗ ptsToUninit (base + 600#64) 8 ∗
       ptsToUninit (base + 608#64) 8 ∗ ptsToUninit (base + 616#64) 8 ∗
       ptsToUninit (base + 624#64) 16 ∗ ptsToUninit (base + 640#64) 8 ∗ ptsToUninit (base + 648#64) 8 ∗
       ptsToUninit (base + 656#64) 8 ∗ ptsToUninit (base + 664#64) 8 ∗
       ptsToUninit (base + 672#64) 16 ∗ ptsToUninit (base + 688#64) 16 ∗
       ptsToUninit (base + 704#64) 8 ∗ ptsToUninit (base + 712#64) 8 ∗
       ptsToUninit (base + 720#64) 16 ∗ ptsToUninit (base + 736#64) 16 ∗
       ptsToUninit (base + 752#64) 8 ∗ ptsToUninit (base + 760#64) 8 ∗
       ptsToUninit (base + 768#64) 16 ∗ ptsToUninit (base + 784#64) 16 ∗
       ptsToUninit (base + 800#64) 8 ∗ ptsToUninit (base + 808#64) 8 ∗
       ptsToUninit (base + 816#64) 16 ∗ ptsToUninit (base + 832#64) 16 ∗
       ptsToUninit (base + 848#64) 16) := by
  have hstep : ∀ (off m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
        (ptsToUninit (base + BitVec.ofNat 64 off) m ∗ ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
    intro off m n h
    rw [ptsToUninit_add h, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := hstep 480 16 368 (by decide); have h2 := hstep 496 16 352 (by decide)
  have h3 := hstep 512 8 344 (by decide); have h4 := hstep 520 8 336 (by decide)
  have h5 := hstep 528 16 320 (by decide); have h6 := hstep 544 8 312 (by decide)
  have h7 := hstep 552 8 304 (by decide); have h8 := hstep 560 8 296 (by decide)
  have h9 := hstep 568 8 288 (by decide); have h10 := hstep 576 16 272 (by decide)
  have h11 := hstep 592 8 264 (by decide); have h12 := hstep 600 8 256 (by decide)
  have h13 := hstep 608 8 248 (by decide); have h14 := hstep 616 8 240 (by decide)
  have h15 := hstep 624 16 224 (by decide); have h16 := hstep 640 8 216 (by decide)
  have h17 := hstep 648 8 208 (by decide); have h18 := hstep 656 8 200 (by decide)
  have h19 := hstep 664 8 192 (by decide); have h20 := hstep 672 16 176 (by decide)
  have h21 := hstep 688 16 160 (by decide); have h22 := hstep 704 8 152 (by decide)
  have h23 := hstep 712 8 144 (by decide); have h24 := hstep 720 16 128 (by decide)
  have h25 := hstep 736 16 112 (by decide); have h26 := hstep 752 8 104 (by decide)
  have h27 := hstep 760 8 96 (by decide); have h28 := hstep 768 16 80 (by decide)
  have h29 := hstep 784 16 64 (by decide); have h30 := hstep 800 8 56 (by decide)
  have h31 := hstep 808 8 48 (by decide); have h32 := hstep 816 16 32 (by decide)
  have h33 := hstep 832 16 16 (by decide)
  dsimp only [BitVec.ofNat] at *
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33]

private theorem enc_b3_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (outPtr pbPtr ptsOuterBuf : BitVec 64) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64)
    (hnext : ∀ u : BitVec 64,
      (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 24 ∗ ZeroHdr24SliceOwn (ab 0 + 480#64) 16 ∗
        ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          4 [.int .w64 pbPtr, .int .w64 2#64, .int .w64 24#64, .int .w64 u, .int .w64 0#64, .int .w64 ptsOuterBuf]) :
    (ptsToUninit (ab 0) 928 ∗ ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗ R) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
        3 [.int .w64 outPtr, .int .w64 pbPtr] := by
  have hab_split : ptsToUninit (ab 0) 928 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
        ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 24 ∗
        ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 64) :=
    (reclaim_ab_all (ab 0)).symm
  rw [hab_split, b3_split_384 (ab 0)]
  prog_enter
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun uVal huTy => ?_
  cases uVal with
  | int w u =>
    cases w with
    | w64 =>
      prog_steps_block
      refine Entails.trans ?_ (hnext u)
      have hv0 : ∀ a : BitVec 64, ptsTo a .full (Val.encodeLE .w128 (.v128 0#128)) =
          (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 0#64) := fun a =>
        ptsTo_v128_split a 0#64 0#64 0#128 (by decide)
      have hv02 : ∀ a : BitVec 64,
          ptsTo a .full (Val.encodeLE .w128 (.v128 0x20000000000000000#128)) =
          (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 2#64) := fun a =>
        ptsTo_v128_split a 0#64 2#64 0x20000000000000000#128 (by decide)
      have hv20 : ∀ a : BitVec 64, ptsTo a .full (Val.encodeLE .w128 (.v128 2#128)) =
          (ptsToU64 a .full 2#64 ∗ ptsToU64 (a + 8#64) .full 0#64) := fun a =>
        ptsTo_v128_split a 2#64 0#64 2#128 (by decide)
      rw [hv0, hv0, hv0, hv0, hv0, hv02, hv02, hv02, hv02, hv02, hv02, hv02, hv02, hv20]
      dsimp only [Val.encodeLE, Val.as64]
      simp only [BitVec.add_assoc,
        show (480#64 : BitVec 64) + 8#64 = 488#64 from rfl,
        show (496#64 : BitVec 64) + 8#64 = 504#64 from rfl,
        show (528#64 : BitVec 64) + 8#64 = 536#64 from rfl,
        show (576#64 : BitVec 64) + 8#64 = 584#64 from rfl,
        show (624#64 : BitVec 64) + 8#64 = 632#64 from rfl,
        show (672#64 : BitVec 64) + 8#64 = 680#64 from rfl,
        show (688#64 : BitVec 64) + 8#64 = 696#64 from rfl,
        show (720#64 : BitVec 64) + 8#64 = 728#64 from rfl,
        show (736#64 : BitVec 64) + 8#64 = 744#64 from rfl,
        show (768#64 : BitVec 64) + 8#64 = 776#64 from rfl,
        show (784#64 : BitVec 64) + 8#64 = 792#64 from rfl,
        show (816#64 : BitVec 64) + 8#64 = 824#64 from rfl,
        show (832#64 : BitVec 64) + 8#64 = 840#64 from rfl,
        show (848#64 : BitVec 64) + 8#64 = 856#64 from rfl]
      have hfz : ∀ (n off : Nat), off + (n + 1) * 24 ≤ 384 →
          (ptsToU64 (ab 0 + BitVec.ofNat 64 (480 + off)) .full 0#64 ∗
            ptsToU64 (ab 0 + BitVec.ofNat 64 (480 + off + 8)) .full 2#64 ∗
            ptsToU64 (ab 0 + BitVec.ofNat 64 (480 + off + 16)) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 (480 + off + 24)) n) ⊢
            ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 (480 + off)) (n + 1) := by
        intro n off ho
        have h := fold_zslice16 (ab 0 + 480#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 480) (n2 := 384) (by omega)) n off ho
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using h
      have hz0 : (ptsToU64 (ab 0 + 840#64) .full 0#64 ∗ ptsToU64 (ab 0 + 848#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 856#64) .full 0#64) ⊢ ZeroHdr24SliceOwn (ab 0 + 840#64) 1 := by
        have h := hfz 0 360 (by decide)
        dsimp only [ZeroHdr24SliceOwn] at h
        rw [sepConj_emp] at h; exact h
      have hz1 := hfz 1 336 (by decide); have hz2 := hfz 2 312 (by decide)
      have hz3 := hfz 3 288 (by decide); have hz4 := hfz 4 264 (by decide)
      have hz5 := hfz 5 240 (by decide); have hz6 := hfz 6 216 (by decide)
      have hz7 := hfz 7 192 (by decide); have hz8 := hfz 8 168 (by decide)
      have hz9 := hfz 9 144 (by decide); have hz10 := hfz 10 120 (by decide)
      have hz11 := hfz 11 96 (by decide); have hz12 := hfz 12 72 (by decide)
      have hz13 := hfz 13 48 (by decide); have hz14 := hfz 14 24 (by decide)
      have hz15 := hfz 15 0 (by decide)
      dsimp only [BitVec.ofNat] at hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11 hz12 hz13 hz14 hz15
      sep_rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15]
      sep_perm
    | _ => cases huTy
  | _ => cases huTy

private theorem enc_pts_inner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (inSlot srcBuf newBuf iWord ptsOuterBuf pbPtr : BitVec 64)
    (pts_i : List (BitVec 8)) (k_tot : Nat)
    (hlen : pts_i.length = 2 * k_tot) (hk_lt63 : 4 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (hnew_bnd : newBuf.toNat + 4 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (R : SepProp),
      k + (rem + 1) = k_tot →
      ((ptsToU64 (inSlot + 8#64) .full srcBuf ∗
        ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
        ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 k_tot) ∗
        ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (gf16ListLeBytes (bytesToGF16Val (pts_i.drop (2 * k)))) ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot) ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          15 [.int .w64 2#64, .int .w64 newBuf, .int .w64 iWord, .int .w64 ptsOuterBuf, .int .w64 pbPtr]) →
      (ptsToU64 (inSlot + 8#64) .full srcBuf ∗
        ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
        ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
        ptsToU64 (ab 0 + 472#64) .full lenWord ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot) ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          11 [.int .w64 newBuf, .int .w64 2#64, .int .w64 (BitVec.ofNat 64 (2 * k)),
              .int .w64 inSlot, .int .w64 newBuf, .int .w64 iWord, .int .w64 ptsOuterBuf,
              .int .w64 (BitVec.ofNat 64 (k + 1)), .int .w64 pbPtr,
              .int .w64 (BitVec.ofNat 64 (2 * k_tot))]
  | rem, k, lenWord, R, hkr, hcont => by
    have hdrop_len : (pts_i.drop (2 * k)).length = 2 * (rem + 1) := by
      rw [List.length_drop, hlen]; omega
    obtain ⟨b0, b1, rest, hdrop_eq⟩ : ∃ b0 b1 rest, pts_i.drop (2 * k) = b0 :: b1 :: rest := by
      cases hd : pts_i.drop (2 * k) with
      | nil => simp [hd] at hdrop_len
      | cons a l =>
        cases l with
        | nil => simp [hd] at hdrop_len; omega
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    have hrest_eq : rest = pts_i.drop (2 * (k + 1)) := by
      have h1 : (pts_i.drop (2 * k)).drop 2 = pts_i.drop (2 * (k + 1)) := by
        rw [List.drop_drop, show 2 * k + 2 = 2 * (k + 1) by omega]
      rw [hdrop_eq] at h1; exact h1
    have hsrc_split : ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * (k + 1))) .full rest) := by
      rw [hdrop_eq, pair2_split _ b0 b1 rest (by
            rw [← hdrop_eq, hdrop_len]; exact add_ofNat_bound (n1 := 2 * k) (n2 := 2 * (rem + 1)) (by omega)),
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hdst_split : ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) 2 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) (2 * rem)) := by
      rw [show 2 * (rem + 1) = 2 + 2 * rem by omega,
        ptsToUninit_add (by omega), bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hgf_eq : gf16ListLeBytes (bytesToGF16Val (pts_i.drop (2 * k))) =
        leBytes16 (u16FromBeBytes b0 b1) ++ gf16ListLeBytes (bytesToGF16Val rest) := by
      rw [hdrop_eq, bytesToGF16Val, gf16ListLeBytes_cons]; rfl
    have hdst_merge : (ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗
        ptsTo (newBuf + BitVec.ofNat 64 (2 * (k + 1))) .full (gf16ListLeBytes (bytesToGF16Val rest))) =
        ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (gf16ListLeBytes (bytesToGF16Val (pts_i.drop (2 * k)))) := by
      have hrl : (gf16ListLeBytes (bytesToGF16Val rest)).length = 2 * rem := by
        rw [gf16ListLeBytes_length, bytesToGF16Val_length rest (by have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega)]
        have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega
      rw [hgf_eq, ptsTo_append (by rw [show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl, hrl]; omega),
        show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl,
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    -- B11 -> B12
    prog_enter; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
    -- B12 -> B13
    prog_enter; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
    -- B13 -> B10
    rw [hsrc_split, hdst_split]
    prog_enter; prog_steps_block
    prog_branch_true by
      have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      rw [hsub]
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    -- B10 -> (B15 | B11)
    prog_enter; prog_steps_block
    have hadd2 : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
    have hadd1 : BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [hadd2, hadd1]
    dsimp only [Val.encodeLE, Val.as64, Val.asInt]
    simp only [↓reduceDIte]
    rw [show BitVec.truncate 16
        ((BitVec.truncate 32 (BitVec.zeroExtend 64 (b1 ++ b0)) &&& 16711935#32) <<< 8 |||
          BitVec.truncate 32 (BitVec.zeroExtend 64 (b1 ++ b0)) >>> 8 &&& 16711935#32) =
        u16FromBeBytes b0 b1 from rev16_v5_be16 b0 b1]
    cases rem with
    | zero =>
      have hk1 : k + 1 = k_tot := by omega
      have hrest_nil : rest = [] := by
        have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; exact this
      prog_branch_true by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
      rw [hk1]
      refine Entails.trans ?_ hcont
      rw [hrest_nil, show bytesToGF16Val [] = [] from rfl, gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp] at hdst_merge
      rw [hrest_nil, ptsTo_nil, sepConj_emp] at hsrc_split
      rw [hrest_nil, ptsTo_nil, sepConj_emp, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
      rw [← hsrc_split, ← hdst_merge]; sep_perm
    | succ r' =>
      prog_branch_false by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
      have hih := enc_pts_inner Heap Block maxReq allocPhys allocSlots ab post tailPost
        inSlot srcBuf newBuf iWord ptsOuterBuf pbPtr pts_i k_tot
        hlen hk_lt63 hsrc_bnd hnew_bnd r' (k + 1) (BitVec.ofNat 64 (k + 1))
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗ R)
        (by omega)
        (Entails.trans (by rw [← hrest_eq, hsrc_split, ← hdst_merge]; sep_perm) hcont)
      refine Entails.trans ?_ hih
      rw [← hrest_eq]; sep_perm

private theorem enc_pts_b17 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (u pbPtr ptsOuterBuf : BitVec 64) (i rem : Nat) (pts_i : List (BitVec 8)) (R : SepProp)
    (hslot24 : (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64)
    (hir : i + (rem + 1) = 16)
    (hnext : ∀ (r' : Nat), rem = r' + 1 →
      (ptsToUninit (ab 0 + 456#64) 24 ∗
        PointOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full { value := bytesToGF16Val pts_i } ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          4 [.int .w64 pbPtr, .int .w64 2#64, .int .w64 24#64, .int .w64 u,
             .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 ptsOuterBuf])
    (hdone : rem = 0 →
      (ptsToUninit (ab 0 + 456#64) 24 ∗
        PointOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full { value := bytesToGF16Val pts_i } ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          59 [.int .w64 pbPtr]) :
    (PointOwn Block (ab 0 + 456#64) .full { value := bytesToGF16Val pts_i } ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗ R) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
        17 [.int .w64 2#64, .int .w64 24#64, .int .w64 u, .int .w64 (BitVec.ofNat 64 i),
            .int .w64 ptsOuterBuf, .int .w64 pbPtr,
            .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24))] := by
  unfold PointOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pBuf => ?_
  dsimp only; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hp_even, hp_le0, hp_cap63, hp_req63, hp_ne, hp_al, hp_bnd⟩ => ?_
  simp only [↓reduceIte]
  have hpair_src : (ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 456#64 + 8#64) .full pBuf) =
      ptsTo (ab 0 + 456#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  have hpair_dst : (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64) =
      ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes64 0#64 ++ leBytes64 2#64) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  have hlen_off : ab 0 + 456#64 + 16#64 = ab 0 + 472#64 := by bv_solve
  have h201 : ab 0 + 201#64 + 0xff#64 = ab 0 + 456#64 := by bv_solve
  rw [hlen_off]
  refine Entails.trans (by sep_rw [Entails.of_eq hpair_src, Entails.of_eq hpair_dst]; sep_perm :
    _ ⊢ ptsTo (ab 0 + 456#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) ∗
        ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
        ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2)) ∗
        ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
        (if pCap = 0 then emp else
          ptsTo pBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
          (ptsToUninit (pBuf + BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2 * 2))
              ((pCap - (gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2) * 2) ∗
            Block pBuf (pCap * 2))) ∗ R) ?_
  prog_enter
  prog_steps_block 7
  -- Reclaim `ab 0 + 456..480` right before op [14] `store (w64)` (which absorbs `|==>`)!
  have hreclaim24 : (ptsTo (ab 0 + 456#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) ∗
      ptsToU64 (ab 0 + 472#64) .full
        (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2))) ⊢
      |==> ptsToUninit (ab 0 + 456#64) 24 := by
    have h1 : ptsTo (ab 0 + 456#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) ⊢
        |==> ptsToUninit (ab 0 + 456#64) 16 := by
      simpa using ptsTo_uninit_of_full (ab 0 + 456#64) (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf)
    have h2 := bupd_u64_to_uninit (ab 0 + 472#64)
      (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2))
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    rw [show ab 0 + 472#64 = ab 0 + 456#64 + 16#64 by bv_solve,
      ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 456#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) ∗
      ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2))) ∗ _) ?_
  refine Entails.trans (sepConj_mono hreclaim24 (bupd_intro _))
    (Entails.trans (bupd_sepConj _ _) (wpOps_store_bupd_elim ?_))
  prog_steps_block
  rw [encodeLE_decodeLE_pair64]
  dsimp only [Val.encodeLE, Val.as64]
  have hpair_new : ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
      (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) =
      (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full pBuf) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  rw [hpair_new]
  have hrepack_slot : (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full pBuf ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full
        (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2)) ∗
      (if pCap = 0 then emp else
        ptsTo pBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
        (ptsToUninit (pBuf + BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2 * 2))
            ((pCap - (gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2) * 2) ∗
          Block pBuf (pCap * 2)))) ⊢
      PointOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
        { value := bytesToGF16Val pts_i } := by
    unfold PointOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ pCap); refine Entails.trans ?_ (sepExists_intro _ pBuf)
    exact pure_sepConj_intro_left ⟨hslot24, hp_even, hp_le0, hp_cap63, hp_req63, hp_ne, hp_al, hp_bnd⟩
      (by simp only [↓reduceIte]; sep_cancel)
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [hi1]
  cases rem with
  | zero =>
    prog_branch_false by
      simp only [bne_eq_false_iff_eq]; exact congrArg (BitVec.ofNat 64) (by omega)
    prog_enter; prog_steps_block 1
    refine Entails.trans ?_ (hdone rfl)
    sep_rw [hrepack_slot]; sep_perm
  | succ r' =>
    prog_branch_true by
      simp only [bne_iff_ne, ne_eq]
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      change i + 1 = 16 at ht; omega
    refine Entails.trans ?_ (hnext r' rfl)
    sep_rw [hrepack_slot]; sep_perm

set_option maxHeartbeats 400000 in
private theorem enc_pts_outer {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr ptsOuterBuf : BitVec 64) (pb : ProtoPolynomialEncoder)
    (pbRest : SepProp) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpb16 : pb.pts.length = 16)
    (hmax : ∀ bs ∈ pb.pts, 2 * bs.length ≤ maxReq)
    (hmax_le : maxReq ≤ MAX_MALLOC_REQ)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts ∗ pbRest) ⊢
      ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    ∀ (rem i : Nat) (u : BitVec 64) (acc : List Point) (restPts : List (List (BitVec 8))) (remP remS : Nat),
      i + (rem + 1) = 16 → acc.length = i →
      pb.pts = pb.pts.take i ++ restPts →
      (restPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum ≤ remP →
      (restPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum ≤ remS →
      physAvail - encFromPbExactCost allocPhys pb ≤
        remP - (restPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum →
      slotsAvail - encFromPbExactCost allocSlots pb ≤
        remS - (restPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum →
      (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 24 ∗
        PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
        ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) (rem + 1) ∗
        ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
        SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full restPts ∗
        pbRest ∗ Heap remP remS) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
          (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
              ((decodePbPointsVal restPts).map fun tl => { idx := pb.idx, s := .points (acc ++ tl) }) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)))
          4 [.int .w64 pbPtr, .int .w64 2#64, .int .w64 24#64, .int .w64 u,
             .int .w64 (BitVec.ofNat 64 i), .int .w64 ptsOuterBuf] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i u acc restPts remP remS hir hacc_len hpb_split hp_le hs_le hp_ge hs_ge
    have hrest_len : restPts.length = rem + 1 := by
      have := congrArg List.length hpb_split
      rw [List.length_append, List.length_take_of_le (by omega), hpb16] at this; omega
    obtain ⟨pts_i, tailPts, rfl⟩ : ∃ x tl, restPts = x :: tl := by
      cases restPts with | nil => simp at hrest_len | cons x tl => exact ⟨x, tl, rfl⟩
    have hmem_i : pts_i ∈ pb.pts := by rw [hpb_split]; simp
    have hmax_i : 2 * pts_i.length ≤ maxReq := hmax pts_i hmem_i
    have hrepack_cur : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
        SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
        SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
        pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb := by
      have hjoin : (SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
          SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
          SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts) =
          SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts := by
        conv_rhs => rw [hpb_split]
        rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
        dsimp only [SpqrByteVecSliceOwn]
        rw [bv_add_ofNat_add, show i * 24 + 24 = (i + 1) * 24 by omega]
      exact Entails.trans (by sep_rw [hjoin]; sep_perm) hrepack_pb
    dsimp only [SpqrByteVecSliceOwn, ZeroHdr24SliceOwn]
    rw [bv_add_ofNat_add ptsOuterBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega,
      bv_add_ofNat_add (ab 0 + 480#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64⌝ ∗
        (SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
          (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
            ptsToUninit (ab 0 + 456#64) 24 ∗ PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
            ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
            ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
            SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
            pbRest ∗ Heap remP remS))) ?_
    refine pure_sepConj_elim_left fun hslot24 => ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine sepExists_elim fun inCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun inBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ => ?_
    simp only [↓reduceIte]
    have hrepack_in : (ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
        ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
        (if inCap = 0 then emp else ptsTo inBuf .full pts_i ∗
          (ptsToUninit (inBuf + BitVec.ofNat 64 pts_i.length) (inCap - pts_i.length) ∗ Block inBuf inCap))) ⊢
        SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ inCap); refine Entails.trans ?_ (sepExists_intro _ inBuf)
      exact pure_sepConj_intro_left ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ (by simp only [↓reduceIte]; sep_cancel)
    have hmul24 : BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) := by
      simp [BitVec.ofNat_mul]
    prog_enter; prog_steps_block 2
    rw [hmul24]
    prog_steps_block
    by_cases hodd : (BitVec.ofNat 64 pts_i.length &&& 1#64 != 0#64) = true
    · -- Odd length -> B58 error exit!
      simp only [hodd, ↓reduceIte]
      have hodd_nat : pts_i.length % 2 = 1 := by
        rw [bne_iff_ne] at hodd
        have h1 : (BitVec.ofNat 64 pts_i.length &&& 1#64).toNat = pts_i.length % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide)]
        have hne0 : (BitVec.ofNat 64 pts_i.length &&& 1#64).toNat ≠ 0 := fun hz =>
          hodd (BitVec.eq_of_toNat_eq hz)
        omega
      have hdec_err : ((decodePbPointsVal (pts_i :: tailPts)).map fun tl =>
          ({ idx := pb.idx, s := .points (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
        unfold decodePbPointsVal; simp [hodd_nat]; rfl
      rw [hdec_err]
      have hslice16 : (PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
          ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
          ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
          ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
          FlatVecSliceOwn Block 2 2 (ab 0 + 480#64)
            ((acc ++ List.replicate (rem + 1) ({ value := [] } : Point)).map fun (p : Point) => gf16ListLeBytes p.value) := by
        rw [← pointSliceOwn_eq_flatVecSliceOwn, pointSliceOwn_append, hacc_len]
        have hz : (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
            PointSliceOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
              (List.replicate (rem + 1) ({ value := [] } : Point)) := by
          refine Entails.trans ?_ (zeroHdr24SliceOwn_to_pointSliceOwn Block (rem + 1) _)
          dsimp only [ZeroHdr24SliceOwn]
          rw [bv_add_ofNat_add (ab 0 + 480#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          exact pure_sepConj_intro_left hslot24 (by sep_cancel)
        sep_rw [hz]; sep_perm
      refine Entails.trans ?_
        (enc_b58 Heap Block maxReq allocPhys allocSlots ab post
          outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ value := [] } : Point)).map fun (p : Point) => gf16ListLeBytes p.value)
          physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
          hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)))
      sep_rw [hslice16, hrepack_in, hrepack_cur]; sep_perm
    · -- Even length -> B5
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have heven : pts_i.length % 2 = 0 := by
        rw [bne_iff_ne, not_not] at hodd
        have h1 : (BitVec.ofNat 64 pts_i.length &&& 1#64).toNat = pts_i.length % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide)]
        have hz : (BitVec.ofNat 64 pts_i.length &&& 1#64).toNat = 0 := congrArg BitVec.toNat hodd
        omega
      have hlen_eq : pts_i.length = 2 * (pts_i.length / 2) := by omega
      have hpts_lt62 : pts_i.length < 2 ^ 62 := by dsimp [MAX_MALLOC_REQ] at hmax_le; omega
      have hdec_step : ((decodePbPointsVal (pts_i :: tailPts)).map fun tl =>
            ({ idx := pb.idx, s := .points (acc ++ tl) } : PolyEncoder)) =
          ((decodePbPointsVal tailPts).map fun tl =>
            ({ idx := pb.idx, s := .points ((acc ++ [{ value := bytesToGF16Val pts_i }]) ++ tl) } : PolyEncoder)) := by
        conv_lhs => unfold decodePbPointsVal
        simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases decodePbPointsVal tailPts <;> simp [Except.map, List.append_assoc]
      rw [hdec_step]
      have hpt_step : ∀ (u' : BitVec 64) (remP' remS' : Nat),
          (tailPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum ≤ remP' →
          (tailPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum ≤ remS' →
          physAvail - encFromPbExactCost allocPhys pb ≤
            remP' - (tailPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum →
          slotsAvail - encFromPbExactCost allocSlots pb ≤
            remS' - (tailPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum →
          (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
            PointOwn Block (ab 0 + 456#64) .full { value := bytesToGF16Val pts_i } ∗
            PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
            ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
            ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
            SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
            SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
            SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
            pbRest ∗ Heap remP' remS') ⊢
            encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
              (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
                  ((decodePbPointsVal tailPts).map fun tl =>
                    { idx := pb.idx, s := .points ((acc ++ [{ value := bytesToGF16Val pts_i }]) ++ tl) }) ∗
                ptsToUninit pbPtr 0x38 ∗
                Heap (physAvail - encFromPbExactCost allocPhys pb)
                  (slotsAvail - encFromPbExactCost allocSlots pb)))
              17 [.int .w64 2#64, .int .w64 24#64, .int .w64 u', .int .w64 (BitVec.ofNat 64 i),
                  .int .w64 ptsOuterBuf, .int .w64 pbPtr,
                  .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24))] := by
        intro u' remP' remS' hp_le' hs_le' hp_ge' hs_ge'
        refine Entails.trans ?_
          (enc_pts_b17 Heap Block maxReq allocPhys allocSlots ab post
            (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
                ((decodePbPointsVal tailPts).map fun tl =>
                  { idx := pb.idx, s := .points ((acc ++ [{ value := bytesToGF16Val pts_i }]) ++ tl) }) ∗
              ptsToUninit pbPtr 0x38 ∗
              Heap (physAvail - encFromPbExactCost allocPhys pb)
                (slotsAvail - encFromPbExactCost allocSlots pb)))
            u' pbPtr ptsOuterBuf i rem pts_i
            (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
              ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
              PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
              ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
              ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
              ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
              SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
              SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
              pbRest ∗ Heap remP' remS')
            hslot24 hir ?_ ?_)
        · sep_perm
        · intro r' hr'; subst hr'
          have htake1 : pb.pts = pb.pts.take (i + 1) ++ tailPts :=
            take_succ_split_enc (by omega) hpb_split
          have hacc_append : (PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
              PointOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
                { value := bytesToGF16Val pts_i }) ⊢
              PointSliceOwn Block (ab 0 + 480#64) .full (acc ++ [{ value := bytesToGF16Val pts_i }]) := by
            rw [pointSliceOwn_append, hacc_len]; dsimp only [PointSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_in : (SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take (i + 1)) := by
            have htk : pb.pts.take (i + 1) = pb.pts.take i ++ [pts_i] := by
              have hlen_t := List.length_take_of_le (l := pb.pts) (by omega : i ≤ pb.pts.length)
              conv_lhs => rw [hpb_split]
              rw [show i + 1 = (pb.pts.take i).length + 1 by omega, List.take_append,
                List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
            rw [htk, byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          have hrec := ih r' (by omega) (i + 1) u' (acc ++ [{ value := bytesToGF16Val pts_i }]) tailPts
            remP' remS' (by omega) (by simp [hacc_len]) htake1 hp_le' hs_le' hp_ge' hs_ge'
          refine Entails.trans ?_ hrec
          sep_rw [hacc_append, Entails.of_eq hjoin_in]; sep_perm
        · intro hr0; subst hr0
          have htail_nil : tailPts = [] := by
            have := hrest_len; simp at this; exact this
          subst htail_nil
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hp_ge' hs_ge'
          simp only [decodePbPointsVal, Except.map, List.append_nil]
          dsimp only [ZeroHdr24SliceOwn]
          have hacc_append : (PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
              PointOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
                { value := bytesToGF16Val pts_i }) ⊢
              PointSliceOwn Block (ab 0 + 480#64) .full (acc ++ [{ value := bytesToGF16Val pts_i }]) := by
            rw [pointSliceOwn_append, hacc_len]; dsimp only [PointSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_all : (SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts := by
            conv_rhs => rw [hpb_split]
            rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          have h59 := enc_b59 (onExit := onExit) (pl := pl) Heap Block maxReq allocPhys allocSlots ab post
            outPtr pbPtr pb (acc ++ [{ value := bytesToGF16Val pts_i }])
            (SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts ∗ pbRest)
            physAvail slotsAvail remP' remS' hab_bnd hout_bnd (by simp [hacc_len]; omega)
            (by sep_rw [hrepack_pb]; sep_perm) hHeapMono hp_ge' hs_ge'
          refine Entails.trans ?_ h59
          dsimp only [SpqrByteVecSliceOwn]
          sep_rw [hacc_append, Entails.of_eq hjoin_all]; sep_perm
      -- Step B5 -> B6 -> (B19 -> B20 -> B17 | B7 -> B8 -> B9 -> inner -> B15 -> B17)
      prog_enter; prog_steps_block
      prog_branch_false by
        simp only [bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt hpts_lt62
      prog_enter; prog_steps_block
      by_cases hlen0 : (BitVec.ofNat 64 pts_i.length == 0#64) = true
      · -- pts_i = [] -> B19 -> B20 -> B17
        simp only [hlen0, ↓reduceIte]
        have hpts_len0 : pts_i.length = 0 := by
          have := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
        have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hpts_len0
        have hopt0 : optAllocCost allocPhys (2 * pts_i.length) = 0 ∧
            optAllocCost allocSlots (2 * pts_i.length) = 0 := by
          simp [optAllocCost, hpts_len0]
        have hsplit24 : ptsToUninit (ab 0 + 456#64) 24 =
            (ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 456#64 + 8#64) 8 ∗
              ptsToUninit (ab 0 + 472#64) 8) := by
          change ptsToUninit (ab 0 + 456#64) (8 + (8 + 8)) = _
          rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            show ab 0 + 456#64 + 8#64 + 8#64 = ab 0 + 472#64 by bv_solve]
        rw [hsplit24]
        prog_enter; prog_steps_block
        rw [hmul24]
        prog_steps_block 3
        have hpt0 : (ptsToU64 (ab 0 + 456#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 456#64 + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 472#64) .full 0#64) ⊢
            PointOwn Block (ab 0 + 456#64) .full { value := bytesToGF16Val pts_i } := by
          rw [hpts_nil]; unfold PointOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 2#64)
          simp only [bytesToGF16Val, gf16ListLeBytes_nil, List.length_nil, Nat.zero_div,
            Nat.zero_mul, ↓reduceIte]
          refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 456) (n2 := 24) (by omega),
            trivial, Nat.le_refl 0, by decide, by decide, by decide, by decide,
            by have := (2#64 : BitVec 64).isLt; omega⟩ ?_
          rw [show ab 0 + 456#64 + 16#64 = ab 0 + 472#64 by bv_solve]; sep_cancel
        refine Entails.trans ?_
          (hpt_step 2#64 remP remS (by simp [hopt0.1] at hp_le; omega) (by simp [hopt0.2] at hs_le; omega)
            (by simp [hopt0.1] at hp_ge; omega) (by simp [hopt0.2] at hs_ge; omega))
        sep_rw [hpt0, hrepack_in]; sep_perm
      · -- pts_i.length > 0 -> B7 (shim + alloc) -> B8 -> B9 -> inner -> B15 -> B17
        simp only [hlen0, Bool.false_eq_true, ↓reduceIte]
        have hpts_pos : 0 < pts_i.length := by
          by_contra h0
          have h0' : pts_i.length = 0 := by omega
          rw [h0'] at hlen0; exact hlen0 rfl
        have hin_cap_ne0 : inCap ≠ 0 := by omega
        simp only [hin_cap_ne0, ↓reduceIte] at hrepack_in ⊢
        have hopt_p : optAllocCost allocPhys (2 * pts_i.length) = allocPhys (2 * pts_i.length) := by
          unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by omega]
        have hopt_s : optAllocCost allocSlots (2 * pts_i.length) = allocSlots (2 * pts_i.length) := by
          unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by omega]
        have hshl1 : (BitVec.ofNat 64 pts_i.length) <<< 1 =
            BitVec.ofNat 64 (2 * pts_i.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
            show pts_i.length * 2 ^ 1 = 2 * pts_i.length by omega,
            Nat.mod_eq_of_lt (by omega)]
        prog_enter; prog_steps_block
        refine enc_call_shim ?_
        prog_steps_block
        rw [hshl1]
        have hsz_nat : (BitVec.ofNat 64 (2 * pts_i.length)).toNat = 2 * pts_i.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine enc_call_alloc (pa := remP) (sa := remS) rfl
          (by rw [hsz_nat, show (2#64 : BitVec 64).toNat = 2 from rfl]
              exact ⟨by omega, hmax_i, by decide, by omega,
                by simp [hopt_p] at hp_le; omega, by simp [hopt_s] at hs_le; omega⟩)
          (by sep_perm) fun newBuf hnew_ne hnew_al16 hnew_bnd => ?_
        rw [hsz_nat] at hnew_bnd ⊢
        prog_steps_block
        prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hnew_ne
        -- B8
        have hsplit24 : ptsToUninit (ab 0 + 456#64) 24 =
            (ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 456#64 + 8#64) 8 ∗
              ptsToUninit (ab 0 + 472#64) 8) := by
          change ptsToUninit (ab 0 + 456#64) (8 + (8 + 8)) = _
          rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            show ab 0 + 456#64 + 8#64 + 8#64 = ab 0 + 472#64 by bv_solve]
        rw [hsplit24]
        prog_enter; prog_steps_block
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
        -- B9 -> B11 (inner loop)
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        have hktot_pos : 0 < pts_i.length / 2 := by omega
        have hnew_split : ptsToUninit newBuf (2 * pts_i.length) =
            (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * 0)) (2 * (pts_i.length / 2 - 1 + 1)) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (pts_i.length / 2))) (2 * (pts_i.length / 2))) := by
          simp only [Nat.mul_zero, BitVec.add_zero]
          rw [show 2 * (pts_i.length / 2 - 1 + 1) = 2 * (pts_i.length / 2) by omega,
            ← ptsToUninit_add (addr := newBuf) (m := 2 * (pts_i.length / 2)) (n := 2 * (pts_i.length / 2)) (by omega),
            show 2 * (pts_i.length / 2) + 2 * (pts_i.length / 2) = 2 * pts_i.length by omega]
        rw [hnew_split, show BitVec.ofNat 64 pts_i.length = BitVec.ofNat 64 (2 * (pts_i.length / 2)) by congr 1]
        refine Entails.trans ?_
          (enc_pts_inner Heap Block maxReq allocPhys allocSlots ab post _
            (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) inBuf newBuf
            (BitVec.ofNat 64 i) ptsOuterBuf pbPtr pts_i (pts_i.length / 2)
            hlen_eq (by omega) (by omega) (by omega)
            (pts_i.length / 2 - 1) 0 0#64
            (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
              ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
              ptsToU64 (ab 0 + 456#64 + 8#64) .full newBuf ∗
              Block newBuf (2 * pts_i.length) ∗
              PointSliceOwn Block (ab 0 + 480#64) .full acc ∗
              ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
              ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
              ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
              ZeroHdr24SliceOwn (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
              ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
              ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
              SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
              ptsToUninit (inBuf + BitVec.ofNat 64 pts_i.length) (inCap - pts_i.length) ∗
              Block inBuf inCap ∗
              SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
              pbRest ∗ Heap (remP - allocPhys (2 * pts_i.length)) (remS - allocSlots (2 * pts_i.length)))
            (by omega) ?_)
        · simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero,
            show 2 * (pts_i.length / 2) = pts_i.length by omega]
          sep_perm
        · -- B15 -> B17
          prog_enter; prog_steps_block; rw [hmul24]
          have hpt_new : (ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (2 * (pts_i.length / 2))) ∗
                ptsToU64 (ab 0 + 456#64 + 8#64) .full newBuf ∗
                ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (pts_i.length / 2)) ∗
                ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
                ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (pts_i.length / 2))) (2 * (pts_i.length / 2)) ∗
                Block newBuf (2 * pts_i.length)) ⊢
                PointOwn Block (ab 0 + 456#64) .full { value := bytesToGF16Val pts_i } := by
            unfold PointOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ pts_i.length)
            refine Entails.trans ?_ (sepExists_intro _ newBuf)
            have hgl : (gf16ListLeBytes (bytesToGF16Val pts_i)).length = pts_i.length := by
              rw [gf16ListLeBytes_length, bytesToGF16Val_length pts_i heven]; omega
            simp only [hgl, show pts_i.length ≠ 0 by omega, ↓reduceIte,
              show pts_i.length / 2 * 2 = pts_i.length by omega,
              show (pts_i.length - pts_i.length / 2) * 2 = 2 * (pts_i.length / 2) by omega,
              show pts_i.length * 2 = 2 * pts_i.length by omega,
              show 2 * (pts_i.length / 2) = pts_i.length by omega]
            refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 456) (n2 := 24) (by omega),
              trivial, by omega, by omega, by omega, hnew_ne, by omega, by omega⟩ ?_
            rw [show ab 0 + 456#64 + 16#64 = ab 0 + 472#64 by bv_solve]
            sep_cancel
          refine Entails.trans ?_
            (hpt_step newBuf (remP - allocPhys (2 * pts_i.length)) (remS - allocSlots (2 * pts_i.length))
              (by simp [hopt_p] at hp_le; omega) (by simp [hopt_s] at hs_le; omega)
              (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega))
          simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero,
            show 2 * (pts_i.length / 2) = pts_i.length by omega] at hpt_new ⊢
          sep_rw [hpt_new, hrepack_in]; sep_perm

/-! ## 6. Polys Arm (`B22..B38`, `B45..B44`, `B48..B50`, `B39`, `B40..B43`) -/

private theorem ptsTo_slice_split (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (hbnd : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ (readSlice bs off len ++ bs.drop (off + len)) := by
    dsimp only [readSlice]
    rw [show bs.drop (off + len) = (bs.drop off).drop len by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have hlt : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlr : (readSlice bs off len).length = len := readSlice_length hbnd
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlt, hlr]; omega), hlt,
    ptsTo_append (by simp [hlr]; omega), hlr, bv_add_ofNat_add]

private theorem ptsTo_slice_merge (base : BitVec 64) (bs patch : List (BitVec 8))
    (off : Nat) (hbnd : off + patch.length ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
      ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
      ptsTo base .full (writeSlice bs off patch) := by
  have hlt : (bs.take off).length = off := List.length_take_of_le (by omega)
  dsimp only [writeSlice]
  rw [List.append_assoc, ptsTo_append (by simp [hlt]; omega), hlt,
    ptsTo_append (by simp; omega), bv_add_ofNat_add]

private theorem ptsTo_slice_split_w64 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 8 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsToU64 (base + BitVec.ofNat 64 off) dq (word64OfBytesLE (readSlice bs off 8) 0) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) := by
  rw [ptsTo_slice_split base dq bs off 8 hbnd hbs, ptsToU64, leBytes64_w64_slice hbnd]

private theorem ptsTo_slice_split_w8 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 1 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq
          [(readSlice bs off 1)[0]'(by rw [readSlice_length hbnd]; decide)] ∗
        ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) := by
  have hlen : (readSlice bs off 1).length = 1 := readSlice_length hbnd
  let b := (readSlice bs off 1)[0]'(by omega)
  have h1 : readSlice bs off 1 = [b] := by
    refine List.ext_getElem (by rw [hlen]; rfl) fun k hk _ => ?_
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  exact (ptsTo_slice_split base dq bs off 1 hbnd hbs).trans
    (congrArg (fun m => ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq m ∗
      ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) h1)

private theorem enc_wpOps_undef64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : ∀ u : BitVec 64, P ⊢ wpOps arm64V4Arch .erased
      (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) rest (.int .w64 u :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (encFromPbEnvCtx pl Heap Block maxReq allocPhys allocSlots ab)
      {} ab (fun out _ => onExit out) (.undef (.int .w64) :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun v hv => by
    cases v with
    | int w u => cases w with | w64 => exact h u | _ => simp at hv
    | _ => simp at hv

private theorem ptsTo_v128_cst01_split (a : BitVec 64) :
    ptsTo a .full (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 0#64 ++ leBytes64 1#64))) =
      (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 1#64) := by
  have heq : Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 0#64 ++ leBytes64 1#64)) =
      leBytes64 0#64 ++ leBytes64 1#64 := by decide
  rw [heq, ptsTo_append (by simp)]; rfl

private theorem b38_split_56 (ab0 : BitVec 64) :
    ptsToUninit ab0 56 =
      (ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 8#64) 8 ∗ ptsToUninit (ab0 + 16#64) 8 ∗
        ptsToUninit (ab0 + 24#64) 8 ∗ ptsToUninit (ab0 + 32#64) 8 ∗
        ptsToUninit (ab0 + 40#64) 8 ∗ ptsToUninit (ab0 + 48#64) 8) := by
  have h := uninit_to_sizes [8, 8, 8, 8, 8, 8, 8] ab0 (by decide)
  dsimp only [UninitSizes] at h
  simp only [sepConj_emp, BitVec.add_assoc] at h
  exact h

private theorem b38_split_384 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 480#64) 384 =
      (ptsToUninit (ab0 + 480#64) 8 ∗ ptsToUninit (ab0 + 488#64) 8 ∗
        ptsToUninit (ab0 + 496#64) 16 ∗ ptsToUninit (ab0 + 512#64) 8 ∗
        ptsToUninit (ab0 + 520#64) 16 ∗ ptsToUninit (ab0 + 536#64) 8 ∗
        ptsToUninit (ab0 + 544#64) 16 ∗ ptsToUninit (ab0 + 560#64) 8 ∗
        ptsToUninit (ab0 + 568#64) 16 ∗ ptsToUninit (ab0 + 584#64) 8 ∗
        ptsToUninit (ab0 + 592#64) 16 ∗ ptsToUninit (ab0 + 608#64) 8 ∗
        ptsToUninit (ab0 + 616#64) 16 ∗ ptsToUninit (ab0 + 632#64) 8 ∗
        ptsToUninit (ab0 + 640#64) 16 ∗ ptsToUninit (ab0 + 656#64) 8 ∗
        ptsToUninit (ab0 + 664#64) 16 ∗ ptsToUninit (ab0 + 680#64) 8 ∗
        ptsToUninit (ab0 + 688#64) 16 ∗ ptsToUninit (ab0 + 704#64) 8 ∗
        ptsToUninit (ab0 + 712#64) 16 ∗ ptsToUninit (ab0 + 728#64) 8 ∗
        ptsToUninit (ab0 + 736#64) 16 ∗ ptsToUninit (ab0 + 752#64) 8 ∗
        ptsToUninit (ab0 + 760#64) 8 ∗ ptsToUninit (ab0 + 768#64) 8 ∗
        ptsToUninit (ab0 + 776#64) 8 ∗ ptsToUninit (ab0 + 784#64) 16 ∗
        ptsToUninit (ab0 + 800#64) 8 ∗ ptsToUninit (ab0 + 808#64) 8 ∗
        ptsToUninit (ab0 + 816#64) 8 ∗ ptsToUninit (ab0 + 824#64) 8 ∗
        ptsToUninit (ab0 + 832#64) 16 ∗ ptsToUninit (ab0 + 848#64) 8 ∗
        ptsToUninit (ab0 + 856#64) 8) := by
  have h := uninit_to_sizes
    [8, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16,
     8, 8, 8, 8, 16, 8, 8, 8, 8, 16, 8, 8] (ab0 + 480#64) (by decide)
  dsimp only [UninitSizes] at h
  simp only [sepConj_emp, BitVec.add_assoc] at h
  exact h

set_option hygiene false in
local macro "step_enc_alloc2_v5" Block:term "," aP:term "," aS:term "," k:num "," pId:ident : tactic =>
  `(tactic| (
    prog_enter
    repeat (refine enc_wpOps_undef64 fun _ => ?_)
    try prog_steps_block
    refine enc_call_shim ?_
    prog_steps_block
    refine enc_call_alloc (sz := 2#64) (align := 2#64)
      (pa := physAvail - $k * $aP 2) (sa := slotsAvail - $k * $aS 2) rfl
      (by simp only [show (2#64 : BitVec 64).toNat = 2 from rfl]
          exact ⟨by decide, h2_max, by decide, by decide, by omega, by omega⟩)
      (by sep_perm) fun $pId hne hal16 hbnd2 => ?_
    simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_sub,
      show $k * $aP 2 + $aP 2 = ($k + 1) * $aP 2 by omega,
      show $k * $aS 2 + $aS 2 = ($k + 1) * $aS 2 by omega, Nat.reduceAdd] at hbnd2 ⊢
    have hbuf : (ptsToUninit $pId 2 ∗ $Block $pId 2) ⊢ Cap1Buf $Block $pId :=
      pure_sepConj_intro_left ⟨hne, hal16, hbnd2⟩ (by sep_cancel)
    refine Entails.trans (by sep_rw [hbuf]; sep_perm) ?_
    prog_steps_block
    prog_branch_false by exact beq_eq_false_iff_ne.mpr hne))

set_option maxHeartbeats 600000 in
private theorem enc_b22_b38_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (outPtr pbPtr polysBuf : BitVec 64) (physAvail slotsAvail : Nat) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64)
    (h2_max : 2 ≤ maxReq)
    (hp16 : 16 * allocPhys 2 ≤ physAvail) (hs16 : 16 * allocSlots 2 ≤ slotsAvail)
    (hnext :
      (ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
        ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 24 ∗
        PolySliceOwn Block (ab 0 + 480#64) .full (List.replicate 16 { coefficients := [] }) ∗
        ptsToUninit (ab 0 + 864#64) 64 ∗
        ptsToU64 (pbPtr + 0x20#64) .full polysBuf ∗
        Heap (physAvail - 16 * allocPhys 2) (slotsAvail - 16 * allocSlots 2) ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          40 [.int .w64 (ab 0 + 928#64), .int .w64 (ab 0 + 864#64),
              .int .w64 0#64, .int .w64 polysBuf, .int .w64 0#64]) :
    (ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsToUninit (ab 0) 928 ∗ ptsToU64 (pbPtr + 0x20#64) .full polysBuf ∗
      Heap physAvail slotsAvail ∗ R) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
        22 [.int .w64 outPtr, .int .w64 pbPtr, .int .w64 (ab 0 + 928#64)] := by
  have hab_split : ptsToUninit (ab 0) 928 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
        ptsToUninit (ab 0 + 72#64) 384 ∗ ptsToUninit (ab 0 + 456#64) 24 ∗
        ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 64) :=
    (reclaim_ab_all (ab 0)).symm
  rw [hab_split, b38_split_56 (ab 0), b38_split_384 (ab 0),
    show physAvail = physAvail - 0 * allocPhys 2 by omega,
    show slotsAvail = slotsAvail - 0 * allocSlots 2 by omega]
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 0, p0
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 1, p1
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 2, p2
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 3, p3
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 4, p4
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 5, p5
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 6, p6
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 7, p7
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 8, p8
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 9, p9
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 10, p10
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 11, p11
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 12, p12
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 13, p13
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 14, p14
  step_enc_alloc2_v5 Block, allocPhys, allocSlots, 15, p15
  -- B38: 123 ops; step through [61] load (last load of ab+0..56) to [64] store, reclaim ab+0..56, finish!
  prog_enter
  prog_steps_block 45
  -- Reclaim spilled pointers p1..p7 at ab+0..48 right before [122] store (w64)
  have hrecl56 : (ptsToU64 (ab 0) .full p7 ∗ ptsToU64 (ab 0 + 8#64) .full p6 ∗
      ptsToU64 (ab 0 + 16#64) .full p5 ∗ ptsToU64 (ab 0 + 24#64) .full p4 ∗
      ptsToU64 (ab 0 + 32#64) .full p3 ∗ ptsToU64 (ab 0 + 40#64) .full p2 ∗
      ptsToU64 (ab 0 + 48#64) .full p1) ⊢ |==> ptsToUninit (ab 0) 56 := by
    refine Entails.trans (sepConj_mono (bupd_u64_to_uninit _ _)
      (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _)
        (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _)
          (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _))))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (bupd_sepConj _ _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [b38_split_56 (ab 0)]; sep_perm
  refine Entails.trans (by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0) .full p7 ∗ ptsToU64 (ab 0 + 8#64) .full p6 ∗
        ptsToU64 (ab 0 + 16#64) .full p5 ∗ ptsToU64 (ab 0 + 24#64) .full p4 ∗
        ptsToU64 (ab 0 + 32#64) .full p3 ∗ ptsToU64 (ab 0 + 40#64) .full p2 ∗
        ptsToU64 (ab 0 + 48#64) .full p1) ∗ _) ?_
    exact Entails.trans (sepConj_mono hrecl56 (bupd_intro _)) (bupd_sepConj _ _))
    (wpOps_store_bupd_elim ?_)
  prog_steps_block
  refine Entails.trans ?_ hnext
  simp only [ptsTo_v128_cst01_split]
  simp only [BitVec.add_assoc,
    show (496#64 : BitVec 64) + 8#64 = 504#64 from rfl,
    show (520#64 : BitVec 64) + 8#64 = 528#64 from rfl,
    show (544#64 : BitVec 64) + 8#64 = 552#64 from rfl,
    show (568#64 : BitVec 64) + 8#64 = 576#64 from rfl,
    show (592#64 : BitVec 64) + 8#64 = 600#64 from rfl,
    show (616#64 : BitVec 64) + 8#64 = 624#64 from rfl,
    show (640#64 : BitVec 64) + 8#64 = 648#64 from rfl,
    show (664#64 : BitVec 64) + 8#64 = 672#64 from rfl,
    show (688#64 : BitVec 64) + 8#64 = 696#64 from rfl,
    show (712#64 : BitVec 64) + 8#64 = 720#64 from rfl,
    show (736#64 : BitVec 64) + 8#64 = 744#64 from rfl,
    show (784#64 : BitVec 64) + 8#64 = 792#64 from rfl,
    show (832#64 : BitVec 64) + 8#64 = 840#64 from rfl]
  have h1 : ∀ (n off : Nat) (p : BitVec 64), off + 24 ≤ 928 →
      (ptsToU64 (ab 0 + BitVec.ofNat 64 off) .full 1#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 8)) .full p ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗ Cap1Buf Block p ∗
        PolySliceOwn Block (ab 0 + BitVec.ofNat 64 (off + 24)) .full
          (List.replicate n { coefficients := [] })) ⊢
        PolySliceOwn Block (ab 0 + BitVec.ofNat 64 off) .full
          (List.replicate (n + 1) { coefficients := [] }) := by
    intro n off p ho
    dsimp only [List.replicate, PolySliceOwn]
    simp only [bv_add_ofNat_add]
    have hfp := fold_cap1_poly Block (ab 0 + BitVec.ofNat 64 off) p
      (add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := 24) (by omega))
    simp only [bv_add_ofNat_add] at hfp
    exact Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + BitVec.ofNat 64 off) .full 1#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 8)) .full p ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗ Cap1Buf Block p) ∗
      PolySliceOwn Block (ab 0 + BitVec.ofNat 64 (off + 24)) .full
        (List.replicate n { coefficients := [] }))
      (sepConj_mono hfp Entails.rfl)
  have h0 : emp ⊢ PolySliceOwn Block (ab 0 + 864#64) .full (List.replicate 0 { coefficients := [] }) :=
    Entails.rfl
  refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono Entails.rfl h0)) ?_
  dsimp only [ptsToU64] at h1 ⊢
  sep_rw [h1 0 840 p15 (by decide), h1 1 816 p14 (by decide), h1 2 792 p13 (by decide),
    h1 3 768 p12 (by decide), h1 4 744 p11 (by decide), h1 5 720 p10 (by decide),
    h1 6 696 p9 (by decide), h1 7 672 p8 (by decide), h1 8 648 p7 (by decide),
    h1 9 624 p6 (by decide), h1 10 600 p5 (by decide), h1 11 576 p4 (by decide),
    h1 12 552 p3 (by decide), h1 13 528 p2 (by decide), h1 14 504 p1 (by decide),
    h1 15 480 p0 (by decide)]
  sep_perm

private theorem enc_polys_inner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (srcBuf newBuf i1W iW polysOuterBuf off24Next : BitVec 64)
    (poly_i : List (BitVec 8)) (k_tot : Nat)
    (hlen : poly_i.length = 2 * k_tot) (hk_lt63 : 2 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (_hnew_bnd : newBuf.toNat + 2 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (R : SepProp),
      k + (rem + 1) = k_tot →
      ((ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (poly_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsToU64 (ab 0 + 912#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full
            (gf16ListLeBytes (bytesToGF16Val (poly_i.drop (2 * k)))) ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          48 [.int .w64 (ab 0 + 928#64), .int .w64 (ab 0 + 864#64),
              .int .w64 i1W, .int .w64 iW, .int .w64 polysOuterBuf, .int .w64 off24Next]) →
      ((ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (poly_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsToU64 (ab 0 + 912#64) .full lenWord ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          45 [.int .w64 newBuf, .int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 (2 * k_tot)),
              .int .w64 (ab 0 + 864#64), .int .w64 i1W, .int .w64 iW,
              .int .w64 polysOuterBuf, .int .w64 off24Next,
              .int .w64 (BitVec.ofNat 64 (2 * k)), .int .w64 srcBuf,
              .int .w64 (BitVec.ofNat 64 (k + 1))]) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k lenWord R hkr hcont
    have hdrop_len : (poly_i.drop (2 * k)).length = 2 * (rem + 1) := by
      rw [List.length_drop, hlen]; omega
    obtain ⟨b0, b1, rest, hdrop_eq⟩ : ∃ b0 b1 rest, poly_i.drop (2 * k) = b0 :: b1 :: rest := by
      cases hd : poly_i.drop (2 * k) with
      | nil => simp [hd] at hdrop_len
      | cons a l =>
        cases l with
        | nil => simp [hd] at hdrop_len; omega
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    have hrest_eq : rest = poly_i.drop (2 * (k + 1)) := by
      have h1 : (poly_i.drop (2 * k)).drop 2 = poly_i.drop (2 * (k + 1)) := by
        rw [List.drop_drop, show 2 * k + 2 = 2 * (k + 1) by omega]
      rw [hdrop_eq] at h1; exact h1
    have hsrc_split : ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (poly_i.drop (2 * k)) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * (k + 1))) .full rest) := by
      rw [hdrop_eq, pair2_split _ b0 b1 rest (by
            rw [← hdrop_eq, hdrop_len]; exact add_ofNat_bound (n1 := 2 * k) (n2 := 2 * (rem + 1)) (by omega)),
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hdst_split : ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) 2 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) (2 * rem)) := by
      rw [show 2 * (rem + 1) = 2 + 2 * rem by omega,
        ptsToUninit_add (by omega), bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hgf_eq : gf16ListLeBytes (bytesToGF16Val (poly_i.drop (2 * k))) =
        leBytes16 (u16FromBeBytes b0 b1) ++ gf16ListLeBytes (bytesToGF16Val rest) := by
      rw [hdrop_eq, bytesToGF16Val, gf16ListLeBytes_cons]; rfl
    have hdst_merge : (ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗
        ptsTo (newBuf + BitVec.ofNat 64 (2 * (k + 1))) .full (gf16ListLeBytes (bytesToGF16Val rest))) =
        ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (gf16ListLeBytes (bytesToGF16Val (poly_i.drop (2 * k)))) := by
      have hrl : (gf16ListLeBytes (bytesToGF16Val rest)).length = 2 * rem := by
        have hlen_r : rest.length = 2 * rem := by
          have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega
        rw [gf16ListLeBytes_length, bytesToGF16Val_length rest (by omega)]; omega
      rw [hgf_eq, ptsTo_append (by rw [show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl, hrl]; omega),
        show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl,
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    -- B45 -> B46
    prog_enter; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
    -- B46 -> B44
    rw [hsrc_split, hdst_split]
    prog_enter; prog_steps_block
    prog_branch_true by
      have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      rw [hsub]
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    -- B44 -> (B48 | B45)
    prog_enter; prog_steps_block
    have hadd2 : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
    have hadd1 : BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [hadd2, hadd1]
    dsimp only [Val.encodeLE, Val.as64, Val.asInt]
    simp only [↓reduceDIte]
    rw [show BitVec.truncate 16
        ((BitVec.truncate 32 (BitVec.zeroExtend 64 (b1 ++ b0)) &&& 16711935#32) <<< 8 |||
          BitVec.truncate 32 (BitVec.zeroExtend 64 (b1 ++ b0)) >>> 8 &&& 16711935#32) =
        u16FromBeBytes b0 b1 from rev16_v5_be16 b0 b1]
    cases rem with
    | zero =>
      have hk1 : k + 1 = k_tot := by omega
      have hrest_nil : rest = [] := by
        have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; exact this
      prog_branch_true by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
      rw [hk1]
      refine Entails.trans ?_ hcont
      rw [hrest_nil, show bytesToGF16Val [] = [] from rfl, gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp] at hdst_merge
      rw [hrest_nil, ptsTo_nil, sepConj_emp] at hsrc_split
      rw [hrest_nil, ptsTo_nil, sepConj_emp, Nat.mul_zero, ptsToUninit_zero, emp_sepConj, ← hsrc_split, ← hdst_merge]
      sep_perm
    | succ r' =>
      prog_branch_false by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * k_tot < 2 ^ 64)]; omega
      have hrec := ih r' (Nat.lt_succ_self r') (k + 1) (BitVec.ofNat 64 (k + 1))
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗ R)
        (by omega)
        (Entails.trans (by rw [← hrest_eq, hsrc_split, ← hdst_merge]; sep_perm) hcont)
      refine Entails.trans ?_ hrec
      rw [← hrest_eq]; sep_perm

private theorem enc_polys_b48_b49 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (polysOuterBuf : BitVec 64) (i capLen oldCap : Nat) (newBuf : BitVec 64) (R : SepProp)
    (hcap_lt : capLen + 1 < 2 ^ 64) (_hi_lt : i < 16) :
    let hdrBs := leBytes64 (BitVec.ofNat 64 capLen) ++ leBytes64 newBuf ++ leBytes64 (BitVec.ofNat 64 capLen)
    let b8 := (readSlice hdrBs 8 1)[0]'(by rw [readSlice_length (by dsimp only [hdrBs]; simp)]; decide)
    let w9 := word64OfBytesLE (readSlice hdrBs 9 8) 0
    let w16 := word64OfBytesLE (readSlice hdrBs 16 8) 0
    (∀ scr32 : List (BitVec 8), scr32.length = 32 →
      let s1 := writeSlice scr32 0 (leBytes64 w9)
      let s2 := writeSlice s1 7 (leBytes64 w16)
      let ws2_0 := word64OfBytesLE (readSlice s2 0 8) 0
      let ws2_7 := word64OfBytesLE (readSlice s2 7 8) 0
      let s3 := writeSlice s2 16 (leBytes64 ws2_0)
      let s4 := writeSlice s3 23 (leBytes64 ws2_7)
      ((BitVec.ofNat 64 oldCap == 0#64) = true →
        (ptsTo (ab 0 + 864#64) .full s4 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗
          ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R) ⊢
          encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
            39 [.int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 capLen),
                .int .w64 (ab 0 + 864#64), .int .w64 (BitVec.ofNat 64 i + 1#64),
                .int .w64 polysOuterBuf, .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64),
                .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)),
                .int .w64 (BitVec.zeroExtend 64 b8)])) →
    (∀ scr32 : List (BitVec 8), scr32.length = 32 →
      let s1 := writeSlice scr32 0 (leBytes64 w9)
      let s2 := writeSlice s1 7 (leBytes64 w16)
      let ws2_0 := word64OfBytesLE (readSlice s2 0 8) 0
      let ws2_7 := word64OfBytesLE (readSlice s2 7 8) 0
      let s3 := writeSlice s2 16 (leBytes64 ws2_0)
      let s4 := writeSlice s3 23 (leBytes64 ws2_7)
      ((BitVec.ofNat 64 oldCap == 0#64) = false →
        (ptsTo (ab 0 + 864#64) .full s4 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗
          ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R) ⊢
          encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
            50 [.int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 oldCap),
                .int .w64 (BitVec.ofNat 64 capLen), .int .w64 (ab 0 + 864#64),
                .int .w64 (BitVec.ofNat 64 i + 1#64), .int .w64 polysOuterBuf,
                .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64),
                .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)),
                .int .w64 (BitVec.zeroExtend 64 b8)])) →
    (ptsToUninit (ab 0 + 864#64) 32 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗
      ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
        48 [.int .w64 (ab 0 + 928#64), .int .w64 (ab 0 + 864#64),
            .int .w64 (BitVec.ofNat 64 i + 1#64), .int .w64 (BitVec.ofNat 64 i),
            .int .w64 polysOuterBuf, .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64)] := by
  intro hdrBs b8 w9 w16 h0 hne0
  have hhdr_len : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
  have hcap_dec : Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 hdrBs)) =
      .int .w64 (BitVec.ofNat 64 capLen) := by
    have hslice : List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 hdrBs) =
        leBytes64 (BitVec.ofNat 64 capLen) := by
      dsimp only [hdrBs, ProofLib.V4.MemW.bytes]
      rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]
    rw [hslice]; dsimp only [Val.decodeLE]; congr 1
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  prog_enter
  prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 864#64) 32 ∗ _)
    (elim_uninit_ent fun scr32 hscr32 => ?_)
  set s1 := writeSlice scr32 0 (leBytes64 w9)
  set s2 := writeSlice s1 7 (leBytes64 w16)
  set ws2_0 := word64OfBytesLE (readSlice s2 0 8) 0
  set ws2_7 := word64OfBytesLE (readSlice s2 7 8) 0
  set s3 := writeSlice s2 16 (leBytes64 ws2_0)
  set s4 := writeSlice s3 23 (leBytes64 ws2_7)
  have hs1_len : s1.length = 32 := (writeSlice_length (by rw [hscr32]; simp)).trans hscr32
  have hs2_len : s2.length = 32 := (writeSlice_length (by rw [hs1_len]; simp)).trans hs1_len
  have hs3_len : s3.length = 32 := (writeSlice_length (by rw [hs2_len]; simp)).trans hs2_len
  -- B48 [2..20]: 4 slice loads from hdrBs + pure ops, stopping right before [21] store w64 scr32[0..8]
  prog_steps_block
  rw [hcap_dec]
  have hsp_h8 := ptsTo_slice_split_w8 (ab 0 + 896#64) .full hdrBs 8 (by omega) (by omega)
  rw [show ab 0 + 896#64 + BitVec.ofNat 64 8 = ab 0 + 904#64 by bv_solve] at hsp_h8
  rw [hsp_h8]; prog_steps_block 1; rw [← hsp_h8]
  prog_steps_block
  have hsp_h9 := ptsTo_slice_split_w64 (ab 0 + 896#64) .full hdrBs 9 (by omega) (by omega)
  rw [show ab 0 + 896#64 + BitVec.ofNat 64 9 = ab 0 + 905#64 by bv_solve] at hsp_h9
  rw [hsp_h9]; prog_steps_block 1; rw [← hsp_h9]
  prog_steps_block
  have hsp_h16 := ptsTo_slice_split_w64 (ab 0 + 896#64) .full hdrBs 16 (by omega) (by omega)
  rw [show ab 0 + 896#64 + BitVec.ofNat 64 16 = ab 0 + 912#64 by bv_solve] at hsp_h16
  rw [hsp_h16]; prog_steps_block 1; rw [← hsp_h16]
  prog_steps_block
  -- B48 [21]: store w64 scr32[0..8] := w9 -> s1 (already stepped by prog_steps_block above)
  -- B48 [22..24]: store w64 s1[7..15] := w16 -> s2
  have hs1_eq : List.take 0 scr32 ++ leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0) ++ List.drop (0 + 8) scr32 = s1 := by
    dsimp only [s1, writeSlice, w9]; rw [AtomSep.Pure.leBytes64_length]
  rw [hs1_eq]
  have hsp_s7 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s1 7 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 7 = ab 0 + 871#64 by bv_solve] at hsp_s7
  rw [hsp_s7]
  prog_steps_block 1
  dsimp only [Val.encodeLE, Val.as64]
  have hmg_s2 := ptsTo_slice_merge (ab 0 + 864#64) s1 (leBytes64 w16) 7 (by simp [hs1_len]) (by omega)
  simp only [AtomSep.Pure.leBytes64_length,
    show ab 0 + 864#64 + 7#64 = ab 0 + 871#64 by bv_solve] at hmg_s2
  refine Entails.trans (by sep_rw [Entails.of_eq hmg_s2]; sep_perm) ?_
  -- B48 term: cap + 1 != 0 -> B49
  prog_steps_block
  prog_branch_false by
    rw [beq_eq_false_iff_ne]; intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    change capLen + 1 = 0 at ht; omega
  -- B49 [0..11]: 2 slice loads from s2 + pure ops, stopping right before [12] store w64 s2[16..24]
  prog_enter
  prog_steps_block
  have hsp_s2_7 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s2 7 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 7 = ab 0 + 871#64 by bv_solve] at hsp_s2_7
  rw [hsp_s2_7]; prog_steps_block 1; rw [← hsp_s2_7]
  prog_steps_block
  have hws2_0_dec : Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 s2)) = .int .w64 ws2_0 := rfl
  rw [hws2_0_dec]
  -- B49 [12]: store w64 s2[16..24] := ws2_0 -> s3
  have hsp_s2_16 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s2 16 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 16 = ab 0 + 880#64 by bv_solve] at hsp_s2_16
  rw [hsp_s2_16]
  prog_steps_block 1
  dsimp only [Val.encodeLE, Val.as64]
  have hmg_s3 := ptsTo_slice_merge (ab 0 + 864#64) s2 (leBytes64 ws2_0) 16 (by simp [hs2_len]) (by omega)
  simp only [AtomSep.Pure.leBytes64_length,
    show ab 0 + 864#64 + 16#64 = ab 0 + 880#64 by bv_solve] at hmg_s3
  refine Entails.trans (by sep_rw [Entails.of_eq hmg_s3]; sep_perm) ?_
  -- B49 [13..15]: store w64 s3[23..31] := ws2_7 -> s4
  prog_steps_block
  have hsp_s3_23 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s3 23 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 23 = ab 0 + 887#64 by bv_solve] at hsp_s3_23
  rw [hsp_s3_23]
  prog_steps_block 1
  dsimp only [Val.encodeLE, Val.as64]
  have hmg_s4 := ptsTo_slice_merge (ab 0 + 864#64) s3 (leBytes64 ws2_7) 23 (by simp [hs3_len]) (by omega)
  simp only [AtomSep.Pure.leBytes64_length,
    show ab 0 + 864#64 + 23#64 = ab 0 + 887#64 by bv_solve] at hmg_s4
  refine Entails.trans (by sep_rw [Entails.of_eq hmg_s4]; sep_perm) ?_
  -- B49 [16..term]: load oldCap at ab+480+i*24, condBr (oldCap == 0) 39 50
  rw [show ab 0 + 480#64 + BitVec.ofNat 64 i * 24#64 = ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) by
    congr 1; simp [BitVec.ofNat_mul]]
  prog_steps_block
  by_cases hold0 : (BitVec.ofNat 64 oldCap == 0#64) = true
  · simp only [hold0, ↓reduceIte]
    exact Entails.trans (by sep_perm) (h0 scr32 hscr32 hold0)
  · simp only [Bool.not_eq_true] at hold0
    simp only [hold0, Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) (hne0 scr32 hscr32 hold0)

private theorem enc_polys_b39_write {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (polysOuterBuf : BitVec 64) (i capLen : Nat) (newBuf : BitVec 64)
    (scr32 oldSlot24 : List (BitVec 8)) (R : SepProp)
    (hscr32 : scr32.length = 32) (hold24 : oldSlot24.length = 24) :
    let hdrBs := leBytes64 (BitVec.ofNat 64 capLen) ++ leBytes64 newBuf ++ leBytes64 (BitVec.ofNat 64 capLen)
    let b8 := (readSlice hdrBs 8 1)[0]'(by rw [readSlice_length (by dsimp only [hdrBs]; simp)]; decide)
    let w9 := word64OfBytesLE (readSlice hdrBs 9 8) 0
    let w16 := word64OfBytesLE (readSlice hdrBs 16 8) 0
    let s1 := writeSlice scr32 0 (leBytes64 w9)
    let s2 := writeSlice s1 7 (leBytes64 w16)
    let ws2_0 := word64OfBytesLE (readSlice s2 0 8) 0
    let ws2_7 := word64OfBytesLE (readSlice s2 7 8) 0
    let s3 := writeSlice s2 16 (leBytes64 ws2_0)
    let s4 := writeSlice s3 23 (leBytes64 ws2_7)
    ((BitVec.ofNat 64 (i * 24) + 24#64 == 0x180#64) = true →
      (ptsToUninit (ab 0 + 864#64) 64 ∗
        ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost 56 []) →
    ((BitVec.ofNat 64 (i * 24) + 24#64 == 0x180#64) = false →
      (ptsToUninit (ab 0 + 864#64) 64 ∗
        ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗ R) ⊢
        encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
          40 [.int .w64 (ab 0 + 928#64), .int .w64 (ab 0 + 864#64),
              .int .w64 (BitVec.ofNat 64 i + 1#64), .int .w64 polysOuterBuf,
              .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64)]) →
    (ptsTo (ab 0 + 864#64) .full s4 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗
      ptsToUninit (ab 0 + 920#64) 8 ∗
      ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 ∗ R) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post tailPost
        39 [.int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 capLen),
            .int .w64 (ab 0 + 864#64), .int .w64 (BitVec.ofNat 64 i + 1#64),
            .int .w64 polysOuterBuf, .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64),
            .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)),
            .int .w64 (BitVec.zeroExtend 64 b8)] := by
  intro hdrBs b8 w9 w16 s1 s2 ws2_0 ws2_7 s3 s4 hdone hloop
  have hhdr_len : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
  have hshuf := polys_hdr_shuffle_eq (BitVec.ofNat 64 capLen) newBuf (BitVec.ofNat 64 capLen)
    scr32 oldSlot24 hscr32 hold24
  dsimp only at hshuf
  have hs4_len : s4.length = 32 := hshuf.1
  set ws4_16 := word64OfBytesLE (readSlice s4 16 8) 0
  set ws4_23 := word64OfBytesLE (readSlice s4 23 8) 0
  set d1 := writeSlice oldSlot24 0 (leBytes64 (BitVec.ofNat 64 capLen))
  set d2 := writeSlice d1 8 [b8]
  set d3 := writeSlice d2 9 (leBytes64 ws4_16)
  set d4 := writeSlice d3 16 (leBytes64 ws4_23)
  have hd1_len : d1.length = 24 := (writeSlice_length (by rw [hold24]; simp)).trans hold24
  have hd2_len : d2.length = 24 := (writeSlice_length (by rw [hd1_len]; simp)).trans hd1_len
  have hd3_len : d3.length = 24 := (writeSlice_length (by rw [hd2_len]; simp)).trans hd2_len
  have hd4_eq : d4 = hdrBs := hshuf.2
  -- B39 [0..9]: 2 slice loads from s4 + pure ops, stopping right before [10] store w64 slot[0..8]
  prog_enter
  prog_steps_block
  have hsp_s4_16 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s4 16 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 16 = ab 0 + 880#64 by bv_solve] at hsp_s4_16
  rw [hsp_s4_16]; prog_steps_block 1; rw [← hsp_s4_16]
  prog_steps_block
  have hsp_s4_23 := ptsTo_slice_split_w64 (ab 0 + 864#64) .full s4 23 (by omega) (by omega)
  rw [show ab 0 + 864#64 + BitVec.ofNat 64 23 = ab 0 + 887#64 by bv_solve] at hsp_s4_23
  rw [hsp_s4_23]; prog_steps_block 1; rw [← hsp_s4_23]
  prog_steps_block
  -- B39 [10]: store w64 slot[0..8] := capLen -> d1 (already stepped by prog_steps_block above)
  -- B39 [11..14]: store w8 slot[8..9] := b8 -> d2
  have hd1_eq : List.take 0 oldSlot24 ++ leBytes64 (BitVec.ofNat 64 capLen) ++ List.drop (0 + 8) oldSlot24 = d1 := by
    dsimp only [d1, writeSlice]; rw [AtomSep.Pure.leBytes64_length]
  rw [hd1_eq]
  have hsp_d8 := ptsTo_slice_split_w8 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full d1 8 (by omega) (by omega)
  rw [hsp_d8]
  prog_steps_block 1
  dsimp only [Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte]
  have hmg_d2 := ptsTo_slice_merge (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) d1 [b8] 8
    (by simp [hd1_len]) (by omega)
  simp only [List.length_singleton] at hmg_d2
  refine Entails.trans (by sep_rw [Entails.of_eq hmg_d2]; sep_perm) ?_
  -- B39 [15..17]: store w64 slot[9..17] := ws4_16 -> d3
  prog_steps_block
  have hsp_d9 := ptsTo_slice_split_w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full d2 9 (by omega) (by omega)
  rw [hsp_d9]
  prog_steps_block 1
  dsimp only [Val.encodeLE, Val.as64]
  have hmg_d3 := ptsTo_slice_merge (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) d2 (leBytes64 ws4_16) 9
    (by simp [hd2_len]) (by omega)
  simp only [AtomSep.Pure.leBytes64_length] at hmg_d3
  refine Entails.trans (by sep_rw [Entails.of_eq hmg_d3]; sep_perm) ?_
  -- B39 [18..20]: reclaim ab+864..928 (64 bytes) right before final store [20] (slot[16..24] := ws4_23 -> d4 = hdrBs)!
  prog_steps_block
  have hreclaim64 : (ptsTo (ab 0 + 864#64) .full s4 ∗
      ptsTo (ab 0 + 896#64) .full hdrBs ∗ ptsToUninit (ab 0 + 920#64) 8) ⊢
      |==> ptsToUninit (ab 0 + 864#64) 64 := by
    have hu32 : ptsTo (ab 0 + 864#64) .full s4 ⊢ |==> ptsToUninit (ab 0 + 864#64) 32 := by
      simpa [hs4_len] using ptsTo_uninit_of_full (ab 0 + 864#64) s4
    have hu24 : ptsTo (ab 0 + 896#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 896#64) 24 := by
      simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 896#64) hdrBs
    refine Entails.trans (sepConj_mono hu32 (sepConj_mono hu24 (bupd_intro _)))
      (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
    rw [show ab 0 + 920#64 = ab 0 + 896#64 + 24#64 by bv_solve,
      ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64),
      show ab 0 + 896#64 = ab 0 + 864#64 + 32#64 by bv_solve,
      ← ptsToUninit_add (by decide : 32 + 32 ≤ 2 ^ 64)]
    exact Entails.rfl
  refine Entails.trans (by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 864#64) .full s4 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗ ptsToUninit (ab 0 + 920#64) 8) ∗ _) ?_
    exact Entails.trans (sepConj_mono hreclaim64 (bupd_intro _)) (bupd_sepConj _ _))
    (wpOps_store_bupd_elim ?_)
  have hsp_d16 := ptsTo_slice_split_w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full d3 16 (by omega) (by omega)
  rw [hsp_d16]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  have hmg_d4 := ptsTo_slice_merge (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) d3 (leBytes64 ws4_23) 16
    (by simp [hd3_len]) (by omega)
  simp only [AtomSep.Pure.leBytes64_length] at hmg_d4
  by_cases heq384 : (BitVec.ofNat 64 (i * 24) + 24#64 == 0x180#64) = true
  · simp only [heq384, ↓reduceIte]
    refine Entails.trans ?_ (hdone heq384)
    rw [← hd4_eq]; sep_rw [Entails.of_eq hmg_d4]; sep_perm
  · simp only [Bool.not_eq_true] at heq384
    simp only [heq384, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (hloop heq384)
    rw [← hd4_eq]; sep_rw [Entails.of_eq hmg_d4]; sep_perm

set_option maxHeartbeats 600000 in
private theorem enc_polys_outer {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr polysOuterBuf : BitVec 64) (pb : ProtoPolynomialEncoder)
    (pbRest : SepProp) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 928 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpb16 : pb.polys.length = 16)
    (hmax : ∀ bs ∈ pb.polys, bs.length ≤ maxReq)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block polysOuterBuf .full pb.polys ∗ pbRest) ⊢
      ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    ∀ (rem i : Nat) (acc : List Poly) (restPolys : List (List (BitVec 8))) (remP remS : Nat),
      i + (rem + 1) = 16 → acc.length = i →
      pb.polys = pb.polys.take i ++ restPolys →
      (restPolys.map fun bs => optAllocCost allocPhys bs.length).sum ≤ remP →
      (restPolys.map fun bs => optAllocCost allocSlots bs.length).sum ≤ remS →
      physAvail - encFromPbExactCost allocPhys pb ≤
        remP - (restPolys.map fun bs => optAllocCost allocPhys bs.length).sum →
      slotsAvail - encFromPbExactCost allocSlots pb ≤
        remS - (restPolys.map fun bs => optAllocCost allocSlots bs.length).sum →
      (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
        ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 24 ∗
        PolySliceOwn Block (ab 0 + 480#64) .full acc ∗
        PolySliceOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
          (List.replicate (rem + 1) { coefficients := [] }) ∗
        ptsToUninit (ab 0 + 864#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
        SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full restPolys ∗
        pbRest ∗ Heap remP remS) ⊢
      encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
        (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
            ((decodePbPolysVal restPolys).map fun tl => { idx := pb.idx, s := .polys (acc ++ tl) }) ∗
          ptsToUninit pbPtr 0x38 ∗
          Heap (physAvail - encFromPbExactCost allocPhys pb)
            (slotsAvail - encFromPbExactCost allocSlots pb)))
        40 [.int .w64 (ab 0 + 928#64), .int .w64 (ab 0 + 864#64),
            .int .w64 (BitVec.ofNat 64 i), .int .w64 polysOuterBuf,
            .int .w64 (BitVec.ofNat 64 (i * 24))] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i acc restPolys remP remS hir hacc_len hpb_split hp_le hs_le hp_ge hs_ge
    have hrest_len : restPolys.length = rem + 1 := by
      have := congrArg List.length hpb_split
      rw [List.length_append, List.length_take_of_le (by omega), hpb16] at this; omega
    obtain ⟨poly_i, tailPolys, rfl⟩ : ∃ x tl, restPolys = x :: tl := by
      cases restPolys with | nil => simp at hrest_len | cons x tl => exact ⟨x, tl, rfl⟩
    have hmem_i : poly_i ∈ pb.polys := by rw [hpb_split]; simp
    have hmax_i : poly_i.length ≤ maxReq := hmax poly_i hmem_i
    have hrepack_cur : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
        SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗
        SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys ∗
        pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb := by
      have hjoin : (SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
          SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗
          SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys) =
          SpqrByteVecSliceOwn Block polysOuterBuf .full pb.polys := by
        conv_rhs => rw [hpb_split]
        rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
        dsimp only [SpqrByteVecSliceOwn]
        rw [bv_add_ofNat_add, show i * 24 + 24 = (i + 1) * 24 by omega]
      exact Entails.trans (by sep_rw [hjoin]; sep_perm) hrepack_pb
    have hpolys16_flat : (PolySliceOwn Block (ab 0 + 480#64) .full acc ∗
        PolySliceOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
          (List.replicate (rem + 1) { coefficients := [] })) ⊢
        FlatVecSliceOwn Block 2 2 (ab 0 + 480#64)
          ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map
            fun (p : Poly) => gf16ListLeBytes p.coefficients) := by
      rw [← polySliceOwn_eq_flatVecSliceOwn, polySliceOwn_append, hacc_len]; exact Entails.rfl
    dsimp only [SpqrByteVecSliceOwn]
    rw [bv_add_ofNat_add polysOuterBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
    refine Entails.trans (by sep_perm : _ ⊢
      SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine sepExists_elim fun inCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun inBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ => ?_
    simp only [↓reduceIte]
    have hrepack_in : (ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
        ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 poly_i.length) ∗
        (if inCap = 0 then emp else ptsTo inBuf .full poly_i ∗
          (ptsToUninit (inBuf + BitVec.ofNat 64 poly_i.length) (inCap - poly_i.length) ∗ Block inBuf inCap))) ⊢
        SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ inCap); refine Entails.trans ?_ (sepExists_intro _ inBuf)
      exact pure_sepConj_intro_left ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩
        (by simp only [↓reduceIte]; sep_cancel)
    -- B40
    prog_enter; prog_steps_block
    by_cases hlen0 : (BitVec.ofNat 64 poly_i.length == 0#64) = true
    · -- Empty poly -> B53 error
      simp only [hlen0, ↓reduceIte]
      have hnil : poly_i = [] := by
        have := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact List.eq_nil_of_length_eq_zero this
      have hdec_err : ((decodePbPolysVal (poly_i :: tailPolys)).map fun tl =>
          ({ idx := pb.idx, s := .polys (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
        unfold decodePbPolysVal; simp [hnil]; rfl
      rw [hdec_err]
      have h53 := enc_b53 (onExit := onExit) (pl := pl) Heap Block maxReq allocPhys allocSlots ab post
        outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map
          fun (p : Poly) => gf16ListLeBytes p.coefficients)
        physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
        hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _))
      refine Entails.trans ?_ h53
      sep_rw [hpolys16_flat, hrepack_in, hrepack_cur]; sep_perm
    · simp only [Bool.not_eq_true] at hlen0
      simp only [hlen0, Bool.false_eq_true, ↓reduceIte]
      -- B41: odd check
      prog_enter; prog_steps_block
      by_cases hodd : (BitVec.ofNat 64 poly_i.length &&& 1#64 != 0#64) = true
      · simp only [hodd, ↓reduceIte]
        have hodd_nat : poly_i.length % 2 = 1 := by
          simp only [bne_iff_ne] at hodd
          have h1 : (BitVec.ofNat 64 poly_i.length &&& 1#64).toNat = poly_i.length % 2 := by
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.and_one_is_mod]
          have h2 : (BitVec.ofNat 64 poly_i.length &&& 1#64).toNat ≠ 0 := fun h =>
            hodd (BitVec.eq_of_toNat_eq h)
          omega
        have hdec_err : ((decodePbPolysVal (poly_i :: tailPolys)).map fun tl =>
            ({ idx := pb.idx, s := .polys (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
          unfold decodePbPolysVal; simp [hodd_nat]; rfl
        rw [hdec_err]
        have h53 := enc_b53 (onExit := onExit) (pl := pl) Heap Block maxReq allocPhys allocSlots ab post
          outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map
            fun (p : Poly) => gf16ListLeBytes p.coefficients)
          physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
          hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _))
        refine Entails.trans ?_ h53
        sep_rw [hpolys16_flat, hrepack_in, hrepack_cur]; sep_perm
      · simp only [Bool.not_eq_true] at hodd
        simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        have hpoly_pos : 0 < poly_i.length := by
          by_contra h0; have h0' : poly_i.length = 0 := by omega
          rw [h0'] at hlen0; exact absurd hlen0 (by decide)
        have heven : poly_i.length % 2 = 0 := by
          simp only [bne_eq_false_iff_eq] at hodd
          have h1 := congrArg BitVec.toNat hodd
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.and_one_is_mod] at h1
          exact h1
        have hlen_eq : poly_i.length = 2 * (poly_i.length / 2) := by omega
        have hin_cap_ne0 : inCap ≠ 0 := by omega
        simp only [hin_cap_ne0, ↓reduceIte] at hrepack_in ⊢
        have hdec_step : ((decodePbPolysVal (poly_i :: tailPolys)).map fun tl =>
              ({ idx := pb.idx, s := .polys (acc ++ tl) } : PolyEncoder)) =
            ((decodePbPolysVal tailPolys).map fun tl =>
              ({ idx := pb.idx, s := .polys ((acc ++ [{ coefficients := bytesToGF16Val poly_i }]) ++ tl) } : PolyEncoder)) := by
          conv_lhs => unfold decodePbPolysVal
          have hne : poly_i.isEmpty = false := by
            cases h : poly_i with | nil => simp [h] at hpoly_pos | cons _ _ => rfl
          simp only [hne, heven, Bool.false_or]
          cases decodePbPolysVal tailPolys <;> simp [Except.map, List.append_assoc]
        rw [hdec_step]
        have hopt_p : optAllocCost allocPhys poly_i.length = allocPhys poly_i.length := by
          unfold optAllocCost; simp [show poly_i.length ≠ 0 by omega]
        have hopt_s : optAllocCost allocSlots poly_i.length = allocSlots poly_i.length := by
          unfold optAllocCost; simp [show poly_i.length ≠ 0 by omega]
        -- B42: load inBuf, shim, alloc(len, 2)
        prog_enter; prog_steps_block
        refine enc_call_shim ?_
        prog_steps_block
        have hlen_toNat : (BitVec.ofNat 64 poly_i.length).toNat = poly_i.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine enc_call_alloc (sz := BitVec.ofNat 64 poly_i.length) (align := 2#64)
          (pa := remP) (sa := remS) rfl
          (by rw [hlen_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl]
              exact ⟨by omega, hmax_i, by decide, by omega,
                by simp [hopt_p] at hp_le; omega, by simp [hopt_s] at hs_le; omega⟩)
          (by sep_perm) fun newBuf hnew_ne hnew_al16 hnew_bnd => ?_
        rw [hlen_toNat] at hnew_bnd ⊢
        prog_steps_block
        prog_branch_false by exact beq_eq_false_iff_ne.mpr hnew_ne
        -- B43: store len=0 at ab+912, cap=k_tot at ab+896, ptr=newBuf at ab+904
        have hscr_split : ptsToUninit (ab 0 + 864#64) 64 =
            (ptsToUninit (ab 0 + 864#64) 32 ∗ ptsToUninit (ab 0 + 896#64) 8 ∗
              ptsToUninit (ab 0 + 904#64) 8 ∗ ptsToUninit (ab 0 + 912#64) 8 ∗
              ptsToUninit (ab 0 + 920#64) 8) := by
          change ptsToUninit (ab 0 + 864#64) (32 + (8 + (8 + (8 + 8)))) = _
          rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            show ab 0 + 864#64 + 32#64 = ab 0 + 896#64 by bv_solve,
            show ab 0 + 896#64 + 8#64 = ab 0 + 904#64 by bv_solve,
            show ab 0 + 904#64 + 8#64 = ab 0 + 912#64 by bv_solve,
            show ab 0 + 912#64 + 8#64 = ab 0 + 920#64 by bv_solve]
        have hlsr : (BitVec.ofNat 64 poly_i.length) >>> 1 = BitVec.ofNat 64 (poly_i.length / 2) := by
          conv_lhs => rw [hlen_eq]
          exact lsr1_eq_half (by omega)
        rw [hscr_split]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE, Val.as64]
        rw [hlsr]
        have hktot_pos : 0 < poly_i.length / 2 := by omega
        -- Enter inner loop B45 -> B48
        have hinner := enc_polys_inner (onExit := onExit) (pl := pl)
          Heap Block maxReq allocPhys allocSlots ab post
          (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
              ((decodePbPolysVal tailPolys).map fun tl =>
                { idx := pb.idx, s := .polys ((acc ++ [{ coefficients := bytesToGF16Val poly_i }]) ++ tl) }) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)))
          inBuf newBuf (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 i)
          polysOuterBuf (BitVec.ofNat 64 (i * 24) + 24#64)
          poly_i (poly_i.length / 2) hlen_eq (by omega) (by omega) (by omega)
          (poly_i.length / 2 - 1) 0 0#64
          (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
            ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
            ptsToUninit (ab 0 + 456#64) 24 ∗
            PolySliceOwn Block (ab 0 + 480#64) .full acc ∗
            PolySliceOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
              (List.replicate (rem + 1) { coefficients := [] }) ∗
            ptsToUninit (ab 0 + 864#64) 32 ∗ ptsToU64 (ab 0 + 904#64) .full newBuf ∗
            ptsToUninit (ab 0 + 920#64) 8 ∗ Block newBuf poly_i.length ∗
            ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
            SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
            ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
            ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
            ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 poly_i.length) ∗
            ptsToUninit (inBuf + BitVec.ofNat 64 poly_i.length) (inCap - poly_i.length) ∗
            Block inBuf inCap ∗
            SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys ∗
            pbRest ∗ Heap (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length))
          (by omega)
        rw [show 2 * (poly_i.length / 2) = poly_i.length by omega] at hinner
        refine Entails.trans ?_ (hinner ?_)
        · simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero,
            show 2 * (poly_i.length / 2 - 1 + 1) = poly_i.length by omega]
          sep_perm
        · -- B48 -> B49 -> (B39 | B50 -> B39)
          simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero]
          let hdrBs := leBytes64 (BitVec.ofNat 64 (poly_i.length / 2)) ++
            leBytes64 newBuf ++ leBytes64 (BitVec.ofNat 64 (poly_i.length / 2))
          have hhdr_merge : (ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 (poly_i.length / 2)) ∗
              ptsToU64 (ab 0 + 904#64) .full newBuf ∗
              ptsToU64 (ab 0 + 912#64) .full (BitVec.ofNat 64 (poly_i.length / 2))) =
              ptsTo (ab 0 + 896#64) .full hdrBs := by
            dsimp only [hdrBs]; unfold ptsToU64
            rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
              ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
              show ab 0 + 896#64 + 8#64 = ab 0 + 904#64 by bv_solve,
              show ab 0 + 904#64 + 8#64 = ab 0 + 912#64 by bv_solve]
          -- Unpack old PolyOwn at slot i
          dsimp only [List.replicate_succ, PolySliceOwn]
          rw [bv_add_ofNat_add (ab 0 + 480#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          refine Entails.trans (by sep_perm : _ ⊢
            PolyOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full { coefficients := [] } ∗ _) ?_
          unfold PolyOwn SpqrFlatVecOwn
          rw [sepExists_sepConj_left]; refine sepExists_elim fun oldCap => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun oldBuf => ?_
          dsimp only; rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hslot24, _, hold_le, hold_cap63, hold_req63, hold_ne, hold_al, hold_bnd⟩ => ?_
          simp only [↓reduceIte]
          let oldSlot24 := leBytes64 (BitVec.ofNat 64 oldCap) ++ leBytes64 oldBuf ++
            leBytes64 (BitVec.ofNat 64 ((gf16ListLeBytes []).length / 2))
          have hold24_len : oldSlot24.length = 24 := by dsimp only [oldSlot24]; simp
          have hmerge_old : (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full oldBuf ∗
              ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full
                (BitVec.ofNat 64 ((gf16ListLeBytes []).length / 2))) =
              ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 := by
            dsimp only [oldSlot24]; unfold ptsToU64
            rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
              ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
              show ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64 + 8#64 =
                ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64 by bv_solve]
          have hrepack_new : (ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗
              ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val poly_i)) ∗
              Block newBuf poly_i.length) ⊢
              PolyOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
                { coefficients := bytesToGF16Val poly_i } := by
            have hgl : (gf16ListLeBytes (bytesToGF16Val poly_i)).length = poly_i.length := by
              rw [gf16ListLeBytes_length, bytesToGF16Val_length poly_i heven]; omega
            have hsplit_h : ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs =
                (ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 (poly_i.length / 2)) ∗
                  ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full newBuf ∗
                  ptsToU64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full
                    (BitVec.ofNat 64 (poly_i.length / 2))) := by
              dsimp only [hdrBs]; unfold ptsToU64
              rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                show ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 8#64 + 8#64 =
                  ab 0 + 480#64 + BitVec.ofNat 64 (i * 24) + 16#64 by bv_solve]
            rw [hsplit_h]; unfold PolyOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ (poly_i.length / 2))
            refine Entails.trans ?_ (sepExists_intro _ newBuf)
            simp only [hgl, show poly_i.length / 2 ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
              Nat.zero_mul, ptsToUninit_zero, emp_sepConj,
              show poly_i.length / 2 * 2 = poly_i.length by omega]
            exact pure_sepConj_intro_left ⟨hslot24, trivial, Nat.le_refl _, by omega, by omega,
              hnew_ne, by omega, by omega⟩ (by sep_cancel)
          have hacc_append : (PolySliceOwn Block (ab 0 + 480#64) .full acc ∗
              PolyOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full
                { coefficients := bytesToGF16Val poly_i }) ⊢
              PolySliceOwn Block (ab 0 + 480#64) .full (acc ++ [{ coefficients := bytesToGF16Val poly_i }]) := by
            rw [polySliceOwn_append, hacc_len]; dsimp only [PolySliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          -- Shared continuation from B39 (parameterized by scr32)
          have hfinish_b39 : ∀ (scr32 : List (BitVec 8)) (hscr32 : scr32.length = 32),
              let s1 := writeSlice scr32 0 (leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0))
              let s2 := writeSlice s1 7 (leBytes64 (word64OfBytesLE (readSlice hdrBs 16 8) 0))
              let s3 := writeSlice s2 16 (leBytes64 (word64OfBytesLE (readSlice s2 0 8) 0))
              let s4 := writeSlice s3 23 (leBytes64 (word64OfBytesLE (readSlice s2 7 8) 0))
              (ptsTo (ab 0 + 864#64) .full s4 ∗ ptsTo (ab 0 + 896#64) .full hdrBs ∗
                ptsToUninit (ab 0 + 920#64) 8 ∗
                ptsTo (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 ∗
                (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full outPtr ∗
                  ptsToU64 (ab 0 + 64#64) .full pbPtr ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
                  ptsToUninit (ab 0 + 456#64) 24 ∗
                  PolySliceOwn Block (ab 0 + 480#64) .full acc ∗
                  PolySliceOwn Block (ab 0 + 480#64 + BitVec.ofNat 64 ((i + 1) * 24)) .full
                    (List.replicate rem { coefficients := [] }) ∗
                  ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val poly_i)) ∗
                  Block newBuf poly_i.length ∗
                  ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                  SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
                  SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗
                  SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys ∗
                  pbRest ∗ Heap (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length))) ⊢
              encWpBlk (onExit := onExit) pl Heap Block maxReq allocPhys allocSlots ab post
                (fun _ => |==> (PolyEncoderResTag64Own Block outPtr
                    ((decodePbPolysVal tailPolys).map fun tl =>
                      { idx := pb.idx, s := .polys ((acc ++ [{ coefficients := bytesToGF16Val poly_i }]) ++ tl) }) ∗
                  ptsToUninit pbPtr 0x38 ∗
                  Heap (physAvail - encFromPbExactCost allocPhys pb)
                    (slotsAvail - encFromPbExactCost allocSlots pb)))
                39 [.int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 (poly_i.length / 2)),
                    .int .w64 (ab 0 + 864#64), .int .w64 (BitVec.ofNat 64 i + 1#64),
                    .int .w64 polysOuterBuf, .int .w64 (BitVec.ofNat 64 (i * 24) + 24#64),
                    .int .w64 (ab 0 + 480#64 + BitVec.ofNat 64 (i * 24)),
                    .int .w64 (BitVec.zeroExtend 64
                      ((readSlice hdrBs 8 1)[0]'(by rw [readSlice_length (by dsimp only [hdrBs]; simp)]; decide)))] := by
            intro scr32 hscr32 s1 s2 s3 s4
            refine enc_polys_b39_write Heap Block maxReq allocPhys allocSlots ab post _
              polysOuterBuf i (poly_i.length / 2) newBuf scr32 oldSlot24 _ hscr32 hold24_len ?_ ?_
            · intro heq384
              cases rem with
              | zero =>
                have htail_nil : tailPolys = [] := by
                  have := hrest_len; simp at this; exact this
                subst htail_nil
                simp only [decodePbPolysVal, Except.map, List.append_nil] at hp_ge hs_ge ⊢
                dsimp only [List.replicate, PolySliceOwn]
                have hjoin_all : (SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
                    SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i) =
                    SpqrByteVecSliceOwn Block polysOuterBuf .full pb.polys := by
                  conv_rhs => rw [hpb_split]
                  rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
                  dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
                have h56 := enc_b56 (onExit := onExit) (pl := pl) Heap Block maxReq allocPhys allocSlots ab post
                  outPtr pbPtr pb (acc ++ [{ coefficients := bytesToGF16Val poly_i }])
                  (SpqrByteVecSliceOwn Block polysOuterBuf .full pb.polys ∗ pbRest)
                  physAvail slotsAvail (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length)
                  hab_bnd hout_bnd (by simp [hacc_len]; omega)
                  (by sep_rw [hrepack_pb]; sep_perm) hHeapMono
                  (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega)
                refine Entails.trans ?_ h56
                sep_rw [hrepack_new, hacc_append, Entails.of_eq hjoin_all]; sep_perm
              | succ r' =>
                exfalso; simp only [beq_iff_eq] at heq384
                have h := congrArg BitVec.toNat heq384
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
                  show (0x180#64 : BitVec 64).toNat = 384 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
                omega
            · intro heq384
              cases rem with
              | zero =>
                exfalso; simp only [beq_eq_false_iff_ne] at heq384
                exact heq384 (by
                  rw [show BitVec.ofNat 64 (i * 24) + 24#64 = BitVec.ofNat 64 (i * 24 + 24) by
                        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]]
                  congr 1; omega)
              | succ r' =>
                have htake1 : pb.polys = pb.polys.take (i + 1) ++ tailPolys :=
                  take_succ_split_enc (by omega) hpb_split
                have hjoin_in : (SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
                    SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i) =
                    SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take (i + 1)) := by
                  have htk : pb.polys.take (i + 1) = pb.polys.take i ++ [poly_i] := by
                    have hlen_t := List.length_take_of_le (l := pb.polys) (by omega : i ≤ pb.polys.length)
                    conv_lhs => rw [hpb_split]
                    rw [show i + 1 = (pb.polys.take i).length + 1 by omega, List.take_append,
                      List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
                  rw [htk, byteVecSliceOwn_append, List.length_take_of_le (by omega)]
                  dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
                rw [show BitVec.ofNat 64 (i * 24) + 24#64 = BitVec.ofNat 64 ((i + 1) * 24) by
                      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega,
                  show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
                      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
                have hrec := ih r' (Nat.lt_succ_self r') (i + 1)
                  (acc ++ [{ coefficients := bytesToGF16Val poly_i }])
                  tailPolys (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length)
                  (by omega) (by simp [hacc_len]) htake1
                  (by simp [hopt_p] at hp_le; omega) (by simp [hopt_s] at hs_le; omega)
                  (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega)
                refine Entails.trans ?_ hrec
                sep_rw [hrepack_new, hacc_append, Entails.of_eq hjoin_in]; sep_perm
          -- Step B48 -> B49 -> (B39 | B50 -> B39)
          refine Entails.trans (by sep_rw [Entails.of_eq hhdr_merge]; sep_perm)
            (enc_polys_b48_b49 Heap Block maxReq allocPhys allocSlots ab post _
              polysOuterBuf i (poly_i.length / 2) oldCap newBuf _ (by omega) (by omega) ?_ ?_)
          · intro scr32 hscr32; dsimp only; intro hold0
            have hc0 : oldCap = 0 := (cap_ofNat64_eq_zero_iff hold_cap63).mp (beq_iff_eq.mp hold0)
            simp only [hc0, ↓reduceIte, emp_sepConj]
            have hf := hfinish_b39 scr32 hscr32
            refine Entails.trans ?_ hf
            rw [hc0] at hmerge_old; rw [← hmerge_old]; sep_rw [hrepack_in]; sep_perm
          · intro scr32 hscr32; dsimp only; intro hold0
            have hcne : oldCap ≠ 0 := fun h0 => by
              rw [h0] at hold0; exact absurd hold0 (by decide)
            simp only [hcne, ↓reduceIte, gf16ListLeBytes_nil, List.length_nil, Nat.zero_div,
              Nat.zero_mul, Nat.sub_zero, BitVec.add_zero, ptsTo_nil, emp_sepConj]
            -- B50: load oldBuf, dealloc -> B39
            prog_enter; prog_steps_block
            refine enc_call_dealloc (ptr := oldBuf) (req := oldCap * 2)
              (pa := remP - allocPhys poly_i.length) (sa := remS - allocSlots poly_i.length)
              rfl hold_ne (by sep_perm) ?_
            prog_steps_block 1
            have hf := hfinish_b39 scr32 hscr32
            refine Entails.trans ?_ hf
            rw [← hmerge_old]; sep_rw [hrepack_in]; sep_perm

public section

/-- Allocator-parametric `Tag64` `AbiCallOk` contract for `PolyEncoder::from_pb`. -/
theorem poly_encoder_from_pb_tag64_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hro_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) :=
    Entails.trans (Entails.trans hro (roData_cst16_off180 pl)) (pure_sepConj_elim_left fun _ => Entails.rfl)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1] =>
            let costP := encFromPbExactCost D.A.allocPhys pb
            let costS := encFromPbExactCost D.A.allocSlots pb
            ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
            ⌜a0 = outPtr ∧ a1 = pbPtr ∧
              PolyEncoder.fromPb pb = .ok res ∧
              outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
              PolyEncFromPbExactMaxOk D.A.maxReq pb ∧
              costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
            ptsToUninit outPtr 0x190 ∗
            ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
            D.A.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ _ =>
        let costP := encFromPbExactCost D.A.allocPhys pb
        let costS := encFromPbExactCost D.A.allocSlots pb
        PolyEncoderResTag64Own D.A.Block outPtr res ∗
        ptsToUninit pbPtr 0x38 ∗
        D.A.Heap (physAvail - costP) (slotsAvail - costS) }
  have hOk : AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrPolyEncFromPb_cc
        (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca (encFromPb_lowerSound D hpl hctx) ?_
    intro args ab hab
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
    · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
    · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w0 a0 =>
        cases w0 with
        | w64 =>
          cases v1 with
          | int w1 a1 =>
            cases w1 with
            | w64 =>
              have hall : spqrPolyEncFromPb_l2_dead.allocas = [{ size := 928, align := 16 }] := rfl
              dsimp only [v4Spec]
              rw [hall, allocaRes_singleton]
              dsimp only
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜a0 = outPtr ∧ a1 = pbPtr ∧ PolyEncoder.fromPb pb = .ok res ∧
                  outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
                  PolyEncFromPbExactMaxOk D.A.maxReq pb ∧
                  encFromPbExactCost D.A.allocPhys pb ≤ physAvail ∧
                  encFromPbExactCost D.A.allocSlots pb ≤ slotsAvail⌝ ∗
                ⌜(ab 0).toNat + 928 ≤ 2 ^ 64⌝ ∗
                (ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
                  ptsToUninit (ab 0) 928 ∗ ptsToUninit outPtr 0x190 ∗
                  ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗ D.A.Heap physAvail slotsAvail)) ?_
              refine pure_sepConj_elim_left fun ⟨ha0, ha1, hfrom_pb, hout_bnd, hpb_bnd, hmax_ok, hp_cost, hs_cost⟩ => ?_
              refine pure_sepConj_elim_left fun hab_bnd => ?_
              subst ha0 ha1
              have hres_val : polyEncoderFromPbVal pb = res := by
                rw [polyEncoder_fromPb_eq_ok] at hfrom_pb; exact Except.ok.inj hfrom_pb
              -- Unpack ProtoPolyEncoderOwn
              have hopen_pts : SpqrNestedByteVecOwn D.A.Block a1 .full pb.pts ⊢
                  ∃ₛ ptsCap, ∃ₛ ptsBuf,
                    ⌜a1.toNat + 24 ≤ 2 ^ 64 ∧ pb.pts.length ≤ ptsCap ∧ ptsCap * 24 < 2 ^ 63 ∧
                      ptsBuf ≠ 0#64 ∧ ptsBuf.toNat % 8 = 0 ∧ ptsBuf.toNat + ptsCap * 24 ≤ 2 ^ 64⌝ ∗
                    ptsToU64 a1 .full (BitVec.ofNat 64 ptsCap) ∗ ptsToU64 (a1 + 8#64) .full ptsBuf ∗
                    ptsToU64 (a1 + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
                    (if ptsCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block ptsBuf .full pb.pts ∗
                      (ptsToUninit (ptsBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((ptsCap - pb.pts.length) * 24) ∗
                        D.A.Block ptsBuf (ptsCap * 24))) := by
                unfold SpqrNestedByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl
              have hopen_polys : SpqrNestedByteVecOwn D.A.Block (a1 + 0x18#64) .full pb.polys ⊢
                  ∃ₛ polysCap, ∃ₛ polysBuf,
                    ⌜(a1 + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.polys.length ≤ polysCap ∧ polysCap * 24 < 2 ^ 63 ∧
                      polysBuf ≠ 0#64 ∧ polysBuf.toNat % 8 = 0 ∧ polysBuf.toNat + polysCap * 24 ≤ 2 ^ 64⌝ ∗
                    ptsToU64 (a1 + 0x18#64) .full (BitVec.ofNat 64 polysCap) ∗
                    ptsToU64 (a1 + 0x18#64 + 8#64) .full polysBuf ∗
                    ptsToU64 (a1 + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
                    (if polysCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block polysBuf .full pb.polys ∗
                      (ptsToUninit (polysBuf + BitVec.ofNat 64 (pb.polys.length * 24)) ((polysCap - pb.polys.length) * 24) ∗
                        D.A.Block polysBuf (polysCap * 24))) := by
                unfold SpqrNestedByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl
              refine Entails.trans (by sep_perm : _ ⊢ ProtoPolyEncoderOwn D.A.Block a1 .full pb ∗ _) ?_
              unfold ProtoPolyEncoderOwn
              rw [sepExists_sepConj_left]; refine sepExists_elim fun pad4 => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
              refine Entails.trans (by sep_perm : _ ⊢ SpqrNestedByteVecOwn D.A.Block a1 .full pb.pts ∗ _) ?_
              refine Entails.trans (sepConj_mono hopen_pts Entails.rfl) ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun ptsCap => ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun ptsBuf => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpts_h24, hpts_le, hpts_cap63, hpts_ne, hpts_al, hpts_bnd⟩ => ?_
              refine Entails.trans (by sep_perm : _ ⊢ SpqrNestedByteVecOwn D.A.Block (a1 + 0x18#64) .full pb.polys ∗ _) ?_
              refine Entails.trans (sepConj_mono hopen_polys Entails.rfl) ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun polysCap => ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun polysBuf => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpolys_h24, hpolys_le, hpolys_cap63, hpolys_ne, hpolys_al, hpolys_bnd⟩ => ?_
              have hrepack_pts_nested : (ptsToU64 a1 .full (BitVec.ofNat 64 ptsCap) ∗
                  ptsToU64 (a1 + 8#64) .full ptsBuf ∗
                  ptsToU64 (a1 + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
                  (if ptsCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block ptsBuf .full pb.pts ∗
                    (ptsToUninit (ptsBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((ptsCap - pb.pts.length) * 24) ∗
                      D.A.Block ptsBuf (ptsCap * 24)))) ⊢
                  SpqrNestedByteVecOwn D.A.Block a1 .full pb.pts := by
                unfold SpqrNestedByteVecOwn
                refine Entails.trans ?_ (sepExists_intro _ ptsCap); refine Entails.trans ?_ (sepExists_intro _ ptsBuf)
                exact pure_sepConj_intro_left ⟨hpts_h24, hpts_le, hpts_cap63, hpts_ne, hpts_al, hpts_bnd⟩
                  (by simp only [↓reduceIte]; sep_cancel)
              have hrepack_polys_nested : (ptsToU64 (a1 + 0x18#64) .full (BitVec.ofNat 64 polysCap) ∗
                  ptsToU64 (a1 + 0x18#64 + 8#64) .full polysBuf ∗
                  ptsToU64 (a1 + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
                  (if polysCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block polysBuf .full pb.polys ∗
                    (ptsToUninit (polysBuf + BitVec.ofNat 64 (pb.polys.length * 24)) ((polysCap - pb.polys.length) * 24) ∗
                      D.A.Block polysBuf (polysCap * 24)))) ⊢
                  SpqrNestedByteVecOwn D.A.Block (a1 + 0x18#64) .full pb.polys := by
                unfold SpqrNestedByteVecOwn
                refine Entails.trans ?_ (sepExists_intro _ polysCap); refine Entails.trans ?_ (sepExists_intro _ polysBuf)
                exact pure_sepConj_intro_left ⟨hpolys_h24, hpolys_le, hpolys_cap63, hpolys_ne, hpolys_al, hpolys_bnd⟩
                  (by simp only [↓reduceIte]; sep_cancel)
              have hrepack_pb_all : (SpqrNestedByteVecOwn D.A.Block a1 .full pb.pts ∗
                  SpqrNestedByteVecOwn D.A.Block (a1 + 0x18#64) .full pb.polys ∗
                  ptsToU32 (a1 + 0x30#64) .full pb.idx ∗ ptsTo (a1 + 0x34#64) .full pad4) ⊢
                  ProtoPolyEncoderOwn D.A.Block a1 .full pb := by
                unfold ProtoPolyEncoderOwn
                refine Entails.trans ?_ (sepExists_intro _ pad4)
                exact pure_sepConj_intro_left ⟨hpb_bnd, hpad4⟩ (by sep_cancel)
              have ha1_28 : a1 + 0x18#64 + 16#64 = a1 + 0x28#64 := by bv_solve
              have ha1_20 : a1 + 0x18#64 + 8#64 = a1 + 0x20#64 := by bv_solve
              rw [ha1_28, ha1_20] at hrepack_polys_nested ⊢
              let fnPost : List Val → SepProp := fun rets =>
                |==> (allocaRes spqrPolyEncFromPb_l2_dead.allocas ab ∗ v4Spec.post [.int .w64 a0, .int .w64 a1] rets)
              change _ ⊢ encWpBlk (onExit := onExit) pl D.A.Heap D.A.Block D.A.maxReq
                D.A.allocPhys D.A.allocSlots ab fnPost
                (fun _ => |==> (PolyEncoderResTag64Own D.A.Block a0 res ∗ ptsToUninit a1 0x38 ∗
                  D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
                    (slotsAvail - encFromPbExactCost D.A.allocSlots pb)))
                0 [.int .w64 a0, .int .w64 a1]
              -- B0: load pb.pts.length and pb.polys.length, branch on pts.length == 0
              prog_enter; prog_steps_block
              by_cases hpts0 : (BitVec.ofNat 64 pb.pts.length == 0#64) = true
              · -- pb.pts.length == 0 -> B21 (check pb.polys.length != 16)
                simp only [hpts0, ↓reduceIte]
                have hpts_len0 : pb.pts.length = 0 := by
                  have := congrArg BitVec.toNat (beq_iff_eq.mp hpts0)
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                have hpts_empty : pb.pts.isEmpty = true := by
                  cases h : pb.pts with | nil => rfl | cons _ _ => simp [h] at hpts_len0
                prog_enter; prog_steps_block
                by_cases hpolys_ne16 : (BitVec.ofNat 64 pb.polys.length != 16#64) = true
                · -- pb.polys.length ≠ 16 -> B51 early error
                  simp only [hpolys_ne16, ↓reduceIte]
                  have hne16 : pb.polys.length ≠ 16 := by
                    intro h16; rw [h16] at hpolys_ne16; exact absurd hpolys_ne16 (by decide)
                  have herr : res = .error .serializationInvalid := by
                    rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_empty, hne16]
                  rw [herr]
                  have h51 := enc_b51 (onExit := onExit) (pl := pl) D.A.Heap D.A.Block D.A.maxReq
                    D.A.allocPhys D.A.allocSlots ab fnPost a0 a1 pb physAvail slotsAvail hab_bnd hout_bnd
                    (fun hp hs => D.A.Heap_mono hp hs)
                  refine Entails.trans ?_ h51
                  sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
                · -- pb.polys.length = 16 -> B22..B38 -> B40 polys outer loop
                  simp only [Bool.not_eq_true] at hpolys_ne16
                  simp only [hpolys_ne16, Bool.false_eq_true, ↓reduceIte]
                  have hpolys16 : pb.polys.length = 16 := by
                    simp only [bne_eq_false_iff_eq] at hpolys_ne16
                    have := congrArg BitVec.toNat hpolys_ne16
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                  have hpolys_cap_ne0 : polysCap ≠ 0 := by omega
                  simp only [hpolys_cap_ne0, ↓reduceIte] at hrepack_polys_nested ⊢
                  have ⟨h2_max, hmax_polys⟩ := hmax_ok.2 hpts_empty hpolys16
                  have hcost_p : encFromPbExactCost D.A.allocPhys pb =
                      16 * D.A.allocPhys 2 + (pb.polys.map fun bs => optAllocCost D.A.allocPhys bs.length).sum := by
                    unfold encFromPbExactCost; simp [hpts_empty, hpolys16]
                  have hcost_s : encFromPbExactCost D.A.allocSlots pb =
                      16 * D.A.allocSlots 2 + (pb.polys.map fun bs => optAllocCost D.A.allocSlots bs.length).sum := by
                    unfold encFromPbExactCost; simp [hpts_empty, hpolys16]
                  rw [hcost_p] at hp_cost; rw [hcost_s] at hs_cost
                  have hres_polys : ((decodePbPolysVal pb.polys).map fun tl =>
                      ({ idx := pb.idx, s := .polys ([] ++ tl) } : PolyEncoder)) = res := by
                    rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_empty, hpolys16]
                  rw [← hres_polys]
                  refine Entails.trans (by sep_perm)
                    (enc_b22_b38_init D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots ab fnPost _
                      a0 a1 polysBuf physAvail slotsAvail _ hab_bnd h2_max (by omega) (by omega) ?_)
                  have houter := enc_polys_outer (onExit := onExit) (pl := pl)
                    D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots ab fnPost a0 a1 polysBuf pb
                    (ptsToU64 a1 .full (BitVec.ofNat 64 ptsCap) ∗ ptsToU64 (a1 + 8#64) .full ptsBuf ∗
                      ptsToU64 (a1 + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
                      (if ptsCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block ptsBuf .full pb.pts ∗
                        (ptsToUninit (ptsBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((ptsCap - pb.pts.length) * 24) ∗
                          D.A.Block ptsBuf (ptsCap * 24))) ∗
                      ptsToU64 (a1 + 0x18#64) .full (BitVec.ofNat 64 polysCap) ∗
                      ptsToU64 (a1 + 0x20#64) .full polysBuf ∗
                      ptsToU64 (a1 + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
                      ptsToUninit (polysBuf + BitVec.ofNat 64 (pb.polys.length * 24)) ((polysCap - pb.polys.length) * 24) ∗
                      D.A.Block polysBuf (polysCap * 24) ∗ ptsTo (a1 + 0x34#64) .full pad4)
                    physAvail slotsAvail hab_bnd hout_bnd hpolys16 hmax_polys
                    (by sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_perm)
                    (fun hp hs => D.A.Heap_mono hp hs)
                    15 0 [] pb.polys (physAvail - 16 * D.A.allocPhys 2) (slotsAvail - 16 * D.A.allocSlots 2)
                    rfl rfl rfl (by omega) (by omega) (by rw [hcost_p]; omega) (by rw [hcost_s]; omega)
                  refine Entails.trans ?_ houter
                  simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero, show (15 + 1 : Nat) = 16 from rfl]
                  dsimp only [PolySliceOwn, SpqrByteVecSliceOwn]
                  simp only [emp_sepConj]
                  sep_cancel
              · -- pb.pts.length ≠ 0 -> B1 (check pb.polys.length != 0) -> B2 (check pb.pts.length != 16) -> B3 -> B4
                simp only [Bool.not_eq_true] at hpts0
                simp only [hpts0, Bool.false_eq_true, ↓reduceIte]
                have hpts_ne0 : pb.pts.length ≠ 0 := fun h0 => by rw [h0] at hpts0; exact absurd hpts0 (by decide)
                have hpts_nempty : (!pb.pts.isEmpty) = true := by
                  cases h : pb.pts with | nil => simp [h] at hpts_ne0 | cons _ _ => rfl
                prog_enter; prog_steps_block
                by_cases hpolys_ne0 : (BitVec.ofNat 64 pb.polys.length != 0#64) = true
                · -- pb.polys.length ≠ 0 -> B51 early error
                  simp only [hpolys_ne0, ↓reduceIte]
                  have hne0 : pb.polys.length ≠ 0 := fun h0 => by rw [h0] at hpolys_ne0; exact absurd hpolys_ne0 (by decide)
                  have hne_b : (!pb.polys.isEmpty) = true := by
                    cases h : pb.polys with | nil => simp [h] at hne0 | cons _ _ => rfl
                  have herr : res = .error .serializationInvalid := by
                    rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hne_b]
                  rw [herr]
                  have h51 := enc_b51 (onExit := onExit) (pl := pl) D.A.Heap D.A.Block D.A.maxReq
                    D.A.allocPhys D.A.allocSlots ab fnPost a0 a1 pb physAvail slotsAvail hab_bnd hout_bnd
                    (fun hp hs => D.A.Heap_mono hp hs)
                  refine Entails.trans ?_ h51
                  sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
                · simp only [Bool.not_eq_true] at hpolys_ne0
                  simp only [hpolys_ne0, Bool.false_eq_true, ↓reduceIte]
                  have hpolys0 : pb.polys.length = 0 := by
                    simp only [bne_eq_false_iff_eq] at hpolys_ne0
                    have := congrArg BitVec.toNat hpolys_ne0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                  have hpolys_empty : pb.polys.isEmpty = true := by
                    cases h : pb.polys with | nil => rfl | cons _ _ => simp [h] at hpolys0
                  prog_enter; prog_steps_block
                  by_cases hpts_ne16 : (BitVec.ofNat 64 pb.pts.length != 16#64) = true
                  · -- pb.pts.length ≠ 16 -> B51 early error
                    simp only [hpts_ne16, ↓reduceIte]
                    have hne16 : pb.pts.length ≠ 16 := fun h16 => by rw [h16] at hpts_ne16; exact absurd hpts_ne16 (by decide)
                    have herr : res = .error .serializationInvalid := by
                      rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hpolys_empty, hne16]
                    rw [herr]
                    have h51 := enc_b51 (onExit := onExit) (pl := pl) D.A.Heap D.A.Block D.A.maxReq
                      D.A.allocPhys D.A.allocSlots ab fnPost a0 a1 pb physAvail slotsAvail hab_bnd hout_bnd
                      (fun hp hs => D.A.Heap_mono hp hs)
                    refine Entails.trans ?_ h51
                    sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
                  · -- pb.pts.length = 16, pb.polys = [] -> B3 -> B4 points outer loop
                    simp only [Bool.not_eq_true] at hpts_ne16
                    simp only [hpts_ne16, Bool.false_eq_true, ↓reduceIte]
                    have hpts16 : pb.pts.length = 16 := by
                      simp only [bne_eq_false_iff_eq] at hpts_ne16
                      have := congrArg BitVec.toNat hpts_ne16
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                    have hpts_cap_ne0 : ptsCap ≠ 0 := by omega
                    simp only [hpts_cap_ne0, ↓reduceIte] at hrepack_pts_nested ⊢
                    have hmax_pts := hmax_ok.1 hpts_nempty hpolys_empty hpts16
                    have hcost_p : encFromPbExactCost D.A.allocPhys pb =
                        (pb.pts.map fun bs => optAllocCost D.A.allocPhys (2 * bs.length)).sum := by
                      unfold encFromPbExactCost; simp [hpts_nempty, hpolys_empty, hpts16]
                    have hcost_s : encFromPbExactCost D.A.allocSlots pb =
                        (pb.pts.map fun bs => optAllocCost D.A.allocSlots (2 * bs.length)).sum := by
                      unfold encFromPbExactCost; simp [hpts_nempty, hpolys_empty, hpts16]
                    rw [hcost_p] at hp_cost; rw [hcost_s] at hs_cost
                    have hres_pts : ((decodePbPointsVal pb.pts).map fun tl =>
                        ({ idx := pb.idx, s := .points ([] ++ tl) } : PolyEncoder)) = res := by
                      rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hpolys_empty, hpts16]
                    rw [← hres_pts]
                    refine Entails.trans (by sep_perm)
                      (enc_b3_init D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots ab fnPost _
                        a0 a1 ptsBuf _ hab_bnd fun u => ?_)
                    have houter := enc_pts_outer (onExit := onExit) (pl := pl)
                      D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots ab fnPost a0 a1 ptsBuf pb
                      (ptsToU64 a1 .full (BitVec.ofNat 64 ptsCap) ∗ ptsToU64 (a1 + 8#64) .full ptsBuf ∗
                        ptsToU64 (a1 + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
                        ptsToUninit (ptsBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((ptsCap - pb.pts.length) * 24) ∗
                        D.A.Block ptsBuf (ptsCap * 24) ∗
                        ptsToU64 (a1 + 0x18#64) .full (BitVec.ofNat 64 polysCap) ∗
                        ptsToU64 (a1 + 0x20#64) .full polysBuf ∗
                        ptsToU64 (a1 + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
                        (if polysCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block polysBuf .full pb.polys ∗
                          (ptsToUninit (polysBuf + BitVec.ofNat 64 (pb.polys.length * 24)) ((polysCap - pb.polys.length) * 24) ∗
                            D.A.Block polysBuf (polysCap * 24))) ∗
                        ptsTo (a1 + 0x34#64) .full pad4)
                      physAvail slotsAvail hab_bnd hout_bnd hpts16 hmax_pts D.A.maxReq_le
                      (by sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_perm)
                      (fun hp hs => D.A.Heap_mono hp hs)
                      15 0 u [] pb.pts physAvail slotsAvail rfl rfl rfl hp_cost hs_cost
                      (by rw [hcost_p]) (by rw [hcost_s])
                    refine Entails.trans ?_ houter
                    simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero, show (15 + 1 : Nat) = 16 from rfl]
                    dsimp only [PointSliceOwn, SpqrByteVecSliceOwn]
                    simp only [emp_sepConj]
                    sep_cancel
            | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
        | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
      | _ => simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
    · simp only [v4Spec]; exact pure_sepConj_elim_left False.elim
  intro rb cap hsp_al hcap
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hOk rb cap hsp_al hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvArgs,
    List.map, Arm64Loc.readMachineRegs, spqrPolyEncFromPb_cc, v4Spec,
    polyEncoderFromPbTag64UnifiedSpec]
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hro_pts)
  refine Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

/-- Stronger ABI contract for `PolyEncoder::from_pb` preserving the 64-bit discriminant word. -/
theorem poly_encoder_from_pb_tag64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbTag64Spec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) := by
  let D := SpqrFromPbDeps.ofPolyExtDeps hdeps
  have hraw := poly_encoder_from_pb_tag64_unified_atom_ok D outPtr pbPtr pb res physAvail slotsAvail hpl hctx
  refine AbiCallOk.conseq
    (spec := polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
  · dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbTag64UnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hmax, hp, hs⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hfrom, hout_b, hpb_b,
      polyEncFromPbExactMaxOk_of_malloc hmax hp,
      Nat.le_trans (encFromPbExactCost_le_mallocPhys pb) hp,
      Nat.le_trans (encFromPbExactCost_le_mallocSlots pb) hs⟩ Entails.rfl
  · dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbTag64UnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    exact sepConj_mono_right _ (sepConj_mono_right _
      (m.Heap_mono
        (Nat.sub_le_sub_left (encFromPbExactCost_le_mallocPhys pb) physAvail)
        (Nat.sub_le_sub_left (encFromPbExactCost_le_mallocSlots pb) slotsAvail)))

/-- Atom-level `AbiCallOk` contract for `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`). -/
theorem poly_encoder_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) := by
  intro rb cap hsp_al hcap
  have htag := poly_encoder_from_pb_tag64_atom_ok m outPtr pbPtr pb res
    physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps rb cap hsp_al hcap
  refine Reaches.mono_post ?_ htag
  intro pc'
  refine sepConj_mono_right _ ?_
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (polyEncoderResTag64Own_entails_resOwn m.Block outPtr res))))

end

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb
