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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolySortedSet
import GeneratedLean.VDec.SpqrV5PolyDecFromPbDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb`)

ProofLib V5 proof of `poly_decoder_from_pb_unified_atom_ok` and `poly_decoder_from_pb_atom_ok` for
`spqr::encoding::polynomial::PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`
(`polyDecoderFromPbAtom`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails Dfrac
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_sepConj ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (
  AllocaId AllocaSlot BlockId CallConv CallConvId CallConvTable SymId Val V4Block V4CallSpec V4Fn
  wpBlockTerm wpFnTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AtomHints Arm64EnvCtx Arm64Loc
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca AtomLiveVeneersLoaded FrameChunksAbLayout
  allocaRes arm64V4Arch callConvToCallSig? checkArm64Atom checkArm64AtomNoTpidrFast
  checkArm64Atom_of_noTpidrFast fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
)
open ProofLib.V4.Tactics (wpOps_call_erased_rule)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open ProofLib.Core.V5 (wpBlockTerm_elim_bupd wpBlockTerm_elim_uninit)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  optAllocCost unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt PolyDecoder ProtoPolynomialDecoder PolynomialError u16FromBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ptListLeBytes ptListLeBytes_length SortedSetPtOwn SortedSetSliceOwn
  ProtoPolyDecoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGlueSortedSet16Atom polyDecoderFromPbAtom SpqrPolyExtDeps
  SortedSetPtWf PolyDecoderWf polyErrorByte PolyDecoderErrOwn PolyDecoderResOwn
  hwBisectLoop hwBinarySearch_eq_spec ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropCodeCtx DropSliceReady DropSlotReady
  sortedSetSliceOwn_eq_flatVecSliceOwn byteVecSliceOwn_to_dropSliceReady_gen cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_sorted_set16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (
  SortedSetPtWf.length_le_65536 ptListLeBytes_snoc ptListLeBytes_getElem ptListLeBytes_set
  ptListLeBytes_insert writeSlice_memmove_shift
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  decFromPbCallOffsets SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx SpqrFromPbDeps
  pushChunksExact4Val pushChunksExact4Val_wf decodeDecoderPbPtsVal
  polyDecoderFromPbVal polyDecoder_fromPb_eq_ok
  decFromPbPhysCost decFromPbSlotsCost PolyDecFromPbMaxOk
  decFromPbExactCost PolyDecFromPbExactMaxOk
  decFromPbExactCost_le_mallocPhys decFromPbExactCost_le_mallocSlots
  polyDecFromPbExactMaxOk_of_malloc
  add_ofNat_bound bv_add_ofNat_add flatVecSliceOwn_append byteVecSliceOwn_append
  flatVecSliceOwn_reloc chunk4_split rev16_lo16_quad rev16_hi16_quad
  sortedSetPt_push_len_le ZeroHdr24SliceOwn zeroHdr24SliceOwn_to_sortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (polyDecoderFromPbStackNeed)
open GeneratedLean.VDec.SpqrV5PolyDecFromPbDecomp (
  spqrPolyDecFromPb_cc spqrPolyDecFromPb_ccEntries spqrPolyDecFromPb_ccTable
  spqrPolyDecFromPb_hints spqrPolyDecFromPb_l1
)

public section
export LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (polyDecoderFromPbStackNeed)

/-! ## 1. Public Specifications -/

/-- Allocator-parametric ABI contract for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyDecoderFromPbUnifiedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyDecoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      PolyDecFromPbExactMaxOk maxReq pb ∧
      decFromPbExactCost allocPhys pb ≤ physAvail ∧ decFromPbExactCost allocSlots pb ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn block pbPtr .full pb ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderResOwn block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
    heap (physAvail - decFromPbExactCost allocPhys pb) (slotsAvail - decFromPbExactCost allocSlots pb)

/-- Rust internal ABI contract for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyDecoderFromPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyDecoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (PolyDecFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      decFromPbPhysCost pb ≤ physAvail ∧ decFromPbSlotsCost pb ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn block pbPtr .full pb ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderResOwn block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
    heap (physAvail - decFromPbPhysCost pb) (slotsAvail - decFromPbSlotsCost pb)

#derive_abi_frames polyDecoderFromPbSpec
end

/-! ## 2. Patched V5 Hints / L1 / L2 Certificates & Callee Environment -/

/-- Locally patched `Arm64AtomHints` for `PolyDecoder::from_pb`:
- marks the two cold panic blocks `0x4fc` (`B78`) and `0x508` (`B79`) dead so their veneers
  (`0x504`, `0x510`) are skipped by `AtomLiveVeneersLoaded` and `sym := 7` is dropped;
- splits `B43`'s live `.jump26` tail call to `___rust_dealloc` onto fresh `sym := 10` so normal
  `Op.call` sites (`sym := 4`) keep `allocaRes` while `B43` surrenders `|==> allocaRes`. -/
private def decFromPbHints : Arm64AtomHints := {
  spqrPolyDecFromPb_hints with
  callees := spqrPolyDecFromPb_hints.callees ++ [
    { sym := 10
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
      addend := 0
      ccId := 5
      stackNeed := 0
      flavor := .sysv }
  ]
  blocks := spqrPolyDecFromPb_hints.blocks.map fun b =>
    if b.off == 0x4fc || b.off == 0x508 then { b with dead := true } else b
  syms := []
}

private def decPatchBlocks : Nat → List V4Block → List V4Block
  | _, [] => []
  | idx, b :: rest =>
    let b' := if idx == 43 then
        { b with term := .tailCall 10 5 [4, 0, 2] }
      else if idx == 78 || idx == 79 then
        { b with ops := [], term := .unreachable }
      else
        b
    b' :: decPatchBlocks (idx + 1) rest

private def decFromPbL1 : V4Fn := {
  spqrPolyDecFromPb_l1 with
  blocks := decPatchBlocks 0 spqrPolyDecFromPb_l1.blocks
}

private theorem decFromPb_atom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast polyDecoderFromPbAtom spqrPolyDecFromPb_ccTable decFromPbHints decFromPbL1 = true := by
  decide +kernel

private theorem decFromPb_atom_ok :
    checkArm64Atom polyDecoderFromPbAtom spqrPolyDecFromPb_ccTable decFromPbHints decFromPbL1 = true :=
  checkArm64Atom_of_noTpidrFast polyDecoderFromPbAtom spqrPolyDecFromPb_ccTable decFromPbHints decFromPbL1
    decFromPb_atom_noTpidr_fast_ok

private theorem decFromPb_no_tls : fnUsesTlsBase decFromPbL1 = false := by
  decide +kernel

private theorem decFromPb_live_relocs_in_offsets :
    polyDecoderFromPbAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if decFromPbHints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          decFromPbCallOffsets.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem decFromPb_sym4_no_tail :
    decFromPbL1.blocks.all (fun b =>
      match b.term with
      | .tailCall s _ _ => s != 4
      | _ => true) = true := by
  decide +kernel

private theorem decFromPb_sym10_no_call :
    decFromPbL1.blocks.all (fun b =>
      b.ops.all fun op =>
        match op with
        | .call s _ _ => s != 10
        | _ => true) = true := by
  decide +kernel

private theorem decFromPb_liveVeneers {pl : LinkPlacement} (hpl : SpqrPolyFromPbPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded polyDecoderFromPbAtom decFromPbHints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind ⟨b, hbMem, hbDead, hlo, hhi⟩ => ?_
  have hall := List.all_eq_true.mp decFromPb_live_relocs_in_offsets r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hlive : decFromPbHints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hlive, ↓reduceIte] at hall
  exact hpl.ven_dec_from_pb r.offset (List.contains_iff_mem.mp hall)

private def dropGlueSortedSet16UnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
    SortedSetSliceOwn Block basePtr .full sets ∗ Heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (pAv sAv : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => match xs with
      | [sz, al] =>
        ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ maxReq ∧
          al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
          allocPhys sz.toNat ≤ pAv ∧ allocSlots sz.toNat ≤ sAv⌝ ∗
        Heap pAv sAv
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sz.toNat ∗ Block ptr sz.toNat ∗
        Heap (pAv - allocPhys sz.toNat) (sAv - allocSlots sz.toNat)
      | _, _ => ⌜False⌝)

private def memmoveV4Spec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜dst = base + BitVec.ofNat 64 dstOff ∧ src = base + BitVec.ofNat 64 srcOff ∧
          dstOff + n.toNat ≤ bufBs.length ∧ srcOff + n.toNat ≤ bufBs.length ∧
          n.toNat < 2 ^ 63 ∧ base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _, n], [ret] =>
        ptsTo base .full
          (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def deallocV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (ptrV : BitVec 64) (req pAv sAv : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 0
    (fun xs => match xs with
      | [p, _, _] =>
        ⌜p = ptrV ∧ ptrV ≠ 0#64⌝ ∗
        ptsToUninit ptrV req ∗ Block ptrV req ∗ Heap pAv sAv
      | _ => ⌜False⌝)
    (fun _ _ => Heap pAv sAv)

private def drop16V4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) (pAv sAv : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 1 0
    (fun xs => match xs with
      | [p] =>
        ⌜p = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
        SortedSetSliceOwn Block basePtr .full sets ∗ Heap pAv sAv
      | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit basePtr 384 ∗ Heap pAv sAv)

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def decFromPbEnvCtx (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  (((((((Arm64EnvCtx.empty (fun _ => 0#64) spqrPolyDecFromPb_ccTable)
    |>.withCall 0 1 shimV4Spec)
    |>.withCallFam 1 2 fun ps : Nat × Nat => allocV4Spec Heap Block maxReq allocPhys allocSlots ps.1 ps.2)
    |>.withCallFam 2 3 fun p : BitVec 64 × List (BitVec 8) × Nat × Nat =>
      memmoveV4Spec p.1 p.2.1 p.2.2.1 p.2.2.2)
    |>.withCallFam 4 5 fun p : BitVec 64 × Nat × Nat × Nat =>
      deallocV4Spec Heap Block p.1 p.2.1 p.2.2.1 p.2.2.2)
    |>.withCallFam 5 4 fun p : BitVec 64 × List SortedSetPt × Nat × Nat =>
      drop16V4Spec Heap Block p.1 p.2.1 p.2.2.1 p.2.2.2)
    |>.withCallFam 6 3 fun p : Dfrac × List (BitVec 8) => memcpyV4Spec p.1 p.2)
    |>.withCallFam 10 5 fun p : BitVec 64 × Nat × Nat × Nat =>
      ProofLib.Arm64.V4.V4CallSpec.withTailAlloca decFromPbL1.allocas ab
        (deallocV4Spec Heap Block p.1 p.2.1 p.2.2.1 p.2.2.2)

private def decFromPbCalleeStack (allocSN deallocSN : Nat) (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 1 => allocSN
  | 4 => deallocSN
  | 5 => 32 + deallocSN
  | 10 => deallocSN
  | _ => 0

private theorem decFromPb_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (decFromPbEnvCtx D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots)
      spqrPolyDecFromPb_cc (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) .sysv
      (FrameChunksAbLayout decFromPbHints.frameSize decFromPbHints.chunks) decFromPbL1 := by
  have hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_s16 : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded polyDecoderFromPbAtom decFromPbHints pl :=
    Entails.trans (Entails.of_eq (sepConj_emp ctx).symm)
      (Entails.trans (sepConj_mono_right ctx (decFromPb_liveVeneers hpl))
        (AtomSep.sepConj_elim_right _ _))
  let mcs := Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)
  have hdrop_ok : ∀ basePtr sets p s',
      AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
        (dropGlueSortedSet16UnifiedSpec D.A.Heap D.A.Block basePtr sets p s' D.A.freeStackNeed) := by
    intro basePtr sets p s'
    exact drop_glue_sorted_set16_unified_atom_ok D.A.Heap D.A.Block basePtr sets p s'
      D.A.freeStackNeed hpl.drop_pl hcode_s16 D.A.dealloc_noRefund_ok
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
    onExit polyDecoderFromPbAtom pl ctx spqrPolyDecFromPb_ccTable spqrPolyDecFromPb_cc
    decFromPbHints decFromPbL1
    (decFromPbEnvCtx D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots)
    mcs (decFromPbCalleeStack D.A.allocStackNeed D.A.freeStackNeed) (fun d => d.stackNeed)
    rfl (fun _ h => h) decFromPb_no_tls hcode hven decFromPb_atom_ok
    (by
      intro d hd _
      dsimp only [decFromPbCalleeStack, mcs]
      rcases d with ⟨sym, _, _, _, _, _⟩
      match sym with
      | 1 => exact Nat.le_max_left _ _
      | 4 => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)
      | 5 => exact Nat.le_max_right _ _
      | 10 => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)
      | 0 | 2 | 3 | 6 | 7 | 8 | 9 | _ + 11 => exact Nat.zero_le _)
    (by
      intro d hd _
      have hle : decFromPbCalleeStack D.A.allocStackNeed D.A.freeStackNeed d ≤ mcs := by
        dsimp only [decFromPbCalleeStack, mcs]
        rcases d with ⟨sym, _, _, _, _, _⟩
        match sym with
        | 1 => exact Nat.le_max_left _ _
        | 4 => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)
        | 5 => exact Nat.le_max_right _ _
        | 10 => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _)
        | 0 | 2 | 3 | 6 | 7 | 8 | 9 | _ + 11 => exact Nat.zero_le _
      exact Nat.le_trans hle (Nat.le_add_left _ _))
    (by intro _ h; cases h)
    -- hCalls (normal Op.call sites only)
    (by
      intro ab desc calleeCc sig spec _ hHasCall hMem hCc hSig hEnv
      simp only [decFromPbHints, spqrPolyDecFromPb_hints, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hMem
      rcases hMem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
      · -- sym 0: rust_no_alloc_shim
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨h6, _⟩ | ⟨h5, _⟩ | ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨_, _, rfl⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h6
        all_goals try cases h5
        all_goals try cases h4
        all_goals try cases h2
        all_goals try cases h1
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, rustNoAllocShimSym, shimV4Spec] using
          (FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 0) (nRets := 0) (stackNeed := 0)
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) D.shim_ok)
      · -- sym 1: ___rust_alloc
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨h6, _⟩ | ⟨h5, _⟩ | ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨_, _, ⟨p, s'⟩, rfl⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h6
        all_goals try cases h5
        all_goals try cases h4
        all_goals try cases h2
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 2 1 D.A.allocStackNeed .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, allocV4Spec] using
          (FnSpecAt.ofAbiCallOk (ccId := 2) (nArgs := 2) (nRets := 1)
            (stackNeed := D.A.allocStackNeed) (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (D.A.alloc_ok p s'))
      · -- sym 2: memmove
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨h6, _⟩ | ⟨h5, _⟩ | ⟨h4, _⟩ | ⟨_, _, ⟨base, bufBs, dstOff, srcOff⟩, rfl⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h6
        all_goals try cases h5
        all_goals try cases h4
        all_goals try cases h1
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, memmoveV4Spec] using
          (FnSpecAt.ofAbiCallOk (ccId := 3) (nArgs := 3) (nRets := 1) (stackNeed := 0)
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (D.memmove_ok base bufBs dstOff srcOff))
      · -- sym 3: grow_one (unused)
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hEmpty <;>
          first | cases h | exact False.elim hEmpty
      · -- sym 4: ___rust_dealloc (normal call)
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨h6, _⟩ | ⟨h5, _⟩ | ⟨_, _, ⟨ptrV, req, p, s'⟩, rfl⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h6
        all_goals try cases h5
        all_goals try cases h2
        all_goals try cases h1
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 3 0 D.A.freeStackNeed .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, deallocV4Spec] using
          (FnSpecAt.ofAbiCallOk (ccId := 5) (nArgs := 3) (nRets := 0)
            (stackNeed := D.A.freeStackNeed) (Nat.le_refl _)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (D.A.dealloc_noRefund_ok ptrV req p s'))
      · -- sym 5: drop_glue_sorted_set16
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨h6, _⟩ | ⟨_, _, ⟨basePtr, sets, p, s'⟩, rfl⟩ | ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h6
        all_goals try cases h4
        all_goals try cases h2
        all_goals try cases h1
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 1 0 (32 + D.A.freeStackNeed) .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        have hfn := FnSpecAt.ofAbiCallOk (ccId := 4) (nArgs := 1) (nRets := 0)
          (stackNeed := 32 + D.A.freeStackNeed)
          (preFn := fun xs => match xs with
            | [p_1] => ⌜p_1 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
                SortedSetSliceOwn D.A.Block basePtr .full sets ∗ D.A.Heap p s'
            | _ => ⌜False⌝)
          (postFn := fun _ _ => ptsToUninit basePtr 384 ∗ D.A.Heap p s')
          (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hdrop_ok basePtr sets p s')
        simp only [LinkPlacement.resolveTarget_atom_zero, drop16V4Spec]
        exact hfn
      · -- sym 6: memcpy
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h10, _⟩ | ⟨_, _, ⟨dq, srcBs⟩, rfl⟩ | ⟨h5, _⟩ | ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h10
        all_goals try cases h5
        all_goals try cases h4
        all_goals try cases h2
        all_goals try cases h1
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, memcpyV4Spec] using
          (FnSpecAt.ofAbiCallOk (ccId := 3) (nArgs := 3) (nRets := 1) (stackNeed := 0)
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (D.memcpy_ok dq srcBs))
      · -- sym 8: dead panic
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hEmpty <;>
          first | cases h | exact False.elim hEmpty
      · -- sym 9: dead handle_error
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hEmpty <;>
          first | cases h | exact False.elim hEmpty
      · -- sym 10: never appears in Op.call!
        exfalso
        rcases hHasCall with ⟨b, hbMem, argVars, hOpMem⟩
        have h1 := List.all_eq_true.mp decFromPb_sym10_no_call b hbMem
        have h2 := List.all_eq_true.mp h1 (.call 10 5 argVars) hOpMem
        simp at h2)
    -- hTailCalls (B43 tail call `sym := 10` only)
    (by
      intro ab desc calleeCc sig spec _ hHasTail hMem hCc hSig hEnv
      simp only [decFromPbHints, spqrPolyDecFromPb_hints, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hMem
      rcases hMem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
      · -- sym 0..9: only sym 10 is ever tail-called!
        rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have h1 := List.all_eq_true.mp decFromPb_sym4_no_tail b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · rcases hHasTail with ⟨b, hbMem, argVars, hTerm⟩
        have : decFromPbL1.blocks.all (fun b => match b.term with | .tailCall s _ _ => s == 10 | _ => true) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp this b hbMem; rw [hTerm] at h1; simp at h1
      · -- sym 10: B43 tail call to ___rust_dealloc with allocaRes reclamation!
        simp only [decFromPbEnvCtx, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam,
          Arm64EnvCtx.empty] at hEnv
        rcases hEnv with ⟨_, _, ⟨ptrV, req, p, s'⟩, rfl⟩ | ⟨h6, _⟩ | ⟨h5, _⟩ | ⟨h4, _⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | hEmpty
        all_goals try cases h6
        all_goals try cases h5
        all_goals try cases h4
        all_goals try cases h2
        all_goals try cases h1
        all_goals try cases h0
        all_goals try exact False.elim hEmpty
        cases hCc
        have hSigEq : sig = CallSig.c 3 0 D.A.freeStackNeed .sysv := Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨deallocV4Spec D.A.Heap D.A.Block ptrV req p s', ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · intro args
          dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca]
          exact Entails.trans (sepConj_mono Entails.rfl (bupd_intro _)) (bupd_sepConj _ _)
        · simpa [LinkPlacement.resolveTarget, deallocV4Spec] using
            (FnSpecAt.ofAbiCallOk (ccId := 5) (nArgs := 3) (nRets := 0)
              (stackNeed := D.A.freeStackNeed) (Nat.le_refl _)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (D.A.dealloc_noRefund_ok ptrV req p s')))

/-! ## 3. Pure, Separation-Logic, & V5 Stepping Helpers -/

private def UninitSizes (p : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit p n
  | n :: ns => ptsToUninit p n ∗ UninitSizes (p + BitVec.ofNat 64 n) ns

private theorem ptsToUninit_split_sizes (p : BitVec 64) :
    ∀ (ns : List Nat), ns.sum < 2 ^ 64 → ptsToUninit p ns.sum = UninitSizes p ns
  | [], _ => ptsToUninit_zero p
  | [_], _ => by simp [UninitSizes]
  | n :: m :: rest, h => by
    simp only [List.sum_cons, UninitSizes] at h ⊢
    rw [ptsToUninit_add (by omega), show m + rest.sum = (m :: rest).sum from rfl,
      ptsToUninit_split_sizes (p + BitVec.ofNat 64 n) (m :: rest) (by simp; omega)]

private theorem bupd_u64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem bupd_u32_to_uninit (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; simpa [AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full p (leBytes32 v)

private theorem bupd_u8_to_uninit (p : BitVec 64) (v : BitVec 8) : ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; simpa using ptsTo_uninit_of_full p [v]

private theorem fold_dec_err_own (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (hbnd : outPtr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsToU64 outPtr .full (-1#64) ∗ ptsToU8 (outPtr + 8#64) .full 2#8 ∗
      ptsToUninit (outPtr + 9#64) (0x190 - 9)) ⊢
      PolyDecoderResOwn block outPtr (.error .serializationInvalid) := by
  dsimp only [PolyDecoderResOwn, PolyDecoderErrOwn, polyErrorByte]
  rw [show (-1#64 : BitVec 64) = vecNoneNicheWord by decide]
  exact pure_sepConj_intro_left hbnd (by sep_cancel)

private theorem sortedSetSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List SortedSetPt) (basePtr : BitVec 64) :
    SortedSetSliceOwn block basePtr .full (xs ++ ys) =
      (SortedSetSliceOwn block basePtr .full xs ∗
        SortedSetSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← sortedSetSliceOwn_eq_flatVecSliceOwn, ← sortedSetSliceOwn_eq_flatVecSliceOwn]

private theorem pushChunksExact4Val_len_le :
    ∀ (bs : List (BitVec 8)) (v : SortedSetPt),
      (pushChunksExact4Val bs v).vec.length ≤ v.vec.length + bs.length / 4
  | [], _ => by simp [pushChunksExact4Val]
  | [_], _ => by simp [pushChunksExact4Val]
  | [_, _], _ => by simp [pushChunksExact4Val]
  | [_, _, _], _ => by simp [pushChunksExact4Val]
  | b0 :: b1 :: b2 :: b3 :: rest, v => by
    dsimp only [pushChunksExact4Val]
    set pt : Pt := { x := GF16.new (u16FromBeBytes b0 b1), y := GF16.new (u16FromBeBytes b2 b3) }
    have hstep := sortedSetPt_push_len_le v pt
    have hrec := pushChunksExact4Val_len_le rest (v.push pt).1
    simp only [List.length_cons]; omega

private theorem take_succ_split {α : Type} {xs : List α} {i : Nat} {x : α} {tail : List α}
    (hi : i ≤ xs.length) (h : xs = xs.take i ++ (x :: tail)) :
    xs = xs.take (i + 1) ++ tail := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have htk : xs.take (i + 1) = xs.take i ++ [x] := by
    conv_lhs => rw [h]
    rw [show i + 1 = (xs.take i).length + 1 by omega, List.take_append,
      List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
  rw [htk, List.append_assoc]; exact h

private theorem lsl2_eq_mul4 {k : Nat} (hk : k * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 k) <<< 2 = BitVec.ofNat 64 (k * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.shiftLeft_eq,
    show k * 2 ^ 2 = k * 4 by omega, Nat.mod_eq_of_lt hk]

private theorem lsr2_of_mul4 {n : Nat} (hn : n * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 (n * 4)) >>> 2 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, show n * 4 / 2 ^ 2 = n by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem and3_eq_mod4 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 4 < 2 ^ 64),
    show 3 % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem and_neg4_of_mul4 {n : Nat} (_hn : n * 4 < 2 ^ 64) :
    BitVec.ofNat 64 (n * 4) &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 (n * 4) := by
  have hmask : ∀ j < 64, 2 ≤ j → (0xfffffffffffffffc#64 : BitVec 64).getLsbD j = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and]
  by_cases hj2 : 2 ≤ j
  · simp [hmask j hj hj2]
  · have h0 : (BitVec.ofNat 64 (n * 4)).getLsbD j = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp <;> omega
    simp [h0]

private theorem bv_sub_eq_zero_iff {n : Nat} (a b : BitVec n) :
    (a - b == 0#n) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_eq_false_iff_ne]
    intro hs
    have h' := congrArg (· + b) hs
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
    exact h h'

private theorem bv_ule_and_sub_ne_eq_ult {n : Nat} (a b : BitVec n) :
    (a.ule b && !(b - a == 0#n)) = a.ult b := by
  rw [bv_sub_eq_zero_iff]
  simp only [BitVec.ule, BitVec.ult]
  by_cases h1 : a.toNat ≤ b.toNat <;> by_cases h2 : b = a
  · subst h2; simp
  · have hne : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h.symm)
    simp [h1, h2, show a.toNat < b.toNat by omega]
  · subst h2; simp at h1
  · simp [h1, show ¬ (a.toNat < b.toNat) by omega]

private theorem bv_not_ult_eq_ule {n : Nat} (a b : BitVec n) :
    (!(a.ule b && !(b - a == 0#n))) = b.ule a := by
  rw [bv_ule_and_sub_ne_eq_ult]
  simp only [BitVec.ult, BitVec.ule]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) :
    (a - b == 0#64) = (a == b) := bv_sub_eq_zero_iff a b

private theorem bv64_not_sub_eq_zero_iff (a b : BitVec 64) :
    (!(a - b == 0#64)) = (a != b) := by rw [bv_sub_eq_zero_iff]; rfl

private theorem bv32_not_sub_eq_zero_iff (a b : BitVec 32) :
    (!(a - b == 0#32)) = (a != b) := by rw [bv_sub_eq_zero_iff]; rfl

private theorem bv64_not_beq_eq_bne (a b : BitVec 64) :
    (!(a == b)) = (a != b) := rfl

private theorem bv64_ule_and_sub_ne_eq_ult (a b : BitVec 64) :
    (a.ule b && !(b - a == 0#64)) = a.ult b := bv_ule_and_sub_ne_eq_ult a b

private theorem bv32_ule_and_sub_ne_eq_ult (a b : BitVec 32) :
    (a.ule b && !(b - a == 0#32)) = a.ult b := bv_ule_and_sub_ne_eq_ult a b

private theorem bv32_not_ult_eq_ule (a b : BitVec 32) :
    (!(a.ule b && !(b - a == 0#32))) = b.ule a := bv_not_ult_eq_ule a b

private theorem bv64_not_ult_eq_ule (a b : BitVec 64) :
    (!(a.ule b && !(b - a == 0#64))) = b.ule a := bv_not_ult_eq_ule a b

private theorem ptsTo_split_4_u16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) :
    ∃ x y : BitVec 16, ptsTo p .full bs = (ptsToU16 p .full x ∗ ptsToU16 (p + 2#64) .full y) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  refine ⟨b1 ++ b0, b3 ++ b2, ?_⟩
  unfold ptsToU16
  have h1 : leBytes16 (b1 ++ b0) = [b0, b1] := by
    unfold leBytes16; congr 1; · bv_solve
    congr 1; bv_solve
  have h2 : leBytes16 (b3 ++ b2) = [b2, b3] := by
    unfold leBytes16; congr 1; · bv_solve
    congr 1; bv_solve
  rw [h1, h2]
  exact ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1]) (bs2 := [b2, b3]) (by simp)

private theorem tr32_ze64_u16 (x : BitVec 16) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = BitVec.zeroExtend 32 x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

private theorem focus_pt_at (bufPtr : BitVec 64) (vec : List Pt) (k : Nat) (hk : k < vec.length)
    (hbnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ptsTo bufPtr .full (ptListLeBytes vec) =
      (ptsTo bufPtr .full (ptListLeBytes (vec.take k)) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (k * 4)) .full (vec[k]'hk).x.value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (k * 4) + 2#64) .full (vec[k]'hk).y.value ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((k + 1) * 4)) .full (ptListLeBytes (vec.drop (k + 1)))) := by
  have hpre : (ptListLeBytes (vec.take k)).length = k * 4 := by
    rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hk)]
  have hsuf : (ptListLeBytes (vec.drop (k + 1))).length = (vec.length - (k + 1)) * 4 := by
    simp [ptListLeBytes_length]
  have _ := hbnd
  conv_lhs => rw [ptListLeBytes_getElem vec k hk]
  rw [List.append_assoc, ptsTo_append (by simp [hpre, hsuf]; omega), hpre,
    ptsTo_append (by simp [hsuf]; omega), ptsTo_append (by simp)]
  unfold ptsToU16; simp only [leBytes16, List.length_cons, List.length_nil, List.length_append,
    bv_add_ofNat_add, show k * 4 + 4 = (k + 1) * 4 by omega, sepConj_assoc]

private theorem mul24_eq_shl (n : Nat) (hn : n * 24 < 2 ^ 64) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n) <<< 1) <<< 3 = BitVec.ofNat 64 (n * 24) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show n * 2 ^ 1 = 2 * n by omega, Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + 2 * n < 2 ^ 64),
    show (n + 2 * n) * 2 ^ 3 = n * 24 by omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]

private theorem fold_zslice16 (base : BitVec 64) (hbnd : base.toNat + 384 ≤ 2 ^ 64) :
    ∀ (n off : Nat), off + (n + 1) * 24 ≤ 384 →
      (ptsToU64 (base + BitVec.ofNat 64 off) .full 0#64 ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full 2#64 ∗
        ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗
        ZeroHdr24SliceOwn (base + BitVec.ofNat 64 (off + 24)) n) ⊢
        ZeroHdr24SliceOwn (base + BitVec.ofNat 64 off) (n + 1) := by
  intro n off ho
  dsimp only [ZeroHdr24SliceOwn]
  simp only [bv_add_ofNat_add]
  exact pure_sepConj_intro_left (add_ofNat_bound (n1 := off) (n2 := 24) (by omega)) (by sep_cancel)

private def SpillHdrOwn (ab : AllocaId → BitVec 64) (outPtr pbPtr outerBuf : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 8#64) .full outPtr ∗
  ptsToU64 (ab 0 + 16#64) .full pbPtr ∗
  ptsToU64 (ab 0 + 24#64) .full outerBuf

private theorem reclaim_spillHdr_bupd (ab : AllocaId → BitVec 64) (outPtr pbPtr outerBuf : BitVec 64) :
    SpillHdrOwn ab outPtr pbPtr outerBuf ⊢ |==> ptsToUninit (ab 0) 32 := by
  unfold SpillHdrOwn
  refine Entails.trans (sepConj_mono (bupd_intro _)
    (sepConj_mono (bupd_u64_to_uninit _ _)
      (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [show ab 0 + 24#64 = ab 0 + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
    show ab 0 + 16#64 = ab 0 + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]
  exact Entails.rfl

private def DecBufState (ab : AllocaId → BitVec 64) (bufPtr : BitVec 64)
    (cap : Nat) (s : SortedSetPt) : SepProp :=
  ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (ab 0 + 424#64) .full bufPtr ∗
  ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 s.vec.length) ∗
  ptsTo bufPtr .full (ptListLeBytes s.vec) ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 (s.vec.length * 4)) ((cap - s.vec.length) * 4)

private def ProtoDecFieldsOwn (pbPtr outerBuf : BitVec 64) (outerCap : Nat)
    (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8)) : SepProp :=
  ptsToU64 pbPtr .full (BitVec.ofNat 64 outerCap) ∗
  ptsToU64 (pbPtr + 8#64) .full outerBuf ∗
  ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
  ptsToU32 (pbPtr + 24#64) .full pb.ptsNeeded ∗
  ptsToU32 (pbPtr + 28#64) .full pb.polys ∗
  ptsToU8 (pbPtr + 32#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
  ptsTo (pbPtr + 33#64) .full pad7

private theorem reclaim_protoDecFields_bupd (pbPtr outerBuf : BitVec 64) (outerCap : Nat)
    (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8)) (hpad7 : pad7.length = 7) :
    ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ⊢ |==> ptsToUninit pbPtr 0x28 := by
  unfold ProtoDecFieldsOwn
  refine Entails.trans (sepConj_mono (bupd_u64_to_uninit _ _)
    (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _)
      (sepConj_mono (bupd_u32_to_uninit _ _) (sepConj_mono (bupd_u32_to_uninit _ _)
        (sepConj_mono (bupd_u8_to_uninit _ _) (by simpa [hpad7] using ptsTo_uninit_of_full (pbPtr + 33#64) pad7))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have hm (a b c : Nat) (hbc : b + c ≤ 2 ^ 64)
      (h : pbPtr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = pbPtr + BitVec.ofNat 64 (a + b)) :
      (ptsToUninit (pbPtr + BitVec.ofNat 64 a) b ∗ ptsToUninit (pbPtr + BitVec.ofNat 64 (a + b)) c) =
      ptsToUninit (pbPtr + BitVec.ofNat 64 a) (b + c) := by
    rw [← h, ← ptsToUninit_add hbc]
  rw [show pbPtr + 33#64 = pbPtr + BitVec.ofNat 64 (32 + 1) from rfl,
    hm 32 1 7 (by decide) (bv_add_ofNat_add pbPtr 32 1),
    show pbPtr + 32#64 = pbPtr + BitVec.ofNat 64 (28 + 4) from rfl,
    hm 28 4 8 (by decide) (bv_add_ofNat_add pbPtr 28 4),
    show pbPtr + 28#64 = pbPtr + BitVec.ofNat 64 (24 + 4) from rfl,
    hm 24 4 12 (by decide) (bv_add_ofNat_add pbPtr 24 4),
    show pbPtr + 24#64 = pbPtr + BitVec.ofNat 64 (16 + 8) from rfl,
    hm 16 8 16 (by decide) (bv_add_ofNat_add pbPtr 16 8),
    show pbPtr + 16#64 = pbPtr + BitVec.ofNat 64 (8 + 8) from rfl,
    hm 8 8 24 (by decide) (bv_add_ofNat_add pbPtr 8 8),
    ← ptsToUninit_add (by decide : 8 + 32 ≤ 2 ^ 64)]
  exact Entails.rfl

private theorem reclaim_byteVec_buf_bupd (Block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (c : Nat) (hle : bs.length ≤ c) (hc : c < 2 ^ 63) :
    (ptsTo p .full bs ∗ (ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ Block p c)) ⊢
      |==> (ptsToUninit p c ∗ Block p c) := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full p bs) (bupd_intro _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

private abbrev DecWpBlk (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab)
    { tlsBase := 0#64 } decFromPbL1 ab post tailPost (fun out _ => onExit out) bid args

private theorem decEnv_shim (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 0 1 shimV4Spec := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))))))

private theorem decEnv_alloc (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64) (pAv sAv : Nat) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 1 2
      (allocV4Spec Heap Block maxReq allocPhys allocSlots pAv sAv) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 1 2 _ (pAv, sAv))))))

private theorem decEnv_memmove (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 2 3
      (memmoveV4Spec base bufBs dstOff srcOff) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 2 3 _ (base, bufBs, dstOff, srcOff)))))

private theorem decEnv_dealloc (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64)
    (ptrV : BitVec 64) (req pAv sAv : Nat) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 4 5
      (deallocV4Spec Heap Block ptrV req pAv sAv) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 4 5 _ (ptrV, req, pAv, sAv))))

private theorem decEnv_drop16 (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64)
    (basePtr : BitVec 64) (sets : List SortedSetPt) (pAv sAv : Nat) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 5 4
      (drop16V4Spec Heap Block basePtr sets pAv sAv) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 5 4 _ (basePtr, sets, pAv, sAv)))

private theorem decEnv_memcpy (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 6 3
      (memcpyV4Spec dq srcBs) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 6 3 _ (dq, srcBs))

private theorem decEnv_tailDealloc (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (ab : AllocaId → BitVec 64)
    (ptrV : BitVec 64) (req pAv sAv : Nat) :
    (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab).calls 10 5
      (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca decFromPbL1.allocas ab
        (deallocV4Spec Heap Block ptrV req pAv sAv)) := by
  unfold decFromPbEnvCtx
  exact Arm64EnvCtx.withCallFam_self _ 10 5 _ (ptrV, req, pAv, sAv)

private theorem bupd_elim_of_elimBupd {P Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (h1 : P ⊢ |==> Q) : P ⊢ Q :=
  Entails.trans h1 hE.elim_bupd

private theorem bupd_sep_elim {P P' Q R : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (hb : P ⊢ |==> P') (hk : (P' ∗ R) ⊢ Q) : (P ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono hb (bupd_intro R))
    (Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono hk) hE.elim_bupd))

private theorem wpTerm_tailCall_rule
    {envCtx : Arm64EnvCtx} {bid : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {env : List Val} {spec : V4CallSpec SepProp} {P F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (ProofLib.V4.envGetList env argVars) ∗ F)
    (hPost : ∀ retVals : List Val, (spec.post (ProofLib.V4.envGetList env argVars) retVals ∗ F) ⊢ tailPost retVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.tailCall sym cc argVars) env := by
  dsimp only [wpTerm, arm64V4Arch]
  refine Entails.trans hPre (Entails.trans ?_ (AtomSep.sepExists_intro _ spec))
  refine pure_sepConj_intro_left hCall ?_
  refine sepConj_mono_right _ ?_
  exact AtomSep.sepForall_intro fun retVals =>
    AtomSep.sepImp_intro (Entails.trans (by sep_perm) (hPost retVals))

private theorem wpOps_call_gpr0
    {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {P F : SepProp} {argGprs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ∀ f : List (BitVec 64) → SepProp,
      ProofLib.Arm64.V4.Bridges.matchGprList nArgs (ProofLib.V4.envGetList env argVars) f = f argGprs)
    (hPre : P ⊢ preFn argGprs ∗ F)
    (hCont : (postFn argGprs [] ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit (F := F) hCall ?_ ?_
  · change P ⊢ (mkV4GprSpec cc nArgs 0 preFn postFn).pre (ProofLib.V4.envGetList env argVars) ∗ F
    dsimp only [mkV4GprSpec]; rw [hArgs]; exact hPre
  · intro rets
    change ((mkV4GprSpec cc nArgs 0 preFn postFn).post (ProofLib.V4.envGetList env argVars) rets ∗ F) ⊢ _
    cases rets with
    | nil =>
      dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse_nil, List.nil_append]
      rw [hArgs]; exact hCont
    | cons _ _ =>
      dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      rw [hArgs]
      exact pure_sepConj_elim_left False.elim

private theorem wpOps_call_gpr1
    {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {P F : SepProp} {argGprs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : ∀ f : List (BitVec 64) → SepProp,
      ProofLib.Arm64.V4.Bridges.matchGprList nArgs (ProofLib.V4.envGetList env argVars) f = f argGprs)
    (hPre : P ⊢ preFn argGprs ∗ F)
    (hCont : ∀ rv : BitVec 64, (postFn argGprs [rv] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit (F := F) hCall ?_ ?_
  · change P ⊢ (mkV4GprSpec cc nArgs 1 preFn postFn).pre (ProofLib.V4.envGetList env argVars) ∗ F
    dsimp only [mkV4GprSpec]; rw [hArgs]; exact hPre
  · intro rets
    change ((mkV4GprSpec cc nArgs 1 preFn postFn).post (ProofLib.V4.envGetList env argVars) rets ∗ F) ⊢ _
    match rets with
    | [.int .w64 rv] =>
      dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append]
      rw [hArgs]; exact hCont rv
    | [] | [.int .w8 _] | [.int .w16 _] | [.int .w32 _]
    | [.v128 _] | [.bool _] =>
      dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      rw [hArgs]
      exact pure_sepConj_elim_left False.elim
    | r0 :: _ :: _ =>
      dsimp only [mkV4GprSpec]
      rw [hArgs]
      cases r0 with
      | int w _ => cases w <;> (dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim)
      | v128 _ | bool _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim

/-! ## 4. Exit Paths (`B42`/`B43`/`B76`/`B77`, `B38..B41`, `B37`, `B44..B75`) -/

private theorem dec_tail_free_b43_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (_hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 448 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗
      R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post
        (fun rv => |==> match rv with
          | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
        43 [.int .w64 outerBuf, .int .w64 (BitVec.ofNat 64 outerCap)] := by
  prog_enter; prog_steps_block
  have hreclaim_pb := reclaim_protoDecFields_bupd pbPtr outerBuf outerCap pb pad7 hpad7
  refine wpTerm_tailCall_rule
    (decEnv_tailDealloc Heap Block maxReq allocPhys allocSlots ab outerBuf (outerCap * 24) remP remS)
    (F := R ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7) ?_ ?_
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.Arm64.V4.Bridges.matchGprList,
      decFromPbL1, spqrPolyDecFromPb_l1, allocaRes, ProofLib.Arm64.V4.allocaResAux]
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0) 448 ∗ emp) ∗
          (ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗ Heap remP remS)) ∗
        (R ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7)) ?_
    refine sepConj_mono (sepConj_mono ?_ ?_) Entails.rfl
    · exact Entails.trans (pure_sepConj_intro_left hab_bnd Entails.rfl) (bupd_intro _)
    · exact pure_sepConj_intro_left ⟨rfl, hbuf_ne⟩ Entails.rfl
  · intro retVals
    cases retVals with
    | nil =>
      change (Heap remP remS ∗ (R ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7)) ⊢ _
      refine Entails.trans
        (by sep_perm : _ ⊢ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗ (Heap remP remS ∗ R)) ?_
      refine bupd_sep_elim hreclaim_pb ?_
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only
      sep_rw [hHeapMono hp_ge hs_ge]; sep_perm
    | cons _ _ =>
      change (⌜False⌝ ∗ _) ⊢ _
      exact pure_sepConj_elim_left False.elim

private theorem dec_b42_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 448 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      (if outerCap = 0 then emp else ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24)) ∗
      R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
        (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
          | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝))
        (fun rv => |==> match rv with
          | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
        42 [.int .w64 pbPtr, .int .w64 outerBuf] := by
  have hreclaim_pb := reclaim_protoDecFields_bupd pbPtr outerBuf outerCap pb pad7 hpad7
  unfold ProtoDecFieldsOwn
  prog_enter; prog_steps_block
  by_cases hc0 : (BitVec.ofNat 64 outerCap == 0#64) = true
  · simp only [hc0, ↓reduceIte]
    have hcap0 : outerCap = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    rw [hcap0] at hreclaim_pb
    prog_enter; prog_steps_block
    refine Entails.trans (by unfold ProtoDecFieldsOwn; sep_perm :
        _ ⊢ ProtoDecFieldsOwn pbPtr outerBuf 0 pb pad7 ∗ _) ?_
    refine bupd_sep_elim hreclaim_pb ?_
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [decFromPbL1, spqrPolyDecFromPb_l1, allocaRes,
      ProofLib.Arm64.V4.allocaResAux]
    exact Entails.trans (by sep_rw [hHeapMono hp_ge hs_ge]; sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 448 ∗ emp) ∗
          (R ∗ ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)))
      (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl))
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    have hc_ne0 : outerCap ≠ 0 := fun h0 => by subst h0; exact hc0 (by decide)
    simp only [hc_ne0, ↓reduceIte]
    exact Entails.trans (by unfold ProtoDecFieldsOwn; sep_perm)
      (dec_tail_free_b43_v5 Heap Block maxReq allocPhys allocSlots onExit ab _
        pbPtr outerBuf outerCap pb pad7 R physAvail slotsAvail remP remS
        hab_bnd hpad7 hcap24 hbuf_ne hHeapMono hp_ge hs_ge)

private theorem dec_b76_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hc_ne0 : outerCap ≠ 0)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS) :
    (ptsToUninit (ab 0) 448 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗
      R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
        (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
          | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝))
        (fun rv => |==> match rv with
          | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
        76 [.int .w64 outerBuf, .int .w64 pbPtr] := by
  unfold ProtoDecFieldsOwn
  prog_enter; prog_steps_block
  by_cases hne0 : (BitVec.ofNat 64 outerCap != 0#64) = true
  · simp only [hne0, ↓reduceIte]
    exact Entails.trans (by unfold ProtoDecFieldsOwn; sep_perm)
      (dec_tail_free_b43_v5 Heap Block maxReq allocPhys allocSlots onExit ab _
        pbPtr outerBuf outerCap pb pad7 R physAvail slotsAvail remP remS
        hab_bnd hpad7 hcap24 hbuf_ne hHeapMono hp_ge hs_ge)
  · exfalso
    exact hc_ne0 ((cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne0))))

local instance instElimBupdArm64WpOpsPureLocal
    (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit rest
      (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
        (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @ProofLib.Core.V5.instElimBupdWpOpsPure _ arm64V4Arch ext cfg ab onExit pop argVars rest env k hRest

local instance instElimBupdArm64WpOpsLoadLocal
    (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  @ProofLib.Core.V5.instElimBupdWpOpsLoad _ arm64V4Arch ext cfg ab onExit w addrVar rest env k

local instance instElimBupdArm64WpOpsStoreLocal
    (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  @ProofLib.Core.V5.instElimBupdWpOpsStore _ arm64V4Arch ext cfg ab onExit w addrVar valVar rest env k

private def opsAbsorbsBupd : List ProofLib.V4.Op → Bool
  | .pure _ _ :: rest => opsAbsorbsBupd rest
  | .load _ _ :: _ => true
  | .store _ _ _ :: _ => true
  | _ => false

private theorem elimBupd_wpOps_of_opsAbsorbsBupd
    (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (h : opsAbsorbsBupd ops = true) :
    AtomSep.IPM.ElimBupd (wpOps arm64V4Arch .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsAbsorbsBupd] at h
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      exact @instElimBupdArm64WpOpsPureLocal ext cfg ab onExit pop args rest env k
        (ih (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (ProofLib.V4.envGetList env args) :: env) h)
    | load w addr => exact instElimBupdArm64WpOpsLoadLocal ext cfg ab onExit w addr rest env k
    | store w addr v => exact instElimBupdArm64WpOpsStoreLocal ext cfg ab onExit w addr v rest env k
    | _ => simp [opsAbsorbsBupd] at h

private def decBlkAbsorbsBupd (bid : BlockId) : Bool :=
  match decFromPbL1.blocks[bid]? with
  | some blk => opsAbsorbsBupd blk.ops
  | none => false

private theorem decWpBlk_bupd_elim
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    (hOk : decBlkAbsorbsBupd bid = true) :
    (|==> DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost bid args) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost bid args := by
  unfold decBlkAbsorbsBupd at hOk
  cases hblk : decFromPbL1.blocks[bid]? with
  | none => simp [hblk] at hOk
  | some blk =>
    simp [hblk] at hOk
    unfold DecWpBlk
    have hEq := ProofLib.V4.wpBlockTerm_eq_step arm64V4Arch .erased
      (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab) {} decFromPbL1 ab post tailPost
      (fun out _ => onExit out) bid args
    rw [hEq]
    simp only [ProofLib.V4.wpBlockStep, hblk, arm64V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ emp ∗ _
    rw [emp_sepConj]
    exact (elimBupd_wpOps_of_opsAbsorbsBupd _ _ _ _ blk.ops args.reverse _ hOk).elim_bupd

set_option hygiene false in
local macro "v5_blk_bupd" hb:term "," hk:term : tactic =>
  `(tactic|
    exact Entails.trans (sepConj_mono $hb (bupd_intro _))
      (Entails.trans (bupd_sepConj _ _)
        (Entails.trans (bupd_mono $hk) (decWpBlk_bupd_elim (by decide +kernel)))))

private def opsAbsorbsUninit : List ProofLib.V4.Op → Bool
  | .pure _ _ :: rest => opsAbsorbsUninit rest
  | .load _ _ :: _ => true
  | _ => false

private theorem elimUninit_wpOps_of_opsAbsorbsUninit
    (ext : Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (h : opsAbsorbsUninit ops = true) :
    AtomSep.IPM.ElimUninit (wpOps arm64V4Arch .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsAbsorbsUninit] at h
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      exact @ProofLib.Core.V5.instElimUninitWpOpsPure _ arm64V4Arch ext cfg ab onExit pop args rest env k
        (ih (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (ProofLib.V4.envGetList env args) :: env) h)
    | load w addr => exact @ProofLib.Core.V5.instElimUninitWpOpsLoad _ arm64V4Arch ext cfg ab onExit w addr rest env k
    | _ => simp [opsAbsorbsUninit] at h

private def decBlkAbsorbsUninit (bid : BlockId) : Bool :=
  match decFromPbL1.blocks[bid]? with
  | some blk => opsAbsorbsUninit blk.ops
  | none => false

private theorem decWpBlk_materialize_uninit
    {Heap : Nat → Nat → SepProp} {Block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    (hOk : decBlkAbsorbsUninit bid = true)
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost bid args) :
    (ptsToUninit addr len ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost bid args := by
  unfold decBlkAbsorbsUninit at hOk
  cases hblk : decFromPbL1.blocks[bid]? with
  | none => simp [hblk] at hOk
  | some blk =>
    simp [hblk] at hOk
    have hEq := ProofLib.V4.wpBlockTerm_eq_step arm64V4Arch .erased
      (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab) {} decFromPbL1 ab post tailPost
      (fun out _ => onExit out) bid args
    have hElim : @AtomSep.IPM.ElimUninit SepProp arm64V4Arch.logic
        (wpOps arm64V4Arch .erased (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab) {} ab
          (fun out _ => onExit out) blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab) bid
            (DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost) post tailPost blk.term env') :=
      elimUninit_wpOps_of_opsAbsorbsUninit _ _ _ _ blk.ops args.reverse _ hOk
    exact @ProofLib.Core.V5.wpBlockTerm_elim_uninit SepProp arm64V4Arch
      (decFromPbEnvCtx Heap Block maxReq allocPhys allocSlots ab) {} decFromPbL1 ab post tailPost
      (fun out _ => onExit out) bid args blk addr len R hblk hElim fun bs hlen => by
        have hstep := h bs hlen
        unfold DecWpBlk at hstep
        rw [hEq] at hstep
        simp only [ProofLib.V4.wpBlockStep, hblk, arm64V4Arch.emitLeak_erased] at hstep
        change (ptsTo addr .full bs ∗ R) ⊢ emp ∗ _ at hstep
        rw [emp_sepConj] at hstep
        exact hstep

private theorem dec_free_pb_pts_loop_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (totLen : Nat) (R : SepProp) (remP remS : Nat)
    (hbnd : outerBuf.toNat + totLen * 24 ≤ 2 ^ 64) (hlen63 : totLen < 2 ^ 63)
    (hk : (ptsToUninit outerBuf (totLen * 24) ∗ R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        42 [.int .w64 pbPtr, .int .w64 outerBuf]) :
    ∀ (rem i : Nat) (vecs : List (List (BitVec 8))), i + (rem + 1) = totLen → vecs.length = rem + 1 →
      (ptsToUninit outerBuf (i * 24) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full vecs ∗
        R ∗ Heap remP remS) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          40 [.int .w64 pbPtr, .int .w64 (BitVec.ofNat 64 (rem + 1)),
              .int .w64 outerBuf, .int .w64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64)]
  | rem, i, vecs, hsum, hvecs => by
    obtain ⟨bs, restVecs, rfl⟩ : ∃ x tl, vecs = x :: tl := by
      cases vecs with | nil => simp at hvecs | cons x tl => exact ⟨x, tl, rfl⟩
    dsimp only [SpqrByteVecSliceOwn]
    refine Entails.trans
      (by sep_perm : _ ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full bs ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun c => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun p => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle_c, hc63, hpne, _⟩ => ?_
    simp only [↓reduceIte]
    have hmerge : (ptsToUninit outerBuf (i * 24) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        |==> ptsToUninit outerBuf ((i + 1) * 24) := by
      refine Entails.trans (sepConj_mono (bupd_intro _)
        (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      rw [show outerBuf + BitVec.ofNat 64 (i * 24) + 16#64 =
            outerBuf + BitVec.ofNat 64 (i * 24) + 8#64 + 8#64 by
            rw [BitVec.add_assoc (outerBuf + _)]; congr 1,
        ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
        ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
        ← ptsToUninit_add (by omega : i * 24 + 24 ≤ 2 ^ 64),
        show i * 24 + 24 = (i + 1) * 24 by omega]
      exact Entails.rfl
    have hstep_b39 : (ptsToUninit outerBuf (i * 24) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full restVecs ∗
        R ∗ Heap remP remS) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          39 [.int .w64 pbPtr, .int .w64 (BitVec.ofNat 64 (rem + 1)),
              .int .w64 outerBuf, .int .w64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64)] := by
      prog_enter; prog_steps_block
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [show BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 by rw [BitVec.ofNat_add],
          BitVec.add_sub_cancel]
      rw [bv64_sub_eq_zero_iff]
      by_cases heq1 : (BitVec.ofNat 64 (rem + 1) == 1#64) = true
      · simp only [heq1, ↓reduceIte]
        cases rem with
        | zero =>
          have hi1 : i + 1 = totLen := by omega
          have hnil : restVecs = [] := List.eq_nil_of_length_eq_zero (by simpa using hvecs)
          subst hnil; dsimp only [SpqrByteVecSliceOwn]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf (i * 24) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
          v5_blk_bupd hmerge, (by rw [hi1]; exact Entails.trans (by sep_perm) hk)
        | succ r' =>
          exfalso
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq1)
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)] at ht; omega
      · simp only [heq1, Bool.false_eq_true, ↓reduceIte]
        cases rem with
        | zero => exfalso; exact heq1 (by decide)
        | succ r' =>
          rw [hsub,
            show outerBuf + BitVec.ofNat 64 (i * 24) + 32#64 =
              outerBuf + BitVec.ofNat 64 ((i + 1) * 24) + 8#64 by
              rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
              rw [show BitVec.ofNat 64 ((i + 1) * 24) = BitVec.ofNat 64 (i * 24) + 24#64 by
                    rw [show (i + 1) * 24 = i * 24 + 24 by omega, BitVec.ofNat_add]]
              bv_solve,
            bv_add_ofNat_add outerBuf (i * 24) 24,
            show i * 24 + 24 = (i + 1) * 24 by omega]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf (i * 24) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
          v5_blk_bupd hmerge,
            (Entails.trans (by sep_perm)
              (dec_free_pb_pts_loop_v5 Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                pbPtr outerBuf totLen R remP remS hbnd hlen63 hk r' (i + 1) restVecs
                (by omega) (by simp at hvecs; omega)))
    prog_enter; prog_steps_block
    by_cases hc0 : (BitVec.ofNat 64 c == 0#64) = true
    · simp only [hc0, ↓reduceIte]
      have hcz : c = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
      simp only [hcz, ↓reduceIte]
      exact Entails.trans (by rw [hcz]; sep_perm) hstep_b39
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      have hcne : c ≠ 0 := fun h0 => by rw [h0] at hc0; exact hc0 (by decide)
      simp only [hcne, ↓reduceIte]
      prog_enter
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo p .full bs ∗ (ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ Block p c)) ∗ _) ?_
      refine bupd_sep_elim (reclaim_byteVec_buf_bupd Block p bs c hle_c hc63) ?_
      prog_steps_block
      refine wpOps_call_gpr0
        (decEnv_dealloc Heap Block maxReq allocPhys allocSlots ab p c remP remS) (fun _ => rfl)
        (F := ptsToUninit outerBuf (i * 24) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full restVecs ∗ R)
        (by
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpne⟩ Entails.rfl))) ?_
      exact Entails.trans (by sep_perm) hstep_b39

private theorem dec_b37_err_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (sets16 : List SortedSetPt)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hsets16 : sets16.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS) :
    (SpillHdrOwn ab outPtr pbPtr outerBuf ∗
      SortedSetSliceOwn Block (ab 0 + 32#64) .full sets16 ∗
      ptsToUninit (ab 0 + 416#64) 32 ∗
      ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      SpqrByteVecSliceOwn Block outerBuf .full pb.pts ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      Block outerBuf (outerCap * 24) ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
        (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
          | [] => PolyDecoderResOwn Block outPtr (.error .serializationInvalid) ∗
              ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝))
        (fun rv => |==> match rv with
          | [] => PolyDecoderResOwn Block outPtr (.error .serializationInvalid) ∗
              ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
        37 [.int .w64 16#64, .int .w64 outerBuf] := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  unfold SpillHdrOwn
  prog_enter; prog_steps_block
  refine wpOps_call_gpr0
    (decEnv_drop16 Heap Block maxReq allocPhys allocSlots ab (ab 0 + 32#64) sets16 remP remS) (fun _ => rfl)
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full outPtr ∗
      ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
      ptsToUninit (ab 0 + 416#64) 32 ∗
      ptsToU64 outPtr .full (-1#64) ∗ ptsToU8 (outPtr + 8#64) .full 2#8 ∗
      ptsToUninit (outPtr + 9#64) (0x190 - 9) ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      SpqrByteVecSliceOwn Block outerBuf .full pb.pts ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      Block outerBuf (outerCap * 24))
    (by
      have hab32 : (ab 0 + 32#64).toNat + 384 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 384) (by omega)
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hab32, hsets16⟩ Entails.rfl))) ?_
  prog_steps_block
  prog_enter; prog_steps_block
  have hmerge_ab : (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 384 ∗ ptsToUninit (ab 0 + 416#64) 32) =
      ptsToUninit (ab 0) 448 := by
    rw [show ab 0 + 416#64 = ab 0 + 32#64 + 384#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 384 + 32 ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 32 + 416 ≤ 2 ^ 64)]
  have hmerge_out : (ptsToUninit outerBuf (16 * 24) ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
      ptsToUninit outerBuf (outerCap * 24) := by
    have hsum : 16 * 24 + (outerCap - 16) * 24 = outerCap * 24 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle16]
    rw [show (384 : Nat) = 16 * 24 from rfl,
      ← ptsToUninit_add (by omega : 16 * 24 + (outerCap - 16) * 24 ≤ 2 ^ 64), hsum]
  have hloop := dec_free_pb_pts_loop_v5 Heap Block maxReq allocPhys allocSlots onExit ab _ _
    pbPtr outerBuf 16
    (ptsToUninit (ab 0) 448 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      Block outerBuf (outerCap * 24) ∗
      PolyDecoderResOwn Block outPtr (.error .serializationInvalid))
    remP remS (by omega) (by decide)
    (Entails.trans (by
      have hcne : outerCap ≠ 0 := by omega
      simp only [hcne, ↓reduceIte, ← hmerge_out]; sep_perm)
      (dec_b42_v5 Heap Block maxReq allocPhys allocSlots onExit ab
        pbPtr outerBuf outerCap pb pad7
        (PolyDecoderResOwn Block outPtr (.error .serializationInvalid))
        physAvail slotsAvail remP remS hab_bnd hpad7 hcap24 hbuf_ne hHeapMono hp_ge hs_ge))
    15 0 pb.pts rfl hpb16
  simp only [Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj] at hloop
  refine Entails.trans (by unfold SpillHdrOwn; sep_perm :
      _ ⊢ SpillHdrOwn ab outPtr pbPtr outerBuf ∗ _) ?_
  v5_blk_bupd (reclaim_spillHdr_bupd ab outPtr pbPtr outerBuf),
    (by refine Entails.trans ?_ hloop; rw [← hmerge_ab]; sep_rw [fold_dec_err_own Block outPtr hout_bnd]; sep_perm)

private theorem dec_free_slot_hdr_bupd (outerBuf p : BitVec 64) (off c len : Nat)
    (hoff : off + 24 ≤ 2 ^ 64) :
    (ptsToUninit outerBuf off ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 c) ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 len)) ⊢
      |==> ptsToUninit outerBuf (off + 24) := by
  refine Entails.trans (sepConj_mono (bupd_intro _)
    (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [show outerBuf + BitVec.ofNat 64 off + 16#64 = outerBuf + BitVec.ofNat 64 off + 8#64 + 8#64 by
        rw [BitVec.add_assoc (outerBuf + _)]; congr 1,
    ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
    ← ptsToUninit_add hoff]
  exact Entails.rfl

private theorem spqrByteVecSliceOwn_cons (Block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn Block base dq (v :: rest) =
      (SpqrByteVecOwn Block base dq v ∗ SpqrByteVecSliceOwn Block (base + 24#64) dq rest) := rfl

private theorem ptsTo_encodeLE_w64 (a : BitVec 64) (v : BitVec 64) :
    ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := rfl

private theorem ptsTo_encodeLE_w8 (a : BitVec 64) (v : BitVec 8) :
    ptsTo a .full (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 a .full v := rfl

set_option hygiene false in
local macro "chain_dec_free_slot_v5" Heap:ident "," Block:ident "," maxReq:ident ","
    allocPhys:ident "," allocSlots:ident "," ab:ident "," outerBuf:ident "," pbPtr:ident ","
    R:ident "," remP:ident "," remS:ident "," off:num "," v:ident "," rest:term "," hnext:ident : tactic =>
  `(tactic| (
    rw [spqrByteVecSliceOwn_cons]
    rw [sepConj_assoc]
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun c_s => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun p_s => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle_s, hc63_s, hpne_s, _⟩ => ?_
    simp only [↓reduceIte]
    have hmerge_s := dec_free_slot_hdr_bupd $outerBuf p_s $off c_s ($v).length (by decide)
    prog_enter; prog_steps_block
    by_cases hc0_s : (BitVec.ofNat 64 c_s == 0#64) = true
    · simp only [hc0_s, ↓reduceIte]
      have hcz_s : c_s = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0_s)
      simp only [hcz_s, ↓reduceIte, emp_sepConj, sepConj_emp]
      rw [hcz_s] at hmerge_s
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit $outerBuf $off ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 8#64) .full p_s ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 16#64) .full (BitVec.ofNat 64 ($v).length)) ∗
          (SpqrByteVecSliceOwn $Block ($outerBuf + BitVec.ofNat 64 $off + 24#64) .full $rest ∗
            ptsToU64 ($ab 0 + 16#64) .full $pbPtr ∗ $R ∗ $Heap $remP $remS)) ?_
      refine Entails.trans (sepConj_mono hmerge_s (bupd_intro _))
        (Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_) (decWpBlk_bupd_elim (by decide +kernel))))
      dsimp only [Nat.reduceAdd]
      rw [show $outerBuf + BitVec.ofNat 64 $off + 24#64 = $outerBuf + BitVec.ofNat 64 ($off + 24) by
            rw [BitVec.add_assoc]; rfl]
      dsimp only [Nat.reduceAdd]
      exact Entails.trans (by sep_perm) $hnext
    · simp only [hc0_s, Bool.false_eq_true, ↓reduceIte]
      have hcne_s : c_s ≠ 0 := fun h0 => by rw [h0] at hc0_s; exact hc0_s (by decide)
      simp only [hcne_s, ↓reduceIte]
      prog_enter
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo p_s .full $v ∗ (ptsToUninit (p_s + BitVec.ofNat 64 ($v).length) (c_s - ($v).length) ∗ $Block p_s c_s)) ∗
          (ptsToUninit $outerBuf $off ∗ ptsToU64 ($ab 0 + 16#64) .full $pbPtr ∗
            ptsToU64 ($outerBuf + BitVec.ofNat 64 $off) .full (BitVec.ofNat 64 c_s) ∗
            ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 8#64) .full p_s ∗
            ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 16#64) .full (BitVec.ofNat 64 ($v).length) ∗
            SpqrByteVecSliceOwn $Block ($outerBuf + BitVec.ofNat 64 $off + 24#64) .full $rest ∗ $R ∗ $Heap $remP $remS)) ?_
      refine bupd_sep_elim (reclaim_byteVec_buf_bupd $Block p_s $v c_s hle_s hc63_s) ?_
      rw [show $outerBuf + BitVec.ofNat 64 $off + 8#64 = $outerBuf + BitVec.ofNat 64 ($off + 8) by
            rw [BitVec.add_assoc]; rfl]
      dsimp only [Nat.reduceAdd]
      prog_steps_block
      refine wpOps_call_gpr0
        (decEnv_dealloc $Heap $Block $maxReq $allocPhys $allocSlots $ab p_s c_s $remP $remS) (fun _ => rfl)
        (F := ptsToUninit $outerBuf $off ∗ ptsToU64 ($ab 0 + 16#64) .full $pbPtr ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off) .full (BitVec.ofNat 64 c_s) ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 ($off + 8)) .full p_s ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 16#64) .full (BitVec.ofNat 64 ($v).length) ∗
          SpqrByteVecSliceOwn $Block ($outerBuf + BitVec.ofNat 64 $off + 24#64) .full $rest ∗ $R)
        (by dsimp only [Nat.reduceAdd]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpne_s⟩ Entails.rfl))) ?_
      rw [show $outerBuf + BitVec.ofNat 64 ($off + 8) = $outerBuf + BitVec.ofNat 64 $off + 8#64 by
            rw [BitVec.add_assoc]; rfl]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit $outerBuf $off ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off) .full (BitVec.ofNat 64 c_s) ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 8#64) .full p_s ∗
          ptsToU64 ($outerBuf + BitVec.ofNat 64 $off + 16#64) .full (BitVec.ofNat 64 ($v).length)) ∗
          (SpqrByteVecSliceOwn $Block ($outerBuf + BitVec.ofNat 64 $off + 24#64) .full $rest ∗
            ptsToU64 ($ab 0 + 16#64) .full $pbPtr ∗ $R ∗ $Heap $remP $remS)) ?_
      refine Entails.trans (sepConj_mono hmerge_s (bupd_intro _))
        (Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_) (decWpBlk_bupd_elim (by decide +kernel))))
      dsimp only [Nat.reduceAdd]
      rw [show $outerBuf + BitVec.ofNat 64 $off + 24#64 = $outerBuf + BitVec.ofNat 64 ($off + 24) by
            rw [BitVec.add_assoc]; rfl]
      dsimp only [Nat.reduceAdd]
      exact Entails.trans (by sep_perm) $hnext))

set_option maxRecDepth 2000 in
private theorem dec_b46_unrolled_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (outerBuf pbPtr : BitVec 64) (R : SepProp) (remP remS : Nat)
    (vecs15 : List (List (BitVec 8))) (hvecs15 : vecs15.length = 15)
    (h76 : (ptsToUninit outerBuf 384 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        76 [.int .w64 outerBuf, .int .w64 pbPtr]) :
    (ptsToUninit outerBuf 24 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗
      SpqrByteVecSliceOwn Block (outerBuf + 24#64) .full vecs15 ∗
      R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        46 [.int .w64 outerBuf] := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ :
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15,
        vecs15 = [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := by
    rcases vecs15 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · simp at hvecs15
    · exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩
    · simp at hvecs15
  have h76_base : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 384) .full [] ∗
      ptsToUninit outerBuf 384 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        76 [.int .w64 outerBuf, .int .w64 pbPtr] := by
    dsimp only [SpqrByteVecSliceOwn]
    exact Entails.trans (by sep_perm) h76
  refine Entails.trans (by
    rw [show outerBuf + 24#64 = outerBuf + BitVec.ofNat 64 24 from rfl]; sep_perm :
      _ ⊢ SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 24) .full
            [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
          ptsToUninit outerBuf 24 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ?_
  suffices h74 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 360) .full [v15] ∗
      ptsToUninit outerBuf 360 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        74 [.int .w64 outerBuf, .int .w64 pbPtr] by
    suffices h72 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 336) .full [v14, v15] ∗
        ptsToUninit outerBuf 336 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          72 [.int .w64 outerBuf, .int .w64 pbPtr] by
      suffices h70 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 312) .full [v13, v14, v15] ∗
          ptsToUninit outerBuf 312 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
          DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
            70 [.int .w64 outerBuf, .int .w64 pbPtr] by
        suffices h68 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 288) .full [v12, v13, v14, v15] ∗
            ptsToUninit outerBuf 288 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
            DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
              68 [.int .w64 outerBuf, .int .w64 pbPtr] by
          suffices h66 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 264) .full [v11, v12, v13, v14, v15] ∗
              ptsToUninit outerBuf 264 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
              DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                66 [.int .w64 outerBuf, .int .w64 pbPtr] by
            suffices h64 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 240) .full [v10, v11, v12, v13, v14, v15] ∗
                ptsToUninit outerBuf 240 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                  64 [.int .w64 outerBuf, .int .w64 pbPtr] by
              suffices h62 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 216) .full [v9, v10, v11, v12, v13, v14, v15] ∗
                  ptsToUninit outerBuf 216 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                  DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                    62 [.int .w64 outerBuf, .int .w64 pbPtr] by
                suffices h60 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 192) .full [v8, v9, v10, v11, v12, v13, v14, v15] ∗
                    ptsToUninit outerBuf 192 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                    DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                      60 [.int .w64 outerBuf, .int .w64 pbPtr] by
                  suffices h58 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 168) .full [v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                      ptsToUninit outerBuf 168 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                        58 [.int .w64 outerBuf, .int .w64 pbPtr] by
                    suffices h56 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 144) .full [v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                        ptsToUninit outerBuf 144 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                          56 [.int .w64 outerBuf, .int .w64 pbPtr] by
                      suffices h54 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 120) .full [v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                          ptsToUninit outerBuf 120 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                          DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                            54 [.int .w64 outerBuf, .int .w64 pbPtr] by
                        suffices h52 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 96) .full [v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                            ptsToUninit outerBuf 96 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                            DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                              52 [.int .w64 outerBuf, .int .w64 pbPtr] by
                          suffices h50 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 72) .full [v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                              ptsToUninit outerBuf 72 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                              DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                                50 [.int .w64 outerBuf, .int .w64 pbPtr] by
                            suffices h48 : (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 48) .full [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ∗
                                ptsToUninit outerBuf 48 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ R ∗ Heap remP remS) ⊢
                                DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
                                  48 [.int .w64 outerBuf] by
                              chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 24, v1, [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], h48
                            chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 48, v2, [v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], h50
                          chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 72, v3, [v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], h52
                        chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 96, v4, [v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], h54
                      chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 120, v5, [v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], h56
                    chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 144, v6, [v7, v8, v9, v10, v11, v12, v13, v14, v15], h58
                  chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 168, v7, [v8, v9, v10, v11, v12, v13, v14, v15], h60
                chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 192, v8, [v9, v10, v11, v12, v13, v14, v15], h62
              chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 216, v9, [v10, v11, v12, v13, v14, v15], h64
            chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 240, v10, [v11, v12, v13, v14, v15], h66
          chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 264, v11, [v12, v13, v14, v15], h68
        chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 288, v12, [v13, v14, v15], h70
      chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 312, v13, [v14, v15], h72
    chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 336, v14, [v15], h74
  chain_dec_free_slot_v5 Heap, Block, maxReq, allocPhys, allocSlots, ab, outerBuf, pbPtr, R, remP, remS, 360, v15, [], h76_base

private theorem dec_b44_ok_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (sets16 : List SortedSetPt)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (_hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hsets16 : sets16.length = 16) (hwf16 : ∀ s ∈ sets16, SortedSetPtWf s)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS) :
    (SpillHdrOwn ab outPtr pbPtr outerBuf ∗
      SortedSetSliceOwn Block (ab 0 + 32#64) .full sets16 ∗
      ptsToUninit (ab 0 + 416#64) 32 ∗
      ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
      SpqrByteVecSliceOwn Block outerBuf .full pb.pts ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      Block outerBuf (outerCap * 24) ∗ Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
        (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
          | [] => PolyDecoderResOwn Block outPtr
                (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
              ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝))
        (fun rv => |==> match rv with
          | [] => PolyDecoderResOwn Block outPtr
                (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
              ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
        44 [.int .w64 outerBuf] := by
  have hab32_bnd : (ab 0 + 32#64).toNat + 384 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 384) (by omega)
  have hreloc := flatVecSliceOwn_reloc (block := Block) (elemSize := 4) (elemAlign := 2)
    (sets16.map fun s => ptListLeBytes s.vec) (ab 0 + 32#64) (by simp [hsets16]; omega)
  rw [← sortedSetSliceOwn_eq_flatVecSliceOwn] at hreloc
  refine Entails.trans (by sep_rw [hreloc]; sep_perm) ?_
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun hdrBs => ?_
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hhdr_len, hdst_fold⟩ => ?_
  simp only [List.length_map, hsets16] at hhdr_len
  obtain ⟨v0, rest15, hpb_cons⟩ : ∃ v0 rest15, pb.pts = v0 :: rest15 := by
    cases h : pb.pts with | nil => simp [h] at hpb16 | cons x tl => exact ⟨x, tl, rfl⟩
  have hrest15_len : rest15.length = 15 := by rw [hpb_cons] at hpb16; simp at hpb16; exact hpb16
  rw [hpb_cons]
  rw [spqrByteVecSliceOwn_cons]
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 384 ∗ ptsToUninit (outPtr + 0x180#64) 8 ∗
        ptsToUninit (outPtr + 0x188#64) 1 ∗ ptsToUninit (outPtr + 0x189#64) 7) := by
    change ptsToUninit outPtr (384 + (8 + (1 + 7))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 0x180#64 + 8#64 = outPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
      show outPtr + 0x188#64 + 1#64 = outPtr + 0x189#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn Block outerBuf .full v0 ∗ _) ?_
  unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun c0 => ?_
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun p0 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle0, hc0_63, hp0_ne, _⟩ => ?_
  simp only [↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 0x189#64) 7 ∗ _)
    (decWpBlk_materialize_uninit (by decide +kernel) (outPtr + 0x189#64) 7 _ fun padOut hpadOut => ?_)
  unfold SpillHdrOwn ProtoDecFieldsOwn
  prog_enter; prog_steps_block
  refine wpOps_call_gpr1
    (decEnv_memcpy Heap Block maxReq allocPhys allocSlots ab .full hdrBs) (fun _ => rfl)
    (F := ptsTo (outPtr + 0x189#64) .full padOut ∗
      ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗
      ptsToU64 (outerBuf + 8#64) .full p0 ∗
      ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length) ∗
      (if c0 = 0 then emp else ptsTo p0 .full v0 ∗ ptsToUninit (p0 + BitVec.ofNat 64 v0.length) (c0 - v0.length) ∗ Block p0 c0) ∗
      H ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full outPtr ∗
      ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
      ptsToUninit (ab 0 + 416#64) 32 ∗
      ptsToUninit (outPtr + 0x180#64) 8 ∗ ptsToUninit (outPtr + 0x188#64) 1 ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 outerCap) ∗
      ptsToU64 (pbPtr + 8#64) .full outerBuf ∗
      ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
      ptsToU32 (pbPtr + 24#64) .full pb.ptsNeeded ∗
      ptsToU32 (pbPtr + 28#64) .full pb.polys ∗
      ptsToU8 (pbPtr + 32#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (pbPtr + 33#64) .full pad7 ∗
      SpqrByteVecSliceOwn Block (outerBuf + 24#64) .full rest15 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      Block outerBuf (outerCap * 24) ∗ Heap remP remS)
    (by
      dsimp only
      refine Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
      simp only [show (384#64 : BitVec 64).toNat = 384 from rfl]
      exact ⟨by omega, by omega, by omega⟩)
    fun _ => ?_
  dsimp only
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _))) ?_
  prog_steps_block
  rw [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]
  have hzext_pts : BitVec.zeroExtend 64 pb.ptsNeeded = BitVec.ofNat 64 pb.ptsNeeded.toNat := by simp
  have hfold_ok : (ptsTo outPtr .full hdrBs ∗ H ∗
      ptsToU64 (outPtr + 0x180#64) .full (BitVec.zeroExtend 64 pb.ptsNeeded) ∗
      ptsToU8 (outPtr + 0x188#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (outPtr + 0x189#64) .full padOut) ⊢
      PolyDecoderResOwn Block outPtr
        (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) := by
    unfold PolyDecoderResOwn; dsimp only
    refine Entails.trans ?_ (by sep_perm :
      ⌜PolyDecoderWf { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }⌝ ∗
        PolyDecoderOwn Block outPtr .full { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete } ⊢ _)
    refine pure_sepConj_intro_left hwf16 ?_
    unfold PolyDecoderOwn
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ padOut)
    refine pure_sepConj_intro_left
      ⟨hout_bnd, hsets16, Nat.lt_trans pb.ptsNeeded.isLt (by decide), hpadOut⟩ ?_
    have hss := hdst_fold outPtr (by simp [hsets16]; omega)
    rw [← sortedSetSliceOwn_eq_flatVecSliceOwn] at hss
    rw [hzext_pts]
    sep_rw [hss]; sep_perm
  have hrecl_ab32 : (ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32) ⊢
      |==> ptsToUninit (ab 0 + 32#64) 416 := by
    have hu384 : ptsTo (ab 0 + 32#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 32#64) 384 := by
      have h := ptsTo_uninit_of_full (ab 0 + 32#64) hdrBs; rw [hhdr_len] at h; exact h
    refine Entails.trans (sepConj_mono hu384 (bupd_intro _))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    rw [show ab 0 + 416#64 = ab 0 + 32#64 + 384#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 384 + 32 ≤ 2 ^ 64)]
    exact Entails.rfl
  have hmerge_ab : (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 416) = ptsToUninit (ab 0) 448 := by
    rw [← ptsToUninit_add (by decide : 32 + 416 ≤ 2 ^ 64)]
  have hmerge_out : (ptsToUninit outerBuf 384 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
      ptsToUninit outerBuf (outerCap * 24) := by
    have hsum : 384 + (outerCap - 16) * 24 = outerCap * 24 := by
      rw [show (384 : Nat) = 16 * 24 from rfl, ← Nat.add_mul, Nat.add_sub_of_le hle16]
    rw [← ptsToUninit_add (by omega : 384 + (outerCap - 16) * 24 ≤ 2 ^ 64), hsum]
  let okPost : List Val → SepProp := fun rv =>
    |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
      | [] => PolyDecoderResOwn Block outPtr
            (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
          ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝)
  let okTailPost : List Val → SepProp := fun rv =>
    |==> match rv with
      | [] => PolyDecoderResOwn Block outPtr
            (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
          ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝
  let R76 : SepProp :=
    ptsToUninit (ab 0 + 32#64) 416 ∗
    PolyDecoderResOwn Block outPtr
      (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
    ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
    ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
    Block outerBuf (outerCap * 24)
  have h76_cont : (ptsToUninit outerBuf 384 ∗ ptsToU64 (ab 0 + 16#64) .full pbPtr ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full outPtr ∗ ptsToU64 (ab 0 + 24#64) .full outerBuf ∗ R76) ∗
      Heap remP remS) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab okPost okTailPost
        76 [.int .w64 outerBuf, .int .w64 pbPtr] := by
    refine Entails.trans (by unfold SpillHdrOwn; sep_perm :
        _ ⊢ SpillHdrOwn ab outPtr pbPtr outerBuf ∗ (ptsToUninit outerBuf 384 ∗ R76 ∗ Heap remP remS)) ?_
    v5_blk_bupd (reclaim_spillHdr_bupd ab outPtr pbPtr outerBuf),
      (Entails.trans (by dsimp only [R76]; rw [← hmerge_ab, ← hmerge_out]; sep_perm)
        (dec_b76_v5 Heap Block maxReq allocPhys allocSlots onExit ab
          pbPtr outerBuf outerCap pb pad7
          (PolyDecoderResOwn Block outPtr
            (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }))
          physAvail slotsAvail remP remS hab_bnd hpad7 hcap24 hbuf_ne (by omega) hHeapMono hp_ge hs_ge))
  have htail_from_46 := dec_b46_unrolled_v5 Heap Block maxReq allocPhys allocSlots onExit ab okPost okTailPost
    outerBuf pbPtr _ remP remS rest15 hrest15_len h76_cont
  have hrecl0 (c0' : Nat) : (ptsToU64 outerBuf .full (BitVec.ofNat 64 c0') ∗
      ptsToU64 (outerBuf + 8#64) .full p0 ∗
      ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length)) ⊢
      |==> ptsToUninit outerBuf 24 := by
    have h := dec_free_slot_hdr_bupd outerBuf p0 0 c0' v0.length (by decide)
    simpa only [ptsToUninit_zero, emp_sepConj, BitVec.add_zero, Nat.zero_add] using h
  let Rok : SepProp :=
    PolyDecoderResOwn Block outPtr
      (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
    ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full outPtr ∗
    ptsToU64 (ab 0 + 16#64) .full pbPtr ∗ ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
    ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
    SpqrByteVecSliceOwn Block (outerBuf + 24#64) .full rest15 ∗
    ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
    Block outerBuf (outerCap * 24)
  by_cases hc0_z : (BitVec.ofNat 64 c0 == 0#64) = true
  · simp only [hc0_z, ↓reduceIte]
    have hcz : c0 = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0_z)
    simp only [hcz, ↓reduceIte, emp_sepConj]
    have hbupd : ((ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32) ∗
        (ptsToU64 outerBuf .full (BitVec.ofNat 64 0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
          ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length))) ⊢
        |==> (ptsToUninit (ab 0 + 32#64) 416 ∗ ptsToUninit outerBuf 24) :=
      Entails.trans (sepConj_mono hrecl_ab32 (hrecl0 0)) (bupd_sepConj _ _)
    refine Entails.trans (by dsimp only [Rok]; unfold ProtoDecFieldsOwn; sep_rw [hfold_ok]; sep_perm :
        _ ⊢ ((ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32) ∗
          (ptsToU64 outerBuf .full (BitVec.ofNat 64 0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
            ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length))) ∗ (Rok ∗ Heap remP remS)) ?_
    v5_blk_bupd hbupd, (Entails.trans (by dsimp only [Rok, R76]; sep_perm) htail_from_46)
  · simp only [hc0_z, Bool.false_eq_true, ↓reduceIte]
    have hcne : c0 ≠ 0 := fun h0 => by rw [h0] at hc0_z; exact hc0_z (by decide)
    simp only [hcne, ↓reduceIte]
    prog_enter
    refine Entails.trans (by dsimp only [Rok]; unfold ProtoDecFieldsOwn; sep_rw [hfold_ok]; sep_perm : _ ⊢
        (ptsTo p0 .full v0 ∗ (ptsToUninit (p0 + BitVec.ofNat 64 v0.length) (c0 - v0.length) ∗ Block p0 c0)) ∗
        (ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32 ∗
          ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
          ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length) ∗ Rok ∗ Heap remP remS)) ?_
    refine bupd_sep_elim (reclaim_byteVec_buf_bupd Block p0 v0 c0 hle0 hc0_63) ?_
    prog_steps_block
    refine wpOps_call_gpr0
      (decEnv_dealloc Heap Block maxReq allocPhys allocSlots ab p0 c0 remP remS) (fun _ => rfl)
      (F := ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32 ∗
        ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
        ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length) ∗ Rok)
      (by exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hp0_ne⟩ Entails.rfl))) ?_
    have hbupd : ((ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32) ∗
        (ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
          ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length))) ⊢
        |==> (ptsToUninit (ab 0 + 32#64) 416 ∗ ptsToUninit outerBuf 24) :=
      Entails.trans (sepConj_mono hrecl_ab32 (hrecl0 c0)) (bupd_sepConj _ _)
    refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo (ab 0 + 32#64) .full hdrBs ∗ ptsToUninit (ab 0 + 416#64) 32) ∗
          (ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
            ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length))) ∗ (Rok ∗ Heap remP remS)) ?_
    v5_blk_bupd hbupd, (Entails.trans (by dsimp only [Rok, R76]; sep_perm) htail_from_46)

/-! ## 5. Inner Binary-Search, `replace`, & 4-Byte Chunk Loop (`B21`, `B22..B27`, `B9..B20`) -/

private theorem ptsTo_encodeLE_w16 (a : BitVec 64) (v : BitVec 16) :
    ptsTo a .full (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 a .full v := rfl

private theorem v5_rev16_lo16 (b0 b1 b2 b3 : BitVec 8) :
    let w : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
    (BitVec.zeroExtend 64 (((w &&& 16711935#32) <<< 8) ||| ((w >>> 8) &&& 16711935#32))).truncate 16 =
      u16FromBeBytes b0 b1 := by
  dsimp only [u16FromBeBytes]; bv_solve

private theorem v5_rev16_hi16 (b0 b1 b2 b3 : BitVec 8) :
    let w : BitVec 32 := (b3 ++ b2 ++ b1 ++ b0) >>> 16
    (BitVec.zeroExtend 64 (((w &&& 16711935#32) <<< 8) ||| ((w >>> 8) &&& 16711935#32))).truncate 16 =
      u16FromBeBytes b2 b3 := by
  dsimp only [u16FromBeBytes]; bv_solve

private theorem v5_rev16_mask16 (b0 b1 b2 b3 : BitVec 8) :
    (((b3 ++ b2 ++ b1 ++ b0 &&& 16711935#32) <<< 8 |||
      (b3 ++ b2 ++ b1 ++ b0) >>> 8 &&& 16711935#32) &&& 65535#32) =
      BitVec.zeroExtend 32 (u16FromBeBytes b0 b1) := by
  dsimp only [u16FromBeBytes]; bv_solve

private theorem encodeLE_w32_insert16 (x y : BitVec 16) :
    Val.encodeLE .w32 (.int .w32 (ProofLib.V4.bvInsertBits 16 16 (BitVec.zeroExtend 32 x) (BitVec.zeroExtend 32 y))) =
      leBytes16 x ++ leBytes16 y := by
  simp only [Val.encodeLE, Val.asInt, ProofLib.V4.bvInsertBits, leBytes32, leBytes16, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem leBytes32_insert16 (x y : BitVec 16) :
    leBytes32 (ProofLib.V4.bvInsertBits 16 16 (BitVec.zeroExtend 32 x) (BitVec.zeroExtend 32 y)) =
      leBytes16 x ++ leBytes16 y :=
  encodeLE_w32_insert16 x y

private theorem ptsTo_leBytes64 (a : BitVec 64) (v : BitVec 64) :
    ptsTo a .full (leBytes64 v) = ptsToU64 a .full v := rfl

private theorem dec_bisect_b21_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (bufPtr : BitVec 64) (vec : List Pt) (targetW : BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Val) (R : SepProp)
    (hvec65536 : vec.length ≤ 65536) (hbuf_bnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ∀ (size base : Nat), 1 < size → base + size ≤ vec.length →
      ((ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          22 [a0, a1, a2, a3, a4, a5, a6,
              .int .w64 (BitVec.ofNat 64 (hwBisectLoop vec (targetW.truncate 16) base size)),
              .int .w64 bufPtr, a7, a8, .int .w64 targetW]) →
      ((ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          21 [a0, a1, a2, a3, a4, a5, a6,
              .int .w64 (BitVec.ofNat 64 base), .int .w64 bufPtr, a7, a8,
              .int .w64 targetW, .int .w64 (BitVec.ofNat 64 size)]) := by
  intro size; induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base h1 hbnd hdone
    set half := size / 2; set mid := base + half; set size' := size - half
    set targetX := targetW.truncate 16
    have hmid_lt : mid < vec.length := by omega
    have hlsr : (BitVec.ofNat 64 size) >>> 1 = BitVec.ofNat 64 half := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : size < 2 ^ 64), Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    have hadd_mid : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by
      rw [← BitVec.ofNat_add, show half + base = mid by omega]
    have hsub_sz : BitVec.ofNat 64 size - BitVec.ofNat 64 half = BitVec.ofNat 64 size' := by
      rw [show size = size' + half by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hsplit_pts := focus_pt_at bufPtr vec mid hmid_lt hbuf_bnd
    rw [hsplit_pts]
    prog_enter; prog_steps_block
    rw [hlsr, hadd_mid, hsub_sz]
    have hbisect_step : hwBisectLoop vec targetX base size = hwBisectLoop vec targetX
        (if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid) size' := by
      conv_lhs => unfold hwBisectLoop
      have hg : vec.getD (base + size / 2) default = vec[mid]'hmid_lt := by
        change vec.getD mid default = _; simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      simp only [h1, ↓reduceDIte]; rw [hg]
    set base' := if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid
    have hcmp_ult : (BitVec.zeroExtend 32 (BitVec.truncate 16 targetW)).ult
          (BitVec.zeroExtend 32 (vec[mid]'hmid_lt).x.value) =
        decide (targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat) := by
      have h1' := (vec[mid]'hmid_lt).x.value.isLt
      change (BitVec.zeroExtend 32 targetX).ult (BitVec.zeroExtend 32 (vec[mid]'hmid_lt).x.value) = _
      have h2' := targetX.isLt
      simp only [BitVec.ult, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : targetX.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (vec[mid]'hmid_lt).x.value.toNat < 2 ^ 32)]
    have hsel : (if (BitVec.zeroExtend 32 (BitVec.truncate 16 targetW)).ult
          (BitVec.zeroExtend 32 (vec[mid]'hmid_lt).x.value) = true
        then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 base' := by
      rw [hcmp_ult]; dsimp only [base']
      by_cases h : targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat <;> simp [h]
    have hsz_ult : (1#64).ult (BitVec.ofNat 64 size') = decide (1 < size') := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : size' < 2 ^ 64)]
    rw [bv64_ule_and_sub_ne_eq_ult, tr32_ze64_u16, bv32_ule_and_sub_ne_eq_ult, hsel, hsz_ult]
    by_cases hgt1 : 1 < size'
    · simp only [hgt1, decide_true, ↓reduceIte]
      refine Entails.trans (by rw [hsplit_pts]; sep_perm)
        (ih size' (by omega) base' hgt1 (by dsimp only [base']; split <;> omega) ?_)
      rw [← hbisect_step]; exact hdone
    · have hsz'_eq1 : size' = 1 := by omega
      simp only [hgt1, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hbisect_step, hsz'_eq1] at hdone; unfold hwBisectLoop at hdone
      have hdone' : (ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) ⊢
          DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
            22 [a0, a1, a2, a3, a4, a5, a6,
                .int .w64 (BitVec.ofNat 64 base'), .int .w64 bufPtr, a7, a8, .int .w64 targetW] := by
        simpa using hdone
      exact Entails.trans (by rw [hsplit_pts]; sep_perm) hdone'

private theorem dec_replace_b22_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (bufPtr targetW yW : BitVec 64) (a1 a3 a5 a6 a8 : Val)
    (curSet : SortedSetPt) (pt : Pt) (cap b : Nat) (R : SepProp)
    (hwf_cur : SortedSetPtWf curSet) (hcap_gt : curSet.vec.length < cap) (hc63 : cap < 2 ^ 63)
    (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64) (hb_lt : b < curSet.vec.length)
    (hbs_eq : (curSet.replace pt).1 =
      if (curSet.vec[b]'hb_lt).x.value == pt.x.value then
        { vec := curSet.vec.set b pt }
      else
        let ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
        { vec := curSet.vec.insertIdx ins pt })
    (hx_eq : targetW.truncate 16 = pt.x.value) (hy_eq : yW.truncate 16 = pt.y.value)
    (hk : ∀ scratch : Val, (DecBufState ab bufPtr cap (curSet.replace pt).1 ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        9 [a1, .int .w64 (ab 0 + 448#64), a3, .int .w64 1#64, a5, scratch,
           .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 (curSet.replace pt).1.vec.length), a8]) :
    (DecBufState ab bufPtr cap curSet ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        22 [.int .w64 yW, a1, .int .w64 (ab 0 + 448#64), a3, .int .w64 1#64, a5, a6,
            .int .w64 (BitVec.ofNat 64 b), .int .w64 bufPtr,
            .int .w64 (BitVec.ofNat 64 curSet.vec.length), a8, .int .w64 targetW] := by
  have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
  unfold DecBufState at hk ⊢
  have hsplit_pts := focus_pt_at bufPtr curSet.vec b hb_lt (by omega)
  rw [hsplit_pts]
  prog_enter; prog_steps_block
  rw [tr32_ze64_u16, bv32_not_sub_eq_zero_iff]
  by_cases hne_x : (BitVec.zeroExtend 32 (curSet.vec[b]'hb_lt).x.value !=
      BitVec.zeroExtend 32 (BitVec.truncate 16 targetW)) = true
  · -- Not equal -> B24 -> B25 -> (B26 memmove ->) B27 -> B9
    simp only [hne_x, ↓reduceIte]
    have hne_val : (curSet.vec[b]'hb_lt).x.value ≠ pt.x.value := by
      intro heq; rw [hx_eq, heq] at hne_x; simp at hne_x
    have hbeq_f : ((curSet.vec[b]'hb_lt).x.value == pt.x.value) = false := beq_false_of_ne hne_val
    set ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
    have hrep_ins : (curSet.replace pt).1 = { vec := curSet.vec.insertIdx ins pt } := by
      rw [hbs_eq]; simp [hbeq_f, ins]
    have hins_le : ins ≤ curSet.vec.length := by dsimp only [ins]; split <;> omega
    have hlen_ins : (curSet.vec.insertIdx ins pt).length = curSet.vec.length + 1 := by
      rw [List.length_insertIdx]; simp [hins_le]
    have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
        ((cap - curSet.vec.length) * 4) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
            ((cap - (curSet.vec.length + 1)) * 4)) := by
      have hs : (cap - curSet.vec.length) * 4 = 4 + (cap - (curSet.vec.length + 1)) * 4 := by omega
      rw [hs, ptsToUninit_add (by omega), bv_add_ofNat_add bufPtr (curSet.vec.length * 4) 4,
        show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
    rw [huninit_split]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 ∗
          (ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 424#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (curSet.vec[b]'hb_lt).x.value ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full (curSet.vec[b]'hb_lt).y.value ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1))) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
              ((cap - (curSet.vec.length + 1)) * 4) ∗ R))
      (decWpBlk_materialize_uninit (by decide +kernel) _ 4 _ fun extra4 hex4 => ?_)
    prog_enter; prog_steps_block
    have hcsinc_eq : (if BitVec.ule (BitVec.zeroExtend 32 (BitVec.truncate 16 targetW))
          (BitVec.zeroExtend 32 (curSet.vec[b]'hb_lt).x.value) = true
        then BitVec.ofNat 64 b else BitVec.ofNat 64 b + 1#64) = BitVec.ofNat 64 ins := by
      rw [hx_eq]; dsimp only [ins]
      have h1 := (curSet.vec[b]'hb_lt).x.value.isLt; have h2 := pt.x.value.isLt
      simp only [BitVec.ule, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : (curSet.vec[b]'hb_lt).x.value.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32), decide_eq_true_eq]
      by_cases hlt : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat
      · simp [hlt, show ¬ (pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat) by omega, BitVec.ofNat_add]
      · simp [hlt, show pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat by omega]
    rw [hcsinc_eq, bv64_sub_eq_zero_iff]
    by_cases hcap_eq : (BitVec.ofNat 64 curSet.vec.length == BitVec.ofNat 64 cap) = true
    · exfalso
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap_eq)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    · simp only [hcap_eq, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hlen_sub : BitVec.ofNat 64 curSet.vec.length - BitVec.ofNat 64 ins =
          BitVec.ofNat 64 (curSet.vec.length - ins) := by
        conv_lhs => rw [show curSet.vec.length = (curSet.vec.length - ins) + ins by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      rw [bv64_not_ult_eq_ule]
      by_cases hge_ins : (BitVec.ule (BitVec.ofNat 64 curSet.vec.length) (BitVec.ofNat 64 ins)) = true
      · -- ins = curSet.vec.length (append at end, no memmove) -> B27 -> B9
        simp only [hge_ins, ↓reduceIte]
        have hins_eq : ins = curSet.vec.length := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : curSet.vec.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ins < 2 ^ 64), decide_eq_true_eq] at hge_ins
          omega
        obtain ⟨ex0, ey0, hex_sp⟩ := ptsTo_split_4_u16 (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) extra4 hex4
        rw [hins_eq, lsl2_eq_mul4 (by omega : curSet.vec.length * 4 < 2 ^ 64), hex_sp]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        rw [hx_eq, hy_eq,
          show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
            rw [BitVec.ofNat_add]]
        have hjoin_ins0 : (ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full (leBytes16 pt.x.value) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4) + 2#64) .full (leBytes16 pt.y.value)) =
            ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full
              (leBytes16 pt.x.value ++ leBytes16 pt.y.value) :=
          (ptsTo_append (by simp [AtomSep.Pure.leBytes16_length])).symm
        have hk' := hk (.int .w64 (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)))
        rw [hrep_ins, hlen_ins] at hk'
        refine Entails.trans ?_ hk'
        dsimp only
        have hins_app : curSet.vec.insertIdx curSet.vec.length pt = curSet.vec ++ [pt] := by
          have h : ∀ (xs : List Pt), xs.insertIdx xs.length pt = xs ++ [pt] := by
            intro xs; induction xs with | nil => rfl | cons x tl ih => simp [List.insertIdx_succ_cons, ih]
          exact h curSet.vec
        conv_rhs =>
          rw [hins_eq, hins_app, ptListLeBytes_snoc, ptsTo_append (by simp [ptListLeBytes_length]; omega),
            ptListLeBytes_length, hsplit_pts]
        sep_rw [Entails.of_eq hjoin_ins0]; sep_perm
      · -- ins < curSet.vec.length -> B26 memmove -> B27 -> B9
        simp only [hge_ins, Bool.false_eq_true, ↓reduceIte]
        have hins_lt : ins < curSet.vec.length := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : curSet.vec.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ins < 2 ^ 64), decide_eq_true_eq] at hge_ins
          omega
        set shiftCnt := curSet.vec.length - ins
        have hrejoin_cur : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (curSet.vec[b]'hb_lt).x.value ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full (curSet.vec[b]'hb_lt).y.value ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1)))) =
            ptsTo bufPtr .full (ptListLeBytes curSet.vec) := hsplit_pts.symm
        have hsplit_ins : ptsTo bufPtr .full (ptListLeBytes curSet.vec) =
            (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) := by
          conv_lhs => rw [← List.take_append_drop ins curSet.vec]
          have hfl : ptListLeBytes (curSet.vec.take ins ++ curSet.vec.drop ins) =
              ptListLeBytes (curSet.vec.take ins) ++ ptListLeBytes (curSet.vec.drop ins) := by
            simp only [ptListLeBytes, List.flatMap_append]
          rw [hfl, ptsTo_append (by simp [ptListLeBytes_length]; omega),
            ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
        have htail_join : (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (ptListLeBytes (curSet.vec.drop ins)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full extra4) =
            ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (ptListLeBytes (curSet.vec.drop ins) ++ extra4) := by
          rw [ptsTo_append (by simp [ptListLeBytes_length, hex4]; omega),
            ptListLeBytes_length, List.length_drop, bv_add_ofNat_add bufPtr (ins * 4) ((curSet.vec.length - ins) * 4),
            show ins * 4 + (curSet.vec.length - ins) * 4 = curSet.vec.length * 4 by omega]
        rw [lsl2_eq_mul4 (by omega : ins * 4 < 2 ^ 64), hlen_sub]
        prog_enter; prog_steps_block
        rw [lsl2_eq_mul4 (by omega : shiftCnt * 4 < 2 ^ 64)]
        refine wpOps_call_gpr1
          (decEnv_memmove Heap Block maxReq allocPhys allocSlots ab
            (bufPtr + BitVec.ofNat 64 (ins * 4)) (ptListLeBytes (curSet.vec.drop ins) ++ extra4) 4 0)
          (fun _ => rfl)
          (F := ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 424#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
              ((cap - (curSet.vec.length + 1)) * 4) ∗ R)
          (by
            dsimp only
            refine Entails.trans (by
                sep_rw [Entails.of_eq hrejoin_cur]
                sep_rw [Entails.of_eq hsplit_ins]
                sep_rw [Entails.of_eq htail_join]
                sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
            have hdrop_len : (ptListLeBytes (curSet.vec.drop ins)).length = shiftCnt * 4 := by
              rw [ptListLeBytes_length, List.length_drop]
            refine ⟨rfl, (BitVec.add_zero _).symm, ?_, ?_, ?_, ?_⟩
            · rw [List.length_append, hdrop_len, hex4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [List.length_append, hdrop_len, hex4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [List.length_append, hdrop_len, hex4]
              exact add_ofNat_bound (n1 := ins * 4) (n2 := shiftCnt * 4 + 4) (by omega))
          fun _ => ?_
        dsimp only
        rw [sepConj_assoc]
        refine Entails.trans (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) ?_
        have hdrop_len : (ptListLeBytes (curSet.vec.drop ins)).length = shiftCnt * 4 := by
          rw [ptListLeBytes_length, List.length_drop]
        have hbuf_eq :
            AtomSep.Pure.writeSlice (ptListLeBytes (curSet.vec.drop ins) ++ extra4) 4
              (AtomSep.Pure.readSlice (ptListLeBytes (curSet.vec.drop ins) ++ extra4) 0
                (BitVec.ofNat 64 (shiftCnt * 4)).toNat) =
            (ptListLeBytes (curSet.vec.drop ins) ++ extra4).take 4 ++ ptListLeBytes (curSet.vec.drop ins) := by
          unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shiftCnt * 4 < 2 ^ 64), List.drop_zero]
          have h1 : (ptListLeBytes (curSet.vec.drop ins) ++ extra4).take (shiftCnt * 4) =
              ptListLeBytes (curSet.vec.drop ins) := by
            rw [← hdrop_len, List.take_left]
          have h2 : (ptListLeBytes (curSet.vec.drop ins) ++ extra4).drop (4 + (ptListLeBytes (curSet.vec.drop ins)).length) = [] := by
            apply List.drop_eq_nil_of_le; rw [List.length_append, hdrop_len, hex4]; omega
          rw [h1, h2, List.append_nil]
        rw [hbuf_eq]
        have htake4_len : ((ptListLeBytes (curSet.vec.drop ins) ++ extra4).take 4).length = 4 := by
          rw [List.length_take_of_le (by rw [List.length_append, hdrop_len, hex4]; omega)]
        have hsplit_post : ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full
            ((ptListLeBytes (curSet.vec.drop ins) ++ extra4).take 4 ++ ptListLeBytes (curSet.vec.drop ins)) =
            (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full
                ((ptListLeBytes (curSet.vec.drop ins) ++ extra4).take 4) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full
                (ptListLeBytes (curSet.vec.drop ins))) := by
          rw [ptsTo_append (by rw [htake4_len, hdrop_len]; omega), htake4_len,
            bv_add_ofNat_add bufPtr (ins * 4) 4, show ins * 4 + 4 = (ins + 1) * 4 by omega]
        obtain ⟨ex1, ey1, htk_sp⟩ := ptsTo_split_4_u16 (bufPtr + BitVec.ofNat 64 (ins * 4)) _ htake4_len
        rw [hsplit_post, htk_sp]
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        rw [hx_eq, hy_eq,
          show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
            rw [BitVec.ofNat_add]]
        have hjoin_ins1 : (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (leBytes16 pt.x.value) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4) + 2#64) .full (leBytes16 pt.y.value)) =
            ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full
              (leBytes16 pt.x.value ++ leBytes16 pt.y.value) :=
          (ptsTo_append (by simp [AtomSep.Pure.leBytes16_length])).symm
        have hk' := hk (.int .w64 (bufPtr + BitVec.ofNat 64 (ins * 4)))
        rw [hrep_ins, hlen_ins] at hk'
        refine Entails.trans ?_ hk'
        dsimp only
        have hrejoin_ins : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full
              (leBytes16 pt.x.value ++ leBytes16 pt.y.value) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) =
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.insertIdx ins pt)) := by
          have hpre : (ptListLeBytes (curSet.vec.take ins)).length = ins * 4 := by
            rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
          have htd : ∀ (xs : List Pt) (k : Nat), k ≤ xs.length →
              xs.insertIdx k pt = xs.take k ++ pt :: xs.drop k := by
            intro xs; induction xs with
            | nil => intro k hk'; cases k with | zero => rfl | succ _ => simp at hk'
            | cons x tl ih =>
              intro k hk'; cases k with
              | zero => rfl
              | succ k' => simp [List.insertIdx_succ_cons, ih k' (by simp at hk'; omega)]
          conv_rhs =>
            rw [htd curSet.vec ins hins_le, ptListLeBytes_insert curSet.vec ins pt, List.append_assoc,
              ptsTo_append (by simp [ptListLeBytes_length]; omega), hpre,
              ptsTo_append (by simp [ptListLeBytes_length]; omega)]
          simp only [List.length_append, AtomSep.Pure.leBytes16_length, bv_add_ofNat_add,
            show ins * 4 + 4 = (ins + 1) * 4 by omega]
        rw [← hrejoin_ins]; sep_rw [Entails.of_eq hjoin_ins1]; sep_perm
  · -- Equal -> B23 overwrite y at b -> B9!
    simp only [hne_x, Bool.false_eq_true, ↓reduceIte]
    have heq_val : (curSet.vec[b]'hb_lt).x.value = pt.x.value := by
      rw [hx_eq] at hne_x
      have h := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne_x)
      have ht := congrArg BitVec.toNat h
      have h1 := (curSet.vec[b]'hb_lt).x.value.isLt; have h2 := pt.x.value.isLt
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : (curSet.vec[b]'hb_lt).x.value.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32)] at ht
      exact BitVec.eq_of_toNat_eq ht
    have hrep_set : (curSet.replace pt).1 = { vec := curSet.vec.set b pt } := by
      rw [hbs_eq]; simp [heq_val]
    prog_enter; prog_steps_block
    rw [hy_eq]
    have hk' := hk a6
    rw [hrep_set, List.length_set] at hk'
    refine Entails.trans ?_ hk'
    dsimp only
    have hrejoin_set : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (curSet.vec[b]'hb_lt).x.value ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full (leBytes16 pt.y.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1)))) =
        ptsTo bufPtr .full (ptListLeBytes (curSet.vec.set b pt)) := by
      have hpre : (ptListLeBytes (curSet.vec.take b)).length = b * 4 := by
        rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hb_lt)]
      rw [heq_val, ptListLeBytes_set curSet.vec b hb_lt pt, List.append_assoc,
        ptsTo_append (by simp [ptListLeBytes_length]; omega), hpre,
        ptsTo_append (by simp [ptListLeBytes_length]; omega),
        ptsTo_append (by simp)]
      unfold ptsToU16
      simp only [AtomSep.Pure.leBytes16_length, List.length_append, bv_add_ofNat_add,
        show b * 4 + 4 = (b + 1) * 4 by omega, sepConj_assoc]
    rw [← hrejoin_set]; sep_perm

set_option maxHeartbeats 400000 in
private theorem dec_inner_loop_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (bufPtr : BitVec 64) (cap i : Nat) (R : SepProp)
    (hc63 : cap < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64) :
    ∀ (remChunks : Nat) (srcPtr : BitVec 64) (srcBs : List (BitVec 8)) (curSet : SortedSetPt) (scratch : Val),
      srcBs.length = (remChunks + 1) * 4 →
      SortedSetPtWf curSet →
      curSet.vec.length + (remChunks + 1) ≤ cap →
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 →
      ((DecBufState ab bufPtr cap (pushChunksExact4Val srcBs curSet) ∗ ptsTo srcPtr .full srcBs ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          33 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 i)]) →
      ((DecBufState ab bufPtr cap curSet ∗ ptsTo srcPtr .full srcBs ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          10 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 ((remChunks + 1) * 4)),
              .int .w64 1#64, .int .w64 (BitVec.ofNat 64 i), scratch,
              .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 curSet.vec.length), .int .w64 srcPtr])
  | remChunks, srcPtr, srcBs, curSet, scratch, hlen_bs, hwf_cur, hcap_fit, hsrc_bnd, hdone => by
    obtain ⟨b0, b1, b2, b3, restBs, rfl⟩ : ∃ b0 b1 b2 b3 rest, srcBs = b0 :: b1 :: b2 :: b3 :: rest := by
      rcases srcBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · simp at hlen_bs
      · simp at hlen_bs; omega
      · simp at hlen_bs; omega
      · simp at hlen_bs; omega
      · exact ⟨b0, b1, b2, b3, rest, rfl⟩
    have hrest_len : restBs.length = remChunks * 4 := by simp at hlen_bs; omega
    set pt : Pt := { x := GF16.new (u16FromBeBytes b0 b1), y := GF16.new (u16FromBeBytes b2 b3) }
    set nextSet := (curSet.push pt).1
    have hpush_eq : pushChunksExact4Val (b0 :: b1 :: b2 :: b3 :: restBs) curSet =
        pushChunksExact4Val restBs nextSet := rfl
    have hwf_next : SortedSetPtWf nextSet := SortedSetPtWf.push hwf_cur pt
    have hnext_le : nextSet.vec.length ≤ curSet.vec.length + 1 := sortedSetPt_push_len_le curSet pt
    have hsrc_split : ptsTo srcPtr .full (b0 :: b1 :: b2 :: b3 :: restBs) =
        (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full restBs) :=
      chunk4_split srcPtr b0 b1 b2 b3 restBs hsrc_bnd
    have hlo := v5_rev16_lo16 b0 b1 b2 b3
    have hhi := v5_rev16_hi16 b0 b1 b2 b3
    -- Step from B9 after updating curSet -> nextSet!
    have hstep_b9 : ∀ scratch' : Val,
        (DecBufState ab bufPtr cap nextSet ∗
          ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗
          ptsTo (srcPtr + 4#64) .full restBs ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          9 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 ((remChunks + 1) * 4)),
             .int .w64 1#64, .int .w64 (BitVec.ofNat 64 i), scratch',
             .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 nextSet.vec.length), .int .w64 (srcPtr + 4#64)] := by
      intro scratch'
      prog_enter; prog_steps_block
      have hsub4 : BitVec.ofNat 64 ((remChunks + 1) * 4) - 4#64 = BitVec.ofNat 64 (remChunks * 4) := by
        rw [show BitVec.ofNat 64 ((remChunks + 1) * 4) = BitVec.ofNat 64 (remChunks * 4) + 4#64 by
              rw [show (remChunks + 1) * 4 = remChunks * 4 + 4 by omega, BitVec.ofNat_add],
          BitVec.add_sub_cancel]
      rw [bv64_sub_eq_zero_iff]
      by_cases hrem0 : (BitVec.ofNat 64 ((remChunks + 1) * 4) == 4#64) = true
      · simp only [hrem0, ↓reduceIte]
        cases remChunks with
        | zero =>
          have hnil : restBs = [] := List.eq_nil_of_length_eq_zero (by simpa using hrest_len)
          subst hnil
          rw [hpush_eq] at hdone; dsimp only [pushChunksExact4Val] at hdone
          exact Entails.trans (by rw [hsrc_split]; sep_perm) hdone
        | succ r' =>
          exfalso
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hrem0)
          rw [BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl] at ht
          by_cases hlt : (r' + 1 + 1) * 4 < 2 ^ 64
          · rw [Nat.mod_eq_of_lt hlt] at ht; omega
          · have heq : (r' + 1 + 1) * 4 = 2 ^ 64 := by omega
            rw [heq] at ht; simp at ht
      · simp only [hrem0, Bool.false_eq_true, ↓reduceIte]
        cases remChunks with
        | zero => exfalso; exact hrem0 (by decide)
        | succ r' =>
          rw [hsub4]
          rw [hpush_eq] at hdone
          exact Entails.trans (by sep_perm)
            (dec_inner_loop_v5 Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
              bufPtr cap i (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ R)
              hc63 hbuf_bnd r' (srcPtr + 4#64) restBs nextSet scratch' hrest_len hwf_next (by omega)
              (add_ofNat_bound (n1 := 4) (n2 := restBs.length) (by simp at hsrc_bnd; omega))
              (Entails.trans (by rw [hsrc_split]; sep_perm) hdone))
    rw [hsrc_split]
    prog_enter; prog_steps_block
    by_cases hlen0 : (BitVec.ofNat 64 curSet.vec.length == 0#64) = true
    · -- curSet.vec.length == 0 -> B16 -> B17 -> B9!
      simp only [hlen0, ↓reduceIte]
      have hlenz : curSet.vec.length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact ht
      have hvec_nil : curSet.vec = [] := List.eq_nil_of_length_eq_zero hlenz
      have hnext_eq : nextSet = { vec := [pt] } := by
        dsimp only [nextSet, SortedSetPt.push]; rw [hvec_nil]; rfl
      unfold DecBufState
      prog_enter; prog_steps_block
      by_cases hcap0 : (BitVec.ofNat 64 cap == 0#64) = true
      · exfalso
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      · simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
        have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
            ((cap - curSet.vec.length) * 4) =
            (ptsToUninit bufPtr 4 ∗ ptsToUninit (bufPtr + 4#64) ((cap - 1) * 4)) := by
          rw [hlenz]; simp only [Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
          have hs : cap * 4 = 4 + (cap - 1) * 4 := by omega
          rw [hs, ptsToUninit_add (by omega)]
        rw [huninit_split]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        rw [hlo, hhi]
        have hjoin4 : (ptsTo bufPtr .full (leBytes16 (u16FromBeBytes b0 b1)) ∗
            ptsTo (bufPtr + 2#64) .full (leBytes16 (u16FromBeBytes b2 b3))) =
            ptsTo bufPtr .full (leBytes16 (u16FromBeBytes b0 b1) ++ leBytes16 (u16FromBeBytes b2 b3)) :=
          (ptsTo_append (by simp [AtomSep.Pure.leBytes16_length])).symm
        have hb9 := hstep_b9 scratch
        rw [hnext_eq] at hb9
        refine Entails.trans ?_ hb9
        unfold DecBufState; dsimp only
        simp only [List.length_singleton, Nat.one_mul, hvec_nil, ptListLeBytes_nil,
          AtomSep.ptsTo_nil, emp_sepConj]
        have hpt1 : ptListLeBytes [pt] = leBytes16 (u16FromBeBytes b0 b1) ++ leBytes16 (u16FromBeBytes b2 b3) := rfl
        rw [hpt1]; sep_rw [Entails.of_eq hjoin4]; sep_perm
    · -- curSet.vec.length != 0 -> B11!
      simp only [hlen0, Bool.false_eq_true, ↓reduceIte]
      have hlen_pos : 1 ≤ curSet.vec.length := by
        by_contra h0; have hz : curSet.vec.length = 0 := by omega
        rw [hz] at hlen0; exact hlen0 (by decide)
      have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
      have hlast_lt : curSet.vec.length - 1 < curSet.vec.length := by omega
      have hlast_pt := focus_pt_at bufPtr curSet.vec (curSet.vec.length - 1) hlast_lt (by omega)
      have hlast_addr : bufPtr + (BitVec.ofNat 64 curSet.vec.length <<< 2) + 18446744073709551612#64 =
          bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) := by
        have h1 : BitVec.ofNat 64 (curSet.vec.length * 4) + 18446744073709551612#64 =
            BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) := by
          rw [show curSet.vec.length * 4 = (curSet.vec.length - 1) * 4 + 4 by omega, BitVec.ofNat_add,
            BitVec.add_assoc, show (4#64 : BitVec 64) + 18446744073709551612#64 = 0#64 from rfl, BitVec.add_zero]
        rw [lsl2_eq_mul4 (by omega : curSet.vec.length * 4 < 2 ^ 64), BitVec.add_assoc, h1]
      unfold DecBufState
      rw [hlast_pt]
      prog_enter; prog_steps_block
      -- Check B11 comparison result!
      set x32 : BitVec 32 := BitVec.zeroExtend 32 pt.x.value
      set lx32 : BitVec 32 := BitVec.zeroExtend 32 (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value
      have hx_mask : (((b3 ++ b2 ++ b1 ++ b0 &&& 16711935#32) <<< 8 |||
            (b3 ++ b2 ++ b1 ++ b0) >>> 8 &&& 16711935#32) &&& 65535#32) = x32 :=
        v5_rev16_mask16 b0 b1 b2 b3
      rw [hx_mask]
      have hule_lx_x : lx32.ule x32 = decide ((curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat) := by
        have h1 := (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.isLt; have h2 := pt.x.value.isLt
        simp only [lx32, x32, BitVec.ule, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32)]
      have hule_x_lx : x32.ule lx32 = decide (pt.x.value.toNat ≤ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) := by
        have h1 := (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.isLt; have h2 := pt.x.value.isLt
        simp only [lx32, x32, BitVec.ule, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32)]
      rw [tr32_ze64_u16, bv32_not_ult_eq_ule, hule_lx_x, hule_x_lx]
      rcases Nat.lt_trichotomy pt.x.value.toNat (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat with
          hlt_last | heq_last | hgt_last
      · -- pt.x < last.x -> B12 -> B18 -> (B19 | B20 -> B21) -> B22 -> B9!
        have h1f : decide ((curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat) = false :=
          decide_eq_false (by omega)
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        have hne0 : ((4294967295#32 &&& 255#32) == 0#32) = false := by decide
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv32_not_sub_eq_zero_iff]
        have hlt_b12 : (4294967295#32 &&& 255#32 != 1#32) = true := by decide
        simp only [hlt_b12, ↓reduceIte]
        obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_cur hlen_pos pt
        set b := hwBisectLoop curSet.vec pt.x.value 0 curSet.vec.length
        have hnext_rep : nextSet = (curSet.replace pt).1 := by
          dsimp only [nextSet, SortedSetPt.push]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
          have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .lt := by
            dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]; simp [hlt_last]
          rw [hcmp]
        have hrep_eq : (curSet.replace pt).1 =
            if (curSet.vec[b]'hb_lt).x.value == pt.x.value then { vec := curSet.vec.set b pt }
            else let ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
                 { vec := curSet.vec.insertIdx ins pt } := by
          have htd : ∀ (xs : List Pt) (k : Nat), k ≤ xs.length →
              xs.take k ++ pt :: xs.drop k = xs.insertIdx k pt := by
            intro xs; induction xs with
            | nil => intro k hk; cases k with | zero => rfl | succ _ => simp at hk
            | cons x tl ih =>
              intro k hk; cases k with
              | zero => rfl
              | succ k' => simp [List.insertIdx_succ_cons, ih k' (by simp at hk; omega)]
          have hbs_eq' : curSet.binarySearch pt =
              if (curSet.vec[b]'hb_lt).x.value = pt.x.value then Except.ok b
              else if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then Except.error (b + 1)
              else Except.error b := hbs_eq
          dsimp only [SortedSetPt.replace]; rw [hbs_eq']
          by_cases he : (curSet.vec[b]'hb_lt).x.value = pt.x.value
          · simp only [he, ↓reduceIte, beq_self_eq_true]
          · have hf : ((curSet.vec[b]'hb_lt).x.value == pt.x.value) = false := beq_false_of_ne he
            by_cases hlt : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat
            · simp only [he, hf, hlt, ↓reduceIte, Bool.false_eq_true]
              exact congrArg SortedSetPt.mk (htd curSet.vec (b + 1) (by omega))
            · simp only [he, hf, hlt, ↓reduceIte, Bool.false_eq_true]
              exact congrArg SortedSetPt.mk (htd curSet.vec b (by omega))
        have hgo22 : (DecBufState ab bufPtr cap curSet ∗
            ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full restBs ∗ R) ⊢
            DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
              22 [.int .w64 (BitVec.zeroExtend 64
                    (((b3 ++ b2 ++ b1 ++ b0) >>> 16 &&& 16711935#32) <<< 8 |||
                      (b3 ++ b2 ++ b1 ++ b0) >>> 16 >>> 8 &&& 16711935#32)),
                  .int .w64 16#64, .int .w64 (ab 0 + 448#64),
                  .int .w64 (BitVec.ofNat 64 ((remChunks + 1) * 4)), .int .w64 1#64,
                  .int .w64 (BitVec.ofNat 64 i), scratch,
                  .int .w64 (BitVec.ofNat 64 b), .int .w64 bufPtr,
                  .int .w64 (BitVec.ofNat 64 curSet.vec.length), .int .w64 (srcPtr + 4#64),
                  .int .w64 (BitVec.zeroExtend 64
                    ((b3 ++ b2 ++ b1 ++ b0 &&& 16711935#32) <<< 8 |||
                      (b3 ++ b2 ++ b1 ++ b0) >>> 8 &&& 16711935#32))] := by
          rw [hnext_rep] at hstep_b9
          exact dec_replace_b22_v5 Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
            bufPtr _ _ (.int .w64 16#64) (.int .w64 (BitVec.ofNat 64 ((remChunks + 1) * 4)))
            (.int .w64 (BitVec.ofNat 64 i)) scratch (.int .w64 (srcPtr + 4#64))
            curSet pt cap b (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full restBs ∗ R)
            hwf_cur (by omega) hc63 hbuf_bnd hb_lt hrep_eq hlo hhi hstep_b9
        prog_enter; prog_steps_block
        rw [bv64_not_sub_eq_zero_iff]
        by_cases hne1 : (BitVec.ofNat 64 curSet.vec.length != 1#64) = true
        · simp only [hne1, ↓reduceIte]
          have hgt1 : 1 < curSet.vec.length := by
            by_contra hle; have heq1 : curSet.vec.length = 1 := by omega
            rw [heq1] at hne1; exact absurd hne1 (by decide)
          prog_enter; prog_steps_block
          refine Entails.trans (by rw [hlast_pt]; sep_perm :
              _ ⊢ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
                (ptsToU64 (ab 0 + 416#64) .full (BitVec.ofNat 64 cap) ∗
                  ptsToU64 (ab 0 + 424#64) .full bufPtr ∗
                  ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
                  ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full restBs ∗ R))
            (dec_bisect_b21_v5 Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
              bufPtr curSet.vec _ _ _ _ _ _ _ _ _ _ _ hlen65536 (by omega) curSet.vec.length 0 hgt1 (by omega) ?_)
          rw [hlo]
          exact Entails.trans (by unfold DecBufState; sep_perm) hgo22
        · simp only [hne1, Bool.false_eq_true, ↓reduceIte]
          have heq1 : curSet.vec.length = 1 := by
            have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne1))
            rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)] at ht; exact ht
          have hb0 : b = 0 := by dsimp only [b]; rw [heq1]; unfold hwBisectLoop; rfl
          prog_enter; prog_steps_block
          rw [hb0] at hgo22
          exact Entails.trans (by unfold DecBufState; rw [hlast_pt]; sep_perm) hgo22
      · -- pt.x = last.x -> B8 overwrite last pt -> B9!
        have h1t : decide ((curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat) = true :=
          decide_eq_true (by omega)
        have h2t : decide (pt.x.value.toNat ≤ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) = true :=
          decide_eq_true (by omega)
        simp only [h1t, h2t, ↓reduceIte]
        have heq0 : ((0#32 &&& 255#32) == 0#32) = true := by decide
        simp only [heq0, ↓reduceIte]
        have hnext_eq : nextSet = { vec := curSet.vec.set (curSet.vec.length - 1) pt } := by
          dsimp only [nextSet, SortedSetPt.push]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
          have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .eq := by
            dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]; simp [heq_last]
          rw [hcmp]
          have hdrop : curSet.vec.dropLast ++ [pt] = curSet.vec.set (curSet.vec.length - 1) pt := by
            apply List.ext_getElem
            · simp; omega
            · intro k hk1 hk2
              simp only [List.getElem_set]
              by_cases hkl : k < curSet.vec.length - 1
              · have h1 : k < curSet.vec.dropLast.length := by simp; omega
                rw [List.getElem_append_left h1, List.getElem_dropLast]
                simp [show curSet.vec.length - 1 ≠ k by omega]
              · have hke : k = curSet.vec.length - 1 := by simp at hk1; omega
                subst hke
                rw [List.getElem_append_right (by simp)]
                simp
          rw [hdrop]
        have hlast_addr2 : bufPtr + BitVec.ofNat 64 curSet.vec.length <<< 2 + 18446744073709551614#64 =
            bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) + 2#64 := by
          rw [← hlast_addr]; bv_solve
        rw [← hlast_addr2, ← hlast_addr]
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        rw [hlo, hhi, hlast_addr, hlast_addr2]
        have hjoin_w : (ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) + 2#64) .full (leBytes16 (u16FromBeBytes b2 b3))) =
            ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4)) .full
              (leBytes16 (u16FromBeBytes b0 b1) ++ leBytes16 (u16FromBeBytes b2 b3)) :=
          (ptsTo_append (by simp [AtomSep.Pure.leBytes16_length])).symm
        have hb9 := hstep_b9 scratch
        rw [hnext_eq, List.length_set] at hb9
        refine Entails.trans ?_ hb9
        unfold DecBufState; dsimp only
        have hrejoin_set : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4)) .full
              (leBytes16 pt.x.value ++ leBytes16 pt.y.value) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1 + 1) * 4)) .full
              (ptListLeBytes (curSet.vec.drop (curSet.vec.length - 1 + 1)))) =
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.set (curSet.vec.length - 1) pt)) := by
          have hpre : (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))).length = (curSet.vec.length - 1) * 4 := by
            rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hlast_lt)]
          conv_rhs =>
            rw [ptListLeBytes_set curSet.vec (curSet.vec.length - 1) hlast_lt pt, List.append_assoc,
              ptsTo_append (by simp [ptListLeBytes_length]; omega), hpre,
              ptsTo_append (by simp [ptListLeBytes_length]; omega)]
          simp only [List.length_append, AtomSep.Pure.leBytes16_length, bv_add_ofNat_add,
            show (curSet.vec.length - 1) * 4 + 4 = (curSet.vec.length - 1 + 1) * 4 by omega]
        rw [← hrejoin_set]
        simp only [List.length_set]
        dsimp only [pt, GF16.new]
        sep_rw [Entails.of_eq hjoin_w]; sep_perm
      · -- pt.x > last.x -> B12 -> B13 -> B14 (fast append!) -> B9!
        have h1t : decide ((curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat) = true :=
          decide_eq_true (by omega)
        have h2f : decide (pt.x.value.toNat ≤ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) = false :=
          decide_eq_false (by omega)
        simp only [h1t, h2f, ↓reduceIte, Bool.false_eq_true]
        have hne0 : ((1#32 &&& 255#32) == 0#32) = false := by decide
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        rw [bv32_not_sub_eq_zero_iff]
        have hgt_b12 : (1#32 &&& 255#32 != 1#32) = false := by decide
        simp only [hgt_b12, Bool.false_eq_true, ↓reduceIte]
        have hnext_eq : nextSet = { vec := curSet.vec ++ [pt] } := by
          dsimp only [nextSet, SortedSetPt.push]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
          have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .gt := by
            dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]
            simp [show ¬ (pt.x.value.toNat < (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) by omega,
              show pt.x.value.toNat ≠ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat by omega]
          rw [hcmp]
        prog_enter; prog_steps_block
        rw [bv64_sub_eq_zero_iff]
        by_cases hcap_eq : (BitVec.ofNat 64 curSet.vec.length == BitVec.ofNat 64 cap) = true
        · exfalso
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap_eq)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
        · simp only [hcap_eq, Bool.false_eq_true, ↓reduceIte]
          have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
              ((cap - curSet.vec.length) * 4) =
              (ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
                  ((cap - (curSet.vec.length + 1)) * 4)) := by
            have hs : (cap - curSet.vec.length) * 4 = 4 + (cap - (curSet.vec.length + 1)) * 4 := by omega
            rw [hs, ptsToUninit_add (by omega), bv_add_ofNat_add bufPtr (curSet.vec.length * 4) 4,
              show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
          rw [huninit_split, lsl2_eq_mul4 (by omega : curSet.vec.length * 4 < 2 ^ 64)]
          prog_enter; prog_steps_block
          have hovf : ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64
              (BitVec.ofNat 64 curSet.vec.length) 1#64 = false := by
            simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : curSet.vec.length < 2 ^ 64), decide_eq_false_iff_not]
            omega
          simp only [hovf, Bool.not_false, ↓reduceIte]
          dsimp only [Val.encodeLE]
          rw [hlo, hhi,
            show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
              rw [BitVec.ofNat_add]]
          have hjoin_snoc : (ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4) + 2#64) .full (leBytes16 (u16FromBeBytes b2 b3))) =
              ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full
                (leBytes16 (u16FromBeBytes b0 b1) ++ leBytes16 (u16FromBeBytes b2 b3)) :=
            (ptsTo_append (by simp [AtomSep.Pure.leBytes16_length])).symm
          have hb9 := hstep_b9 scratch
          rw [hnext_eq, List.length_append, List.length_singleton] at hb9
          refine Entails.trans ?_ hb9
          unfold DecBufState; dsimp only
          simp only [List.length_append, List.length_singleton]
          conv_rhs =>
            rw [ptListLeBytes_snoc, ptsTo_append (by simp [ptListLeBytes_length]; omega),
              ptListLeBytes_length, hlast_pt]
          sep_rw [Entails.of_eq hjoin_snoc]; sep_perm

/-! ## 6. Outer 16-Bucket Loop (`B1`, `B33`/`B2`, `B3..B7`/`B32`) & Top-Level Entry (`B0`) -/

private theorem ptsTo_pair_u64_to_w128 (a lo hi : BitVec 64) :
    (ptsToU64 a .full lo ∗ ptsToU64 (a + 8#64) .full hi) =
      ptsTo a .full (leBytes128 (hi ++ lo)) := by
  unfold ptsToU64
  rw [show a + 8#64 = a + BitVec.ofNat 64 (leBytes64 lo).length by simp [AtomSep.Pure.leBytes64_length],
    ← ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  congr 1
  simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve,
    by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem ptsTo_encodeLE_w128_eq (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) = ptsTo a .full (leBytes128 v) := rfl

private theorem val_decodeLE_w128_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (leBytes128 v) = .v128 v :=
  ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl

private theorem ptsTo_w128_zero (a : BitVec 64) :
    ptsTo a .full (leBytes128 0#128) = (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 0#64) :=
  (ptsTo_pair_u64_to_w128 a 0#64 0#64).symm

private theorem ptsTo_w128_hi2 (a : BitVec 64) :
    ptsTo a .full (leBytes128 36893488147419103232#128) =
      (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 2#64) :=
  (ptsTo_pair_u64_to_w128 a 0#64 2#64).symm

private theorem ptsTo_w128_lo2 (a : BitVec 64) :
    ptsTo a .full (leBytes128 2#128) = (ptsToU64 a .full 2#64 ∗ ptsToU64 (a + 8#64) .full 0#64) :=
  (ptsTo_pair_u64_to_w128 a 2#64 0#64).symm

private theorem dec_b1_init_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (outPtr pbPtr outerBuf : BitVec 64) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64)
    (hk : (SpillHdrOwn ab outPtr pbPtr outerBuf ∗
        ZeroHdr24SliceOwn (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 32 ∗
        ptsToU64 (pbPtr + 8#64) .full outerBuf ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        3 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 outerBuf, .int .w64 24#64, .int .w64 0#64]) :
    (ptsToUninit (ab 0) 448 ∗ ptsToU64 (pbPtr + 8#64) .full outerBuf ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        1 [.int .w64 outPtr, .int .w64 pbPtr, .int .w64 16#64, .int .w64 (ab 0 + 448#64)] := by
  have hsplit : ptsToUninit (ab 0) 448 = UninitSizes (ab 0)
      [8, 8, 8, 8,
       16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16, 32] :=
    ptsToUninit_split_sizes (ab 0)
      [8, 8, 8, 8,
       16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16, 32] (by decide)
  rw [hsplit]
  dsimp only [UninitSizes]
  simp only [bv_add_ofNat_add, Nat.reduceAdd]
  prog_enter; prog_steps_block
  simp only [ptsTo_encodeLE_w64, bv_add_ofNat_add, Nat.reduceAdd]
  have hab32_bnd : (ab 0 + 32#64).toNat + 384 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 384) (by omega)
  have hstep := fold_zslice16 (ab 0 + 32#64) hab32_bnd
  have hfold_all :
      (ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (ab 0 + 40#64) .full 2#64 ∗ ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 56#64) .full 0#64 ∗ ptsToU64 (ab 0 + 64#64) .full 2#64 ∗ ptsToU64 (ab 0 + 72#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 80#64) .full 0#64 ∗ ptsToU64 (ab 0 + 88#64) .full 2#64 ∗ ptsToU64 (ab 0 + 96#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 104#64) .full 0#64 ∗ ptsToU64 (ab 0 + 112#64) .full 2#64 ∗ ptsToU64 (ab 0 + 120#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 128#64) .full 0#64 ∗ ptsToU64 (ab 0 + 136#64) .full 2#64 ∗ ptsToU64 (ab 0 + 144#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 152#64) .full 0#64 ∗ ptsToU64 (ab 0 + 160#64) .full 2#64 ∗ ptsToU64 (ab 0 + 168#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ ptsToU64 (ab 0 + 184#64) .full 2#64 ∗ ptsToU64 (ab 0 + 192#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 200#64) .full 0#64 ∗ ptsToU64 (ab 0 + 208#64) .full 2#64 ∗ ptsToU64 (ab 0 + 216#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 224#64) .full 0#64 ∗ ptsToU64 (ab 0 + 232#64) .full 2#64 ∗ ptsToU64 (ab 0 + 240#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 248#64) .full 0#64 ∗ ptsToU64 (ab 0 + 256#64) .full 2#64 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 272#64) .full 0#64 ∗ ptsToU64 (ab 0 + 280#64) .full 2#64 ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 296#64) .full 0#64 ∗ ptsToU64 (ab 0 + 304#64) .full 2#64 ∗ ptsToU64 (ab 0 + 312#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 320#64) .full 0#64 ∗ ptsToU64 (ab 0 + 328#64) .full 2#64 ∗ ptsToU64 (ab 0 + 336#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 344#64) .full 0#64 ∗ ptsToU64 (ab 0 + 352#64) .full 2#64 ∗ ptsToU64 (ab 0 + 360#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 368#64) .full 0#64 ∗ ptsToU64 (ab 0 + 376#64) .full 2#64 ∗ ptsToU64 (ab 0 + 384#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 392#64) .full 0#64 ∗ ptsToU64 (ab 0 + 400#64) .full 2#64 ∗ ptsToU64 (ab 0 + 408#64) .full 0#64) ⊢
      ZeroHdr24SliceOwn (ab 0 + 32#64) 16 := by
    have hz0 : emp ⊢ ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 384) 0 := Entails.rfl
    have hadd (k : Nat) : ab 0 + 32#64 + BitVec.ofNat 64 k = ab 0 + BitVec.ofNat 64 (32 + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hstep' (n off : Nat) (h : off + (n + 1) * 24 ≤ 384) :
        (ptsToU64 (ab 0 + BitVec.ofNat 64 (32 + off)) .full 0#64 ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (32 + (off + 8))) .full 2#64 ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (32 + (off + 16))) .full 0#64 ∗
          ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (off + 24)) n) ⊢
        ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 off) (n + 1) := by
      simpa only [hadd] using hstep n off h
    have h0 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hz0))) (hstep' 0 360 (by decide))
    have h1 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h0))) (hstep' 1 336 (by decide))
    have h2 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h1))) (hstep' 2 312 (by decide))
    have h3 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h2))) (hstep' 3 288 (by decide))
    have h4 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h3))) (hstep' 4 264 (by decide))
    have h5 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h4))) (hstep' 5 240 (by decide))
    have h6 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h5))) (hstep' 6 216 (by decide))
    have h7 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h6))) (hstep' 7 192 (by decide))
    have h8 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h7))) (hstep' 8 168 (by decide))
    have h9 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h8))) (hstep' 9 144 (by decide))
    have h10 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h9))) (hstep' 10 120 (by decide))
    have h11 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h10))) (hstep' 11 96 (by decide))
    have h12 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h11))) (hstep' 12 72 (by decide))
    have h13 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h12))) (hstep' 13 48 (by decide))
    have h14 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h13))) (hstep' 14 24 (by decide))
    have h15 := Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h14))) (hstep' 15 0 (by decide))
    rw [show ab 0 + 32#64 + BitVec.ofNat 64 0 = ab 0 + 32#64 by rw [BitVec.add_zero]] at h15
    dsimp only [Nat.reduceAdd] at h15
    exact Entails.trans (by sep_perm) h15
  refine Entails.trans ?_ (Entails.trans
    (sepConj_mono_left (SpillHdrOwn ab outPtr pbPtr outerBuf ∗ ptsToUninit (ab 0 + 416#64) 32 ∗
      ptsToU64 (pbPtr + 8#64) .full outerBuf ∗ R) hfold_all)
    (Entails.trans (by sep_perm) hk))
  unfold SpillHdrOwn; sep_perm

private theorem dec_b33_b2_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (outerBuf : BitVec 64) (i rem : Nat) (newSet : SortedSetPt) (R : SepProp)
    (hslot24 : (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64)
    (hir : i + (rem + 1) = 16)
    (hnext : ∀ (r' : Nat), rem = r' + 1 →
      (ptsToUninit (ab 0 + 416#64) 24 ∗
        ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
        SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          3 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 outerBuf, .int .w64 24#64,
             .int .w64 (BitVec.ofNat 64 (i + 1))])
    (hdone : rem = 0 →
      (ptsToUninit (ab 0 + 416#64) 24 ∗
        ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
        SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
          44 [.int .w64 outerBuf]) :
    (SortedSetPtOwn Block (ab 0 + 416#64) .full newSet ∗
      ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
      ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
      ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
      ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗ R) ⊢
      DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab post tailPost
        33 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 i)] := by
  unfold SortedSetPtOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sCap => ?_
  rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sBuf => ?_
  dsimp only; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hs_mod4, hs_le, hs_cap63, hs_req63, hs_ne, hs_al, hs_bnd⟩ => ?_
  simp only [↓reduceIte]
  have hmadd : ab 0 + 32#64 + BitVec.ofNat 64 i * 24#64 = ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) := by
    congr 1; simp [BitVec.ofNat_mul]
  prog_enter
  prog_steps_block
  rw [hmadd]
  prog_steps_block
  have hpair_src := ptsTo_pair_u64_to_w128 (ab 0 + 416#64) (BitVec.ofNat 64 sCap) sBuf
  have hpair_dst := ptsTo_pair_u64_to_w128 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) 0#64 2#64
  rw [show ab 0 + 416#64 + 8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl] at hpair_src
  rw [show ab 0 + 416#64 + 16#64 = ab 0 + 432#64 by rw [BitVec.add_assoc]; rfl,
    ptListLeBytes_length, Nat.mul_div_cancel _ (by decide : 0 < 4), Nat.sub_mul]
  refine Entails.trans (by sep_rw [Entails.of_eq hpair_src, Entails.of_eq hpair_dst]; sep_perm :
      _ ⊢ ptsTo (ab 0 + 416#64) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ∗
        (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes128 (2#64 ++ 0#64)) ∗
        ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 newSet.vec.length) ∗
        ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
        ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
        (if sCap = 0 then emp
         else ptsTo sBuf .full (ptListLeBytes newSet.vec) ∗
           ptsToUninit (sBuf + BitVec.ofNat 64 (newSet.vec.length * 4))
             (sCap * 4 - newSet.vec.length * 4) ∗ Block sBuf (sCap * 4)) ∗ R)) ?_
  refine ProofLib.Arm64.V4.wpOps_cons_load_full_erased rfl (by simp [leBytes128]) ?_
  rw [val_decodeLE_w128_leBytes128]
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq, ptsTo_encodeLE_w64]
  have hfold_dst : (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ∗
      ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 newSet.vec.length) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full (ptListLeBytes newSet.vec) ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 (newSet.vec.length * 4))
           (sCap * 4 - newSet.vec.length * 4) ∗ Block sBuf (sCap * 4))) ⊢
      SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet := by
    unfold SortedSetPtOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ sCap)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ sBuf)
    dsimp only
    refine pure_sepConj_intro_left ⟨hslot24, hs_mod4, hs_le, hs_cap63, hs_req63, hs_ne, hs_al, hs_bnd⟩ ?_
    simp only [↓reduceIte, ptListLeBytes_length, Nat.mul_div_cancel _ (by decide : 0 < 4), Nat.sub_mul]
    rw [← ptsTo_pair_u64_to_w128]; sep_perm
  have hrecl24 : (ptsTo (ab 0 + 416#64) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ∗
      ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 newSet.vec.length)) ⊢
      |==> ptsToUninit (ab 0 + 416#64) 24 := by
    have h16 : ptsTo (ab 0 + 416#64) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ⊢
        |==> ptsToUninit (ab 0 + 416#64) 16 := by
      have h := ptsTo_uninit_of_full (ab 0 + 416#64) (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap))
      simpa [leBytes128] using h
    refine Entails.trans (sepConj_mono h16 (bupd_u64_to_uninit _ _))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    rw [show ab 0 + 432#64 = ab 0 + 416#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
    exact Entails.rfl
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add],
    bv64_sub_eq_zero_iff]
  by_cases hdone_cmp : (BitVec.ofNat 64 (i + 1) == 16#64) = true
  · simp only [hdone_cmp, ↓reduceIte]
    have hr0 : rem = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdone_cmp)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (16#64 : BitVec 64).toNat = 16 from rfl] at ht; omega
    refine Entails.trans (by sep_rw [hfold_dst]; sep_perm :
        _ ⊢ (ptsTo (ab 0 + 416#64) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ∗
              ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 newSet.vec.length)) ∗
            (ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
              SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R)) ?_
    v5_blk_bupd hrecl24, (Entails.trans (by sep_perm) (hdone hr0))
  · simp only [hdone_cmp, Bool.false_eq_true, ↓reduceIte]
    cases rem with
    | zero =>
      exfalso; have hi16 : i + 1 = 16 := by omega
      rw [hi16] at hdone_cmp; exact hdone_cmp (by decide)
    | succ r' =>
      refine Entails.trans (by sep_rw [hfold_dst]; sep_perm :
          _ ⊢ (ptsTo (ab 0 + 416#64) .full (leBytes128 (sBuf ++ BitVec.ofNat 64 sCap)) ∗
                ptsToU64 (ab 0 + 432#64) .full (BitVec.ofNat 64 newSet.vec.length)) ∗
              (ptsToU64 (ab 0 + 24#64) .full outerBuf ∗
                SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R)) ?_
      v5_blk_bupd hrecl24, (Entails.trans (by sep_perm) (hnext r' rfl))

set_option maxHeartbeats 800000 in
private theorem dec_outer_loop_b3_v5
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 448 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hall_max : ∀ bs ∈ pb.pts, bs.length ≤ maxReq)
    (hmax_le : maxReq < 2 ^ 63)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    ∀ (rem i : Nat) (accSets : List SortedSetPt) (restPts : List (List (BitVec 8)))
      (remP remS : Nat),
      i + (rem + 1) = 16 →
      accSets.length = i →
      (∀ s ∈ accSets, SortedSetPtWf s) →
      pb.pts = pb.pts.take i ++ restPts →
      (decodeDecoderPbPtsVal restPts).map (fun tl =>
        ({ pts := accSets ++ tl, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete } : PolyDecoder)) =
        polyDecoderFromPbVal pb →
      (restPts.map fun bs => optAllocCost allocPhys bs.length).sum ≤ remP →
      (restPts.map fun bs => optAllocCost allocSlots bs.length).sum ≤ remS →
      physAvail - decFromPbExactCost allocPhys pb ≤
        remP - (restPts.map fun bs => optAllocCost allocPhys bs.length).sum →
      slotsAvail - decFromPbExactCost allocSlots pb ≤
        remS - (restPts.map fun bs => optAllocCost allocSlots bs.length).sum →
      (SpillHdrOwn ab outPtr pbPtr outerBuf ∗
        SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
        ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) (rem + 1) ∗
        ptsToUninit (ab 0 + 416#64) 32 ∗
        ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full restPts ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        Block outerBuf (outerCap * 24) ∗ Heap remP remS) ⊢
        DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
          (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
            | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
                ptsToUninit pbPtr 0x28 ∗
                Heap (physAvail - decFromPbExactCost allocPhys pb)
                  (slotsAvail - decFromPbExactCost allocSlots pb)
            | _ => ⌜False⌝))
          (fun rv => |==> match rv with
            | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
                ptsToUninit pbPtr 0x28 ∗
                Heap (physAvail - decFromPbExactCost allocPhys pb)
                  (slotsAvail - decFromPbExactCost allocSlots pb)
            | _ => ⌜False⌝)
          3 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 outerBuf, .int .w64 24#64,
             .int .w64 (BitVec.ofNat 64 i)]
  | rem, i, accSets, restPts, remP, remS, hir, hacc_len, hwf_acc, hpb_split, hres_inv,
    hp_le, hs_le, hp_ge, hs_ge => by
    have hrest_len : restPts.length = rem + 1 := by
      have h := congrArg List.length hpb_split
      rw [hpb16, List.length_append, List.length_take_of_le (by omega)] at h; omega
    obtain ⟨pts_i, tailPts, rfl⟩ : ∃ x tl, restPts = x :: tl := by
      cases restPts with | nil => simp at hrest_len | cons x tl => exact ⟨x, tl, rfl⟩
    have hpts_i_mem : pts_i ∈ pb.pts := by rw [hpb_split]; simp
    have hpts_i_max : pts_i.length ≤ maxReq := hall_max pts_i hpts_i_mem
    have hslot24 : (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64 := by
      rw [bv_add_ofNat_add (ab 0) 32 (i * 24)]
      exact add_ofNat_bound (ptr := ab 0) (n1 := 32 + i * 24) (n2 := 24) (by omega)
    dsimp only [ZeroHdr24SliceOwn]
    rw [spqrByteVecSliceOwn_cons]
    refine Entails.trans (by sep_perm :
        _ ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun c_i => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun p_i => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hs_bnd_i, hle_ci, hc_i63, hp_i_ne, hp_i_bnd⟩ => ?_
    simp only [↓reduceIte]
    have hrepack_in : (ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c_i) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p_i ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
        (if c_i = 0 then emp
         else ptsTo p_i .full pts_i ∗ ptsToUninit (p_i + BitVec.ofNat 64 pts_i.length) (c_i - pts_i.length) ∗ Block p_i c_i)) ⊢
        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ c_i)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ p_i)
      refine pure_sepConj_intro_left ⟨hs_bnd_i, hle_ci, hc_i63, hp_i_ne, hp_i_bnd⟩ ?_
      simp only [↓reduceIte]; exact Entails.rfl
    have hjoin_pb : (SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts) =
        SpqrByteVecSliceOwn Block outerBuf .full pb.pts := by
      conv_rhs => rw [hpb_split]
      rw [byteVecSliceOwn_append, List.length_take_of_le (by omega), spqrByteVecSliceOwn_cons]
    prog_enter; prog_steps_block
    rw [and3_eq_mod4 (by omega : pts_i.length < 2 ^ 64), bv64_not_beq_eq_bne]
    by_cases hmod4_ne : (BitVec.ofNat 64 (pts_i.length % 4) != 0#64) = true
    · -- pts_i.length % 4 ≠ 0 -> B37 error!
      simp only [hmod4_ne, ↓reduceIte]
      have hmod4 : pts_i.length % 4 ≠ 0 := fun h0 => by rw [h0] at hmod4_ne; exact absurd hmod4_ne (by decide)
      have herr_val : polyDecoderFromPbVal pb = .error .serializationInvalid := by
        rw [← hres_inv]; unfold decodeDecoderPbPtsVal
        simp [hmod4, Except.map]
      rw [herr_val]
      have hslice16 : (SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
          ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
          ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem) ⊢
          SortedSetSliceOwn Block (ab 0 + 32#64) .full (accSets ++ List.replicate (rem + 1) SortedSetPt.new) := by
        rw [sortedSetSliceOwn_append, hacc_len]
        have hz : (ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem) ⊢
            SortedSetSliceOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full
              (List.replicate (rem + 1) SortedSetPt.new) := by
          refine Entails.trans ?_ (zeroHdr24SliceOwn_to_sortedSetSliceOwn Block
            (rem + 1) (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)))
          dsimp only [ZeroHdr24SliceOwn]
          exact pure_sepConj_intro_left hslot24 (by sep_cancel)
        sep_rw [hz]; sep_perm
      refine Entails.trans ?_
        (dec_b37_err_v5 Heap Block maxReq allocPhys allocSlots onExit ab
          outPtr pbPtr outerBuf outerCap pb pad7 (accSets ++ List.replicate (rem + 1) SortedSetPt.new)
          physAvail slotsAvail remP remS hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd
          (by simp [hacc_len]; omega) hHeapMono
          (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)))
      sep_rw [hslice16, hrepack_in, Entails.of_eq hjoin_pb]; sep_perm
    · -- pts_i.length % 4 = 0 -> B4 -> (B32 if 0, else B5 -> B6 -> B7 -> inner -> B33) -> B2
      simp only [hmod4_ne, Bool.false_eq_true, ↓reduceIte]
      have hmod4 : pts_i.length % 4 = 0 := by
        have h := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hmod4_ne)
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts_i.length % 4 < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact ht
      set newSet := pushChunksExact4Val pts_i SortedSetPt.new
      have hwf_new : SortedSetPtWf newSet :=
        pushChunksExact4Val_wf pts_i SortedSetPt.new List.Pairwise.nil
      have hres_next : (decodeDecoderPbPtsVal tailPts).map (fun tl =>
          ({ pts := (accSets ++ [newSet]) ++ tl,
             ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete } : PolyDecoder)) =
          polyDecoderFromPbVal pb := by
        rw [← hres_inv]
        conv_rhs => unfold decodeDecoderPbPtsVal
        simp only [hmod4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases decodeDecoderPbPtsVal tailPts <;> simp [Except.map, List.append_assoc, newSet]
      have hsplit32 : ptsToUninit (ab 0 + 416#64) 32 =
          (ptsToUninit (ab 0 + 416#64) 24 ∗ ptsToUninit (ab 0 + 440#64) 8) := by
        rw [show ab 0 + 440#64 = ab 0 + 416#64 + 24#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64)]
      have hrejoin32 : (ptsToUninit (ab 0 + 416#64) 24 ∗ ptsToUninit (ab 0 + 440#64) 8) =
          ptsToUninit (ab 0 + 416#64) 32 := hsplit32.symm
      -- Continuation from B33!
      have hstep_b33 : ∀ (remP' remS' : Nat),
          (tailPts.map fun bs => optAllocCost allocPhys bs.length).sum ≤ remP' →
          (tailPts.map fun bs => optAllocCost allocSlots bs.length).sum ≤ remS' →
          physAvail - decFromPbExactCost allocPhys pb ≤
            remP' - (tailPts.map fun bs => optAllocCost allocPhys bs.length).sum →
          slotsAvail - decFromPbExactCost allocSlots pb ≤
            remS' - (tailPts.map fun bs => optAllocCost allocSlots bs.length).sum →
          (SpillHdrOwn ab outPtr pbPtr outerBuf ∗
            SortedSetPtOwn Block (ab 0 + 416#64) .full newSet ∗
            ptsToUninit (ab 0 + 440#64) 8 ∗
            SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem ∗
            ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            Block outerBuf (outerCap * 24) ∗ Heap remP' remS') ⊢
            DecWpBlk Heap Block maxReq allocPhys allocSlots onExit ab
              (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
                | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
                    ptsToUninit pbPtr 0x28 ∗
                    Heap (physAvail - decFromPbExactCost allocPhys pb)
                      (slotsAvail - decFromPbExactCost allocSlots pb)
                | _ => ⌜False⌝))
              (fun rv => |==> match rv with
                | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
                    ptsToUninit pbPtr 0x28 ∗
                    Heap (physAvail - decFromPbExactCost allocPhys pb)
                      (slotsAvail - decFromPbExactCost allocSlots pb)
                | _ => ⌜False⌝)
              33 [.int .w64 16#64, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 i)] := by
        intro remP' remS' hp_le' hs_le' hp_ge' hs_ge'
        unfold SpillHdrOwn
        refine Entails.trans (by sep_perm)
          (dec_b33_b2_v5 Heap Block maxReq allocPhys allocSlots onExit ab _ _ outerBuf i rem newSet _
            hslot24 hir ?_ ?_)
        · intro r' hr'; subst hr'
          have htake1 : pb.pts = pb.pts.take (i + 1) ++ tailPts := take_succ_split (by omega) hpb_split
          have hacc_append : (SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
              SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet) ⊢
              SortedSetSliceOwn Block (ab 0 + 32#64) .full (accSets ++ [newSet]) := by
            rw [sortedSetSliceOwn_append, hacc_len]; dsimp only [SortedSetSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_in : (SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take (i + 1)) := by
            have htk : pb.pts.take (i + 1) = pb.pts.take i ++ [pts_i] := by
              have hlen_t := List.length_take_of_le (l := pb.pts) (by omega : i ≤ pb.pts.length)
              conv_lhs => rw [hpb_split]
              rw [show i + 1 = (pb.pts.take i).length + 1 by omega, List.take_append,
                List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
            rw [htk, byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          have hshift_ab : ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64 =
              ab 0 + 32#64 + BitVec.ofNat 64 ((i + 1) * 24) := by
            rw [bv_add_ofNat_add (ab 0 + 32#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          have hshift_ob : outerBuf + BitVec.ofNat 64 (i * 24) + 24#64 =
              outerBuf + BitVec.ofNat 64 ((i + 1) * 24) := by
            rw [bv_add_ofNat_add outerBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          refine Entails.trans (by
            unfold SpillHdrOwn
            rw [hshift_ab, hshift_ob]
            sep_rw [hacc_append, Entails.of_eq hjoin_in]
            rw [← hrejoin32]; sep_perm)
            (dec_outer_loop_b3_v5 Heap Block maxReq allocPhys allocSlots onExit ab
              outPtr pbPtr outerBuf outerCap pb pad7 physAvail slotsAvail
              hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd hall_max hmax_le hHeapMono
              r' (i + 1) (accSets ++ [newSet]) tailPts remP' remS' (by omega) (by simp [hacc_len])
              (fun s hs => by simp at hs; rcases hs with h1 | rfl; exact hwf_acc s h1; exact hwf_new)
              htake1 hres_next hp_le' hs_le' hp_ge' hs_ge')
        · intro hr0; subst hr0
          have htail_nil : tailPts = [] := by simp at hrest_len; exact hrest_len
          subst htail_nil
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hp_ge' hs_ge'
          simp only [decodeDecoderPbPtsVal, Except.map, List.append_nil] at hres_next
          rw [← hres_next]
          dsimp only [ZeroHdr24SliceOwn]
          have hacc_append : (SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
              SortedSetPtOwn Block (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full newSet) ⊢
              SortedSetSliceOwn Block (ab 0 + 32#64) .full (accSets ++ [newSet]) := by
            rw [sortedSetSliceOwn_append, hacc_len]; dsimp only [SortedSetSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_all : (SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block outerBuf .full pb.pts := by
            conv_rhs => rw [hpb_split]
            rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          refine Entails.trans (by
            unfold SpillHdrOwn
            sep_rw [hacc_append, Entails.of_eq hjoin_all]
            rw [← hrejoin32]; sep_perm)
            (dec_b44_ok_v5 Heap Block maxReq allocPhys allocSlots onExit ab
              outPtr pbPtr outerBuf outerCap pb pad7 (accSets ++ [newSet])
              physAvail slotsAvail remP' remS' hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd
              (by simp [hacc_len]; omega)
              (fun s hs => by simp at hs; rcases hs with h1 | rfl; exact hwf_acc s h1; exact hwf_new)
              hHeapMono hp_ge' hs_ge')
      -- Now step B4!
      have hsplit32' : ptsToUninit (ab 0 + 416#64) 32 =
          (ptsToUninit (ab 0 + 416#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
            ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 440#64) 8) := by
        change ptsToUninit (ab 0 + 416#64) (8 + (8 + (8 + 8))) = _
        rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          show ab 0 + 416#64 + 8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl,
          show ab 0 + 424#64 + 8#64 = ab 0 + 432#64 by rw [BitVec.add_assoc]; rfl,
          show ab 0 + 432#64 + 8#64 = ab 0 + 440#64 by rw [BitVec.add_assoc]; rfl]
      prog_enter; prog_steps_block
      by_cases hlen0 : (BitVec.ofNat 64 pts_i.length == 0#64) = true
      · -- pts_i = [] -> B32 -> B33
        simp only [hlen0, ↓reduceIte]
        have hlenz : pts_i.length = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
        have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hlenz
        have hopt0 : optAllocCost allocPhys pts_i.length = 0 ∧ optAllocCost allocSlots pts_i.length = 0 := by
          simp [optAllocCost, hlenz]
        have hsplit32_b32 : ptsToUninit (ab 0 + 416#64) 32 =
            (ptsToUninit (ab 0 + 416#64) 16 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
              ptsToUninit (ab 0 + 440#64) 8) := by
          change ptsToUninit (ab 0 + 416#64) (16 + (8 + 8)) = _
          rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            show ab 0 + 416#64 + 16#64 = ab 0 + 432#64 by rw [BitVec.add_assoc]; rfl,
            show ab 0 + 432#64 + 8#64 = ab 0 + 440#64 by rw [BitVec.add_assoc]; rfl]
        rw [hsplit32_b32]
        prog_enter; prog_steps_block
        rw [show ab 0 + 416#64 + 8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl]
        have hss0 : (ptsToU64 (ab 0 + 416#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 424#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 432#64) .full 0#64) ⊢
            SortedSetPtOwn Block (ab 0 + 416#64) .full newSet := by
          dsimp only [newSet]; rw [hpts_nil]; dsimp only [pushChunksExact4Val, SortedSetPt.new]
          unfold SortedSetPtOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ 2#64)
          refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 416) (n2 := 24) (by omega),
            by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
          simp only [↓reduceIte, List.length_nil, ptListLeBytes_nil, sepConj_emp]
          rw [show ab 0 + 416#64 + 8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl,
            show ab 0 + 416#64 + 16#64 = ab 0 + 432#64 by rw [BitVec.add_assoc]; rfl]
          sep_perm
        refine Entails.trans (by sep_rw [hss0, hrepack_in]; sep_perm)
          (hstep_b33 remP remS (by simp [hopt0.1] at hp_le; exact hp_le)
            (by simp [hopt0.2] at hs_le; exact hs_le)
            (by simp [hopt0.1] at hp_ge; omega)
            (by simp [hopt0.2] at hs_ge; omega))
      · -- pts_i.length > 0 -> B5 (shim + alloc) -> B6 -> B7 -> dec_inner_loop_v5 -> B33!
        simp only [hlen0, Bool.false_eq_true, ↓reduceIte]
        have hlen_pos : 0 < pts_i.length := by
          by_contra h0; have hz : pts_i.length = 0 := by omega
          rw [hz] at hlen0; exact hlen0 (by decide)
        have hc_ne0 : c_i ≠ 0 := by omega
        simp only [hc_ne0, ↓reduceIte]
        have hopt_p : optAllocCost allocPhys pts_i.length = allocPhys pts_i.length := by
          simp [optAllocCost, show pts_i.length ≠ 0 by omega]
        have hopt_s : optAllocCost allocSlots pts_i.length = allocSlots pts_i.length := by
          simp [optAllocCost, show pts_i.length ≠ 0 by omega]
        have hp_fit : allocPhys pts_i.length ≤ remP := by
          simp only [List.map_cons, List.sum_cons, hopt_p] at hp_le; omega
        have hs_fit : allocSlots pts_i.length ≤ remS := by
          simp only [List.map_cons, List.sum_cons, hopt_s] at hs_le; omega
        prog_enter
        refine wpOps_call_gpr0 (decEnv_shim Heap Block maxReq allocPhys allocSlots ab) (fun _ => rfl)
          (F := ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c_i) ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p_i ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
            ptsTo p_i .full pts_i ∗ ptsToUninit (p_i + BitVec.ofNat 64 pts_i.length) (c_i - pts_i.length) ∗
            Block p_i c_i ∗ SpillHdrOwn ab outPtr pbPtr outerBuf ∗
            SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem ∗
            ptsToUninit (ab 0 + 416#64) 32 ∗
            ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            Block outerBuf (outerCap * 24) ∗ Heap remP remS)
          (by rw [emp_sepConj]; sep_perm) ?_
        rw [emp_sepConj]
        prog_steps_block
        refine wpOps_call_gpr1 (decEnv_alloc Heap Block maxReq allocPhys allocSlots ab remP remS) (fun _ => rfl)
          (F := ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c_i) ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p_i ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
            ptsTo p_i .full pts_i ∗ ptsToUninit (p_i + BitVec.ofNat 64 pts_i.length) (c_i - pts_i.length) ∗
            Block p_i c_i ∗ SpillHdrOwn ab outPtr pbPtr outerBuf ∗
            SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem ∗
            ptsToUninit (ab 0 + 416#64) 32 ∗
            ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            Block outerBuf (outerCap * 24))
          (by
            dsimp only
            refine Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl))
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts_i.length < 2 ^ 64)]
            exact ⟨by omega, hpts_i_max, by decide, by show 2 ≤ pts_i.length; omega, hp_fit, hs_fit⟩)
          fun bufPtr => ?_
        dsimp only
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts_i.length < 2 ^ 64), sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hbuf_ne', hbuf_al2, _, hbuf_bnd'⟩ => ?_
        prog_steps_block
        have hbuf_eq0_f : (bufPtr == 0#64) = false := beq_false_of_ne hbuf_ne'
        simp only [hbuf_eq0_f, Bool.false_eq_true, ↓reduceIte]
        set nChunks := pts_i.length / 4
        have hnchunks_pos : 1 ≤ nChunks := by omega
        have hnchunks4 : nChunks * 4 = pts_i.length := by omega
        have hrem_eq : nChunks = (nChunks - 1) + 1 := by omega
        rw [hsplit32']
        prog_enter; prog_steps_block
        simp only [ptsTo_encodeLE_w64]
        have hlsr2 : BitVec.ofNat 64 pts_i.length >>> 2 = BitVec.ofNat 64 nChunks := by
          rw [← hnchunks4]; exact lsr2_of_mul4 (by omega)
        have hand4 : BitVec.ofNat 64 pts_i.length &&& 18446744073709551612#64 = BitVec.ofNat 64 pts_i.length := by
          rw [← hnchunks4]; exact and_neg4_of_mul4 (by omega)
        rw [hlsr2, hand4]
        have hlen_ne0_f : (BitVec.ofNat 64 pts_i.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
        simp only [hlen_ne0_f, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        have hcap_le : newSet.vec.length ≤ nChunks := by
          have h := pushChunksExact4Val_len_le pts_i SortedSetPt.new
          simp only [SortedSetPt.new, List.length_nil, Nat.zero_add] at h; exact h
        have hfold_new : (DecBufState ab bufPtr nChunks newSet ∗ Block bufPtr pts_i.length) ⊢
            SortedSetPtOwn Block (ab 0 + 416#64) .full newSet := by
          unfold DecBufState SortedSetPtOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ nChunks)
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ bufPtr)
          refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 416) (n2 := 24) (by omega),
            by rw [ptListLeBytes_length]; omega,
            by rw [ptListLeBytes_length]; omega,
            by omega, by omega, hbuf_ne', by omega, by omega⟩ ?_
          have hcn0 : nChunks ≠ 0 := by omega
          simp only [hcn0, ↓reduceIte, ptListLeBytes_length, hnchunks4, Nat.mul_div_cancel _ (by decide : 0 < 4)]
          rw [show ab 0 + 416#64 + 8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl,
            show ab 0 + 416#64 + 16#64 = ab 0 + 432#64 by rw [BitVec.add_assoc]; rfl]
          sep_perm
        have hinner := dec_inner_loop_v5 Heap Block maxReq allocPhys allocSlots onExit ab _ _
          bufPtr nChunks i
          (Block bufPtr pts_i.length ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c_i) ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p_i ∗
            ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
            ptsToUninit (p_i + BitVec.ofNat 64 pts_i.length) (c_i - pts_i.length) ∗ Block p_i c_i ∗
            SpillHdrOwn ab outPtr pbPtr outerBuf ∗
            ptsToUninit (ab 0 + 440#64) 8 ∗
            SortedSetSliceOwn Block (ab 0 + 32#64) .full accSets ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 32#64 + BitVec.ofNat 64 (i * 24) + 24#64) rem ∗
            ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            Block outerBuf (outerCap * 24) ∗
            Heap (remP - allocPhys pts_i.length) (remS - allocSlots pts_i.length))
          (by omega) (by omega)
          (nChunks - 1) p_i pts_i SortedSetPt.new (.int .w64 (BitVec.ofNat 64 pts_i.length))
          (by omega) List.Pairwise.nil (by simp [SortedSetPt.new]; omega) (by omega)
          (Entails.trans (by
            have hrepack' : (ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c_i) ∗
                ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p_i ∗
                ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
                ptsTo p_i .full pts_i ∗ ptsToUninit (p_i + BitVec.ofNat 64 pts_i.length) (c_i - pts_i.length) ∗
                Block p_i c_i) ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i := by
              simpa [hc_ne0] using hrepack_in
            sep_rw [hfold_new, hrepack']; sep_perm)
            (hstep_b33 (remP - allocPhys pts_i.length) (remS - allocSlots pts_i.length)
              (by simp only [List.map_cons, List.sum_cons, hopt_p] at hp_le; omega)
              (by simp only [List.map_cons, List.sum_cons, hopt_s] at hs_le; omega)
              (by simp only [List.map_cons, List.sum_cons, hopt_p] at hp_ge; omega)
              (by simp only [List.map_cons, List.sum_cons, hopt_s] at hs_ge; omega)))
        rw [show (nChunks - 1 + 1) * 4 = pts_i.length by omega] at hinner
        refine Entails.trans ?_ hinner
        unfold DecBufState; dsimp only [SortedSetPt.new]
        simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero,
          ptListLeBytes_nil, AtomSep.ptsTo_nil, emp_sepConj, hnchunks4]
        sep_perm

public section

/-- Allocator-parametric atom-level `AbiCallOk` contract for `PolyDecoder::from_pb`
(`polyDecoderFromPbAtom`). -/
theorem poly_decoder_from_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed) := by
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun xs => match xs with
        | [r0, r1] =>
          ⌜r0 = outPtr ∧ r1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
            outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
            PolyDecFromPbExactMaxOk D.A.maxReq pb ∧
            decFromPbExactCost D.A.allocPhys pb ≤ physAvail ∧
            decFromPbExactCost D.A.allocSlots pb ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn D.A.Block pbPtr .full pb ∗
          D.A.Heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun _ _ =>
        PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
        D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - decFromPbExactCost D.A.allocSlots pb))
  have hraw := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca (spec := v4Spec)
    (decFromPb_lowerSound D hpl hctx) ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderFromPbUnifiedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec,
        mkV4GprSpec, spqrPolyDecFromPb_cc, ProofLib.Arm64.V4.readCallConvArgs,
        ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl
    · dsimp only [polyDecoderFromPbUnifiedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec,
        mkV4GprSpec, spqrPolyDecFromPb_cc, ProofLib.Arm64.V4.readCallConvArgs,
        ProofLib.Arm64.V4.readCallConvRets, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl
  · intro args ab _
    dsimp only [v4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨_ | _ | _ | _, _⟩ | _ | _ <;>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList] <;> exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w0 r0 =>
        cases w0 with
        | w64 =>
          cases v1 with
          | int w1 r1 =>
            cases w1 with
            | w64 =>
              dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
              have har : allocaRes decFromPbL1.allocas ab =
                  (⌜(ab 0).toNat + 448 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 448 ∗ emp) := rfl
              conv_lhs => rw [har, sepConj_emp]
              refine Entails.trans (by sep_perm :
                  _ ⊢ ⌜r0 = outPtr ∧ r1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
                        outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
                        PolyDecFromPbExactMaxOk D.A.maxReq pb ∧
                        decFromPbExactCost D.A.allocPhys pb ≤ physAvail ∧
                        decFromPbExactCost D.A.allocSlots pb ≤ slotsAvail⌝ ∗
                      (⌜(ab 0).toNat + 448 ≤ 2 ^ 64⌝ ∗
                        ptsToUninit (ab 0) 448 ∗ ptsToUninit outPtr 0x190 ∗
                        ProtoPolyDecoderOwn D.A.Block pbPtr .full pb ∗ D.A.Heap physAvail slotsAvail)) ?_
              refine pure_sepConj_elim_left fun ⟨hr0, hr1, hfrom, hout_bnd, hpb_bnd, hmax_ok, hp_av, hs_av⟩ => ?_
              subst r0; subst r1
              refine pure_sepConj_elim_left fun hab_bnd => ?_
              have hres_eq : res = polyDecoderFromPbVal pb := by
                rw [polyDecoder_fromPb_eq_ok] at hfrom
                exact Except.ok.inj hfrom.symm
              subst hres_eq
              refine Entails.trans (by sep_perm :
                  _ ⊢ ProtoPolyDecoderOwn D.A.Block pbPtr .full pb ∗
                    (ptsToUninit (ab 0) 448 ∗ ptsToUninit outPtr 0x190 ∗ D.A.Heap physAvail slotsAvail)) ?_
              unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
              rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad7 => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
              rw [sepConj_assoc, sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun outerCap => ?_
              rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun outerBuf => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle_outer, hcap24, hbuf_ne, _, hbuf_bnd⟩ => ?_
              simp only [↓reduceIte]
              have hlen_lt24 : pb.pts.length < 2 ^ 63 := by omega
              dsimp only [ProofLib.V4.wpFnTerm]
              have hmg0 (P : SepProp) (rets : List Val) :
                  ProofLib.Arm64.V4.Bridges.matchGprList 0 rets (fun _ => P) =
                    match rets with | [] => P | _ => ⌜False⌝ := by
                cases rets <;> rfl
              simp only [hmg0, show decFromPbL1.entry = 0 from rfl]
              change _ ⊢ DecWpBlk D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots onExit ab
                (fun rv => |==> (allocaRes decFromPbL1.allocas ab ∗ match rv with
                  | [] => PolyDecoderResOwn D.A.Block outPtr (polyDecoderFromPbVal pb) ∗
                      ptsToUninit pbPtr 0x28 ∗
                      D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
                        (slotsAvail - decFromPbExactCost D.A.allocSlots pb)
                  | _ => ⌜False⌝))
                (fun rv => |==> match rv with
                  | [] => PolyDecoderResOwn D.A.Block outPtr (polyDecoderFromPbVal pb) ∗
                      ptsToUninit pbPtr 0x28 ∗
                      D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
                        (slotsAvail - decFromPbExactCost D.A.allocSlots pb)
                  | _ => ⌜False⌝)
                0 [.int .w64 outPtr, .int .w64 pbPtr]
              prog_enter; prog_steps_block
              rw [bv64_not_sub_eq_zero_iff]
              by_cases hne16 : (BitVec.ofNat 64 pb.pts.length != 16#64) = true
              · -- pb.pts.length ≠ 16 -> B35 -> (B36 -> B42 | B38 -> B40 -> B42)!
                simp only [hne16, ↓reduceIte]
                have hlen_ne16 : pb.pts.length ≠ 16 := fun h16 => by rw [h16] at hne16; exact absurd hne16 (by decide)
                have herr_val : polyDecoderFromPbVal pb = .error .serializationInvalid := by
                  unfold polyDecoderFromPbVal; simp [hlen_ne16]
                have hcost0 : decFromPbExactCost D.A.allocPhys pb = 0 ∧ decFromPbExactCost D.A.allocSlots pb = 0 := by
                  simp [decFromPbExactCost, hlen_ne16]
                rw [herr_val]
                have hout_split : ptsToUninit outPtr 0x190 =
                    (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
                  change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
                  rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                    show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
                rw [hout_split]
                prog_enter; prog_steps_block
                rw [ptsTo_encodeLE_w64, ptsTo_encodeLE_w8]
                by_cases hne0 : (BitVec.ofNat 64 pb.pts.length != 0#64) = true
                · -- pb.pts.length > 0 -> B38 -> B40 loop -> B42
                  simp only [hne0, ↓reduceIte]
                  have hlen_pos : 0 < pb.pts.length := by
                    by_contra h0; have hz : pb.pts.length = 0 := by omega
                    rw [hz] at hne0; exact absurd hne0 (by decide)
                  have hc_ne0 : outerCap ≠ 0 := by omega
                  simp only [hc_ne0, ↓reduceIte]
                  have hmerge_out : (ptsToUninit outerBuf (pb.pts.length * 24) ∗
                      ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((outerCap - pb.pts.length) * 24)) =
                      ptsToUninit outerBuf (outerCap * 24) := by
                    have hsum : pb.pts.length * 24 + (outerCap - pb.pts.length) * 24 = outerCap * 24 := by
                      rw [← Nat.add_mul, Nat.add_sub_of_le hle_outer]
                    rw [← ptsToUninit_add (by omega : pb.pts.length * 24 + (outerCap - pb.pts.length) * 24 ≤ 2 ^ 64), hsum]
                  prog_enter; prog_steps_block
                  have hloop := dec_free_pb_pts_loop_v5 D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
                    onExit ab _ _ pbPtr outerBuf pb.pts.length
                    (ptsToUninit (ab 0) 448 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                      ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((outerCap - pb.pts.length) * 24) ∗
                      D.A.Block outerBuf (outerCap * 24) ∗
                      PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid))
                    physAvail slotsAvail (by omega) (by omega)
                    (Entails.trans (by simp only [hc_ne0, ↓reduceIte, ← hmerge_out]; sep_perm)
                      (dec_b42_v5 D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots onExit ab
                        pbPtr outerBuf outerCap pb pad7
                        (PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid))
                        physAvail slotsAvail physAvail slotsAvail hab_bnd hpad7 hcap24 hbuf_ne
                        (fun hp hs => D.A.Heap_mono hp hs) (by omega) (by omega)))
                    (pb.pts.length - 1) 0 pb.pts (by omega) (by omega)
                  rw [show pb.pts.length - 1 + 1 = pb.pts.length by omega] at hloop
                  simp only [Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj] at hloop
                  refine Entails.trans ?_ hloop
                  unfold ProtoDecFieldsOwn
                  sep_rw [fold_dec_err_own D.A.Block outPtr hout_bnd]; sep_perm
                · -- pb.pts.length = 0 -> B36 -> B42
                  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                  have hlenz : pb.pts.length = 0 := by
                    have h := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne0)
                    have ht := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact ht
                  have hpts_nil : pb.pts = [] := List.eq_nil_of_length_eq_zero hlenz
                  have hconv_empty : (if outerCap = 0 then emp
                      else SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
                        ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
                          ((outerCap - pb.pts.length) * 24) ∗ D.A.Block outerBuf (outerCap * 24)) =
                      (if outerCap = 0 then emp
                       else ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24)) := by
                    by_cases hc0 : outerCap = 0
                    · simp [hc0]
                    · simp [hc0, hpts_nil, SpqrByteVecSliceOwn, emp_sepConj]
                  prog_enter; prog_steps_block
                  by_cases hc0 : (BitVec.ofNat 64 outerCap == 0#64) = true
                  · simp only [hc0, ↓reduceIte]
                    have hcap0 : outerCap = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
                    simp only [hcap0, ↓reduceIte]
                    prog_enter; prog_steps_block
                    have hreclaim_pb := reclaim_protoDecFields_bupd pbPtr outerBuf 0 pb pad7 hpad7
                    refine Entails.trans (by
                        unfold ProtoDecFieldsOwn
                        sep_rw [fold_dec_err_own D.A.Block outPtr hout_bnd]; sep_perm :
                        _ ⊢ ProtoDecFieldsOwn pbPtr outerBuf 0 pb pad7 ∗
                          (ptsToUninit (ab 0) 448 ∗
                            PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid) ∗
                            D.A.Heap physAvail slotsAvail)) ?_
                    refine bupd_sep_elim hreclaim_pb ?_
                    refine Entails.trans ?_ (bupd_intro _)
                    have har' : allocaRes decFromPbL1.allocas ab =
                        (⌜(ab 0).toNat + 448 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 448 ∗ emp) := rfl
                    rw [har', hcost0.1, hcost0.2, Nat.sub_zero, Nat.sub_zero]
                    exact Entails.trans (by sep_perm :
                        _ ⊢ (ptsToUninit (ab 0) 448 ∗ emp) ∗
                          (PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid) ∗
                            ptsToUninit pbPtr 0x28 ∗ D.A.Heap physAvail slotsAvail))
                      (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl))
                  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
                    have hc_ne0 : outerCap ≠ 0 := fun h0 => by subst h0; exact hc0 (by decide)
                    refine Entails.trans ?_
                      (dec_tail_free_b43_v5 D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
                        onExit ab _ pbPtr outerBuf outerCap pb pad7
                        (PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid))
                        physAvail slotsAvail physAvail slotsAvail hab_bnd hpad7 hcap24 hbuf_ne
                        (fun hp hs => D.A.Heap_mono hp hs) (by omega) (by omega))
                    unfold ProtoDecFieldsOwn
                    sep_rw [Entails.of_eq hconv_empty, fold_dec_err_own D.A.Block outPtr hout_bnd]
                    simp only [hc_ne0, ↓reduceIte]; sep_perm
              · -- pb.pts.length = 16 -> B1 -> B3 outer loop!
                simp only [hne16, Bool.false_eq_true, ↓reduceIte]
                have hpb16 : pb.pts.length = 16 := by
                  have h := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne16)
                  have ht := congrArg BitVec.toNat h
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (16#64 : BitVec 64).toNat = 16 from rfl] at ht; exact ht
                have hc_ne0 : outerCap ≠ 0 := by omega
                simp only [hc_ne0, ↓reduceIte]
                have hcost_p : (pb.pts.map fun bs => optAllocCost D.A.allocPhys bs.length).sum =
                    decFromPbExactCost D.A.allocPhys pb := by simp [decFromPbExactCost, hpb16]
                have hcost_s : (pb.pts.map fun bs => optAllocCost D.A.allocSlots bs.length).sum =
                    decFromPbExactCost D.A.allocSlots pb := by simp [decFromPbExactCost, hpb16]
                have hall_max : ∀ bs ∈ pb.pts, bs.length ≤ D.A.maxReq := hmax_ok hpb16
                rw [hpb16]
                refine Entails.trans (by sep_perm)
                  (dec_b1_init_v5 D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots onExit ab _ _
                    outPtr pbPtr outerBuf _ hab_bnd ?_)
                have hloop := dec_outer_loop_b3_v5 D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
                  onExit ab outPtr pbPtr outerBuf outerCap pb pad7 physAvail slotsAvail
                  hab_bnd hout_bnd hpad7 hpb16 (by omega) hcap24 hbuf_ne hbuf_bnd hall_max
                  (Nat.lt_of_le_of_lt D.A.maxReq_le (by decide : MAX_MALLOC_REQ < 2 ^ 63))
                  (fun hp hs => D.A.Heap_mono hp hs)
                  15 0 [] pb.pts physAvail slotsAvail rfl rfl (by simp) (by simp)
                  (by
                    unfold polyDecoderFromPbVal
                    simp only [hpb16, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    cases decodeDecoderPbPtsVal pb.pts <;> simp [Except.map])
                  (by rw [hcost_p]; exact hp_av) (by rw [hcost_s]; exact hs_av)
                  (by rw [hcost_p]) (by rw [hcost_s])
                simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero] at hloop
                dsimp only [SortedSetSliceOwn, SpqrByteVecSliceOwn] at hloop
                simp only [emp_sepConj] at hloop
                refine Entails.trans ?_ hloop
                unfold ProtoDecFieldsOwn; rw [hpb16]; sep_perm
            | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
    · rcases v0 with ⟨_ | _ | _ | _, _⟩ | _ | _ <;> rcases v1 with ⟨_ | _ | _ | _, _⟩ | _ | _ <;>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList] <;> exact pure_sepConj_elim_left False.elim

/-- Atom-level `AbiCallOk` contract for `PolyDecoder::from_pb` (`polyDecoderFromPbAtom`). -/
theorem poly_decoder_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res physAvail slotsAvail allocSN deallocSN) := by
  let D := SpqrFromPbDeps.ofPolyExtDeps hdeps
  have hraw := poly_decoder_from_pb_unified_atom_ok D outPtr pbPtr pb res physAvail slotsAvail hpl hctx
  refine AbiCallOk.conseq
    (spec := polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
  · dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbUnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hmax, hp, hs⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hfrom, hout_b, hpb_b,
      polyDecFromPbExactMaxOk_of_malloc hmax hp,
      Nat.le_trans (decFromPbExactCost_le_mallocPhys pb) hp,
      Nat.le_trans (decFromPbExactCost_le_mallocSlots pb) hs⟩ Entails.rfl
  · dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbUnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    exact sepConj_mono_right _ (sepConj_mono_right _
      (m.Heap_mono
        (Nat.sub_le_sub_left (decFromPbExactCost_le_mallocPhys pb) physAvail)
        (Nat.sub_le_sub_left (decFromPbExactCost_le_mallocSlots pb) slotsAvail)))

end

end LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb
