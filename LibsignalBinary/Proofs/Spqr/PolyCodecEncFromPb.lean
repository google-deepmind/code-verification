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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolyDrop
import GeneratedLean.VDec.SpqrPolyEncFromPbDecomp

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb`)

VDec proof of `poly_encoder_from_pb_tag64_unified_atom_ok`, `poly_encoder_from_pb_tag64_atom_ok`,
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
open GeneratedLean.VDec.SpqrPolyEncFromPbDecomp (
  spqrPolyEncFromPbMachCFG spqrPolyEncFromPbHints spqrPolyEncFromPbIR
  spqrPolyEncFromPb_decompiled spqrPolyEncFromPb_all64
)
open VDec.IR (Val CalleeEnv IRReaches)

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

/-! ## 2. Private Helpers, Slice/Shuffle Lemmas, & IR Macros -/

private def encFromPbCalleeEnv (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat) : CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl spqrPolyEncFromPbMachCFG.symSigs [
    fun s => ∃ p s' : Nat, s = VDec.Lift.abiCallSpec 2 1
      (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots p s' allocSN),
    fun s => ∃ ptr req p s' : Nat, ∃ ptrV : BitVec 64, ptr = ptrV.toNat ∧
      s = VDec.Lift.abiCallSpec 3 0
        (unifiedRdlDeallocNoRefundSpec Heap Block ptrV req p s' deallocSN),
    fun s => s = VDec.Lift.abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ (dq : Dfrac) (srcBs : List (BitVec 8)),
      s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (p s' : Nat),
      s = VDec.Lift.abiCallSpec 1 0
        (dropGlueFlat16UnifiedSpec Heap Block 2 basePtr bss p s' deallocSN),
    fun s => ∃ (pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (p s' : Nat),
      s = VDec.Lift.abiCallSpec 1 0
        (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb p s' deallocSN),
    fun _ => False
  ]

set_option hygiene false in
local macro "ir_ualloc" Heap:term "," Block:term "," maxReq:term "," allocPhys:term ","
    allocSlots:term "," pAv:term "," sAv:term "," aSN:term "," hside:term "with" ptr:ident : tactic =>
  `(tactic| (
    apply VDec.IR.wpOps_call1
      (spec := VDec.Lift.abiCallSpec 2 1
        (unifiedRdlAllocSpec $Heap $Block $maxReq $allocPhys $allocSlots $pAv $sAv $aSN))
    · exact ⟨$pAv, $sAv, rfl⟩
    · ir_abi_simp; dsimp only [unifiedRdlAllocSpec]
      exact AtomSep.Entails.trans (by sep_perm)
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left $hside AtomSep.Entails.rfl))
    intro $ptr:ident
    ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, unifiedRdlAllocSpec]
    rw [AtomSep.sepConj_assoc]))

set_option hygiene false in
local macro "ir_udealloc" Heap:term "," Block:term "," ptrV:term "," req:term ","
    pAv:term "," sAv:term "," dSN:term "," hside:term : tactic =>
  `(tactic| (
    apply VDec.IR.wpOps_call0
      (spec := VDec.Lift.abiCallSpec 3 0
        (unifiedRdlDeallocNoRefundSpec $Heap $Block $ptrV $req $pAv $sAv $dSN))
    · exact ⟨($ptrV).toNat, $req, $pAv, $sAv, $ptrV, rfl, rfl⟩
    · ir_abi_simp; dsimp only [unifiedRdlDeallocNoRefundSpec]
      exact AtomSep.Entails.trans (by sep_perm)
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left $hside AtomSep.Entails.rfl))
    ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, unifiedRdlDeallocNoRefundSpec]))

private theorem wpOps_store8_slice {callees : CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List VDec.IR.Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {fullBs outBs : List (BitVec 8)} {off : Nat} {oldB newB : BitVec 8}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base .full fullBs ∗ R)
    (haddr : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hval : (VDec.IR.envGet env valIdx).as32.truncate 8 = newB)
    (hbnd : off + 1 ≤ fullBs.length)
    (hslice : readSlice fullBs off 1 = [oldB])
    (hout : writeSlice fullBs off [newB] = outBs)
    (hnext : VDec.IR.wpOps callees allocaBase rest env (ptsTo base .full outBs ∗ R) k) :
    VDec.IR.wpOps callees allocaBase (.store .B8 addrIdx valIdx :: rest) env P k := by
  have hfeq := AtomSep.ptsTo_focus_eq_simplified (base := base) (dq := .full) (off := off) (len := 1)
    (haddr := rfl) hbnd hslice
  have hunf := AtomSep.ptsTo_unfocus_write (base := base) (addr := base + BitVec.ofNat 64 off)
    (dq := .full) (fullBs := fullBs) (patch := [newB]) (outBs := outBs) (off := off) (len := 1)
    rfl rfl hout
  refine VDec.IR.wpOps.conseq hent ?_
  refine VDec.IR.wpOps_store8_at (addr := base + BitVec.ofNat 64 off) (oldV := oldB) (newV := newB)
    (R := AtomSep.PtsToFocusedRest base .full fullBs off 1 ∗ R) haddr hval ?_ ?_
  · rw [hfeq]; exact Entails.of_eq (sepConj_assoc _ _ _)
  · refine VDec.IR.wpOps.conseq ?_ hnext
    exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans (sepConj_mono hunf Entails.rfl)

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

private theorem getLsbD0_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).getLsbD 0 = decide (n % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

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

private theorem leBytes16_rev16_be (b0 b1 : BitVec 8) :
    BitVec.truncate 16 (Arm64.rev16_64 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (b1 ++ b0)))))) =
      u16FromBeBytes b0 b1 := by
  have h := rev16_pair_be16 b0 b1
  have heq : BitVec.truncate 16 (Arm64.rev16_64 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (b1 ++ b0)))))) =
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (Arm64.rev16_64 (BitVec.zeroExtend 64 (b1 ++ b0))))).truncate 16 := by
    have hz : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (b1 ++ b0)))) =
        BitVec.zeroExtend 64 (b1 ++ b0) := by bv_solve
    rw [hz]; bv_solve
  rw [heq, h]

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
    (ptsToUninit ab0 384 ∗ ptsToUninit (ab0 + 384#64) 24 ∗
      ptsToUninit (ab0 + 408#64) 384 ∗ ptsToUninit (ab0 + 792#64) 64) =
      ptsToUninit ab0 856 := by
  rw [show ab0 + 792#64 = (ab0 + 408#64) + 384#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
    show ab0 + 408#64 = (ab0 + 384#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 384 + 472 ≤ 2 ^ 64)]

private theorem bupd_u64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := ptsTo_uninit_of_full p (leBytes64 v)

/-! ## 3. Shared Exit Blocks (`B53`, `B52`, `B54`, `B59`, `B58`, `B57`, `B60`) -/

private theorem enc_b53_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail remP remS : Nat)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 53
      [.i64 pbPtr]
      (ptsToUninit (ab 0) 856 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗
        PolyEncoderResTag64Own Block outPtr res ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  ir_enter
  dsimp only [spqrPolyEncFromPbIR]
  apply VDec.IR.wpTerm_tailCall_alloca_post_rw
    (spec := VDec.Lift.abiCallSpec 1 0
      (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb remP remS deallocSN))
    (R := PolyEncoderResTag64Own Block outPtr res)
    (postP := VDec.Lift.abiCallPost
      (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb remP remS deallocSN) [.i64 pbPtr] 0)
  · exact ⟨pbPtr, pb, remP, remS, rfl⟩
  · ir_abi_simp; dsimp only [dropGlueProtoPolyEncoderUnifiedSpec, VDec.IR.allocasUninit]
    exact Entails.trans (by sep_perm : _ ⊢
        (ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS) ∗
          (ptsToUninit (ab 0) 856 ∗ emp) ∗ PolyEncoderResTag64Own Block outPtr res)
      (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
  · intro _; rfl
  · intro rv; cases rv with
    | nil =>
      simp only [VDec.Lift.abiCallPost, dropGlueProtoPolyEncoderUnifiedSpec]
      sep_rw [hHeapMono hp_ge hs_ge]; sep_perm
    | cons _ _ =>
      dsimp only [VDec.Lift.abiCallPost]
      exact pure_sepConj_elim_left False.elim

private theorem enc_b52_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 52
      [.i64 outPtr, .i64 pbPtr]
      (ptsToUninit (ab 0) 856 ∗ ptsToUninit outPtr 0x190 ∗
        ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  ir_enter; ir_steps
  refine VDec.IR.IRReaches.conseq ?_
    (enc_b53_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
      outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail physAvail slotsAvail
      hHeapMono (Nat.sub_le _ _) (Nat.sub_le _ _))
  sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm

private theorem enc_b54_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (bss : List (List (BitVec 8)))
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hbss16 : bss.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 54
      [.i64 outPtr, .i64 2#64, .i64 pbPtr]
      (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
        FlatVecSliceOwn Block 2 2 (ab 0 + 408#64) bss ∗ ptsToUninit (ab 0 + 792#64) 64 ∗
        ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  ir_enter; ir_steps
  ir_call (dropGlueFlat16UnifiedSpec Heap Block 2 (ab 0 + 408#64) bss remP remS deallocSN)
  · ir_steps
    refine VDec.IR.IRReaches.conseq ?_
      (enc_b53_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail remP remS
        hHeapMono hp_ge hs_ge)
    rw [← reclaim_ab_all (ab 0)]
    sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm
  · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega), hbss16⟩

private theorem enc_b59_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (bss : List (List (BitVec 8)))
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hbss16 : bss.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 59
      [.i64 outPtr, .i64 pbPtr]
      (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
        FlatVecSliceOwn Block 2 2 (ab 0 + 408#64) bss ∗ ptsToUninit (ab 0 + 792#64) 64 ∗
        ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.error .serializationInvalid) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  ir_enter; ir_steps
  ir_call (dropGlueFlat16UnifiedSpec Heap Block 2 (ab 0 + 408#64) bss remP remS deallocSN)
  · ir_steps
    refine VDec.IR.IRReaches.conseq ?_
      (enc_b53_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        outPtr pbPtr pb (.error .serializationInvalid) physAvail slotsAvail remP remS
        hHeapMono hp_ge hs_ge)
    rw [← reclaim_ab_all (ab 0)]
    sep_rw [fold_enc_err_own Block outPtr hout_bnd]; sep_perm
  · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega), hbss16⟩

private theorem enc_b58_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr tagW : BitVec 64) (pb : ProtoPolynomialEncoder) (enc : PolyEncoder)
    (hdrBs : List (BitVec 8)) (H pbRest : SepProp)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 384)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hfold_enc : ∀ pad1 : List (BitVec 8), pad1.length = 4 →
      (ptsToU64 outPtr .full tagW ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H ∗
        ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗ ptsTo (outPtr + 0x18c#64) .full pad1) ⊢
        PolyEncoderResTag64Own Block outPtr (.ok enc))
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 58
      [.i64 outPtr, .i64 pbPtr, .i64 tagW]
      (ptsTo (ab 0) .full hdrBs ∗ ptsToUninit (ab 0 + 384#64) 472 ∗
        ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ H ∗
        Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.ok enc) ∗ ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 384 ∗
        ptsToUninit (outPtr + 0x188#64) 4 ∗ ptsToUninit (outPtr + 0x18c#64) 4) := by
    change ptsToUninit outPtr (8 + (384 + (4 + 4))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 384#64 = outPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
      show outPtr + 0x188#64 + 4#64 = outPtr + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (VDec.IR.IRReaches.materialize_uninit (outPtr + 0x18c#64) 4 fun pad1 hpad1 => ?_)
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full hdrBs)
  · ir_steps
    refine VDec.IR.IRReaches.bupd ?_
      (enc_b53_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        outPtr pbPtr pb (.ok enc) physAvail slotsAvail remP remS hHeapMono hp_ge hs_ge)
    have hu384 : ptsTo (ab 0) .full hdrBs ⊢ |==> ptsToUninit (ab 0) 384 := by
      simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0) hdrBs
    have hmerge : (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 472) =
        ptsToUninit (ab 0) 856 := by
      rw [← ptsToUninit_add (by decide : 384 + 472 ≤ 2 ^ 64)]
    have hpb_enc : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
        ptsToU64 outPtr .full tagW ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H ∗
        ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗ ptsTo (outPtr + 0x18c#64) .full pad1) ⊢
        (ProtoPolyEncoderOwn Block pbPtr .full pb ∗ PolyEncoderResTag64Own Block outPtr (.ok enc)) := by
      sep_rw [hrepack_pb, hfold_enc pad1 hpad1]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full hdrBs ∗ _)
      (Entails.trans (sepConj_mono hu384 (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
    rw [← hmerge]; sep_rw [hpb_enc]; sep_perm
  · simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl]
    exact ⟨hhdr_len, add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega), by omega⟩

private theorem enc_b57_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (polys : List Poly)
    (pbRest : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpolys16 : polys.length = 16)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 57
      [.i64 pbPtr, .i64 outPtr]
      (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
        PolySliceOwn Block (ab 0 + 408#64) .full polys ∗ ptsToUninit (ab 0 + 792#64) 64 ∗
        ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
        Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.ok { idx := pb.idx, s := .polys polys }) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hreloc : PolySliceOwn Block (ab 0 + 408#64) .full polys ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 384 ∧ (∀ dst : BitVec 64, dst.toNat + 384 ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ PolySliceOwn Block dst .full polys)⌝ ∗
        ptsTo (ab 0 + 408#64) .full hdrBs ∗ H := by
    rw [polySliceOwn_eq_flatVecSliceOwn]
    simpa [hpolys16, polySliceOwn_eq_flatVecSliceOwn] using
      flatVecSliceOwn_reloc (block := Block) (elemSize := 2) (elemAlign := 2)
        (polys.map fun p => gf16ListLeBytes p.coefficients) (ab 0 + 408#64)
        (by rw [List.length_map, hpolys16]; exact add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega))
  refine VDec.IR.IRReaches.conseq
    (Entails.trans (by sep_perm : _ ⊢ PolySliceOwn Block (ab 0 + 408#64) .full polys ∗ _)
      (Entails.trans (sepConj_mono hreloc Entails.rfl) (Entails.of_eq (sepExists_sepConj_left _ _))))
    (VDec.IR.IRReaches.exists_left fun hdrBs =>
      VDec.IR.IRReaches.conseq (Entails.of_eq (sepExists_sepConj_left _ _))
        (VDec.IR.IRReaches.exists_left fun H =>
          VDec.IR.IRReaches.conseq (Entails.of_eq (sepConj_assoc _ _ _))
            (VDec.IR.IRReaches.pure_left fun ⟨hhdr_len, hrec⟩ => ?_)))
  ir_enter
  ir_call (memcpyUninitSpec .full hdrBs)
  · ir_steps
    refine VDec.IR.IRReaches.bupd ?_
      (enc_b58_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        outPtr pbPtr 1#64 pb { idx := pb.idx, s := .polys polys } hdrBs H pbRest
        physAvail slotsAvail remP remS hab_bnd hout_bnd hhdr_len hrepack_pb ?_ hHeapMono hp_ge hs_ge)
    · have hu408 : ptsTo (ab 0 + 408#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 408#64) 384 := by
        simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 408#64) hdrBs
      have hmerge472 : (ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 384 ∗
          ptsToUninit (ab 0 + 792#64) 64) = ptsToUninit (ab 0 + 384#64) 472 := by
        rw [show ab 0 + 792#64 = (ab 0 + 408#64) + 384#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
          show ab 0 + 408#64 = (ab 0 + 384#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64)]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 408#64) .full hdrBs ∗ _)
        (Entails.trans (sepConj_mono hu408 (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      rw [← hmerge472]; sep_perm
    · intro pad1 hpad1
      dsimp only [PolyEncoderResTag64Own]
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗
        ptsTo (outPtr + 0x18c#64) .full pad1 ∗ (ptsToU64 outPtr .full 1#64 ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpolys16 ?_))
      have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega))
      sep_rw [hr]; sep_perm
  · simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl]
    exact ⟨hhdr_len, by omega, add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega)⟩

private theorem enc_b60_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder) (pts : List Point)
    (pbRest : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpts16 : pts.length = 16)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢ ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - encFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost allocSlots pb ≤ remS) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 60
      [.i64 pbPtr, .i64 outPtr]
      (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
        PointSliceOwn Block (ab 0 + 408#64) .full pts ∗ ptsToUninit (ab 0 + 792#64) 64 ∗
        ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗
        Heap remP remS)
      (fun rv => match rv with
        | [] => PolyEncoderResTag64Own Block outPtr (.ok { idx := pb.idx, s := .points pts }) ∗
            ptsToUninit pbPtr 0x38 ∗
            Heap (physAvail - encFromPbExactCost allocPhys pb)
              (slotsAvail - encFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hreloc : PointSliceOwn Block (ab 0 + 408#64) .full pts ⊢
      ∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜hdrBs.length = 384 ∧ (∀ dst : BitVec 64, dst.toNat + 384 ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ PointSliceOwn Block dst .full pts)⌝ ∗
        ptsTo (ab 0 + 408#64) .full hdrBs ∗ H := by
    rw [pointSliceOwn_eq_flatVecSliceOwn]
    simpa [hpts16, pointSliceOwn_eq_flatVecSliceOwn] using
      flatVecSliceOwn_reloc (block := Block) (elemSize := 2) (elemAlign := 2)
        (pts.map fun p => gf16ListLeBytes p.value) (ab 0 + 408#64)
        (by rw [List.length_map, hpts16]; exact add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega))
  refine VDec.IR.IRReaches.conseq
    (Entails.trans (by sep_perm : _ ⊢ PointSliceOwn Block (ab 0 + 408#64) .full pts ∗ _)
      (Entails.trans (sepConj_mono hreloc Entails.rfl) (Entails.of_eq (sepExists_sepConj_left _ _))))
    (VDec.IR.IRReaches.exists_left fun hdrBs =>
      VDec.IR.IRReaches.conseq (Entails.of_eq (sepExists_sepConj_left _ _))
        (VDec.IR.IRReaches.exists_left fun H =>
          VDec.IR.IRReaches.conseq (Entails.of_eq (sepConj_assoc _ _ _))
            (VDec.IR.IRReaches.pure_left fun ⟨hhdr_len, hrec⟩ => ?_)))
  ir_enter
  ir_call (memcpyUninitSpec .full hdrBs)
  · ir_steps
    refine VDec.IR.IRReaches.bupd ?_
      (enc_b58_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        outPtr pbPtr 0#64 pb { idx := pb.idx, s := .points pts } hdrBs H pbRest
        physAvail slotsAvail remP remS hab_bnd hout_bnd hhdr_len hrepack_pb ?_ hHeapMono hp_ge hs_ge)
    · have hu408 : ptsTo (ab 0 + 408#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 408#64) 384 := by
        simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 408#64) hdrBs
      have hmerge472 : (ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 384 ∗
          ptsToUninit (ab 0 + 792#64) 64) = ptsToUninit (ab 0 + 384#64) 472 := by
        rw [show ab 0 + 792#64 = (ab 0 + 408#64) + 384#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
          show ab 0 + 408#64 = (ab 0 + 384#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64)]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 408#64) .full hdrBs ∗ _)
        (Entails.trans (sepConj_mono hu408 (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      rw [← hmerge472]; sep_perm
    · intro pad1 hpad1
      dsimp only [PolyEncoderResTag64Own]
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (outPtr + 0x188#64) .full pb.idx ∗
        ptsTo (outPtr + 0x18c#64) .full pad1 ∗ (ptsToU64 outPtr .full 0#64 ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpts16 ?_))
      have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 384) (by omega))
      sep_rw [hr]; sep_perm
  · simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl]
    exact ⟨hhdr_len, by omega, add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega)⟩

/-! ## 4. Points Arm Inner & Outer Loops (`B11..B13→B10→B15` and `B4..B20→B59/B60`) -/

private theorem enc_pts_inner_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (inSlot srcBuf newBuf x24 x26 x25 outPtr x21 : BitVec 64)
    (pts_i : List (BitVec 8)) (k_tot : Nat)
    (hlen : pts_i.length = 2 * k_tot) (hk_lt63 : 4 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (hnew_bnd : newBuf.toNat + 4 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (R : SepProp),
      k + (rem + 1) = k_tot →
      IRReaches spqrPolyEncFromPbIR callees ab post 15
        [.i64 x24, .i64 x26, .i64 x25, .i64 outPtr, .i64 x21]
        (ptsToU64 (inSlot + 8#64) .full srcBuf ∗
          ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (gf16ListLeBytes (bytesToGF16Val (pts_i.drop (2 * k)))) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot) ∗ R)
        tailPost →
      IRReaches spqrPolyEncFromPbIR callees ab post 11
        [.i64 inSlot, .i64 (BitVec.ofNat 64 (2 * k)), .i64 (BitVec.ofNat 64 (k + 1)),
         .i64 newBuf, .i64 (BitVec.ofNat 64 (2 * k_tot)),
         .i64 x24, .i64 x26, .i64 x25, .i64 outPtr, .i64 x21]
        (ptsToU64 (inSlot + 8#64) .full srcBuf ∗
          ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsToU64 (ab 0 + 400#64) .full lenWord ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot) ∗ R)
        tailPost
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
        rw [gf16ListLeBytes_length, bytesToGF16Val_length rest (by have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega)]; have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega
      rw [hgf_eq, ptsTo_append (by rw [show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl, hrl]; omega), show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl,
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    ir_enter; ir_steps
    ir_branch_bv hcs1
    · exfalso; simp only [decide_eq_true_eq] at hcs1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcs1; omega
    · ir_enter
      ir_branch_bv hcs2
      · exfalso; simp only [decide_eq_true_eq] at hcs2
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hcs2; omega
      · rw [hsrc_split, hdst_split]
        ir_enter; ir_steps
        ir_branch_bv hne
        · ir_enter; ir_steps
          rw [show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) by
                rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1,
            show BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
            leBytes16_rev16_be]
          ir_branch_bv hdone
          · cases rem with
            | zero =>
              have hk1 : k + 1 = k_tot := by omega
              have hrest_nil : rest = [] := by
                have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; exact this
              rw [hk1]
              exact VDec.IR.IRReaches.conseq (by
                rw [hrest_nil, show bytesToGF16Val [] = [] from rfl, gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp] at hdst_merge
                rw [hrest_nil, ptsTo_nil, sepConj_emp] at hsrc_split
                rw [hrest_nil, ptsTo_nil, emp_sepConj, ptsToUninit_zero, emp_sepConj]
                rw [← hsrc_split, ← hdst_merge]; sep_perm) hcont
            | succ r' =>
              exfalso; simp only [decide_eq_true_eq] at hdone
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdone; omega
          · cases rem with
            | zero =>
              exfalso; simp only [decide_eq_false_iff_not] at hdone
              exact hdone (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
            | succ r' =>
              have hih := enc_pts_inner_ir (callees := callees) (ab := ab) (post := post) (tailPost := tailPost)
                inSlot srcBuf newBuf x24 x26 x25 outPtr x21 pts_i k_tot
                hlen hk_lt63 hsrc_bnd hnew_bnd r' (k + 1) (BitVec.ofNat 64 (k + 1))
                (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
                  ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗ R)
                (by omega) ?_
              · exact VDec.IR.IRReaches.conseq (by rw [← hrest_eq]; sep_perm) hih
              · exact VDec.IR.IRReaches.conseq (by rw [← hrest_eq, hsrc_split, ← hdst_merge]; sep_perm) hcont
        · exfalso; simp only [bne_eq_false_iff_eq] at hne
          have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
          rw [hsub] at hne
          have ht := congrArg BitVec.toNat hne
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega

private theorem enc_pts_b17_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr ptsOuterBuf : BitVec 64) (i rem : Nat) (pts_i : List (BitVec 8)) (R : SepProp)
    (hslot24 : (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64)
    (hir : i + (rem + 1) = 16)
    (hnext : ∀ (r' : Nat), rem = r' + 1 →
      IRReaches spqrPolyEncFromPbIR callees ab post 4
        [.i64 (BitVec.ofNat 64 (i + 1)), .i64 24#64, .i64 ptsOuterBuf, .i64 outPtr, .i64 pbPtr, .i64 2#64]
        (ptsToUninit (ab 0 + 384#64) 24 ∗
          PointOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full { value := bytesToGF16Val pts_i } ∗ R)
        tailPost)
    (hdone : rem = 0 →
      IRReaches spqrPolyEncFromPbIR callees ab post 60 [.i64 pbPtr, .i64 outPtr]
        (ptsToUninit (ab 0 + 384#64) 24 ∗
          PointOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full { value := bytesToGF16Val pts_i } ∗ R)
        tailPost) :
    IRReaches spqrPolyEncFromPbIR callees ab post 17
      [.i64 (BitVec.ofNat 64 i), .i64 pbPtr,
       .i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)), .i64 24#64, .i64 ptsOuterBuf,
       .i64 outPtr, .i64 2#64]
      (PointOwn Block (ab 0 + 384#64) .full { value := bytesToGF16Val pts_i } ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗ R)
      tailPost := by
  unfold PointOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun pCap => ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun pBuf => ?_
  dsimp only; rw [sepConj_assoc]
  refine VDec.IR.IRReaches.pure_left fun ⟨_, hp_even, hp_le0, hp_cap63, hp_req63, hp_ne, hp_al, hp_bnd⟩ => ?_
  simp only [↓reduceIte]
  have hpair_src : (ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 384#64 + 8#64) .full pBuf) =
      ptsTo (ab 0 + 384#64) .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  have hpair_dst : (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64) =
      ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes64 0#64 ++ leBytes64 2#64) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  have hlen_off : ab 0 + 384#64 + 16#64 = ab 0 + 400#64 := by rw [BitVec.add_assoc]; rfl
  rw [hlen_off]
  ir_sep_rw [hpair_src, hpair_dst]
  ir_enter; ir_steps
  have hq_eq : leBytes128 (word128OfBytesLE
      (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) 0) =
      leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf := by
    have hl : (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf).length = 16 := by simp
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hl]), List.drop_zero,
      List.take_of_length_le (by rw [hl])]
  rw [hq_eq, show (384 : BitVec 64) = 384#64 from rfl, ← hpair_src]
  have hpair_new : ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
      (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) =
      (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full pBuf) := by
    unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  rw [show (408 : BitVec 64) = 408#64 from rfl, hpair_new]
  have hrepack_slot : (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full pBuf ∗
      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full
        (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2)) ∗
      (if pCap = 0 then emp else
        ptsTo pBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
        (ptsToUninit (pBuf + BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2 * 2))
            ((pCap - (gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2) * 2) ∗
          Block pBuf (pCap * 2)))) ⊢
      PointOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
        { value := bytesToGF16Val pts_i } := by
    unfold PointOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ pCap); refine Entails.trans ?_ (sepExists_intro _ pBuf)
    exact pure_sepConj_intro_left ⟨hslot24, hp_even, hp_le0, hp_cap63, hp_req63, hp_ne, hp_al, hp_bnd⟩
      (by simp only [↓reduceIte]; sep_cancel)
  have hreclaim24 : (ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 384#64 + 8#64) .full pBuf ∗
      ptsToU64 (ab 0 + 400#64) .full
        (BitVec.ofNat 64 ((gf16ListLeBytes (bytesToGF16Val pts_i)).length / 2))) ⊢
      |==> ptsToUninit (ab 0 + 384#64) 24 := by
    refine Entails.trans (sepConj_mono (bupd_u64_to_uninit _ _)
      (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
    rw [show ab 0 + 400#64 = ab 0 + 384#64 + 8#64 + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
    exact Entails.rfl
  ir_branch_bv hne16
  · cases rem with
    | zero =>
      exfalso; simp only [bne_iff_ne, ne_eq] at hne16
      exact hne16 (by
        rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
        exact congrArg (BitVec.ofNat 64) (by omega))
    | succ r' =>
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
      refine VDec.IR.IRReaches.bupd ?_ (hnext r' rfl)
      refine Entails.trans (by sep_rw [hrepack_slot]; sep_perm)
        (Entails.trans (sepConj_mono hreclaim24 (bupd_intro _))
          (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
  · cases rem with
    | zero =>
      ir_enter
      refine VDec.IR.IRReaches.bupd ?_ (hdone rfl)
      refine Entails.trans (by sep_rw [hrepack_slot]; sep_perm)
        (Entails.trans (sepConj_mono hreclaim24 (bupd_intro _))
          (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
    | succ r' =>
      exfalso; simp only [bne_eq_false_iff_eq] at hne16
      have h := congrArg BitVec.toNat hne16
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      change i + 1 = 16 at h; omega

set_option maxHeartbeats 400000 in
private theorem enc_pts_outer_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr ptsOuterBuf : BitVec 64) (pb : ProtoPolynomialEncoder)
    (pbRest : SepProp) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpb16 : pb.pts.length = 16)
    (hmax : ∀ bs ∈ pb.pts, 2 * bs.length ≤ maxReq)
    (hmax_le : maxReq ≤ MAX_MALLOC_REQ)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts ∗ pbRest) ⊢
      ProtoPolyEncoderOwn Block pbPtr .full pb)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1) :
    ∀ (rem i : Nat) (acc : List Point) (restPts : List (List (BitVec 8))) (remP remS : Nat),
      i + (rem + 1) = 16 → acc.length = i →
      pb.pts = pb.pts.take i ++ restPts →
      (restPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum ≤ remP →
      (restPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum ≤ remS →
      physAvail - encFromPbExactCost allocPhys pb ≤
        remP - (restPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum →
      slotsAvail - encFromPbExactCost allocSlots pb ≤
        remS - (restPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum →
      IRReaches spqrPolyEncFromPbIR
        (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 4
        [.i64 (BitVec.ofNat 64 i), .i64 24#64, .i64 ptsOuterBuf, .i64 outPtr, .i64 pbPtr, .i64 2#64]
        (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
          PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
          ZeroHdr24SliceOwn (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) (rem + 1) ∗
          ptsToUninit (ab 0 + 792#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
          ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
          SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
          SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full restPts ∗
          pbRest ∗ Heap remP remS)
        (fun rv => match rv with
          | [] => PolyEncoderResTag64Own Block outPtr
              ((decodePbPointsVal restPts).map fun tl => { idx := pb.idx, s := .points (acc ++ tl) }) ∗
              ptsToUninit pbPtr 0x38 ∗
              Heap (physAvail - encFromPbExactCost allocPhys pb)
                (slotsAvail - encFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
  | rem, i, acc, restPts, remP, remS, hir, hacc_len, hpb_split, hp_le, hs_le, hp_ge, hs_ge => by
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
    -- Unfold current SpqrByteVecOwn and ZeroHdr24SliceOwn
    dsimp only [SpqrByteVecSliceOwn, ZeroHdr24SliceOwn]
    rw [bv_add_ofNat_add ptsOuterBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega,
      bv_add_ofNat_add (ab 0 + 408#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
    refine VDec.IR.IRReaches.conseq
      (by sep_perm : _ ⊢ SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inCap => ?_
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inBuf => ?_
    rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ => ?_
    simp only [↓reduceIte]
    ir_pure_left hslot24
    have hrepack_in : (ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
        ptsToU64 (ptsOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
        (if inCap = 0 then emp else ptsTo inBuf .full pts_i ∗
          (ptsToUninit (inBuf + BitVec.ofNat 64 pts_i.length) (inCap - pts_i.length) ∗ Block inBuf inCap))) ⊢
        SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ inCap); refine Entails.trans ?_ (sepExists_intro _ inBuf)
      exact pure_sepConj_intro_left ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ (by simp only [↓reduceIte]; sep_cancel)
    have hmadd_slot : BitVec.ofNat 64 i * 24#64 + (ab 0 + 408#64) =
        ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) := by
      rw [BitVec.add_comm]; congr 1; simp [BitVec.ofNat_mul]
    ir_enter; ir_steps
    ir_branch_bv hodd
    · -- Odd length -> B59 error exit!
      have hodd_nat : pts_i.length % 2 = 1 := by
        rw [getLsbD0_ofNat64] at hodd; simpa using hodd
      have hdec_err : ((decodePbPointsVal (pts_i :: tailPts)).map fun tl =>
          ({ idx := pb.idx, s := .points (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
        unfold decodePbPointsVal; simp [hodd_nat]; rfl
      rw [hdec_err]
      have hslice16 : (PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
          ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
          ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
          ZeroHdr24SliceOwn (ab 0 + 408#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
          FlatVecSliceOwn Block 2 2 (ab 0 + 408#64)
            ((acc ++ List.replicate (rem + 1) ({ value := [] } : Point)).map fun (p : Point) => gf16ListLeBytes p.value) := by
        rw [← pointSliceOwn_eq_flatVecSliceOwn, pointSliceOwn_append, hacc_len]
        have hz : (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + 408#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
            PointSliceOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
              (List.replicate (rem + 1) ({ value := [] } : Point)) := by
          refine Entails.trans ?_ (zeroHdr24SliceOwn_to_pointSliceOwn Block (rem + 1) _)
          dsimp only [ZeroHdr24SliceOwn]
          rw [bv_add_ofNat_add (ab 0 + 408#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          exact pure_sepConj_intro_left hslot24 (by sep_cancel)
        sep_rw [hz]; sep_perm
      refine VDec.IR.IRReaches.conseq ?_
        (enc_b59_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
          outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ value := [] } : Point)).map fun (p : Point) => gf16ListLeBytes p.value)
          physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
          hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)))
      sep_rw [hslice16, hrepack_in, hrepack_cur]; sep_perm
    · -- Even length -> proceed to B5
      have heven : pts_i.length % 2 = 0 := by
        rw [getLsbD0_ofNat64] at hodd; simp at hodd; omega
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
      have hpt_step : ∀ (remP' remS' : Nat),
          (tailPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum ≤ remP' →
          (tailPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum ≤ remS' →
          physAvail - encFromPbExactCost allocPhys pb ≤
            remP' - (tailPts.map fun bs => optAllocCost allocPhys (2 * bs.length)).sum →
          slotsAvail - encFromPbExactCost allocSlots pb ≤
            remS' - (tailPts.map fun bs => optAllocCost allocSlots (2 * bs.length)).sum →
          IRReaches spqrPolyEncFromPbIR
            (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 17
            [.i64 (BitVec.ofNat 64 i), .i64 pbPtr,
             .i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)), .i64 24#64, .i64 ptsOuterBuf,
             .i64 outPtr, .i64 2#64]
            (ptsToUninit (ab 0) 384 ∗
              PointOwn Block (ab 0 + 384#64) .full { value := bytesToGF16Val pts_i } ∗
              PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
              ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
              ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
              ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
              ZeroHdr24SliceOwn (ab 0 + 408#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
              ptsToUninit (ab 0 + 792#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
              ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
              SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
              SpqrByteVecSliceOwn Block (ptsOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
              pbRest ∗ Heap remP' remS')
            (fun rv => match rv with
              | [] => PolyEncoderResTag64Own Block outPtr
                  ((decodePbPointsVal tailPts).map fun tl =>
                    { idx := pb.idx, s := .points ((acc ++ [{ value := bytesToGF16Val pts_i }]) ++ tl) }) ∗
                  ptsToUninit pbPtr 0x38 ∗
                  Heap (physAvail - encFromPbExactCost allocPhys pb)
                    (slotsAvail - encFromPbExactCost allocSlots pb)
              | _ => ⌜False⌝) := by
        intro remP' remS' hp_le' hs_le' hp_ge' hs_ge'
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (enc_pts_b17_ir Block outPtr pbPtr ptsOuterBuf i rem pts_i _ hslot24 hir ?_ ?_)
        · intro r' hr'; subst hr'
          have htake1 : pb.pts = pb.pts.take (i + 1) ++ tailPts :=
            take_succ_split_enc (by omega) hpb_split
          have hacc_append : (PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
              PointOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
                { value := bytesToGF16Val pts_i }) ⊢
              PointSliceOwn Block (ab 0 + 408#64) .full (acc ++ [{ value := bytesToGF16Val pts_i }]) := by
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
          refine VDec.IR.IRReaches.conseq (by sep_rw [hacc_append, Entails.of_eq hjoin_in]; sep_perm)
            (enc_pts_outer_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
              outPtr pbPtr ptsOuterBuf pb pbRest physAvail slotsAvail hab_bnd hout_bnd hpb16 hmax hmax_le
              hrepack_pb hHeapMono r' (i + 1) (acc ++ [{ value := bytesToGF16Val pts_i }]) tailPts
              remP' remS' (by omega) (by simp [hacc_len]) htake1 hp_le' hs_le' hp_ge' hs_ge')
        · intro hr0; subst hr0
          have htail_nil : tailPts = [] := by
            have := hrest_len; simp at this; exact this
          subst htail_nil
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hp_ge' hs_ge'
          simp only [decodePbPointsVal, Except.map, List.append_nil]
          dsimp only [ZeroHdr24SliceOwn]
          have hacc_append : (PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
              PointOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
                { value := bytesToGF16Val pts_i }) ⊢
              PointSliceOwn Block (ab 0 + 408#64) .full (acc ++ [{ value := bytesToGF16Val pts_i }]) := by
            rw [pointSliceOwn_append, hacc_len]; dsimp only [PointSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_all : (SpqrByteVecSliceOwn Block ptsOuterBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts := by
            conv_rhs => rw [hpb_split]
            rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          refine VDec.IR.IRReaches.conseq (by sep_rw [hacc_append, Entails.of_eq hjoin_all]; sep_perm)
            (enc_b60_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
              outPtr pbPtr pb (acc ++ [{ value := bytesToGF16Val pts_i }])
              (SpqrByteVecSliceOwn Block ptsOuterBuf .full pb.pts ∗ pbRest)
              physAvail slotsAvail remP' remS' hab_bnd hout_bnd (by simp [hacc_len]; omega)
              (by sep_rw [hrepack_pb]; sep_perm) hHeapMono hp_ge' hs_ge')
      -- Now step B5 -> B6 -> (B19 if len=0, else B7 -> B8 -> B9 -> inner -> B15 -> B17)
      ir_enter
      ir_branch_bv hshr62
      · exfalso; simp only [bne_iff_ne, ne_eq] at hshr62
        exact hshr62 (by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt hpts_lt62)
      · ir_enter
        ir_branch_bv hlen0
        · -- pts_i = [] -> B19 -> B20 -> B17
          have hpts_len0 : pts_i.length = 0 := by
            have := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
          have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hpts_len0
          have hopt0 : optAllocCost allocPhys (2 * pts_i.length) = 0 ∧
              optAllocCost allocSlots (2 * pts_i.length) = 0 := by
            simp [optAllocCost, hpts_len0]
          have hsplit24 : ptsToUninit (ab 0 + 384#64) 24 =
              (ptsToUninit (ab 0 + 384#64) 16 ∗ ptsToUninit (ab 0 + 400#64) 8) := by
            rw [show ab 0 + 400#64 = ab 0 + 384#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
          rw [hsplit24]
          ir_enter; ir_steps
          ir_branch_bv hcap0
          · exfalso; exact absurd hcap0 (by decide)
          · ir_enter
            have hpt0 : (ptsToU64 (ab 0 + 384#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 384#64 + 8#64) .full 2#64 ∗
                ptsToU64 (ab 0 + 400#64) .full 0#64) ⊢
                PointOwn Block (ab 0 + 384#64) .full { value := bytesToGF16Val pts_i } := by
              rw [hpts_nil]; unfold PointOwn SpqrFlatVecOwn
              refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 2#64)
              simp only [bytesToGF16Val, gf16ListLeBytes_nil, List.length_nil, Nat.zero_div,
                Nat.zero_mul, ↓reduceIte]
              refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 384) (n2 := 24) (by omega),
                trivial, Nat.le_refl 0, by decide, by decide, by decide, by decide,
                by have := (2#64 : BitVec 64).isLt; omega⟩ ?_
              rw [show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
            rw [show BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) by simp [BitVec.ofNat_mul]]
            refine VDec.IR.IRReaches.conseq ?_
              (hpt_step remP remS (by simp [hopt0.1] at hp_le; omega) (by simp [hopt0.2] at hs_le; omega)
                (by simp [hopt0.1] at hp_ge; omega) (by simp [hopt0.2] at hs_ge; omega))
            sep_rw [hpt0, hrepack_in]; sep_perm
        · -- pts_i.length > 0 -> B7 (shim + alloc(2 * len, 2)) -> B8 -> B9 -> inner -> B15 -> B17
          have hpts_pos : 0 < pts_i.length := by
            by_contra h0
            have h0' : pts_i.length = 0 := by omega
            rw [h0'] at hlen0; exact absurd hlen0 (by decide)
          have hin_cap_ne0 : inCap ≠ 0 := by omega
          simp only [hin_cap_ne0, ↓reduceIte] at hrepack_in ⊢
          have hopt_p : optAllocCost allocPhys (2 * pts_i.length) = allocPhys (2 * pts_i.length) := by
            unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by omega]
          have hopt_s : optAllocCost allocSlots (2 * pts_i.length) = allocSlots (2 * pts_i.length) := by
            unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by omega]
          have hshl1 : (BitVec.ofNat 64 pts_i.length) <<< 1 = BitVec.ofNat 64 (2 * pts_i.length) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
              show pts_i.length * 2 ^ 1 = 2 * pts_i.length by omega,
              Nat.mod_eq_of_lt (by omega)]
          ir_enter
          ir_call rustNoAllocShimSpec
          · ir_steps
            ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, remP, remS, allocSN,
              (by rw [hshl1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (BitVec.zeroExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl]
                  exact ⟨by omega, hmax_i, by decide, by omega,
                    by simp [hopt_p] at hp_le; omega, by simp [hopt_s] at hs_le; omega⟩) with newBuf
            refine VDec.IR.wpOps_pure_left fun ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩ => ?_
            have hshl_nat : (BitVec.ofNat 64 pts_i.length <<< 1).toNat = 2 * pts_i.length := by
              rw [hshl1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hshl_nat] at hnew_bnd ⊢
            ir_steps
            ir_branch_bv hnull
            · exfalso; exact hnew_ne (beq_iff_eq.mp hnull)
            · have hsplit24 : ptsToUninit (ab 0 + 384#64) 24 =
                  (ptsToUninit (ab 0 + 384#64) 16 ∗ ptsToUninit (ab 0 + 400#64) 8) := by
                rw [show ab 0 + 400#64 = ab 0 + 384#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
              rw [hsplit24]
              ir_enter; ir_steps
              ir_branch_bv hlen0'
              · exfalso
                have := congrArg BitVec.toNat (beq_iff_eq.mp hlen0')
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
              · ir_enter
                have hktot_pos : 0 < pts_i.length / 2 := by omega
                have hnew_split : ptsToUninit newBuf (2 * pts_i.length) =
                    (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * 0)) (2 * (pts_i.length / 2 - 1 + 1)) ∗
                      ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (pts_i.length / 2))) (2 * (pts_i.length / 2))) := by
                  simp only [Nat.mul_zero, BitVec.add_zero]
                  rw [show 2 * (pts_i.length / 2 - 1 + 1) = 2 * (pts_i.length / 2) by omega,
                    ← ptsToUninit_add (addr := newBuf) (m := 2 * (pts_i.length / 2)) (n := 2 * (pts_i.length / 2)) (by omega),
                    show 2 * (pts_i.length / 2) + 2 * (pts_i.length / 2) = 2 * pts_i.length by omega]
                rw [hnew_split, show BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) by simp [BitVec.ofNat_mul],
                  show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl,
                  show BitVec.ofNat 64 pts_i.length = BitVec.ofNat 64 (2 * (pts_i.length / 2)) by congr 1]
                refine VDec.IR.IRReaches.conseq ?_
                  (enc_pts_inner_ir (ptsOuterBuf + BitVec.ofNat 64 (i * 24)) inBuf newBuf
                    (BitVec.ofNat 64 i) pbPtr ptsOuterBuf outPtr 2#64 pts_i (pts_i.length / 2)
                    hlen_eq (by omega) (by omega) (by omega)
                    (pts_i.length / 2 - 1) 0 0#64
                    (ptsToUninit (ab 0) 384 ∗ ptsToU64 (ab 0 + 384#64 + 8#64) .full newBuf ∗
                      Block newBuf (2 * pts_i.length) ∗
                      PointSliceOwn Block (ab 0 + 408#64) .full acc ∗
                      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
                      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
                      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
                      ZeroHdr24SliceOwn (ab 0 + 408#64 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
                      ptsToUninit (ab 0 + 792#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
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
                  ir_enter
                  rw [show BitVec.zeroExtend 64 (24#32 : BitVec 32) = 24#64 from rfl,
                    show BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) by simp [BitVec.ofNat_mul]]
                  ir_steps
                  ir_branch_bv hcap0'
                  · have hpt_new : (ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 (2 * (pts_i.length / 2))) ∗
                        ptsToU64 (ab 0 + 384#64 + 8#64) .full newBuf ∗
                        ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 (pts_i.length / 2)) ∗
                        ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
                        ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (pts_i.length / 2))) (2 * (pts_i.length / 2)) ∗
                        Block newBuf (2 * pts_i.length)) ⊢
                        PointOwn Block (ab 0 + 384#64) .full { value := bytesToGF16Val pts_i } := by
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
                      refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 384) (n2 := 24) (by omega),
                        trivial, by omega, by omega, by omega, hnew_ne, by omega, by omega⟩ ?_
                      rw [show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]
                      sep_cancel
                    refine VDec.IR.IRReaches.conseq ?_
                      (hpt_step (remP - allocPhys (2 * pts_i.length)) (remS - allocSlots (2 * pts_i.length))
                        (by simp [hopt_p] at hp_le; omega) (by simp [hopt_s] at hs_le; omega)
                        (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega))
                    simp only [Nat.mul_zero, List.drop_zero,
                      show 2 * (pts_i.length / 2) = pts_i.length by omega] at hpt_new ⊢
                    sep_rw [hpt_new, hrepack_in]; sep_perm
                  · exfalso; exact absurd hcap0' (by decide)

/-! ## 5. Polys Arm Inner & Outer Loops (`B46..B47→B45→B49` and `B41..B51→B40→B54/B57`) -/

private theorem enc_polys_inner_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (srcBuf newBuf outPtr pbPtr x22 x28 x20 x24 : BitVec 64)
    (poly_i : List (BitVec 8)) (k_tot : Nat)
    (hlen : poly_i.length = 2 * k_tot) (hk_lt63 : 2 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (hnew_bnd : newBuf.toNat + 2 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (R : SepProp),
      k + (rem + 1) = k_tot →
      IRReaches spqrPolyEncFromPbIR callees ab post 49
        [.i64 outPtr, .i64 pbPtr, .i64 x22, .i64 x28, .i64 x20, .i64 x24]
        (ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (poly_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 824#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsToU64 (ab 0 + 840#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full
            (gf16ListLeBytes (bytesToGF16Val (poly_i.drop (2 * k)))) ∗ R)
        tailPost →
      IRReaches spqrPolyEncFromPbIR callees ab post 46
        [.i64 (BitVec.ofNat 64 (2 * k)), .i64 (BitVec.ofNat 64 (2 * k_tot)),
         .i64 (BitVec.ofNat 64 (k + 1)), .i64 srcBuf, .i64 newBuf,
         .i64 outPtr, .i64 pbPtr, .i64 x22, .i64 x28, .i64 x20, .i64 x24]
        (ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (poly_i.drop (2 * k)) ∗
          ptsToU64 (ab 0 + 824#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsToU64 (ab 0 + 840#64) .full lenWord ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) (2 * (rem + 1)) ∗ R)
        tailPost
  | rem, k, lenWord, R, hkr, hcont => by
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
        rw [gf16ListLeBytes_length, bytesToGF16Val_length rest (by have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega)]; have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; omega
      rw [hgf_eq, ptsTo_append (by rw [show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl, hrl]; omega), show (leBytes16 (u16FromBeBytes b0 b1)).length = 2 from rfl,
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have h824 : ab 0 + 856#64 + 0xffffffffffffffe0#64 = ab 0 + 824#64 := by rw [BitVec.add_assoc]; rfl
    have h840 : ab 0 + 856#64 + 0xfffffffffffffff0#64 = ab 0 + 840#64 := by rw [BitVec.add_assoc]; rfl
    ir_enter
    ir_branch_bv hcs1
    · exfalso; simp only [decide_eq_true_eq] at hcs1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hcs1; omega
    · rw [hsrc_split, hdst_split]
      ir_enter; ir_steps
      ir_branch_bv hne
      · ir_enter; ir_steps
        rw [show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) by
              rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1,
          show BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 (k + 1 + 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
          leBytes16_rev16_be]
        ir_branch_bv hdone
        · cases rem with
          | zero =>
            have hk1 : k + 1 = k_tot := by omega
            have hrest_nil : rest = [] := by
              have := congrArg List.length hdrop_eq; simp [hdrop_len] at this; exact this
            rw [hk1]
            exact VDec.IR.IRReaches.conseq (by
              rw [hrest_nil, show bytesToGF16Val [] = [] from rfl, gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp] at hdst_merge
              rw [hrest_nil, ptsTo_nil, sepConj_emp] at hsrc_split
              rw [hrest_nil, ptsTo_nil, emp_sepConj, ptsToUninit_zero, emp_sepConj]
              rw [← hsrc_split, ← hdst_merge]; sep_perm) hcont
          | succ r' =>
            exfalso; simp only [decide_eq_true_eq] at hdone
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdone; omega
        · cases rem with
          | zero =>
            exfalso; simp only [decide_eq_false_iff_not] at hdone
            exact hdone (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
          | succ r' =>
            have hih := enc_polys_inner_ir (callees := callees) (ab := ab) (post := post) (tailPost := tailPost)
              srcBuf newBuf outPtr pbPtr x22 x28 x20 x24 poly_i k_tot
              hlen hk_lt63 hsrc_bnd hnew_bnd r' (k + 1) (BitVec.ofNat 64 (k + 1))
              (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (b1 ++ b0) ∗
                ptsTo (newBuf + BitVec.ofNat 64 (2 * k)) .full (leBytes16 (u16FromBeBytes b0 b1)) ∗ R)
              (by omega) ?_
            · exact VDec.IR.IRReaches.conseq (by rw [← hrest_eq]; sep_perm) hih
            · exact VDec.IR.IRReaches.conseq (by rw [← hrest_eq, hsrc_split, ← hdst_merge]; sep_perm) hcont
      · exfalso; simp only [bne_eq_false_iff_eq] at hne
        have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hsub] at hne
        have ht := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega

private theorem enc_polys_b49_b50_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (outPtr pbPtr polysOuterBuf : BitVec 64) (i capLen oldCap : Nat) (newBuf : BitVec 64)
    (scr32 : List (BitVec 8)) (R : SepProp)
    (hcap_lt : capLen + 1 < 2 ^ 64) (_hi_lt : i < 16)
    (hscr32 : scr32.length = 32) :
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
    ((BitVec.ofNat 64 oldCap == 0#64) = true →
      IRReaches spqrPolyEncFromPbIR callees ab post 40
        [.i64 (BitVec.ofNat 64 (i * 24) + 24#64), .i64 (BitVec.ofNat 64 i + 1#64),
         .i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)),
         .i64 (BitVec.ofNat 64 capLen),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8)),
         .i64 pbPtr, .i64 polysOuterBuf, .i64 outPtr]
        (ptsTo (ab 0 + 792#64) .full s4 ∗ ptsTo (ab 0 + 824#64) .full hdrBs ∗
          ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R)
        tailPost) →
    ((BitVec.ofNat 64 oldCap == 0#64) = false →
      IRReaches spqrPolyEncFromPbIR callees ab post 51
        [.i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)), .i64 (BitVec.ofNat 64 oldCap),
         .i64 (BitVec.ofNat 64 (i * 24) + 24#64), .i64 (BitVec.ofNat 64 i + 1#64),
         .i64 (BitVec.ofNat 64 capLen),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8)),
         .i64 pbPtr, .i64 polysOuterBuf, .i64 outPtr]
        (ptsTo (ab 0 + 792#64) .full s4 ∗ ptsTo (ab 0 + 824#64) .full hdrBs ∗
          ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R)
        tailPost) →
    IRReaches spqrPolyEncFromPbIR callees ab post 49
      [.i64 outPtr, .i64 pbPtr, .i64 (BitVec.ofNat 64 i),
       .i64 (BitVec.ofNat 64 (i * 24) + 24#64), .i64 (BitVec.ofNat 64 i + 1#64),
       .i64 polysOuterBuf]
      (ptsTo (ab 0 + 792#64) .full scr32 ∗
        ptsTo (ab 0 + 824#64) .full hdrBs ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗ R)
      tailPost := by
  intro hdrBs b8 w9 w16 s1 s2 ws2_0 ws2_7 s3 s4 h0 hne0
  have hhdr_len : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
  have hs1_len : s1.length = 32 := (writeSlice_length (by rw [hscr32]; simp)).trans hscr32
  have hs2_len : s2.length = 32 := (writeSlice_length (by rw [hs1_len]; simp)).trans hs1_len
  have hs3_len : s3.length = 32 := (writeSlice_length (by rw [hs2_len]; simp)).trans hs2_len
  ir_enter
  refine VDec.IR.wpOps_load64_slice (base := ab 0 + 824#64) (dq := .full) (fullBs := hdrBs) (off := 0)
    (v := BitVec.ofNat 64 capLen) (hent := by sep_perm) (haddr := by simp) (hbnd := by omega)
    (hslice := by
      dsimp only [hdrBs]; unfold readSlice
      rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]) ?_
  ir_steps
  ir_branch_bv heq_err
  · exfalso; simp only [beq_iff_eq] at heq_err
    have ht := congrArg BitVec.toNat heq_err
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    change capLen + 1 = 0 at ht; omega
  · have hb8_eq : (List.take 1 (List.drop 8 hdrBs)).headD 0#8 = b8 := by
      have h1 : (readSlice hdrBs 8 1).length = 1 := readSlice_length (by omega)
      have h2 : readSlice hdrBs 8 1 = [b8] := by
        refine List.ext_getElem (by rw [h1]; rfl) fun k hk _ => ?_
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      change (readSlice hdrBs 8 1).headD 0#8 = b8
      rw [h2]; rfl
    have hs2_merge :
        (ptsTo (ab 0 + 792#64) .full (List.take 7 (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 9 hdrBs)) 0))) ∗
          ptsToU64 (ab 0 + BitVec.ofInt 64 792 + 7#64) .full (word64OfBytesLE (List.drop 16 hdrBs) 0) ∗
          ptsTo (ab 0 + 807#64) .full (List.drop 7 (List.drop 8 scr32))) =
        ptsTo (ab 0 + 792#64) .full s2 := by
      have hs2_bytes : List.take 7 (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 9 hdrBs)) 0)) ++
          leBytes64 (word64OfBytesLE (List.drop 16 hdrBs) 0) ++ List.drop 7 (List.drop 8 scr32) = s2 := by
        have hw16_eq : List.drop 16 hdrBs = readSlice hdrBs 16 8 := by
          unfold readSlice; rw [List.take_of_length_le (by simp [hhdr_len])]
        have hl1 : (leBytes64 w9).length = 8 := by simp
        have hl2 : (leBytes64 w16).length = 8 := by simp
        rw [hw16_eq]
        change List.take 7 (leBytes64 w9) ++ leBytes64 w16 ++ List.drop 7 (List.drop 8 scr32) = s2
        refine List.ext_getElem (by simp [hscr32, hs2_len]) fun idx hidx _ => ?_
        rw [getElem_writeSlice (bs := s1) (patch := leBytes64 w16) (off := 7) (by rw [hs1_len]; simp) (by omega)]
        by_cases h7 : idx < 7
        · simp only [h7, ↓reduceDIte]
          rw [getElem_writeSlice (bs := scr32) (patch := leBytes64 w9) (off := 0) (by rw [hscr32]; simp) (by omega)]
          simp only [Nat.not_lt_zero, ↓reduceDIte, show idx < 0 + (leBytes64 w9).length by omega, Nat.sub_zero]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
        · by_cases h15 : idx < 7 + (leBytes64 w16).length
          · simp only [h7, h15, ↓reduceDIte]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [hl1]
          · simp only [h7, h15, ↓reduceDIte]
            rw [getElem_writeSlice (bs := scr32) (patch := leBytes64 w9) (off := 0) (by rw [hscr32]; simp) (by omega)]
            simp only [Nat.not_lt_zero, ↓reduceDIte, show ¬ idx < 0 + (leBytes64 w9).length by omega]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_take, AtomSep.Pure.leBytes64_length, List.getElem_drop]
            congr 1; omega
      rw [← hs2_bytes, ptsTo_append (by simp [hscr32]), ptsTo_append (by simp)]
      unfold ptsToU64
      simp only [List.length_append, List.length_take, AtomSep.Pure.leBytes64_length,
        show min 7 8 = 7 from rfl, show 7 + 8 = 15 from rfl,
        show ab 0 + 792#64 + BitVec.ofNat 64 7 = ab 0 + BitVec.ofInt 64 792 + 7#64 from rfl,
        show ab 0 + 792#64 + BitVec.ofNat 64 15 = ab 0 + 807#64 by rw [BitVec.add_assoc]; rfl]
      rw [sepConj_assoc]
    rw [hb8_eq]; ir_sep_rw [hs2_merge]
    ir_enter
    refine VDec.IR.wpOps_load64_slice (base := ab 0 + 792#64) (dq := .full) (fullBs := s2) (off := 7) (v := ws2_7)
      (hent := by sep_perm) (haddr := by simp) (hbnd := by omega)
      (hslice := (leBytes64_w64_slice (bs := s2) (off := 7) (by omega)).symm) ?_
    ir_steps
    rw [show ab 0 + BitVec.ofInt 64 408 + BitVec.ofNat 64 i * BitVec.zeroExtend 64 (24#32 : BitVec 32) =
          ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) by
          congr 1; simp [BitVec.ofNat_mul]]
    ir_steps
    have hs4_merge :
        (ptsTo (ab 0 + 792#64) .full (List.take 16 s2) ∗
          ptsTo (ab 0 + BitVec.ofInt 64 856 + 18446744073709551568#64) .full
            (List.take 7 (leBytes64 (word64OfBytesLE (List.take 8 s2) 0))) ∗
          ptsToU64 (ab 0 + BitVec.ofInt 64 792 + 23#64) .full ws2_7 ∗
          ptsTo (ab 0 + 823#64) .full (List.drop 7 (List.drop 24 s2))) =
        ptsTo (ab 0 + 792#64) .full s4 := by
      have hs4_bytes : List.take 16 s2 ++
          List.take 7 (leBytes64 (word64OfBytesLE (List.take 8 s2) 0)) ++
          leBytes64 ws2_7 ++ List.drop 7 (List.drop 24 s2) = s4 := by
        have hs4_len : s4.length = 32 := (writeSlice_length (by rw [hs3_len]; simp)).trans hs3_len
        have hws2_0_eq : List.take 8 s2 = readSlice s2 0 8 := by unfold readSlice; simp
        have hl0 : (leBytes64 ws2_0).length = 8 := by simp
        have hl7 : (leBytes64 ws2_7).length = 8 := by simp
        rw [hws2_0_eq]
        change List.take 16 s2 ++ List.take 7 (leBytes64 ws2_0) ++ leBytes64 ws2_7 ++ List.drop 7 (List.drop 24 s2) = s4
        refine List.ext_getElem (by simp [hs2_len, hs4_len]) fun idx hidx _ => ?_
        have hidx32 : idx < 32 := by simp [hs2_len] at hidx; exact hidx
        rw [getElem_writeSlice (bs := s3) (patch := leBytes64 ws2_7) (off := 23) (by rw [hs3_len]; simp) (by omega)]
        by_cases h23 : idx < 23
        · simp only [h23, ↓reduceDIte]
          rw [getElem_writeSlice (bs := s2) (patch := leBytes64 ws2_0) (off := 16) (by rw [hs2_len]; simp) (by omega)]
          by_cases h16 : idx < 16
          · simp only [h16, ↓reduceDIte]
            rw [List.getElem_append_left (by simp [hs2_len]; omega),
              List.getElem_append_left (by simp [hs2_len]; omega),
              List.getElem_append_left (by simp [hs2_len]; omega), List.getElem_take]
          · simp only [h16, show idx < 16 + (leBytes64 ws2_0).length by omega, ↓reduceDIte]
            rw [List.getElem_append_left (by simp [hs2_len]; omega),
              List.getElem_append_left (by simp [hs2_len]; omega),
              List.getElem_append_right (by simp [hs2_len]; omega)]
            simp [hs2_len, List.getElem_take]
        · by_cases h31 : idx < 23 + (leBytes64 ws2_7).length
          · simp only [h23, h31, ↓reduceDIte]
            rw [List.getElem_append_left (by simp [hs2_len]; omega),
              List.getElem_append_right (by simp [hs2_len]; omega)]
            simp [hs2_len]
          · simp only [h23, h31, ↓reduceDIte]
            rw [getElem_writeSlice (bs := s2) (patch := leBytes64 ws2_0) (off := 16) (by rw [hs2_len]; simp) (by omega)]
            simp only [show ¬ idx < 16 by omega, show ¬ idx < 16 + (leBytes64 ws2_0).length by omega, ↓reduceDIte]
            rw [List.getElem_append_right (by simp [hs2_len]; omega)]
            simp only [List.length_append, List.length_take, hs2_len, AtomSep.Pure.leBytes64_length, List.getElem_drop]
            congr 1; omega
      rw [← hs4_bytes, ptsTo_append (by simp [hs2_len]), ptsTo_append (by simp [hs2_len]), ptsTo_append (by simp [hs2_len])]
      unfold ptsToU64
      simp only [List.length_append, List.length_take, hs2_len, AtomSep.Pure.leBytes64_length,
        show min 16 32 = 16 from rfl, show min 7 8 = 7 from rfl, show 16 + 7 = 23 from rfl, show 23 + 8 = 31 from rfl,
        show ab 0 + 792#64 + BitVec.ofNat 64 16 = ab 0 + BitVec.ofInt 64 856 + 18446744073709551568#64 by bv_solve,
        show ab 0 + 792#64 + BitVec.ofNat 64 23 = ab 0 + BitVec.ofInt 64 792 + 23#64 by bv_solve,
        show ab 0 + 792#64 + BitVec.ofNat 64 31 = ab 0 + 823#64 by bv_solve]
      rw [sepConj_assoc, sepConj_assoc]
    ir_branch_bv hold0
    · refine VDec.IR.IRReaches.conseq ?_ (h0 hold0)
      rw [← hs4_merge]; sep_perm
    · refine VDec.IR.IRReaches.conseq ?_ (hne0 hold0)
      rw [← hs4_merge]; sep_perm

private theorem enc_polys_b40_write_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (outPtr pbPtr polysOuterBuf : BitVec 64) (i capLen : Nat) (newBuf : BitVec 64)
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
    ((BitVec.ofNat 64 (i * 24) + 24#64 == 384#64) = true →
      IRReaches spqrPolyEncFromPbIR callees ab post 57 [.i64 pbPtr, .i64 outPtr]
        (ptsTo (ab 0 + 792#64) .full s4 ∗
          ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗ R) tailPost) →
    ((BitVec.ofNat 64 (i * 24) + 24#64 == 384#64) = false →
      IRReaches spqrPolyEncFromPbIR callees ab post 41
        [.i64 polysOuterBuf, .i64 (BitVec.ofNat 64 (i * 24) + 24#64),
         .i64 outPtr, .i64 pbPtr, .i64 (BitVec.ofNat 64 i + 1#64)]
        (ptsTo (ab 0 + 792#64) .full s4 ∗
          ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗ R) tailPost) →
    IRReaches spqrPolyEncFromPbIR callees ab post 40
      [.i64 (BitVec.ofNat 64 (i * 24) + 24#64), .i64 (BitVec.ofNat 64 i + 1#64),
       .i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)),
       .i64 (BitVec.ofNat 64 capLen),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8)),
       .i64 pbPtr, .i64 polysOuterBuf, .i64 outPtr]
      (ptsTo (ab 0 + 792#64) .full s4 ∗
        ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 ∗ R)
      tailPost := by
  intro hdrBs b8 w9 w16 s1 s2 ws2_0 ws2_7 s3 s4 hdone hloop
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
  ir_enter
  refine VDec.IR.wpOps_load64_slice (base := ab 0 + 792#64) (dq := .full) (fullBs := s4) (off := 16) (v := ws4_16)
    (hent := by sep_perm)
    (haddr := by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1) (hbnd := by omega)
    (hslice := (leBytes64_w64_slice (bs := s4) (off := 16) (by omega)).symm) ?_
  ir_steps
  have hd4_merge :
      (ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (leBytes64 (BitVec.ofNat 64 capLen)) ∗
        ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full [b8] ∗
        ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 9#64) .full (List.take 7 (leBytes64 ws4_16)) ∗
        ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full ws4_23) =
      ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full d4 := by
    have hd4_bytes : leBytes64 (BitVec.ofNat 64 capLen) ++ [b8] ++ List.take 7 (leBytes64 ws4_16) ++
        leBytes64 ws4_23 = d4 := by
      have hd4_len : d4.length = 24 := (writeSlice_length (by rw [hd3_len]; simp)).trans hd3_len
      refine List.ext_getElem (by simp [hd4_len]) fun idx hidx _ => ?_
      rw [getElem_writeSlice (bs := d3) (patch := leBytes64 ws4_23) (off := 16) (by rw [hd3_len]; simp) (by omega)]
      by_cases h16 : idx < 16
      · simp only [h16, ↓reduceDIte]
        rw [getElem_writeSlice (bs := d2) (patch := leBytes64 ws4_16) (off := 9) (by rw [hd2_len]; simp) (by omega)]
        by_cases h9 : idx < 9
        · simp only [h9, ↓reduceDIte]
          rw [getElem_writeSlice (bs := d1) (patch := [b8]) (off := 8) (by rw [hd1_len]; simp) (by omega)]
          by_cases h8 : idx < 8
          · simp only [h8, ↓reduceDIte]
            rw [getElem_writeSlice (bs := oldSlot24) (patch := leBytes64 (BitVec.ofNat 64 capLen)) (off := 0) (by rw [hold24]; simp) (by omega)]
            simp only [Nat.not_lt_zero, ↓reduceDIte, show idx < 0 + (leBytes64 (BitVec.ofNat 64 capLen)).length by simp; omega, Nat.sub_zero]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
          · have hidx8 : idx = 8 := by omega
            subst hidx8
            simp only [Nat.lt_irrefl, ↓reduceDIte, show 8 < 8 + [b8].length by simp, Nat.sub_self]
            rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
              List.getElem_append_right (by simp)]
            simp
        · simp only [h9, show idx < 9 + (leBytes64 ws4_16).length by simp; omega, ↓reduceDIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [List.getElem_take]
      · simp only [h16, show idx < 16 + (leBytes64 ws4_23).length by simp; omega, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp
    rw [← hd4_bytes, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    unfold ptsToU64
    simp only [List.length_append, List.length_take, List.length_singleton, AtomSep.Pure.leBytes64_length,
      show min 7 8 = 7 from rfl, show 8 + 1 = 9 from rfl, show 9 + 7 = 16 from rfl]
    rw [sepConj_assoc, sepConj_assoc]
  have hd4_eq : d4 = hdrBs := hshuf.2
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8)) = b8 by bv_solve]
  ir_branch_bv heq384
  · refine VDec.IR.IRReaches.conseq ?_ (hdone heq384)
    rw [← hd4_eq, ← hd4_merge]; sep_perm
  · refine VDec.IR.IRReaches.conseq ?_ (hloop heq384)
    rw [← hd4_eq, ← hd4_merge]; sep_perm

set_option maxHeartbeats 400000 in
private theorem enc_polys_outer_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr polysOuterBuf : BitVec 64) (pb : ProtoPolynomialEncoder)
    (pbRest : SepProp) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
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
      IRReaches spqrPolyEncFromPbIR
        (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 41
        [.i64 polysOuterBuf, .i64 (BitVec.ofNat 64 (i * 24)), .i64 outPtr, .i64 pbPtr,
         .i64 (BitVec.ofNat 64 i)]
        (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
          PolySliceOwn Block (ab 0 + 408#64) .full acc ∗
          PolySliceOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
            (List.replicate (rem + 1) { coefficients := [] }) ∗
          ptsToUninit (ab 0 + 792#64) 64 ∗ ptsToUninit outPtr 0x190 ∗
          ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
          SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
          SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full restPolys ∗
          pbRest ∗ Heap remP remS)
        (fun rv => match rv with
          | [] => PolyEncoderResTag64Own Block outPtr
              ((decodePbPolysVal restPolys).map fun tl => { idx := pb.idx, s := .polys (acc ++ tl) }) ∗
              ptsToUninit pbPtr 0x38 ∗
              Heap (physAvail - encFromPbExactCost allocPhys pb)
                (slotsAvail - encFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
  | rem, i, acc, restPolys, remP, remS, hir, hacc_len, hpb_split, hp_le, hs_le, hp_ge, hs_ge => by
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
    have hpolys16_flat : (PolySliceOwn Block (ab 0 + 408#64) .full acc ∗
        PolySliceOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
          (List.replicate (rem + 1) { coefficients := [] })) ⊢
        FlatVecSliceOwn Block 2 2 (ab 0 + 408#64)
          ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map fun (p : Poly) => gf16ListLeBytes p.coefficients) := by
      rw [← polySliceOwn_eq_flatVecSliceOwn, polySliceOwn_append, hacc_len]; exact Entails.rfl
    dsimp only [SpqrByteVecSliceOwn]
    rw [bv_add_ofNat_add polysOuterBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
    refine VDec.IR.IRReaches.conseq
      (by sep_perm : _ ⊢ SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inCap => ?_
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inBuf => ?_
    rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ => ?_
    simp only [↓reduceIte]
    have hrepack_in : (ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
        ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 poly_i.length) ∗
        (if inCap = 0 then emp else ptsTo inBuf .full poly_i ∗
          (ptsToUninit (inBuf + BitVec.ofNat 64 poly_i.length) (inCap - poly_i.length) ∗ Block inBuf inCap))) ⊢
        SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ inCap); refine Entails.trans ?_ (sepExists_intro _ inBuf)
      exact pure_sepConj_intro_left ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ (by simp only [↓reduceIte]; sep_cancel)
    ir_enter; ir_steps
    ir_branch_bv hlen0
    · -- Empty poly -> B54 error!
      have hnil : poly_i = [] := by
        have := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact List.eq_nil_of_length_eq_zero this
      have hdec_err : ((decodePbPolysVal (poly_i :: tailPolys)).map fun tl =>
          ({ idx := pb.idx, s := .polys (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
        unfold decodePbPolysVal; simp [hnil]; rfl
      rw [hdec_err]
      refine VDec.IR.IRReaches.conseq ?_
        (enc_b54_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
          outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map fun (p : Poly) => gf16ListLeBytes p.coefficients)
          physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
          hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)))
      sep_rw [hpolys16_flat, hrepack_in, hrepack_cur]; sep_perm
    · ir_enter
      ir_branch_bv hodd
      · -- Odd length -> B54 error!
        have hodd_nat : poly_i.length % 2 = 1 := by
          rw [getLsbD0_ofNat64] at hodd; simpa using hodd
        have hdec_err : ((decodePbPolysVal (poly_i :: tailPolys)).map fun tl =>
            ({ idx := pb.idx, s := .polys (acc ++ tl) } : PolyEncoder)) = .error .serializationInvalid := by
          unfold decodePbPolysVal; simp [hodd_nat]; rfl
        rw [hdec_err]
        refine VDec.IR.IRReaches.conseq ?_
          (enc_b54_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
            outPtr pbPtr pb ((acc ++ List.replicate (rem + 1) ({ coefficients := [] } : Poly)).map fun (p : Poly) => gf16ListLeBytes p.coefficients)
            physAvail slotsAvail remP remS hab_bnd hout_bnd (by simp [hacc_len]; omega)
            hHeapMono (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)))
        sep_rw [hpolys16_flat, hrepack_in, hrepack_cur]; sep_perm
      · -- Non-empty even length -> B43 (shim + alloc(len, 2)) -> B44 -> inner -> B49 -> B50 -> B51 -> B40
        have hpoly_pos : 0 < poly_i.length := by
          by_contra h0
          have h0' : poly_i.length = 0 := by omega
          rw [h0'] at hlen0; exact absurd hlen0 (by decide)
        have heven : poly_i.length % 2 = 0 := by
          rw [getLsbD0_ofNat64] at hodd; simp at hodd; omega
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
        ir_enter; ir_steps
        ir_call rustNoAllocShimSpec
        · ir_steps
          ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, remP, remS, allocSN,
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  show (BitVec.zeroExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl]
                exact ⟨by omega, hmax_i, by decide, by omega,
                  by simp [hopt_p] at hp_le; omega, by simp [hopt_s] at hs_le; omega⟩) with newBuf
          refine VDec.IR.wpOps_pure_left fun ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩ => ?_
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnew_bnd ⊢
          ir_steps
          ir_branch_bv hnull
          · exfalso; exact hnew_ne (beq_iff_eq.mp hnull)
          · -- B44: setup ab+824..848 = (cap=k_tot, ptr=newBuf, len=0), enter inner loop B46!
            have hscr_split : ptsToUninit (ab 0 + 792#64) 64 =
                (ptsToUninit (ab 0 + 792#64) 32 ∗ ptsToUninit (ab 0 + 824#64) 16 ∗
                  ptsToUninit (ab 0 + 840#64) 8 ∗ ptsToUninit (ab 0 + 848#64) 8) := by
              change ptsToUninit (ab 0 + 792#64) (32 + (16 + (8 + 8))) = _
              rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                show ab 0 + 792#64 + 32#64 = ab 0 + 824#64 by rw [BitVec.add_assoc]; rfl,
                show ab 0 + 824#64 + 16#64 = ab 0 + 840#64 by rw [BitVec.add_assoc]; rfl,
                show ab 0 + 840#64 + 8#64 = ab 0 + 848#64 by rw [BitVec.add_assoc]; rfl]
            have hlsr : (BitVec.ofNat 64 poly_i.length) >>> 1 = BitVec.ofNat 64 (poly_i.length / 2) := by
              conv_lhs => rw [hlen_eq]
              exact lsr1_eq_half (by omega)
            rw [hscr_split]
            ir_enter; ir_steps
            rw [hlsr, show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
            have hktot_pos : 0 < poly_i.length / 2 := by omega
            have hlen_bv : BitVec.ofNat 64 poly_i.length = BitVec.ofNat 64 (2 * (poly_i.length / 2)) := by
              congr 1
            rw [hlen_bv]
            refine VDec.IR.IRReaches.conseq ?_
              (enc_polys_inner_ir inBuf newBuf outPtr pbPtr (BitVec.ofNat 64 i)
                (BitVec.ofNat 64 (i * 24) + 24#64) (BitVec.ofNat 64 i + 1#64) polysOuterBuf
                poly_i (poly_i.length / 2) hlen_eq (by omega) (by omega) (by omega)
                (poly_i.length / 2 - 1) 0 0#64
                (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
                  PolySliceOwn Block (ab 0 + 408#64) .full acc ∗
                  PolySliceOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
                    (List.replicate (rem + 1) { coefficients := [] }) ∗
                  ptsToUninit (ab 0 + 792#64) 32 ∗ ptsToU64 (ab 0 + 824#64 + 8#64) .full newBuf ∗
                  ptsToUninit (ab 0 + 848#64) 8 ∗ Block newBuf poly_i.length ∗
                  ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                  SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
                  ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
                  ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
                  ptsToU64 (polysOuterBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 poly_i.length) ∗
                  ptsToUninit (inBuf + BitVec.ofNat 64 poly_i.length) (inCap - poly_i.length) ∗
                  Block inBuf inCap ∗
                  SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys ∗
                  pbRest ∗ Heap (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length))
                (by omega) ?_)
            · simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero,
                show 2 * (poly_i.length / 2 - 1 + 1) = poly_i.length by omega,
                show 2 * (poly_i.length / 2) = poly_i.length by omega]
              sep_perm
            · -- B49 -> B50 -> B51 -> B40 (unaligned 24-byte header shuffle + dealloc old Cap1Buf!)
              simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero]
              let hdrBs := leBytes64 (BitVec.ofNat 64 (poly_i.length / 2)) ++
                leBytes64 newBuf ++ leBytes64 (BitVec.ofNat 64 (poly_i.length / 2))
              have hhdr_len : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
              have hhdr_merge : (ptsToU64 (ab 0 + 824#64) .full (BitVec.ofNat 64 (poly_i.length / 2)) ∗
                  ptsToU64 (ab 0 + 824#64 + 8#64) .full newBuf ∗
                  ptsToU64 (ab 0 + 840#64) .full (BitVec.ofNat 64 (poly_i.length / 2))) =
                  ptsTo (ab 0 + 824#64) .full hdrBs := by
                dsimp only [hdrBs]; unfold ptsToU64
                rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                  ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                  show ab 0 + 824#64 + 8#64 + 8#64 = ab 0 + 840#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (VDec.IR.IRReaches.materialize_uninit (ab 0 + 792#64) 32 fun scr32 hscr32 => ?_)
              -- Unpack old PolyOwn at slot i
              dsimp only [List.replicate_succ, PolySliceOwn]
              rw [bv_add_ofNat_add (ab 0 + 408#64) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
              refine VDec.IR.IRReaches.conseq
                (by sep_perm : _ ⊢ PolyOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full { coefficients := [] } ∗ _) ?_
              unfold PolyOwn SpqrFlatVecOwn
              rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun oldCap => ?_
              rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun oldBuf => ?_
              dsimp only; rw [sepConj_assoc]
              refine VDec.IR.IRReaches.pure_left fun ⟨hslot24, _, hold_le, hold_cap63, hold_req63, hold_ne, hold_al, hold_bnd⟩ => ?_
              simp only [↓reduceIte]
              let oldSlot24 := leBytes64 (BitVec.ofNat 64 oldCap) ++ leBytes64 oldBuf ++
                leBytes64 (BitVec.ofNat 64 ((gf16ListLeBytes []).length / 2))
              have hold24_len : oldSlot24.length = 24 := by dsimp only [oldSlot24]; simp
              have hshuf := polys_hdr_shuffle_eq (BitVec.ofNat 64 (poly_i.length / 2)) newBuf
                (BitVec.ofNat 64 (poly_i.length / 2)) scr32 oldSlot24 hscr32 hold24_len
              have hmerge_old : (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 oldCap) ∗
                  ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full oldBuf ∗
                  ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full
                    (BitVec.ofNat 64 ((gf16ListLeBytes []).length / 2))) =
                  ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 := by
                dsimp only [oldSlot24]; unfold ptsToU64
                rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                  ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                  show ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64 + 8#64 =
                    ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64 by rw [BitVec.add_assoc]; rfl]
              let s1 := writeSlice scr32 0 (leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0))
              let s2 := writeSlice s1 7 (leBytes64 (word64OfBytesLE (readSlice hdrBs 16 8) 0))
              let s3 := writeSlice s2 16 (leBytes64 (word64OfBytesLE (readSlice s2 0 8) 0))
              let s4 := writeSlice s3 23 (leBytes64 (word64OfBytesLE (readSlice s2 7 8) 0))
              have hs4_len : s4.length = 32 := by dsimp only [s4, s3, s2, s1, hdrBs]; exact hshuf.1
              have hrepack_new : (ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs ∗
                  ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val poly_i)) ∗
                  Block newBuf poly_i.length) ⊢
                  PolyOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
                    { coefficients := bytesToGF16Val poly_i } := by
                have hgl : (gf16ListLeBytes (bytesToGF16Val poly_i)).length = poly_i.length := by
                  rw [gf16ListLeBytes_length, bytesToGF16Val_length poly_i heven]; omega
                have hsplit_h : ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full hdrBs =
                    (ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 (poly_i.length / 2)) ∗
                      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64) .full newBuf ∗
                      ptsToU64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 (poly_i.length / 2))) := by
                  dsimp only [hdrBs]; unfold ptsToU64
                  rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                    ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
                    show ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 8#64 + 8#64 =
                      ab 0 + 408#64 + BitVec.ofNat 64 (i * 24) + 16#64 by rw [BitVec.add_assoc]; rfl]
                rw [hsplit_h]; unfold PolyOwn SpqrFlatVecOwn
                refine Entails.trans ?_ (sepExists_intro _ (poly_i.length / 2))
                refine Entails.trans ?_ (sepExists_intro _ newBuf)
                simp only [hgl, show poly_i.length / 2 ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
                  Nat.zero_mul, ptsToUninit_zero, emp_sepConj,
                  show poly_i.length / 2 * 2 = poly_i.length by omega]
                exact pure_sepConj_intro_left ⟨hslot24, trivial, Nat.le_refl _, by omega, by omega,
                  hnew_ne, by omega, by omega⟩ (by sep_cancel)
              have hacc_append : (PolySliceOwn Block (ab 0 + 408#64) .full acc ∗
                  PolyOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full
                    { coefficients := bytesToGF16Val poly_i }) ⊢
                  PolySliceOwn Block (ab 0 + 408#64) .full (acc ++ [{ coefficients := bytesToGF16Val poly_i }]) := by
                rw [polySliceOwn_append, hacc_len]; dsimp only [PolySliceOwn]; rw [sepConj_emp]; exact Entails.rfl
              have hreclaim64 : (ptsTo (ab 0 + 792#64) .full s4 ∗
                  ptsTo (ab 0 + 824#64) .full hdrBs ∗ ptsToUninit (ab 0 + 848#64) 8) ⊢
                  |==> ptsToUninit (ab 0 + 792#64) 64 := by
                have hu32 : ptsTo (ab 0 + 792#64) .full s4 ⊢ |==> ptsToUninit (ab 0 + 792#64) 32 := by
                  simpa [hs4_len] using ptsTo_uninit_of_full (ab 0 + 792#64) s4
                have hu24 : ptsTo (ab 0 + 824#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 824#64) 24 := by
                  simpa [hhdr_len] using ptsTo_uninit_of_full (ab 0 + 824#64) hdrBs
                refine Entails.trans (sepConj_mono hu32 (sepConj_mono hu24 (bupd_intro _)))
                  (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
                    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
                rw [show ab 0 + 848#64 = ab 0 + 824#64 + 24#64 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64),
                  show ab 0 + 824#64 = ab 0 + 792#64 + 32#64 by rw [BitVec.add_assoc]; rfl,
                  ← ptsToUninit_add (by decide : 32 + 32 ≤ 2 ^ 64)]
                exact Entails.rfl
              have hfinish_b40 :
                  IRReaches spqrPolyEncFromPbIR
                    (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 40
                    [.i64 (BitVec.ofNat 64 (i * 24) + 24#64), .i64 (BitVec.ofNat 64 i + 1#64),
                     .i64 (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)),
                     .i64 (BitVec.ofNat 64 (poly_i.length / 2)),
                     .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32
                       ((readSlice hdrBs 8 1)[0]'(by rw [readSlice_length (by omega)]; decide)))),
                     .i64 pbPtr, .i64 polysOuterBuf, .i64 outPtr]
                    (ptsTo (ab 0 + 792#64) .full s4 ∗
                      ptsTo (ab 0 + 408#64 + BitVec.ofNat 64 (i * 24)) .full oldSlot24 ∗
                      (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 24 ∗
                        PolySliceOwn Block (ab 0 + 408#64) .full acc ∗
                        PolySliceOwn Block (ab 0 + 408#64 + BitVec.ofNat 64 ((i + 1) * 24)) .full
                          (List.replicate rem { coefficients := [] }) ∗
                        ptsTo (ab 0 + 824#64) .full hdrBs ∗ ptsToUninit (ab 0 + 848#64) 8 ∗
                        ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val poly_i)) ∗
                        Block newBuf poly_i.length ∗
                        ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                        SpqrByteVecSliceOwn Block polysOuterBuf .full (pb.polys.take i) ∗
                        SpqrByteVecOwn Block (polysOuterBuf + BitVec.ofNat 64 (i * 24)) .full poly_i ∗
                        SpqrByteVecSliceOwn Block (polysOuterBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPolys ∗
                        pbRest ∗ Heap (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length)))
                    (fun rv => match rv with
                      | [] => PolyEncoderResTag64Own Block outPtr
                          ((decodePbPolysVal tailPolys).map fun tl =>
                            { idx := pb.idx, s := .polys ((acc ++ [{ coefficients := bytesToGF16Val poly_i }]) ++ tl) }) ∗
                          ptsToUninit pbPtr 0x38 ∗
                          Heap (physAvail - encFromPbExactCost allocPhys pb)
                            (slotsAvail - encFromPbExactCost allocSlots pb)
                      | _ => ⌜False⌝) := by
                refine enc_polys_b40_write_ir outPtr pbPtr polysOuterBuf i (poly_i.length / 2) newBuf
                  scr32 oldSlot24 _ hscr32 hold24_len ?_ ?_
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
                    refine VDec.IR.IRReaches.bupd ?_
                      (enc_b57_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
                        outPtr pbPtr pb (acc ++ [{ coefficients := bytesToGF16Val poly_i }])
                        (SpqrByteVecSliceOwn Block polysOuterBuf .full pb.polys ∗ pbRest)
                        physAvail slotsAvail (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length)
                        hab_bnd hout_bnd (by simp [hacc_len]; omega)
                        (by sep_rw [hrepack_pb]; sep_perm) hHeapMono
                        (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega))
                    refine Entails.trans (by sep_rw [hrepack_new, hacc_append, Entails.of_eq hjoin_all]; sep_perm)
                      (Entails.trans (sepConj_mono hreclaim64 (bupd_intro _))
                        (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
                  | succ r' =>
                    exfalso; simp only [beq_iff_eq] at heq384
                    have h := congrArg BitVec.toNat heq384
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
                      show (384#64 : BitVec 64).toNat = 384 from rfl,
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
                    refine VDec.IR.IRReaches.bupd ?_
                      (enc_polys_outer_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
                        outPtr pbPtr polysOuterBuf pb pbRest physAvail slotsAvail hab_bnd hout_bnd hpb16 hmax
                        hrepack_pb hHeapMono r' (i + 1) (acc ++ [{ coefficients := bytesToGF16Val poly_i }])
                        tailPolys (remP - allocPhys poly_i.length) (remS - allocSlots poly_i.length)
                        (by omega) (by simp [hacc_len]) htake1
                        (by simp [hopt_p] at hp_le; omega) (by simp [hopt_s] at hs_le; omega)
                        (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega))
                    refine Entails.trans (by sep_rw [hrepack_new, hacc_append, Entails.of_eq hjoin_in]; sep_perm)
                      (Entails.trans (sepConj_mono hreclaim64 (bupd_intro _))
                        (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
              -- Step B49 -> B50 -> (B40 | B51 -> B40) via isolated shuffle helpers!
              ir_sep_rw [hhdr_merge]
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (enc_polys_b49_b50_ir outPtr pbPtr polysOuterBuf i (poly_i.length / 2) oldCap newBuf
                  scr32 _ (by omega) (by omega) hscr32 ?_ ?_)
              · intro hold0
                have hc0 : oldCap = 0 := (cap_ofNat64_eq_zero_iff hold_cap63).mp (beq_iff_eq.mp hold0)
                simp only [hc0, ↓reduceIte, emp_sepConj]
                exact VDec.IR.IRReaches.conseq (by rw [hc0] at hmerge_old; rw [← hmerge_old]; sep_rw [hrepack_in]; dsimp only [s4, s3, s2, s1, hdrBs]; sep_perm) hfinish_b40
              · intro hold0
                have hcne : oldCap ≠ 0 := fun h0 => by
                  rw [h0] at hold0; exact absurd hold0 (by decide)
                simp only [hcne, ↓reduceIte]
                ir_enter; ir_steps
                have hrecl_old := reclaim_flatVec_buf_gen Block (bufPtr := oldBuf)
                  (elemBytes := gf16ListLeBytes []) (cap := oldCap) (len := 0) (elemSize := 2)
                  rfl (Nat.zero_le _) hold_req63
                refine VDec.IR.wpOps_bupd (by
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo oldBuf .full _ ∗ _) ∗ _)
                    (Entails.trans (sepConj_mono hrecl_old (bupd_intro _))
                      (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))) ?_
                ir_udealloc Heap, Block, oldBuf, (oldCap * 2),
                  (remP - allocPhys poly_i.length), (remS - allocSlots poly_i.length), deallocSN,
                  (⟨rfl, hold_ne⟩)
                ir_steps
                exact VDec.IR.IRReaches.conseq (by rw [← hmerge_old]; sep_rw [hrepack_in]; dsimp only [s4, s3, s2, s1, hdrBs]; sep_perm) hfinish_b40

/-! ## 6. Top-Level `AbiCallOk` Theorems -/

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

private theorem liftFnAtom_abi_sound_alloca_tail_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : AtomSep.ObjLink.CodeAtom) (m : VDec.Lift.FnMachCFG) (hints : VDec.Lift.FnHints)
    (fn : VDec.IR.IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (entryBin : VDec.Lift.FnBlockInHint) (argCount retCount mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : VDec.Lift.checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = VDec.Lift.abiEntryLocs argCount)
    (hrets : hints.retRegs = VDec.Lift.abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs)
    (honly : VDec.Lift.OnlyArgsRets argCount retCount abiSpec)
    (hcallees : VDec.Lift.CalleeAbiEnvTail onExit atom pl ctx mcs
      (hints.layout.frameSize + mcs) m.symSigs callees m.sretSyms (symSimdSigs := m.symSimdSigs))
    (hok : VDec.IR.IRFnOkAlloca fn callees
      (VDec.Lift.abiCallSpec argCount retCount
        { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }))
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : VDec.Lift.FrameLayout).allAllocasNonNull = true)
    (hcallAddr : VDec.Lift.CalleeAddrOk onExit ctx mcs callees.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  let abiSpec' : AbiSpec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
  exact VDec.Lift.abiCallOk_conseq_ctx (spec := abiSpec') (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (VDec.Lift.liftFnAtom_sound_alloca_tail atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
      fn callees (VDec.Lift.abiCallSpec argCount retCount abiSpec') abiSpec' entryBin
      hctx (VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs hdec)
      (VDec.Lift.allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hcallees
      (VDec.Lift.fnAbiBridge_of_only hlocs hrets hstack ⟨fun rb => congrArg (ctx ∗ ·) (honly.pre_eq rb), honly.post_eq⟩ hret)
      hok halign hnonnull hcallAddr)

set_option hygiene false in
local macro "step_enc_alloc2" Heap:term "," Block:term "," maxReq:term "," aP:term "," aS:term ","
    aSN:term "," k:num "," pId:ident : tactic =>
  `(tactic| (
    ir_enter; ir_steps
    ir_call rustNoAllocShimSpec
    ir_steps
    ir_ualloc $Heap, $Block, $maxReq, $aP, $aS,
      (physAvail - $k * $aP 2), (slotsAvail - $k * $aS 2), $aSN,
      (by simp only [show (BitVec.zeroExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl]
          exact ⟨by decide, h2_max, by decide, by decide, by omega, by omega⟩) with $pId
    refine VDec.IR.wpOps_pure_left fun ⟨hne, hal16, _, hbnd2⟩ => ?_
    simp only [show (BitVec.zeroExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl,
      Nat.sub_sub,
      show $k * $aP 2 + $aP 2 = ($k + 1) * $aP 2 by omega,
      show $k * $aS 2 + $aS 2 = ($k + 1) * $aS 2 by omega] at hbnd2 ⊢
    have hbuf : (ptsToUninit $pId 2 ∗ $Block $pId 2) ⊢ Cap1Buf $Block $pId :=
      pure_sepConj_intro_left ⟨hne, hal16, hbnd2⟩ (by sep_cancel)
    ir_sep_apply hbuf
    ir_steps
    ir_branch_bv hnull
    · exfalso; exact hne (beq_iff_eq.mp hnull)))

private theorem storePair64_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]

private theorem enc_b3_init_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (outPtr pbPtr ptsBuf : BitVec 64) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64)
    (hcont : IRReaches spqrPolyEncFromPbIR callees ab post 4
      [.i64 0#64, .i64 24#64, .i64 ptsBuf, .i64 outPtr, .i64 pbPtr, .i64 2#64]
      (ptsToU64 (pbPtr + 8#64) .full ptsBuf ∗ ZeroHdr24SliceOwn (ab 0 + 408#64) 16 ∗ R) tailPost) :
    IRReaches spqrPolyEncFromPbIR callees ab post 3
      [.i64 pbPtr, .i64 outPtr]
      (ptsToU64 (pbPtr + 8#64) .full ptsBuf ∗ ptsToUninit (ab 0 + 408#64) 384 ∗ R) tailPost := by
  have hsplit : ptsToUninit (ab 0 + 408#64) 384 =
      UninitSizes (ab 0 + 408#64)
        [16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
         8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] :=
    uninit_to_sizes
      [16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
       8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] (ab 0 + 408#64) (by decide)
  rw [hsplit]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  ir_enter; ir_steps
  simp only [bv_add_ofNat_add, Nat.reduceAdd,
    show BitVec.zeroExtend 64 (2#32 : BitVec 32) = 2#64 from rfl,
    show BitVec.zeroExtend 64 (24#32 : BitVec 32) = 24#64 from rfl]
  have hb384 : (ab 0 + 408#64).toNat + 384 ≤ 2 ^ 64 := add_ofNat_bound (ptr := ab 0) (n1 := 408) (n2 := 384) (by omega)
  have hstep (n off : Nat) (ho : off + (n + 1) * 24 ≤ 384 := by decide) :=
    fold_zslice16 (ab 0 + 408#64) hb384 n off (by omega)
  simp only [bv_add_ofNat_add] at hstep
  have h0 : R ⊢ R ∗ ZeroHdr24SliceOwn (ab 0 + 792#64) 0 := by
    rw [show ZeroHdr24SliceOwn (ab 0 + 792#64) 0 = emp from rfl, sepConj_emp]; exact Entails.rfl
  ir_sep_apply h0
  ir_sep_apply (hstep 0 360)
  ir_sep_apply (hstep 1 336)
  ir_sep_apply (hstep 2 312)
  ir_sep_apply (hstep 3 288)
  ir_sep_apply (hstep 4 264)
  ir_sep_apply (hstep 5 240)
  ir_sep_apply (hstep 6 216)
  ir_sep_apply (hstep 7 192)
  ir_sep_apply (hstep 8 168)
  ir_sep_apply (hstep 9 144)
  ir_sep_apply (hstep 10 120)
  ir_sep_apply (hstep 11 96)
  ir_sep_apply (hstep 12 72)
  ir_sep_apply (hstep 13 48)
  ir_sep_apply (hstep 14 24)
  ir_sep_apply (hstep 15 0)
  exact VDec.IR.IRReaches.conseq (by sep_perm) hcont

set_option maxHeartbeats 400000 in
private theorem enc_b22_b39_init_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (outPtr pbPtr polysBuf : BitVec 64) (physAvail slotsAvail : Nat) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64)
    (h2_max : 2 ≤ maxReq)
    (hp16 : 16 * allocPhys 2 ≤ physAvail) (hs16 : 16 * allocSlots 2 ≤ slotsAvail)
    (hcont : IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 41
      [.i64 polysBuf, .i64 0#64, .i64 outPtr, .i64 pbPtr, .i64 0#64]
      (ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsToU64 (pbPtr + 0x20#64) .full polysBuf ∗
        PolySliceOwn Block (ab 0 + 408#64) .full (List.replicate 16 { coefficients := [] }) ∗
        Heap (physAvail - 16 * allocPhys 2) (slotsAvail - 16 * allocSlots 2) ∗ R) tailPost) :
    IRReaches spqrPolyEncFromPbIR
      (encFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 22
      [.i64 outPtr, .i64 pbPtr]
      (ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsToU64 (pbPtr + 0x20#64) .full polysBuf ∗
        ptsToUninit (ab 0 + 408#64) 384 ∗ Heap physAvail slotsAvail ∗ R) tailPost := by
  rw [show physAvail = physAvail - 0 * allocPhys 2 by omega,
    show slotsAvail = slotsAvail - 0 * allocSlots 2 by omega]
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 0, p0
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 1, p1
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 2, p2
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 3, p3
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 4, p4
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 5, p5
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 6, p6
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 7, p7
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 8, p8
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 9, p9
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 10, p10
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 11, p11
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 12, p12
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 13, p13
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 14, p14
  step_enc_alloc2 Heap, Block, maxReq, allocPhys, allocSlots, allocSN, 15, p15
  have hsplit : ptsToUninit (ab 0 + 408#64) 384 =
      UninitSizes (ab 0 + 408#64)
        [16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8,
         8, 8, 8, 16, 8, 8, 8, 8, 16, 8, 8] :=
    uninit_to_sizes
      [16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8,
       8, 8, 8, 16, 8, 8, 8, 8, 16, 8, 8] (ab 0 + 408#64) (by decide)
  rw [show (408 : BitVec 64) = 408#64 from rfl, hsplit]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  ir_enter; ir_steps
  simp only [encFromPbCalleeEnv, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    spqrPolyEncFromPbMachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero,
    AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero,
    show cst16_off180Atom.id = Generated.Spqr.cst16_off180AtomId from rfl]
  ir_steps
  ir_enter; ir_steps
  rw [show Generated.Spqr.cst16_off180AtomId = cst16_off180Atom.id from rfl,
    show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl]
  simp only [cst16_storeQ_split, BitVec.add_assoc,
    show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
  have h1 (n off : Nat) (p : BitVec 64) (ho : off + 24 ≤ 856 := by decide) :
      (ptsToU64 (ab 0 + BitVec.ofNat 64 off) .full 1#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 8)) .full p ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗ Cap1Buf Block p ∗
        PolySliceOwn Block (ab 0 + BitVec.ofNat 64 (off + 24)) .full (List.replicate n { coefficients := [] })) ⊢
        PolySliceOwn Block (ab 0 + BitVec.ofNat 64 off) .full (List.replicate (n + 1) { coefficients := [] }) := by
    dsimp only [List.replicate, PolySliceOwn]
    simp only [bv_add_ofNat_add]
    have hfp := fold_cap1_poly Block (ab 0 + BitVec.ofNat 64 off) p
      (add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := 24) (by omega))
    simp only [bv_add_ofNat_add] at hfp
    exact Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + BitVec.ofNat 64 off) .full 1#64 ∗ ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 8)) .full p ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (off + 16)) .full 0#64 ∗ Cap1Buf Block p) ∗
      PolySliceOwn Block (ab 0 + BitVec.ofNat 64 (off + 24)) .full (List.replicate n { coefficients := [] }))
      (sepConj_mono hfp Entails.rfl)
  have h0 : R ⊢ R ∗ PolySliceOwn Block (ab 0 + 792#64) .full (List.replicate 0 { coefficients := [] }) := by
    rw [show PolySliceOwn Block (ab 0 + 792#64) .full (List.replicate 0 { coefficients := [] }) = emp from rfl,
      sepConj_emp]; exact Entails.rfl
  ir_sep_apply h0
  ir_sep_apply (h1 0 768 p15)
  ir_sep_apply (h1 1 744 p14)
  ir_sep_apply (h1 2 720 p13)
  ir_sep_apply (h1 3 696 p12)
  ir_sep_apply (h1 4 672 p11)
  ir_sep_apply (h1 5 648 p10)
  ir_sep_apply (h1 6 624 p9)
  ir_sep_apply (h1 7 600 p8)
  ir_sep_apply (h1 8 576 p7)
  ir_sep_apply (h1 9 552 p6)
  ir_sep_apply (h1 10 528 p5)
  ir_sep_apply (h1 11 504 p4)
  ir_sep_apply (h1 12 480 p3)
  ir_sep_apply (h1 13 456 p2)
  ir_sep_apply (h1 14 432 p1)
  ir_sep_apply (h1 15 408 p0)
  exact VDec.IR.IRReaches.conseq (by sep_perm) hcont

public section

set_option maxHeartbeats 600000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  let mcs := Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)
  have hcallees : VDec.Lift.CalleeAbiEnvTail onExit polyEncoderFromPbAtom pl ctx mcs
      (spqrPolyEncFromPbHints.layout.frameSize + mcs)
      spqrPolyEncFromPbMachCFG.symSigs
      (encFromPbCalleeEnv pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        D.A.allocStackNeed D.A.freeStackNeed)
      spqrPolyEncFromPbMachCFG.sretSyms := by
    refine VDec.Lift.calleeAbiEnvTail_ofList fun i P hget => ?_
    match i with
    | 0 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets
        [0x130, 0x23c, 0x254, 0x26c, 0x284, 0x29c, 0x2b4, 0x2cc, 0x2e4, 0x2fc, 0x314, 0x32c,
         0x344, 0x35c, 0x374, 0x38c, 0x3a4, 0x4b4] rfl
        (fun off hoff => hpl.ven_enc_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨p, s', rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_max_left _ _, D.A.alloc_ok p s'⟩)).toTail
        (Nat.le_add_left _ _)
    | 1 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0x1d8, 0x57c] rfl
        (fun off hoff => hpl.ven_enc_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨_, req, p, s', ptrV, rfl, rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩,
              Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _),
              D.A.dealloc_noRefund_ok ptrV req p s'⟩)).toTail
        (Nat.le_add_left _ _)
    | 2 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets
        [0x124, 0x230, 0x248, 0x260, 0x278, 0x290, 0x2a8, 0x2c0, 0x2d8, 0x2f0, 0x308, 0x320,
         0x338, 0x350, 0x368, 0x380, 0x398, 0x4a8] rfl
        (fun off hoff => hpl.ven_enc_from_pb off (by revert off hoff; decide))
        (by rintro _ rfl
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, D.shim_ok⟩)).toTail
        (Nat.le_add_left _ _)
    | 3 => cases hget; exact VDec.Lift.calleeEntryOkTail_data
    | 4 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0x5f4, 0x618, 0x65c] rfl
        (fun off hoff => hpl.ven_enc_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨dq, srcBs, rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, D.memcpy_ok dq srcBs⟩)).toTail
        (Nat.le_add_left _ _)
    | 5 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_target_atOffsets [0x5c8, 0x640] rfl
        (fun off hoff => hpl.ven_enc_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨basePtr, bss, p, s', rfl⟩
            refine ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_max_right _ _, ?_⟩
            dsimp only [AtomSep.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
            exact drop_glue_poly16_unified_atom_ok D.A.Heap D.A.Block basePtr bss p s'
              D.A.freeStackNeed hpl.drop_pl hcode_p16 D.A.dealloc_noRefund_ok)).toTail
        (Nat.le_add_left _ _)
    | 6 =>
      cases hget
      have hnoC26 : ∀ r ∈ polyEncoderFromPbAtom.relocs,
          r.target = .atom dropGlueProtoPolyEncoderAtom.id 0 → r.kind ≠ .call26 := by
        rw [GeneratedLean.VDec.SpqrPolyEncFromPbDecomp.spqrPolyEncFromPb_relocs_eq]; decide
      have hoff5b0 : ∀ r ∈ polyEncoderFromPbAtom.relocs,
          r.kind = .jump26 → r.target = .atom dropGlueProtoPolyEncoderAtom.id 0 → r.offset = 0x5b0 := by
        rw [GeneratedLean.VDec.SpqrPolyEncFromPbDecomp.spqrPolyEncFromPb_relocs_eq]; decide
      exact VDec.Lift.calleeEntryOkTail_abi_target
        (target := .atom dropGlueProtoPolyEncoderAtom.id 0) (argCount := 1) (retCount := 0) rfl
        (hnoCall26 := hnoC26)
        (hnoVen := fun r hr hk ht => by rw [hoff5b0 r hr hk ht]; exact hpl.ven_enc_from_pb 0x5b0 (by decide))
        (hnotSret := rfl)
        (hok := by
            rintro _ ⟨pbP, pbV, p, s', rfl⟩
            refine ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
            · dsimp only [dropGlueProtoPolyEncoderUnifiedSpec, spqrPolyEncFromPbHints, mcs]; exact Nat.le_trans (by omega : 48 + D.A.freeStackNeed ≤ 1024 + (32 + D.A.freeStackNeed)) (Nat.add_le_add_left (Nat.le_max_right _ _) 1024)
            · dsimp only [AtomSep.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
              exact drop_glue_proto_poly_encoder_unified_atom_ok D.A.Heap D.A.Block pbP pbV p s'
                D.A.freeStackNeed hpl.drop_pl hcode_drop_pb D.A.dealloc_noRefund_ok)
    | 7 => cases hget; exact VDec.Lift.calleeEntryOkTail_data
    | _ + 8 => cases hget
  refine liftFnAtom_abi_sound_alloca_tail_ctx
    polyEncoderFromPbAtom spqrPolyEncFromPbMachCFG spqrPolyEncFromPbHints spqrPolyEncFromPbIR
    (encFromPbCalleeEnv pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      D.A.allocStackNeed D.A.freeStackNeed)
    (polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    _ 2 0 mcs hcode spqrPolyEncFromPb_decompiled spqrPolyEncFromPb_all64 rfl rfl rfl
    (by rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide)
      (by dsimp only [spqrPolyEncFromPbHints]; omega))
  refine VDec.Lift.irFnOkAlloca_abi2 fun ab a0 a1 hab => ?_
  have hab_bnd : (ab 0).toNat + 856 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 856 (by rfl)).2.2 (by decide)
  dsimp only [polyEncoderFromPbTag64UnifiedSpec, spqrPolyEncFromPbIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hfrom_pb, hout_bnd, hpb_bnd, hmax_ok, hp_cost, hs_cost⟩
  subst hx0 hx1
  have hres_val : polyEncoderFromPbVal pb = res := by
    rw [polyEncoder_fromPb_eq_ok] at hfrom_pb; exact Except.ok.inj hfrom_pb
  -- Unpack ProtoPolyEncoderOwn to read pb.pts.length and pb.polys.length
  have hopen_pb : ProtoPolyEncoderOwn D.A.Block a1 .full pb ⊢
      ∃ₛ pad4, ⌜a1.toNat + 0x38 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
        SpqrNestedByteVecOwn D.A.Block a1 .full pb.pts ∗
        SpqrNestedByteVecOwn D.A.Block (a1 + 0x18#64) .full pb.polys ∗
        ptsToU32 (a1 + 0x30#64) .full pb.idx ∗ ptsTo (a1 + 0x34#64) .full pad4 := Entails.rfl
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
  ir_open_inv hopen_pb as [pad4, _, hpad4]
  ir_open_inv hopen_pts as [ptsCap, ptsBuf, hpts_h24, hpts_le, hpts_cap63, hpts_ne, hpts_al, hpts_bnd]
  ir_open_inv hopen_polys as [polysCap, polysBuf, hpolys_h24, hpolys_le, hpolys_cap63, hpolys_ne, hpolys_al, hpolys_bnd]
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
  have ha1_28 : a1 + 0x18#64 + 16#64 = a1 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have ha1_20 : a1 + 0x18#64 + 8#64 = a1 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (0x18 : BitVec 64) = 0x18#64 from rfl, show (16 : BitVec 64) = 16#64 from rfl,
    show (8 : BitVec 64) = 8#64 from rfl]
  rw [ha1_28, ha1_20] at hrepack_polys_nested ⊢
  -- Helper to normalize tailPost to the target abiCallPost
  have htail_norm : ∀ (rv : List Val) (r' : Except PolynomialError PolyEncoder), r' = res →
      (match rv with
        | [] => PolyEncoderResTag64Own D.A.Block a0 r' ∗ ptsToUninit a1 0x38 ∗
            D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
              (slotsAvail - encFromPbExactCost D.A.allocSlots pb)
        | _ => ⌜False⌝) ⊢
      VDec.Lift.abiCallPost
        { stackNeed := polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed,
          pre := fun rb => ctx ∗ (polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq
            D.A.allocPhys D.A.allocSlots a0 a1 pb res physAvail slotsAvail
            D.A.allocStackNeed D.A.freeStackNeed).pre rb,
          post := (polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq
            D.A.allocPhys D.A.allocSlots a0 a1 pb res physAvail slotsAvail
            D.A.allocStackNeed D.A.freeStackNeed).post } [.i64 a0, .i64 a1] 0 rv := by
    intro rv r' hr'; subst hr'
    cases rv with
    | nil => exact Entails.rfl
    | cons _ _ =>
      dsimp only [VDec.Lift.abiCallPost]
      rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim
  ir_enter; ir_steps
  ir_branch_bv hpts0
  · -- Branch: pb.pts.length == 0 -> B21 (check pb.polys.length == 16)
    have hpts_len0 : pb.pts.length = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hpts0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hpts_empty : pb.pts.isEmpty = true := by
      cases h : pb.pts with | nil => rfl | cons _ _ => simp [h] at hpts_len0
    ir_enter
    ir_branch_bv hpolys_ne16
    · -- pb.polys.length ≠ 16 -> B52 early error!
      have hne16 : pb.polys.length ≠ 16 := by
        intro h16; rw [h16] at hpolys_ne16; exact absurd hpolys_ne16 (by decide)
      have herr : res = .error .serializationInvalid := by
        rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_empty, hne16]
      refine VDec.IR.IRReaches.conseq ?_
        (VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl) (fun rv => htail_norm rv _ herr.symm)
          (enc_b52_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
            D.A.allocStackNeed D.A.freeStackNeed ab _ a0 a1 pb physAvail slotsAvail hout_bnd
            (fun hp hs => D.A.Heap_mono hp hs)))
      sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
    · -- pb.polys.length = 16 -> B22..B37 (16x alloc(2,2)) -> B38..B39 -> B41 polys outer loop!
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
      have hres_polys : ((decodePbPolysVal pb.polys).map fun tl => ({ idx := pb.idx, s := .polys ([] ++ tl) } : PolyEncoder)) = res := by
        rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_empty, hpolys16]
      -- Extract ROData cst16_off180 from ctx!
      have hdup_ro : ctx ⊢
          (⌜(pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 ∧
            (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
          ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64)) :=
        Entails.trans hro (roData_cst16_off180 pl)
      ir_sep_apply hdup_ro
      ir_pure_left _
      rw [← reclaim_ab_all (ab 0)]
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (enc_b22_b39_init_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
          D.A.allocStackNeed D.A.freeStackNeed ab _ _ a0 a1 polysBuf physAvail slotsAvail _
          hab_bnd h2_max (by omega) (by omega) ?_)
      refine VDec.IR.IRReaches.conseq ?_
        (VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl) (fun rv => htail_norm rv _ hres_polys)
          (enc_polys_outer_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
            D.A.allocStackNeed D.A.freeStackNeed ab _ a0 a1 polysBuf pb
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
            rfl rfl rfl (by omega) (by omega) (by rw [hcost_p]; omega) (by rw [hcost_s]; omega)))
      simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero,
        show (15 + 1 : Nat) = 16 from rfl]
      dsimp only [PolySliceOwn, SpqrByteVecSliceOwn]
      simp only [emp_sepConj]
      sep_cancel
  · -- Branch: pb.pts.length ≠ 0 -> B1 (check pb.polys.length == 0) -> B2 (check pb.pts.length == 16) -> B3 -> B4!
    have hpts_ne0 : pb.pts.length ≠ 0 := fun h0 => by rw [h0] at hpts0; exact absurd hpts0 (by decide)
    have hpts_nempty : (!pb.pts.isEmpty) = true := by
      cases h : pb.pts with | nil => simp [h] at hpts_ne0 | cons _ _ => rfl
    ir_enter
    ir_branch_bv hpolys_ne0
    · -- pb.polys.length ≠ 0 -> B52 early error!
      have hne0 : pb.polys.length ≠ 0 := fun h0 => by rw [h0] at hpolys_ne0; exact absurd hpolys_ne0 (by decide)
      have hne_b : (!pb.polys.isEmpty) = true := by
        cases h : pb.polys with | nil => simp [h] at hne0 | cons _ _ => rfl
      have herr : res = .error .serializationInvalid := by
        rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hne_b]
      refine VDec.IR.IRReaches.conseq ?_
        (VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl) (fun rv => htail_norm rv _ herr.symm)
          (enc_b52_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
            D.A.allocStackNeed D.A.freeStackNeed ab _ a0 a1 pb physAvail slotsAvail hout_bnd
            (fun hp hs => D.A.Heap_mono hp hs)))
      sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
    · have hpolys0 : pb.polys.length = 0 := by
        simp only [bne_eq_false_iff_eq] at hpolys_ne0
        have := congrArg BitVec.toNat hpolys_ne0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hpolys_empty : pb.polys.isEmpty = true := by
        cases h : pb.polys with | nil => rfl | cons _ _ => simp [h] at hpolys0
      ir_enter
      ir_branch_bv hpts_ne16
      · -- pb.pts.length ≠ 16 -> B52 early error!
        have hne16 : pb.pts.length ≠ 16 := fun h16 => by rw [h16] at hpts_ne16; exact absurd hpts_ne16 (by decide)
        have herr : res = .error .serializationInvalid := by
          rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hpolys_empty, hne16]
        refine VDec.IR.IRReaches.conseq ?_
          (VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl) (fun rv => htail_norm rv _ herr.symm)
            (enc_b52_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
              D.A.allocStackNeed D.A.freeStackNeed ab _ a0 a1 pb physAvail slotsAvail hout_bnd
              (fun hp hs => D.A.Heap_mono hp hs)))
        sep_rw [hrepack_pts_nested, hrepack_polys_nested, hrepack_pb_all]; sep_cancel
      · -- pb.pts.length = 16, pb.polys = [] -> B3 (init 16 zero headers) -> B4 points outer loop!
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
        have hres_pts : ((decodePbPointsVal pb.pts).map fun tl => ({ idx := pb.idx, s := .points ([] ++ tl) } : PolyEncoder)) = res := by
          rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nempty, hpolys_empty, hpts16]
        rw [← reclaim_ab_all (ab 0)]
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (enc_b3_init_ir a0 a1 ptsBuf _ hab_bnd ?_)
        refine VDec.IR.IRReaches.conseq ?_
          (VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl) (fun rv => htail_norm rv _ hres_pts)
            (enc_pts_outer_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
              D.A.allocStackNeed D.A.freeStackNeed ab _ a0 a1 ptsBuf pb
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
              15 0 [] pb.pts physAvail slotsAvail rfl rfl rfl hp_cost hs_cost
              (by rw [hcost_p]) (by rw [hcost_s])))
        simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero,
          show (15 + 1 : Nat) = 16 from rfl]
        dsimp only [PointSliceOwn, SpqrByteVecSliceOwn]
        simp only [emp_sepConj]
        sep_cancel

/-- Atom-level `Tag64` `AbiCallOk` contract for `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`). -/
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
