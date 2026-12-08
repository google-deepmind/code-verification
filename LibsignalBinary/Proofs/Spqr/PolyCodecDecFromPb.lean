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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolySortedSet
import GeneratedLean.VDec.SpqrPolyDecFromPbDecomp

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb`)

VDec proof of `poly_decoder_from_pb_unified_atom_ok` and `poly_decoder_from_pb_atom_ok` for
`spqr::encoding::polynomial::PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`
(`polyDecoderFromPbAtom`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb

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
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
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
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx SpqrFromPbDeps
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
open VDec.IR (Val CalleeEnv IRReaches)
open GeneratedLean.VDec.SpqrPolyDecFromPbDecomp (
  spqrPolyDecFromPbMachCFG spqrPolyDecFromPbHints spqrPolyDecFromPbIR
  spqrPolyDecFromPb_decompiled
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

/-! ## 2. Private Helpers & Callee Environment -/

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

private def dropGlueSortedSet16UnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
    SortedSetSliceOwn Block basePtr .full sets ∗ Heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail

private def decFromPbCalleeEnv (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat) : CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl spqrPolyDecFromPbMachCFG.symSigs [
    fun s => ∃ p s' : Nat, s = VDec.Lift.abiCallSpec 2 1
      (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots p s' allocSN),
    fun s => ∃ ptr req p s' : Nat, ∃ ptrV : BitVec 64, ptr = ptrV.toNat ∧
      s = VDec.Lift.abiCallSpec 3 0
        (unifiedRdlDeallocNoRefundSpec Heap Block ptrV req p s' deallocSN),
    fun s => s = VDec.Lift.abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ (dq : Dfrac) (srcBs : List (BitVec 8)),
      s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      s = VDec.Lift.abiCallSpec 3 1 (memmoveInBufSpec base bufBs dstOff srcOff),
    fun s => ∃ (basePtr : BitVec 64) (sets : List SortedSetPt) (p s' : Nat),
      s = VDec.Lift.abiCallSpec 1 0
        (dropGlueSortedSet16UnifiedSpec Heap Block basePtr sets p s' deallocSN)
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

private def DecBufState (ab : VDec.IR.AllocaId → BitVec 64) (bufPtr : BitVec 64)
    (cap : Nat) (s : SortedSetPt) : SepProp :=
  ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (ab 0 + 392#64) .full bufPtr ∗
  ptsToU64 (ab 0 + 400#64) .full (BitVec.ofNat 64 s.vec.length) ∗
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

/-! ## 3. Exit Paths (`B42`/`B43`/`B76`/`B77`, `B38..B41`, `B35`, `B37`, `B44..B75`) -/

private theorem dec_tail_free_b43_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hpad7 : pad7.length = 7) (_hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (_hc_ne0 : outerCap ≠ 0)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS)
    (_hpost : ∀ rv, (match rv with
      | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 43
      [.i64 (BitVec.ofNat 64 outerCap), .i64 outerBuf]
      (ptsToUninit (ab 0) 416 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗
        R ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hreclaim_pb := reclaim_protoDecFields_bupd pbPtr outerBuf outerCap pb pad7 hpad7
  refine VDec.IR.IRReaches.bupd (by
    refine Entails.trans (by sep_perm : _ ⊢ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗ _)
      (Entails.trans (sepConj_mono hreclaim_pb (bupd_intro _)) (bupd_sepConj _ _))) ?_
  ir_enter
  dsimp only [spqrPolyDecFromPbIR]
  apply VDec.IR.wpTerm_tailCall_alloca_post_rw
    (spec := VDec.Lift.abiCallSpec 3 0
      (unifiedRdlDeallocNoRefundSpec Heap Block outerBuf (outerCap * 24) remP remS deallocSN))
    (R := R ∗ ptsToUninit pbPtr 0x28)
    (postP := VDec.Lift.abiCallPost
      (unifiedRdlDeallocNoRefundSpec Heap Block outerBuf (outerCap * 24) remP remS deallocSN)
      [.i64 outerBuf, .i64 (BitVec.ofNat 64 (outerCap * 24)), .i64 8#64] 0)
  · exact ⟨outerBuf.toNat, outerCap * 24, remP, remS, outerBuf, rfl, rfl⟩
  · ir_abi_simp; dsimp only [unifiedRdlDeallocNoRefundSpec, VDec.IR.allocasUninit]
    exact Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗ Heap remP remS) ∗
          (ptsToUninit (ab 0) 416 ∗ emp) ∗ (R ∗ ptsToUninit pbPtr 0x28))
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hbuf_ne⟩ Entails.rfl))
  · intro _; rfl
  · intro rv; cases rv with
    | nil =>
      simp only [VDec.Lift.abiCallPost, unifiedRdlDeallocNoRefundSpec]
      sep_rw [hHeapMono hp_ge hs_ge]; sep_perm
    | cons _ _ =>
      dsimp only [VDec.Lift.abiCallPost]
      exact pure_sepConj_elim_left False.elim

private theorem dec_b42_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hpad7 : pad7.length = 7) (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS)
    (hpost : ∀ rv, (match rv with
      | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 42
      [.i64 pbPtr, .i64 outerBuf]
      (ptsToUninit (ab 0) 416 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        (if outerCap = 0 then emp else ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24)) ∗
        R ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hreclaim_pb := reclaim_protoDecFields_bupd pbPtr outerBuf outerCap pb pad7 hpad7
  unfold ProtoDecFieldsOwn at hreclaim_pb ⊢
  ir_enter; ir_steps
  ir_branch_bv hc0
  · have hcap0 : outerCap = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    simp only [hcap0, ↓reduceIte, emp_sepConj]
    rw [hcap0] at hreclaim_pb
    refine VDec.IR.IRReaches.bupd (by
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 pbPtr .full (BitVec.ofNat 64 0) ∗ _) ∗ _)
        (Entails.trans (sepConj_mono hreclaim_pb (bupd_intro _)) (bupd_sepConj _ _))) ?_
    ir_enter
    exact Entails.trans
      (by sep_rw [hHeapMono hp_ge hs_ge]; sep_perm : _ ⊢
        (R ∗ ptsToUninit pbPtr 0x28 ∗ Heap (physAvail - decFromPbExactCost allocPhys pb)
          (slotsAvail - decFromPbExactCost allocSlots pb)) ∗ ptsToUninit (ab 0) 416 ∗ emp)
      (hpost [])
  · have hc_ne0 : outerCap ≠ 0 := fun h0 => by rw [h0] at hc0; exact absurd hc0 (by decide)
    simp only [hc_ne0, ↓reduceIte]
    exact VDec.IR.IRReaches.conseq (by unfold ProtoDecFieldsOwn; sep_perm)
      (dec_tail_free_b43_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        pbPtr outerBuf outerCap pb pad7 R physAvail slotsAvail remP remS
        hpad7 hcap24 hbuf_ne hc_ne0 hHeapMono hp_ge hs_ge hpost)

private theorem dec_b76_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (R : SepProp) (physAvail slotsAvail remP remS : Nat)
    (hpad7 : pad7.length = 7) (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hc_ne0 : outerCap ≠ 0)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS)
    (hpost : ∀ rv, (match rv with
      | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 76
      [.i64 pbPtr, .i64 outerBuf]
      (ptsToUninit (ab 0) 416 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        ptsToUninit outerBuf (outerCap * 24) ∗ Block outerBuf (outerCap * 24) ∗
        R ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => R ∗ ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  unfold ProtoDecFieldsOwn
  ir_enter; ir_steps
  ir_branch_bv hne0
  · exact VDec.IR.IRReaches.conseq (by unfold ProtoDecFieldsOwn; sep_perm)
      (dec_tail_free_b43_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
        pbPtr outerBuf outerCap pb pad7 R physAvail slotsAvail remP remS
        hpad7 hcap24 hbuf_ne hc_ne0 hHeapMono hp_ge hs_ge hpost)
  · exfalso
    exact hc_ne0 ((cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hne0)))

private theorem dec_free_pb_pts_loop_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (pbPtr outerBuf : BitVec 64) (totLen : Nat) (R : SepProp) (remP remS : Nat)
    (hbnd : outerBuf.toNat + totLen * 24 ≤ 2 ^ 64) (hlen63 : totLen < 2 ^ 63)
    (hk : IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 42
      [.i64 pbPtr, .i64 outerBuf]
      (ptsToUninit outerBuf (totLen * 24) ∗ R ∗ Heap remP remS) tailPost) :
    ∀ (rem i : Nat) (vecs : List (List (BitVec 8))), i + (rem + 1) = totLen → vecs.length = rem + 1 →
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 40
        [.i64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64), .i64 (BitVec.ofNat 64 (rem + 1)),
         .i64 pbPtr, .i64 outerBuf]
        (ptsToUninit outerBuf (i * 24) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full vecs ∗
          R ∗ Heap remP remS) tailPost
  | rem, i, vecs, hsum, hvecs => by
    obtain ⟨bs, restVecs, rfl⟩ : ∃ x tl, vecs = x :: tl := by
      cases vecs with | nil => simp at hvecs | cons x tl => exact ⟨x, tl, rfl⟩
    dsimp only [SpqrByteVecSliceOwn]
    refine VDec.IR.IRReaches.conseq
      (by sep_perm : _ ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full bs ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun c => ?_
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun p => ?_
    rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨_, hle_c, hc63, hpne, _⟩ => ?_
    simp only [↓reduceIte]
    have hstep_b39 : IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 39
        [.i64 (BitVec.ofNat 64 (rem + 1)), .i64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64),
         .i64 pbPtr, .i64 outerBuf]
        (ptsToUninit outerBuf (i * 24) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24) + 24#64) .full restVecs ∗
          R ∗ Heap remP remS) tailPost := by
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
      ir_enter
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [show BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 by rw [BitVec.ofNat_add],
          BitVec.add_sub_cancel]
      ir_branch_bv heq0
      · cases rem with
        | zero =>
          have hi1 : i + 1 = totLen := by omega
          have hnil : restVecs = [] := List.eq_nil_of_length_eq_zero (by simpa using hvecs)
          subst hnil; dsimp only [SpqrByteVecSliceOwn]
          refine VDec.IR.IRReaches.bupd ?_ hk
          rw [← hi1]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf (i * 24) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
          exact Entails.trans (sepConj_mono hmerge (bupd_intro _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm)))
        | succ r' =>
          exfalso
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq0)
          rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)] at ht; omega
      · cases rem with
        | zero => exfalso; exact absurd heq0 (by decide)
        | succ r' =>
          rw [hsub,
            show outerBuf + BitVec.ofNat 64 (i * 24) + 8#64 + 24#64 =
              outerBuf + BitVec.ofNat 64 ((i + 1) * 24) + 8#64 by
              rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
              rw [show BitVec.ofNat 64 ((i + 1) * 24) = BitVec.ofNat 64 (i * 24) + 24#64 by
                    rw [show (i + 1) * 24 = i * 24 + 24 by omega, BitVec.ofNat_add]]
              bv_solve,
            bv_add_ofNat_add outerBuf (i * 24) 24,
            show i * 24 + 24 = (i + 1) * 24 by omega]
          refine VDec.IR.IRReaches.bupd ?_
            (dec_free_pb_pts_loop_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
              ab post tailPost pbPtr outerBuf totLen R remP remS hbnd hlen63 hk r' (i + 1) restVecs
              (by omega) (by simp at hvecs; omega))
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf (i * 24) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 c) ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full p ∗
              ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
          exact Entails.trans (sepConj_mono hmerge (bupd_intro _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm)))
    ir_enter; ir_steps
    ir_branch_bv hc0
    · have hcz : c = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
      simp only [hcz, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by rw [hcz]; sep_perm) hstep_b39
    · have hcne : c ≠ 0 := fun h0 => by rw [h0] at hc0; exact absurd hc0 (by decide)
      simp only [hcne, ↓reduceIte]
      refine VDec.IR.IRReaches.bupd (by
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo p .full bs ∗ (ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ Block p c)) ∗ _)
          (Entails.trans (sepConj_mono (reclaim_byteVec_buf_bupd Block p bs c hle_c hc63) (bupd_intro _)) (bupd_sepConj _ _))) ?_
      ir_enter; ir_steps
      ir_udealloc Heap, Block, p, c, remP, remS, deallocSN, ⟨rfl, hpne⟩
      ir_steps
      exact VDec.IR.IRReaches.conseq (by sep_perm) hstep_b39

private theorem dec_b37_err_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (sets16 : List SortedSetPt)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 416 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hsets16 : sets16.length = 16)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS)
    (hpost : ∀ rv, (match rv with
      | [] => PolyDecoderResOwn Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 37
      [.i64 outPtr, .i64 pbPtr, .i64 16#64, .i64 outerBuf]
      (SortedSetSliceOwn Block (ab 0) .full sets16 ∗ ptsToUninit (ab 0 + 384#64) 32 ∗
        ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        SpqrByteVecSliceOwn Block outerBuf .full pb.pts ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        Block outerBuf (outerCap * 24) ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => PolyDecoderResOwn Block outPtr (.error .serializationInvalid) ∗
            ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  ir_enter; ir_steps
  ir_call (dropGlueSortedSet16UnifiedSpec Heap Block (ab 0) sets16 remP remS deallocSN)
  · ir_steps
    ir_branch_bv h16z
    · exfalso; exact absurd h16z (by decide)
    · ir_enter
      have hmerge_ab : (ptsToUninit (ab 0) 384 ∗ ptsToUninit (ab 0 + 384#64) 32) =
          ptsToUninit (ab 0) 416 := by
        rw [← ptsToUninit_add (by decide : 384 + 32 ≤ 2 ^ 64)]
      have hmerge_out : (ptsToUninit outerBuf (16 * 24) ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
          ptsToUninit outerBuf (outerCap * 24) := by
        have hsum : 16 * 24 + (outerCap - 16) * 24 = outerCap * 24 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle16]
        rw [show (384 : Nat) = 16 * 24 from rfl,
          ← ptsToUninit_add (by omega : 16 * 24 + (outerCap - 16) * 24 ≤ 2 ^ 64), hsum]
      have hloop := dec_free_pb_pts_loop_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN
        ab post _ pbPtr outerBuf 16
        (ptsToUninit (ab 0) 416 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
          Block outerBuf (outerCap * 24) ∗
          PolyDecoderResOwn Block outPtr (.error .serializationInvalid))
        remP remS (by omega) (by decide)
        (VDec.IR.IRReaches.conseq (by
          have hcne : outerCap ≠ 0 := by omega
          simp only [hcne, ↓reduceIte, ← hmerge_out]; sep_perm)
          (dec_b42_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
            pbPtr outerBuf outerCap pb pad7
            (PolyDecoderResOwn Block outPtr (.error .serializationInvalid))
            physAvail slotsAvail remP remS hpad7 hcap24 hbuf_ne hHeapMono hp_ge hs_ge hpost))
        15 0 pb.pts rfl hpb16
      simp only [Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj] at hloop
      refine VDec.IR.IRReaches.conseq ?_ hloop
      rw [← hmerge_ab]
      sep_rw [fold_dec_err_own Block outPtr hout_bnd]; sep_perm
  · exact ⟨rfl, by omega, hsets16⟩

private theorem dec_free_one_slot_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (outerBuf pbPtr : BitVec 64) (R : SepProp) (remP remS : Nat)
    (bidCheck bidNext off : Nat) (bs : List (BitVec 8)) (restVecs : List (List (BitVec 8)))
    (nextArgs : List Val)
    (hnext : IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidNext
      nextArgs
      (ptsToUninit outerBuf (off + 24) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (off + 24)) .full restVecs ∗
        R ∗ Heap remP remS) tailPost)
    (hstep_zero : ∀ (c : Nat) (p : BitVec 64), c = 0 →
      (IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidNext
        nextArgs
        (ptsToUninit outerBuf off ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full 0#64 ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (off + 24)) .full restVecs ∗
          R ∗ Heap remP remS) tailPost) →
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidCheck
        [.i64 outerBuf, .i64 pbPtr]
        (ptsToUninit outerBuf off ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full 0#64 ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (off + 24)) .full restVecs ∗
          R ∗ Heap remP remS) tailPost)
    (hstep_nz : ∀ (c : Nat) (p : BitVec 64), c ≠ 0 → c < 2 ^ 63 → p ≠ 0#64 →
      (IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidNext
        nextArgs
        (ptsToUninit outerBuf off ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 c) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (off + 24)) .full restVecs ∗
          R ∗ Heap remP remS) tailPost) →
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidCheck
        [.i64 outerBuf, .i64 pbPtr]
        (ptsToUninit outerBuf off ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 c) ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
          ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (ptsToUninit p c ∗ Block p c) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (off + 24)) .full restVecs ∗
          R ∗ Heap remP remS) tailPost)
    (hoff_bnd : off + 24 ≤ 2 ^ 64) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post bidCheck
      [.i64 outerBuf, .i64 pbPtr]
      (ptsToUninit outerBuf off ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 off) .full (bs :: restVecs) ∗
        R ∗ Heap remP remS) tailPost := by
  dsimp only [SpqrByteVecSliceOwn]
  rw [bv_add_ofNat_add outerBuf off 24]
  refine VDec.IR.IRReaches.conseq
    (by sep_perm : _ ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 off) .full bs ∗ _) ?_
  unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun c => ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun p => ?_
  rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨_, hle_c, hc63, hpne, _⟩ => ?_
  simp only [↓reduceIte]
  have hmerge (c' : Nat) : (ptsToUninit outerBuf off ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 c') ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
      ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      |==> ptsToUninit outerBuf (off + 24) := by
    refine Entails.trans (sepConj_mono (bupd_intro _)
      (sepConj_mono (bupd_u64_to_uninit _ _) (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [show outerBuf + BitVec.ofNat 64 off + 16#64 =
          outerBuf + BitVec.ofNat 64 off + 8#64 + 8#64 by
          rw [BitVec.add_assoc (outerBuf + _)]; rfl,
      ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
      ← ptsToUninit_add hoff_bnd]
    exact Entails.rfl
  by_cases hc0 : c = 0
  · subst hc0; simp only [↓reduceIte]
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hstep_zero 0 p rfl ?_)
    refine VDec.IR.IRReaches.bupd ?_ hnext
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf off ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
    exact Entails.trans (sepConj_mono (hmerge 0) (bupd_intro _))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm)))
  · simp only [hc0, ↓reduceIte]
    refine VDec.IR.IRReaches.bupd (by
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo p .full bs ∗ (ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ Block p c)) ∗ _)
        (Entails.trans (sepConj_mono (reclaim_byteVec_buf_bupd Block p bs c hle_c hc63) (bupd_intro _)) (bupd_sepConj _ _))) ?_
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hstep_nz c p hc0 (by omega) hpne ?_)
    refine VDec.IR.IRReaches.bupd ?_ hnext
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit outerBuf off ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 c) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off + 8#64) .full p ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 off + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ _) ?_
    exact Entails.trans (sepConj_mono (hmerge c) (bupd_intro _))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm)))

set_option hygiene false in
local macro "chain_dec_free_slot" Heap:term "," Block:term "," remP:term "," remS:term "," deallocSN:term ","
    bidCheck:num "," bidNext:num "," off:num "," off8:num : tactic =>
  `(tactic| (
    refine dec_free_one_slot_ir $Heap $Block _ _ _ _ $deallocSN _ _ _ _ _ _ $remP $remS
      $bidCheck $bidNext $off _ _ _ ?_
      (fun _ _ _ hk => by
        ir_enter; ir_steps; ir_branch_bv hcz
        · exact VDec.IR.IRReaches.conseq (by sep_perm) hk
        · exfalso; exact absurd hcz (by decide))
      (fun c p hcne hc63 hpne hk => by
        ir_enter; ir_steps; ir_branch_bv hcz
        · exfalso; exact hcne ((cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hcz))
        · ir_enter; ir_steps
          rw [show outerBuf + BitVec.ofNat 64 $off8 = outerBuf + BitVec.ofNat 64 $off + 8#64 by
                rw [bv_add_ofNat_add]]
          ir_steps
          ir_udealloc $Heap, $Block, p, c, $remP, $remS, $deallocSN, ⟨rfl, hpne⟩
          ir_steps
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk)
      (by decide)
  ))

private theorem dec_b46_unrolled_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (outerBuf pbPtr : BitVec 64) (R : SepProp) (remP remS : Nat)
    (vecs15 : List (List (BitVec 8))) (hvecs15 : vecs15.length = 15)
    (h76 : IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 76
      [.i64 pbPtr, .i64 outerBuf]
      (ptsToUninit outerBuf 384 ∗ R ∗ Heap remP remS) tailPost) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 46
      [.i64 outerBuf, .i64 pbPtr]
      (ptsToUninit outerBuf 24 ∗
        SpqrByteVecSliceOwn Block (outerBuf + 24#64) .full vecs15 ∗
        R ∗ Heap remP remS) tailPost := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ :
      ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15,
        vecs15 = [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := by
    rcases vecs15 with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hvecs15)
    exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 46, 48, 24, 32
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 48, 50, 48, 56
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 50, 52, 72, 80
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 52, 54, 96, 104
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 54, 56, 120, 128
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 56, 58, 144, 152
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 58, 60, 168, 176
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 60, 62, 192, 200
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 62, 64, 216, 224
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 64, 66, 240, 248
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 66, 68, 264, 272
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 68, 70, 288, 296
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 70, 72, 312, 320
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 72, 74, 336, 344
  chain_dec_free_slot Heap, Block, remP, remS, deallocSN, 74, 76, 360, 368
  dsimp only [SpqrByteVecSliceOwn]
  exact VDec.IR.IRReaches.conseq (by simp only [emp_sepConj]; sep_perm) h76

private theorem dec_b44_ok_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (sets16 : List SortedSetPt)
    (physAvail slotsAvail remP remS : Nat)
    (hab_bnd : (ab 0).toNat + 416 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (_hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hsets16 : sets16.length = 16) (hwf16 : ∀ s ∈ sets16, SortedSetPtWf s)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hp_ge : physAvail - decFromPbExactCost allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost allocSlots pb ≤ remS)
    (hpost : ∀ rv, (match rv with
      | [] => PolyDecoderResOwn Block outPtr
            (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
          ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 44
      [.i64 outPtr, .i64 pbPtr, .i64 outerBuf]
      (SortedSetSliceOwn Block (ab 0) .full sets16 ∗ ptsToUninit (ab 0 + 384#64) 32 ∗
        ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        SpqrByteVecSliceOwn Block outerBuf .full pb.pts ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        Block outerBuf (outerCap * 24) ∗ Heap remP remS)
      (fun rv => match rv with
        | [] => PolyDecoderResOwn Block outPtr
              (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
            ptsToUninit pbPtr 0x28 ∗
            Heap (physAvail - decFromPbExactCost allocPhys pb)
              (slotsAvail - decFromPbExactCost allocSlots pb)
        | _ => ⌜False⌝) := by
  have hreloc := flatVecSliceOwn_reloc (block := Block) (elemSize := 4) (elemAlign := 2)
    (sets16.map fun s => ptListLeBytes s.vec) (ab 0) (by simp [hsets16]; omega)
  rw [← sortedSetSliceOwn_eq_flatVecSliceOwn] at hreloc
  refine VDec.IR.IRReaches.conseq (by sep_rw [hreloc]; sep_perm) ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun hdrBs => ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun H => ?_
  rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨hhdr_len, hdst_fold⟩ => ?_
  simp only [List.length_map, hsets16] at hhdr_len
  obtain ⟨v0, rest15, hpb_cons⟩ : ∃ v0 rest15, pb.pts = v0 :: rest15 := by
    cases h : pb.pts with | nil => simp [h] at hpb16 | cons x tl => exact ⟨x, tl, rfl⟩
  have hrest15_len : rest15.length = 15 := by rw [hpb_cons] at hpb16; simp at hpb16; exact hpb16
  rw [hpb_cons]
  dsimp only [SpqrByteVecSliceOwn]
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 384 ∗ ptsToUninit (outPtr + 0x180#64) 8 ∗
        ptsToUninit (outPtr + 0x188#64) 1 ∗ ptsToUninit (outPtr + 0x189#64) 7) := by
    change ptsToUninit outPtr (384 + (8 + (1 + 7))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show outPtr + 0x180#64 + 8#64 = outPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
      show outPtr + 0x188#64 + 1#64 = outPtr + 0x189#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢ SpqrByteVecOwn Block outerBuf .full v0 ∗ _) ?_
  unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun c0 => ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun p0 => ?_
  rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨_, hle0, hc0_63, hp0_ne, _⟩ => ?_
  simp only [↓reduceIte]
  unfold ProtoDecFieldsOwn
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (VDec.IR.IRReaches.materialize_uninit (outPtr + 0x189#64) 7 fun padOut hpadOut => ?_)
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full hdrBs)
  · ir_steps
    have hzext_pts : BitVec.zeroExtend 64 pb.ptsNeeded = BitVec.ofNat 64 pb.ptsNeeded.toNat := by
      simp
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
      refine Entails.trans ?_ (sepExists_intro _ padOut)
      refine pure_sepConj_intro_left
        ⟨hout_bnd, hsets16, Nat.lt_trans pb.ptsNeeded.isLt (by decide), hpadOut⟩ ?_
      have hss := hdst_fold outPtr (by simp [hsets16]; omega)
      rw [← sortedSetSliceOwn_eq_flatVecSliceOwn] at hss
      rw [hzext_pts]
      sep_rw [hss]; sep_perm
    have hrecl_ab : (ptsTo (ab 0) .full hdrBs ∗ ptsToUninit (ab 0 + 384#64) 32) ⊢
        |==> ptsToUninit (ab 0) 416 := by
      have hu384 : ptsTo (ab 0) .full hdrBs ⊢ |==> ptsToUninit (ab 0) 384 := by
        have h := ptsTo_uninit_of_full (ab 0) hdrBs; rw [hhdr_len] at h; exact h
      refine Entails.trans (sepConj_mono hu384 (bupd_intro _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
      rw [← ptsToUninit_add (by decide : 384 + 32 ≤ 2 ^ 64)]; exact Entails.rfl
    have hmerge_out : (ptsToUninit outerBuf 384 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
        ptsToUninit outerBuf (outerCap * 24) := by
      have hsum : 384 + (outerCap - 16) * 24 = outerCap * 24 := by
        rw [show (384 : Nat) = 16 * 24 from rfl, ← Nat.add_mul, Nat.add_sub_of_le hle16]
      rw [← ptsToUninit_add (by omega : 384 + (outerCap - 16) * 24 ≤ 2 ^ 64), hsum]
    have htail_from_46 := dec_b46_unrolled_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN
      ab post _ outerBuf pbPtr
      (ptsToUninit (ab 0) 416 ∗
        PolyDecoderResOwn Block outPtr
          (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }) ∗
        ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        Block outerBuf (outerCap * 24))
      remP remS rest15 hrest15_len
      (VDec.IR.IRReaches.conseq (by rw [← hmerge_out]; sep_perm)
        (dec_b76_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
          pbPtr outerBuf outerCap pb pad7
          (PolyDecoderResOwn Block outPtr
            (.ok { pts := sets16, ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete }))
          physAvail slotsAvail remP remS hpad7 hcap24 hbuf_ne (by omega) hHeapMono hp_ge hs_ge hpost))
    have hrecl0 (c0' : Nat) : (ptsToU64 outerBuf .full (BitVec.ofNat 64 c0') ∗
        ptsToU64 (outerBuf + 8#64) .full p0 ∗
        ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length)) ⊢
        |==> ptsToUninit outerBuf 24 := by
      refine Entails.trans (sepConj_mono (bupd_u64_to_uninit _ _)
        (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
          (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      rw [show outerBuf + 16#64 = outerBuf + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
        ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
        ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
      exact Entails.rfl
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 32 (if pb.isComplete then 1#8 else 0#8)) =
        (if pb.isComplete then 1#8 else 0#8) := by cases pb.isComplete <;> rfl
    rw [htr8]
    ir_branch_bv hc0_z
    · ir_pure_left _
      have hcz : c0 = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0_z)
      simp only [hcz, ↓reduceIte, emp_sepConj]
      refine VDec.IR.IRReaches.bupd ?_ htail_from_46
      refine Entails.trans (by sep_rw [hfold_ok]; sep_perm : _ ⊢ (ptsTo (ab 0) .full hdrBs ∗ ptsToUninit (ab 0 + 384#64) 32) ∗
          (ptsToU64 outerBuf .full (BitVec.ofNat 64 0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
            ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hrecl_ab (sepConj_mono (hrecl0 0) (bupd_intro _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono (by unfold ProtoDecFieldsOwn; sep_perm))
    · ir_pure_left _
      have hcne : c0 ≠ 0 := fun h0 => by rw [h0] at hc0_z; exact absurd hc0_z (by decide)
      simp only [hcne, ↓reduceIte]
      refine VDec.IR.IRReaches.bupd (by
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo p0 .full v0 ∗ (ptsToUninit (p0 + BitVec.ofNat 64 v0.length) (c0 - v0.length) ∗ Block p0 c0)) ∗ _)
          (Entails.trans (sepConj_mono (reclaim_byteVec_buf_bupd Block p0 v0 c0 hle0 hc0_63) (bupd_intro _)) (bupd_sepConj _ _))) ?_
      ir_enter; ir_steps
      ir_udealloc Heap, Block, p0, c0, remP, remS, deallocSN, ⟨rfl, hp0_ne⟩
      ir_steps
      refine VDec.IR.IRReaches.bupd ?_ htail_from_46
      refine Entails.trans (by sep_rw [hfold_ok]; sep_perm : _ ⊢ (ptsTo (ab 0) .full hdrBs ∗ ptsToUninit (ab 0 + 384#64) 32) ∗
          (ptsToU64 outerBuf .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (outerBuf + 8#64) .full p0 ∗
            ptsToU64 (outerBuf + 16#64) .full (BitVec.ofNat 64 v0.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hrecl_ab (sepConj_mono (hrecl0 c0) (bupd_intro _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono (by unfold ProtoDecFieldsOwn; sep_perm))
  · simp only [show (BitVec.zeroExtend 64 (384#32 : BitVec 32)).toNat = 384 from rfl]
    exact ⟨by omega, by omega, by omega⟩

/-! ## 4. Inner Binary-Search, `replace`, & 4-Byte Chunk Loop (`B21`, `B22..B27`, `B9..B20`) -/

private theorem dec_bisect_b21_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (bufPtr : BitVec 64) (vec : List Pt) (targetW : BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Val) (R : SepProp)
    (hvec65536 : vec.length ≤ 65536) (hbuf_bnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ∀ (size base : Nat), 1 < size → base + size ≤ vec.length →
      IRReaches spqrPolyDecFromPbIR callees ab post 22
        [.i64 bufPtr, .i64 (BitVec.ofNat 64 (hwBisectLoop vec (targetW.truncate 16) base size)),
         .i64 targetW, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
        (ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) tailPost →
      IRReaches spqrPolyDecFromPbIR callees ab post 21
        [.i64 (BitVec.ofNat 64 size), .i64 (BitVec.ofNat 64 base),
         .i64 bufPtr, .i64 targetW, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
        (ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) tailPost := by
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
    ir_enter; ir_steps
    rw [hlsr, hadd_mid, hsub_sz]
    have hbisect_step : hwBisectLoop vec targetX base size = hwBisectLoop vec targetX
        (if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid) size' := by
      conv_lhs => unfold hwBisectLoop
      have hg : vec.getD (base + size / 2) default = vec[mid]'hmid_lt := by
        change vec.getD mid default = _; simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      simp only [h1, ↓reduceDIte]; rw [hg]
    set base' := if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid
    have hcsel_eq : (if Arm64.ConditionHolds Arm64.CondCode.HI
          (AtomSep.subPState (BitVec.zeroExtend 32 (vec[mid]'hmid_lt).x.value)
            (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.truncate 32 targetW)))) = true
        then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 base' := by
      have htr : BitVec.truncate 16 (BitVec.truncate 32 targetW) = targetX := by
        dsimp only [targetX]; bv_solve
      rw [htr, AtomSep.conditionHolds_HI_subPState]; dsimp only [base']
      have h1' := (vec[mid]'hmid_lt).x.value.isLt; have h2' := targetX.isLt
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : (vec[mid]'hmid_lt).x.value.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : targetX.toNat < 2 ^ 32)]
      split <;> rfl
    ir_branch_bv hbr_hi
    · have hsz'_gt1 : 1 < size' := by
        simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl] at hbr_hi
        rw [Nat.mod_eq_of_lt (by omega)] at hbr_hi
        exact hbr_hi
      rw [hcsel_eq]
      refine VDec.IR.IRReaches.conseq (by rw [hsplit_pts]; sep_perm)
        (ih size' (by omega) base' hsz'_gt1 (by dsimp only [base']; split <;> omega) ?_)
      rw [← hbisect_step]; exact hdone
    · have hsz'_eq1 : size' = 1 := by
        simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl] at hbr_hi
        rw [Nat.mod_eq_of_lt (by omega)] at hbr_hi
        omega
      rw [hcsel_eq]
      rw [hbisect_step, hsz'_eq1] at hdone; unfold hwBisectLoop at hdone
      have hdone' : IRReaches spqrPolyDecFromPbIR callees ab post 22
          [.i64 bufPtr, .i64 (BitVec.ofNat 64 base'), .i64 targetW, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
          (ptsTo bufPtr .full (ptListLeBytes vec) ∗ R) tailPost := by simpa using hdone
      exact VDec.IR.IRReaches.conseq (by rw [hsplit_pts]; sep_perm) hdone'

private theorem dec_replace_b22_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (bufPtr curSrc outerBuf outPtr pbPtr targetW yW : BitVec 64)
    (curSet : SortedSetPt) (pt : Pt) (cap remBytes i b : Nat) (R : SepProp)
    (hwf_cur : SortedSetPtWf curSet) (hlen_pos : 1 ≤ curSet.vec.length)
    (hcap_gt : curSet.vec.length < cap) (hc63 : cap < 2 ^ 63)
    (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64)
    (hb_lt : b < curSet.vec.length)
    (hbs_eq : (curSet.replace pt).1 =
      if (curSet.vec[b]'hb_lt).x.value == pt.x.value then
        { vec := curSet.vec.set b pt }
      else
        let ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
        { vec := curSet.vec.insertIdx ins pt })
    (hx_eq : targetW.truncate 16 = pt.x.value) (hy_eq : yW.truncate 16 = pt.y.value)
    (hk : IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 9
      [.i64 (BitVec.ofNat 64 remBytes), .i64 (BitVec.ofNat 64 i), .i64 curSrc,
       .i64 (BitVec.ofNat 64 (curSet.replace pt).1.vec.length), .i64 outerBuf, .i64 bufPtr,
       .i64 outPtr, .i64 pbPtr, .i64 1#64, .i64 16#64]
      (DecBufState ab bufPtr cap (curSet.replace pt).1 ∗ R) tailPost) :
    IRReaches spqrPolyDecFromPbIR
      (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 22
      [.i64 bufPtr, .i64 (BitVec.ofNat 64 b), .i64 targetW, .i64 (BitVec.ofNat 64 curSet.vec.length),
       .i64 yW, .i64 (BitVec.ofNat 64 remBytes), .i64 (BitVec.ofNat 64 i), .i64 curSrc,
       .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 1#64, .i64 16#64]
      (DecBufState ab bufPtr cap curSet ∗ R) tailPost := by
  have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
  unfold DecBufState at hk ⊢
  have hsplit_pts := focus_pt_at bufPtr curSet.vec b hb_lt (by omega)
  rw [hsplit_pts]
  ir_enter
  rw [lsl2_eq_mul4 (by omega : b * 4 < 2 ^ 64)]
  ir_steps
  have htr_x : BitVec.truncate 16 (BitVec.truncate 32 targetW) = pt.x.value := by
    rw [← hx_eq]; bv_solve
  have htr_y : BitVec.truncate 16 (BitVec.truncate 32 yW) = pt.y.value := by
    rw [← hy_eq]; bv_solve
  ir_branch_bv hne_x
  · -- Not equal -> B24 -> B25 -> (B26 memmove ->) B27 -> B9
    have hne_val : (curSet.vec[b]'hb_lt).x.value ≠ pt.x.value := by
      intro heq; rw [htr_x, heq] at hne_x; simp at hne_x
    have hbeq_f : ((curSet.vec[b]'hb_lt).x.value == pt.x.value) = false := beq_false_of_ne hne_val
    set ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
    have hrep_ins : (curSet.replace pt).1 = { vec := curSet.vec.insertIdx ins pt } := by
      rw [hbs_eq]; simp [hbeq_f, ins]
    have hins_le : ins ≤ curSet.vec.length := by dsimp only [ins]; split <;> omega
    have hlen_ins : (curSet.vec.insertIdx ins pt).length = curSet.vec.length + 1 := by
      rw [List.length_insertIdx]; simp [hins_le]
    have hcsinc_eq : (if Arm64.ConditionHolds Arm64.CondCode.CS
          (AtomSep.subPState (BitVec.zeroExtend 32 (curSet.vec[b]'hb_lt).x.value)
            (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.truncate 32 targetW)))) = true
        then BitVec.ofNat 64 b else BitVec.ofNat 64 b + 1#64) = BitVec.ofNat 64 ins := by
      rw [htr_x, AtomSep.conditionHolds_CS_subPState]; dsimp only [ins]
      have h1 := (curSet.vec[b]'hb_lt).x.value.isLt; have h2 := pt.x.value.isLt
      simp only [decide_eq_true_eq, BitVec.le_def, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : (curSet.vec[b]'hb_lt).x.value.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32)]
      by_cases hlt : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat
      · simp [hlt, show ¬ (pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat) by omega, BitVec.ofNat_add]
      · simp [hlt, show pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat by omega]
    ir_enter; ir_steps
    rw [hcsinc_eq]
    ir_branch_bv hcap_eq
    · exfalso
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap_eq)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    · ir_enter
      rw [lsl2_eq_mul4 (by omega : ins * 4 < 2 ^ 64)]
      have hlen_sub : BitVec.ofNat 64 curSet.vec.length - BitVec.ofNat 64 ins =
          BitVec.ofNat 64 (curSet.vec.length - ins) := by
        conv_lhs => rw [show curSet.vec.length = (curSet.vec.length - ins) + ins by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      ir_branch_bv hls_ins
      · -- ins >= curSet.vec.length, so ins = curSet.vec.length (no memmove!) -> B27 -> B9
        have hins_eq : ins = curSet.vec.length := by
          rw [decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls_ins
          omega
        have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
            ((cap - curSet.vec.length) * 4) =
            (ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 2 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4) + 2#64) 2 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
                ((cap - (curSet.vec.length + 1)) * 4)) := by
          have hs : (cap - curSet.vec.length) * 4 = 2 + (2 + (cap - (curSet.vec.length + 1)) * 4) := by omega
          rw [hs, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            BitVec.add_assoc (bufPtr + _), show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
            bv_add_ofNat_add bufPtr (curSet.vec.length * 4) 4,
            show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
        rw [huninit_split, hins_eq]
        ir_enter; ir_steps
        rw [hx_eq, hy_eq,
          show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
            rw [BitVec.ofNat_add]]
        have hins_snoc : curSet.vec.insertIdx curSet.vec.length pt = curSet.vec ++ [pt] := by
          simp [List.insertIdx_length_self]
        rw [hrep_ins, hins_eq, hins_snoc, List.length_append, List.length_singleton] at hk
        refine VDec.IR.IRReaches.conseq ?_ hk
        rw [ptListLeBytes_snoc, ptsTo_append (by simp [ptListLeBytes_length]; omega),
          ptListLeBytes_length, ptsTo_append (by simp), AtomSep.Pure.leBytes16_length, hsplit_pts]
        unfold ptsToU16; sep_perm
      · -- ins < curSet.vec.length -> B26 memmove -> B27 -> B9
        have hins_lt : ins < curSet.vec.length := by
          rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls_ins
          omega
        -- Materialize 4 uninit bytes at end of curSet.vec for memmove!
        have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
            ((cap - curSet.vec.length) * 4) =
            (ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
                ((cap - (curSet.vec.length + 1)) * 4)) := by
          have hs : (cap - curSet.vec.length) * 4 = 4 + (cap - (curSet.vec.length + 1)) * 4 := by omega
          rw [hs, ptsToUninit_add (by omega), bv_add_ofNat_add,
            show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
        rw [huninit_split]
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (VDec.IR.IRReaches.materialize_uninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 fun extra4 hex4 => ?_)
        have hjoin_buf : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (curSet.vec[b]'hb_lt).x.value ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full (curSet.vec[b]'hb_lt).y.value ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1))) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full extra4) =
            ptsTo bufPtr .full (ptListLeBytes curSet.vec ++ extra4) := by
          rw [ptsTo_append (by rw [ptListLeBytes_length]; omega), ptListLeBytes_length, hsplit_pts,
            sepConj_assoc, sepConj_assoc, sepConj_assoc]
        ir_enter
        rw [hlen_sub, lsl2_eq_mul4 (by omega : (curSet.vec.length - ins) * 4 < 2 ^ 64)]
        refine VDec.IR.wpOps_conseq (by rw [← hjoin_buf]; sep_perm :
          _ ⊢ ptsTo bufPtr .full (ptListLeBytes curSet.vec ++ extra4) ∗ _) ?_
        ir_call (memmoveInBufSpec bufPtr (ptListLeBytes curSet.vec ++ extra4) ((ins + 1) * 4) (ins * 4))
        · ir_steps
          obtain ⟨mid4, hmid4_len, hshift⟩ :=
            writeSlice_memmove_shift curSet.vec ins hins_lt extra4 hex4
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (curSet.vec.length - ins) * 4 < 2 ^ 64),
            hshift]
          have hsplit_mid : ptsTo bufPtr .full
              (ptListLeBytes (curSet.vec.take ins) ++ mid4 ++ ptListLeBytes (curSet.vec.drop ins)) =
              (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
                ptsToU16 (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (word16OfBytesLE mid4 0) ∗
                ptsToU16 (bufPtr + BitVec.ofNat 64 (ins * 4) + 2#64) .full (word16OfBytesLE mid4 2) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) := by
            have hpre : (ptListLeBytes (curSet.vec.take ins)).length = ins * 4 := by
              rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
            have hm2 : mid4 = leBytes16 (word16OfBytesLE mid4 0) ++ leBytes16 (word16OfBytesLE mid4 2) := by
              rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
                AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
              rcases mid4 with _ | ⟨a, _ | ⟨b', _ | ⟨c', _ | ⟨d', _ | _⟩⟩⟩⟩
              · simp at hmid4_len
              · simp at hmid4_len
              · simp at hmid4_len
              · simp at hmid4_len
              · rfl
              · simp at hmid4_len
            rw [List.append_assoc, ptsTo_append (by simp [hpre, hmid4_len, ptListLeBytes_length]; omega),
              hpre, ptsTo_append (by simp [hmid4_len, ptListLeBytes_length]; omega), hmid4_len,
              bv_add_ofNat_add bufPtr (ins * 4) 4, show ins * 4 + 4 = (ins + 1) * 4 by omega]
            conv_lhs => rw [hm2, ptsTo_append (by simp), AtomSep.Pure.leBytes16_length]
            unfold ptsToU16; simp only [sepConj_assoc]
          ir_sep_rw [hsplit_mid]
          ir_enter; ir_steps
          have htr16 (v : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 v) = v.truncate 16 := by bv_solve
          simp only [htr16, hx_eq, hy_eq,
            show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
              rw [BitVec.ofNat_add]]
          rw [hrep_ins, hlen_ins] at hk
          refine VDec.IR.IRReaches.conseq ?_ hk
          have hrejoin_ins : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
              ptsToU16 (bufPtr + BitVec.ofNat 64 (ins * 4)) .full pt.x.value ∗
              ptsToU16 (bufPtr + BitVec.ofNat 64 (ins * 4) + 2#64) .full pt.y.value ∗
              ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) =
              ptsTo bufPtr .full (ptListLeBytes (curSet.vec.insertIdx ins pt)) := by
            have hpre : (ptListLeBytes (curSet.vec.take ins)).length = ins * 4 := by
              rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
            have htd : ∀ (xs : List Pt) (k : Nat), k ≤ xs.length →
                xs.insertIdx k pt = xs.take k ++ pt :: xs.drop k := by
              intro xs; induction xs with
              | nil => intro k hk; cases k with | zero => rfl | succ _ => simp at hk
              | cons x tl ih =>
                intro k hk; cases k with
                | zero => rfl
                | succ k' => simp [List.insertIdx_succ_cons, ih k' (by simp at hk; omega)]
            rw [htd curSet.vec ins hins_le, ptListLeBytes_insert curSet.vec ins pt, List.append_assoc,
              ptsTo_append (by simp [hpre, ptListLeBytes_length]; omega), hpre,
              ptsTo_append (by simp [ptListLeBytes_length]; omega),
              ptsTo_append (by simp)]
            unfold ptsToU16
            simp only [AtomSep.Pure.leBytes16_length, List.length_append, bv_add_ofNat_add,
              show ins * 4 + 4 = (ins + 1) * 4 by omega, sepConj_assoc]
          rw [← hrejoin_ins]; sep_perm
        · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
          · rw [bv_add_ofNat_add, show ins * 4 + 4 = (ins + 1) * 4 by omega]
          · rw [List.length_append, ptListLeBytes_length, hex4, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [List.length_append, ptListLeBytes_length, hex4, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [List.length_append, ptListLeBytes_length, hex4]; omega
  · -- Equal -> B23 overwrite y at b -> B9!
    have heq_val : (curSet.vec[b]'hb_lt).x.value = pt.x.value := by
      rw [htr_x] at hne_x
      have h := bne_eq_false_iff_eq.mp hne_x
      have ht := congrArg BitVec.toNat h
      have h1 := (curSet.vec[b]'hb_lt).x.value.isLt; have h2 := pt.x.value.isLt
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : (curSet.vec[b]'hb_lt).x.value.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pt.x.value.toNat < 2 ^ 32)] at ht
      exact BitVec.eq_of_toNat_eq ht
    have hrep_set : (curSet.replace pt).1 = { vec := curSet.vec.set b pt } := by
      rw [hbs_eq]; simp [heq_val]
    ir_enter; ir_steps
    rw [htr_y]
    rw [hrep_set, List.length_set] at hk
    refine VDec.IR.IRReaches.conseq ?_ hk
    have hrejoin_set : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (curSet.vec[b]'hb_lt).x.value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full pt.y.value ∗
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
private theorem dec_inner_loop_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (bufPtr outerBuf outPtr pbPtr : BitVec 64) (cap i : Nat) (R : SepProp)
    (hc63 : cap < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64) :
    ∀ (remChunks : Nat) (srcPtr : BitVec 64) (srcBs : List (BitVec 8)) (curSet : SortedSetPt),
      srcBs.length = (remChunks + 1) * 4 →
      SortedSetPtWf curSet →
      curSet.vec.length + (remChunks + 1) ≤ cap →
      srcPtr.toNat + srcBs.length ≤ 2 ^ 64 →
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 33
        [.i64 (BitVec.ofNat 64 i), .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 16#64]
        (DecBufState ab bufPtr cap (pushChunksExact4Val srcBs curSet) ∗
          ptsTo srcPtr .full srcBs ∗ R) tailPost →
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 10
        [.i64 srcPtr, .i64 (BitVec.ofNat 64 curSet.vec.length), .i64 bufPtr, .i64 1#64,
         .i64 (BitVec.ofNat 64 ((remChunks + 1) * 4)), .i64 (BitVec.ofNat 64 i),
         .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 16#64]
        (DecBufState ab bufPtr cap curSet ∗ ptsTo srcPtr .full srcBs ∗ R) tailPost
  | remChunks, srcPtr, srcBs, curSet, hlen_bs, hwf_cur, hcap_fit, hsrc_bnd, hdone => by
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
    have hlo : (BitVec.zeroExtend 64 (BitVec.truncate 32
        (Arm64.rev16_64 (BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0))))).truncate 16 = pt.x.value :=
      rev16_lo16_quad b0 b1 b2 b3
    have hlsr16 : (b3 ++ b2 ++ b1 ++ b0) >>> 16 =
        BitVec.truncate 32 ((BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0)) >>> 16) := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (b3 ++ b2 ++ b1 ++ b0).toNat < 2 ^ 32 := (b3 ++ b2 ++ b1 ++ b0).isLt
      simp only [BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 32 < 2 ^ 64)),
        Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hhi : (BitVec.zeroExtend 64 (BitVec.truncate 32
        (Arm64.rev16_64 (BitVec.zeroExtend 64 ((b3 ++ b2 ++ b1 ++ b0) >>> 16))))).truncate 16 =
        pt.y.value := by rw [hlsr16]; exact rev16_hi16_quad b0 b1 b2 b3
    -- Step from B9 after updating curSet -> nextSet!
    have hstep_b9 : IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 9
        [.i64 (BitVec.ofNat 64 ((remChunks + 1) * 4)), .i64 (BitVec.ofNat 64 i), .i64 (srcPtr + 4#64),
         .i64 (BitVec.ofNat 64 nextSet.vec.length), .i64 outerBuf, .i64 bufPtr,
         .i64 outPtr, .i64 pbPtr, .i64 1#64, .i64 16#64]
        (DecBufState ab bufPtr cap nextSet ∗
          ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗
          ptsTo (srcPtr + 4#64) .full restBs ∗ R) tailPost := by
      ir_enter
      have hsub4 : BitVec.ofNat 64 ((remChunks + 1) * 4) - 4#64 = BitVec.ofNat 64 (remChunks * 4) := by
        rw [show BitVec.ofNat 64 ((remChunks + 1) * 4) = BitVec.ofNat 64 (remChunks * 4) + 4#64 by
              rw [show (remChunks + 1) * 4 = remChunks * 4 + 4 by omega, BitVec.ofNat_add],
          BitVec.add_sub_cancel]
      rw [hsub4]
      ir_branch_bv hrem0
      · cases remChunks with
        | zero =>
          have hnil : restBs = [] := List.eq_nil_of_length_eq_zero (by simpa using hrest_len)
          subst hnil
          rw [hpush_eq] at hdone; dsimp only [pushChunksExact4Val] at hdone
          exact VDec.IR.IRReaches.conseq (by rw [hsrc_split]; sep_perm) hdone
        | succ r' =>
          exfalso
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hrem0)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      · cases remChunks with
        | zero => exfalso; exact absurd hrem0 (by decide)
        | succ r' =>
          rw [hpush_eq] at hdone
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (dec_inner_loop_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
              ab post tailPost bufPtr outerBuf outPtr pbPtr cap i
              (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ R)
              hc63 hbuf_bnd r' (srcPtr + 4#64) restBs nextSet hrest_len hwf_next (by omega)
              (add_ofNat_bound (n1 := 4) (n2 := restBs.length) (by simp at hsrc_bnd; omega))
              (VDec.IR.IRReaches.conseq (by rw [hsrc_split]; sep_perm) hdone))
    rw [hsrc_split]
    ir_enter; ir_steps
    ir_branch_bv hlen0
    · -- curSet.vec.length == 0 -> B16 -> B17 -> B9!
      have hlenz : curSet.vec.length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact ht
      have hvec_nil : curSet.vec = [] := List.eq_nil_of_length_eq_zero hlenz
      have hnext_eq : nextSet = { vec := [pt] } := by
        dsimp only [nextSet, SortedSetPt.push]; rw [hvec_nil]; rfl
      unfold DecBufState
      ir_enter; ir_steps
      ir_branch_bv hcap0
      · exfalso
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      · have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
            ((cap - curSet.vec.length) * 4) =
            (ptsToUninit bufPtr 2 ∗ ptsToUninit (bufPtr + 2#64) 2 ∗
              ptsToUninit (bufPtr + 4#64) ((cap - 1) * 4)) := by
          rw [hlenz]; simp only [Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
          have hs : cap * 4 = 2 + (2 + (cap - 1) * 4) := by omega
          rw [hs, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
        rw [huninit_split]
        ir_enter; ir_steps
        rw [hlo, hhi, show BitVec.zeroExtend 64 (1#32 : BitVec 32) = BitVec.ofNat 64 1 from rfl]
        rw [hnext_eq] at hstep_b9
        refine VDec.IR.IRReaches.conseq ?_ hstep_b9
        unfold DecBufState
        simp only [List.length_singleton, Nat.one_mul, hvec_nil, ptListLeBytes_nil,
          AtomSep.ptsTo_nil, emp_sepConj]
        have hpt1 : (ptsToU16 bufPtr .full pt.x.value ∗ ptsToU16 (bufPtr + 2#64) .full pt.y.value) =
            ptsTo bufPtr .full (ptListLeBytes [pt]) := by
          unfold ptsToU16 ptListLeBytes
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [ptsTo_append (by simp), AtomSep.Pure.leBytes16_length]
        rw [← hpt1]; sep_perm
    · -- curSet.vec.length > 0 -> B11 (compare with last element)
      have hlen_pos : 1 ≤ curSet.vec.length := by
        by_contra h0
        have hz : curSet.vec.length = 0 := by omega
        rw [hz] at hlen0; exact absurd hlen0 (by decide)
      have hlast_lt : curSet.vec.length - 1 < curSet.vec.length := by omega
      have hlast_pt := focus_pt_at bufPtr curSet.vec (curSet.vec.length - 1) hlast_lt (by omega)
      have htr_x : BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0))))) &&& 0xffff#32 =
          BitVec.zeroExtend 32 pt.x.value := by
        rw [← hlo]; bv_solve
      unfold DecBufState
      rw [hlast_pt]
      ir_enter; ir_steps
      rw [htr_x]
      ir_branch_bv hord_eq0
      · -- Ord::Equal -> B8 overwrite last element -> B9!
        have heq_last : pt.x.value = (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value := by
          by_cases h1 : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat
          · by_cases h2 : pt.x.value.toNat ≤ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat
            · exact BitVec.eq_of_toNat_eq (by omega)
            · simp [h1, h2] at hord_eq0
          · simp [h1] at hord_eq0
        have hnext_eq : nextSet = { vec := curSet.vec.set (curSet.vec.length - 1) pt } := by
          dsimp only [nextSet, SortedSetPt.push]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
          have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .eq := by
            dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]; simp [heq_last]
          rw [hcmp]; dsimp only
          congr 1
          apply List.ext_getElem (by simp; omega)
          intro k hk1 hk2
          by_cases hk_last : k = curSet.vec.length - 1
          · subst hk_last
            simp [List.getElem_append_right, List.length_dropLast]
          · have hk_lt : k < curSet.vec.dropLast.length := by
              simp only [List.length_append, List.length_dropLast, List.length_singleton] at hk1
              rw [List.length_dropLast]; omega
            rw [List.getElem_append_left hk_lt, List.getElem_dropLast, List.getElem_set_ne (by omega)]
        have htr16 (v : BitVec 64) : BitVec.truncate 16 (BitVec.truncate 32 v) = v.truncate 16 := by bv_solve
        ir_enter; ir_steps
        rw [htr16, htr16, hlo, hhi]
        rw [hnext_eq, List.length_set] at hstep_b9
        refine VDec.IR.IRReaches.conseq ?_ hstep_b9
        unfold DecBufState; dsimp only; simp only [List.length_set]
        have hrejoin : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4)) .full pt.x.value ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) + 2#64) .full pt.y.value ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1 + 1) * 4)) .full
              (ptListLeBytes (curSet.vec.drop (curSet.vec.length - 1 + 1)))) =
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.set (curSet.vec.length - 1) pt)) := by
          have hpre : (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))).length =
              (curSet.vec.length - 1) * 4 := by
            rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hlast_lt)]
          rw [ptListLeBytes_set curSet.vec (curSet.vec.length - 1) hlast_lt pt, List.append_assoc,
            ptsTo_append (by simp [ptListLeBytes_length]; omega), hpre,
            ptsTo_append (by simp [ptListLeBytes_length]; omega), ptsTo_append (by simp)]
          unfold ptsToU16
          simp only [AtomSep.Pure.leBytes16_length, List.length_append, bv_add_ofNat_add,
            show (curSet.vec.length - 1) * 4 + 4 = (curSet.vec.length - 1 + 1) * 4 by omega, sepConj_assoc]
        rw [← hrejoin]; sep_perm
      · -- Not Equal -> B12 (check byte != 1 -> Less vs Greater)
        have hne_last : pt.x.value.toNat ≠ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat := by
          intro heq; simp [heq] at hord_eq0
        ir_enter
        ir_branch_bv hne_ord1
        · -- Less -> B18 -> (B19 | B20 -> B21) -> B22..B27 -> B9!
          have hlt_last : pt.x.value.toNat < (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat := by
            by_cases h1 : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat
            · have h2 : ¬ (pt.x.value.toNat ≤ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) := by omega
              simp [h1, h2] at hne_ord1
            · omega
          have hnext_eq : nextSet = (curSet.replace pt).1 := by
            dsimp only [nextSet, SortedSetPt.push]
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
            have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .lt := by
              dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]; simp [hlt_last]
            rw [hcmp]
          obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_cur hlen_pos pt
          set b := hwBisectLoop curSet.vec pt.x.value 0 curSet.vec.length
          have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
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
          rw [hnext_eq] at hstep_b9
          have hgo22 := dec_replace_b22_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
            ab post tailPost bufPtr (srcPtr + 4#64) outerBuf outPtr pbPtr
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0)))))
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 ((b3 ++ b2 ++ b1 ++ b0) >>> 16)))))
            curSet pt cap ((remChunks + 1) * 4) i b
            (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗
              ptsTo (srcPtr + 4#64) .full restBs ∗ R)
            hwf_cur hlen_pos (by omega) hc63 hbuf_bnd hb_lt hrep_eq hlo hhi
            (VDec.IR.IRReaches.conseq (by sep_perm) hstep_b9)
          ir_enter
          ir_branch_bv hne1
          · -- curSet.vec.length > 1 -> B20 -> B21 -> B22
            have hgt1 : 1 < curSet.vec.length := by
              by_contra hle; have heq1 : curSet.vec.length = 1 := by omega
              rw [heq1] at hne1; exact absurd hne1 (by decide)
            ir_enter
            refine VDec.IR.IRReaches.conseq (by rw [hlast_pt]; sep_perm)
              (dec_bisect_b21_ir bufPtr curSet.vec _ _ _ _ _ _ _ _ _ _ _ _
                hlen65536 (by omega) curSet.vec.length 0 hgt1 (by omega) ?_)
            rw [hlo]
            exact VDec.IR.IRReaches.conseq (by unfold DecBufState; sep_perm) hgo22
          · -- curSet.vec.length = 1 -> B19 -> B22 (b = 0)
            have heq1 : curSet.vec.length = 1 := by
              have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hne1)
              rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)] at ht; exact ht
            have hb0 : b = 0 := by dsimp only [b]; rw [heq1]; unfold hwBisectLoop; rfl
            ir_enter
            rw [hb0] at hgo22
            exact VDec.IR.IRReaches.conseq (by unfold DecBufState; rw [hlast_pt]; sep_perm) hgo22
        · -- Greater -> B13 -> B14 (fast append!) -> B9!
          have hgt_last : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat < pt.x.value.toNat := by
            by_cases h1 : (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat ≤ pt.x.value.toNat
            · omega
            · simp [h1] at hne_ord1
          have hnext_eq : nextSet = { vec := curSet.vec ++ [pt] } := by
            dsimp only [nextSet, SortedSetPt.push]
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]; dsimp only
            have hcmp : pt.cmp (curSet.vec[curSet.vec.length - 1]'hlast_lt) = .gt := by
              dsimp only [Pt.cmp, Ord.compare, compareOfLessAndEq]
              simp [show ¬ (pt.x.value.toNat < (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat) by omega,
                show pt.x.value.toNat ≠ (curSet.vec[curSet.vec.length - 1]'hlast_lt).x.value.toNat by omega]
            rw [hcmp]
          ir_enter; ir_steps
          ir_branch_bv hcap_eq
          · exfalso
            have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcap_eq)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
          · have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4))
                ((cap - curSet.vec.length) * 4) =
                (ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 2 ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4) + 2#64) 2 ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
                    ((cap - (curSet.vec.length + 1)) * 4)) := by
              have hs : (cap - curSet.vec.length) * 4 = 2 + (2 + (cap - (curSet.vec.length + 1)) * 4) := by omega
              rw [hs, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                BitVec.add_assoc (bufPtr + _), show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
                bv_add_ofNat_add bufPtr (curSet.vec.length * 4) 4,
                show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
            rw [huninit_split, lsl2_eq_mul4 (by omega : curSet.vec.length * 4 < 2 ^ 64)]
            ir_enter; ir_steps
            ir_branch_bv hcc_ok
            · rw [hlo, hhi,
                show BitVec.ofNat 64 curSet.vec.length + 1#64 = BitVec.ofNat 64 (curSet.vec.length + 1) by
                  rw [BitVec.ofNat_add]]
              rw [hnext_eq, List.length_append, List.length_singleton] at hstep_b9
              refine VDec.IR.IRReaches.conseq ?_ hstep_b9
              unfold DecBufState; dsimp only
              simp only [List.length_append, List.length_singleton]
              rw [ptListLeBytes_snoc, ptsTo_append (by simp [ptListLeBytes_length]; omega),
                ptListLeBytes_length, ptsTo_append (by simp), AtomSep.Pure.leBytes16_length, hlast_pt]
              unfold ptsToU16; sep_perm
            · exfalso
              simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
                show (1#64 : BitVec 64).toNat = 1 from rfl] at hcc_ok
              rw [Nat.mod_eq_of_lt (by omega)] at hcc_ok
              omega

/-! ## 5. Outer 16-Bucket Loop (`B1`, `B33`/`B2`, `B3..B7`/`B32`) -/

private theorem dec_b1_init_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (pbPtr outPtr outerBuf : BitVec 64) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 416 ≤ 2 ^ 64)
    (hk : IRReaches spqrPolyDecFromPbIR callees ab post 3
      [.i64 0#64, .i64 24#64, .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 16#64, .i64 outerBuf]
      (ZeroHdr24SliceOwn (ab 0) 16 ∗ ptsToUninit (ab 0 + 384#64) 32 ∗
        ptsToU64 (pbPtr + 8#64) .full outerBuf ∗ R) tailPost) :
    IRReaches spqrPolyDecFromPbIR callees ab post 1
      [.i64 pbPtr, .i64 outPtr, .i64 16#64]
      (ptsToUninit (ab 0) 416 ∗ ptsToU64 (pbPtr + 8#64) .full outerBuf ∗ R) tailPost := by
  have hsplit : ptsToUninit (ab 0) 416 = UninitSizes (ab 0)
      [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16, 32] := by
    exact ptsToUninit_split_sizes (ab 0)
      [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16, 16, 16, 16, 16, 32] (by decide)
  rw [hsplit]
  dsimp only [UninitSizes]
  simp only [bv_add_ofNat_add, Nat.reduceAdd]
  ir_enter; ir_steps
  have hfold_emp : emp ⊢ ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 384) 0 := Entails.rfl
  refine VDec.IR.IRReaches.conseq (by
    have h0 := sepConj_emp (ptsToUninit (ab 0 + 384#64) 32)
    sep_perm : _ ⊢ emp ∗ _) ?_
  ir_sep_apply hfold_emp
  have hstep := fold_zslice16 (ab 0) (by omega)
  simp only [BitVec.add_assoc]
  ir_sep_apply (hstep 0 360 (by decide))
  ir_sep_apply (hstep 1 336 (by decide))
  ir_sep_apply (hstep 2 312 (by decide))
  ir_sep_apply (hstep 3 288 (by decide))
  ir_sep_apply (hstep 4 264 (by decide))
  ir_sep_apply (hstep 5 240 (by decide))
  ir_sep_apply (hstep 6 216 (by decide))
  ir_sep_apply (hstep 7 192 (by decide))
  ir_sep_apply (hstep 8 168 (by decide))
  ir_sep_apply (hstep 9 144 (by decide))
  ir_sep_apply (hstep 10 120 (by decide))
  ir_sep_apply (hstep 11 96 (by decide))
  ir_sep_apply (hstep 12 72 (by decide))
  ir_sep_apply (hstep 13 48 (by decide))
  ir_sep_apply (hstep 14 24 (by decide))
  ir_sep_apply (hstep 15 0 (by decide))
  rw [show ab 0 + (0 : BitVec 64) = ab 0 by bv_solve]
  exact VDec.IR.IRReaches.conseq (by sep_perm) hk

private theorem dec_b33_b2_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (Block : BitVec 64 → Nat → SepProp)
    (outerBuf outPtr pbPtr : BitVec 64) (i rem : Nat) (newSet : SortedSetPt) (R : SepProp)
    (hslot24 : (ab 0 + BitVec.ofNat 64 (i * 24)).toNat + 24 ≤ 2 ^ 64)
    (hir : i + (rem + 1) = 16)
    (hnext : ∀ (r' : Nat), rem = r' + 1 →
      IRReaches spqrPolyDecFromPbIR callees ab post 3
        [.i64 (BitVec.ofNat 64 (i + 1)), .i64 24#64, .i64 outerBuf, .i64 outPtr, .i64 pbPtr,
         .i64 16#64, .i64 outerBuf]
        (ptsToUninit (ab 0 + 384#64) 24 ∗
          SortedSetPtOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R) tailPost)
    (hdone : rem = 0 →
      IRReaches spqrPolyDecFromPbIR callees ab post 44
        [.i64 outPtr, .i64 pbPtr, .i64 outerBuf]
        (ptsToUninit (ab 0 + 384#64) 24 ∗
          SortedSetPtOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full newSet ∗ R) tailPost) :
    IRReaches spqrPolyDecFromPbIR callees ab post 33
      [.i64 (BitVec.ofNat 64 i), .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 16#64]
      (SortedSetPtOwn Block (ab 0 + 384#64) .full newSet ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗ R) tailPost := by
  unfold SortedSetPtOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun sCap => ?_
  rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun sBuf => ?_
  dsimp only; rw [sepConj_assoc]
  refine VDec.IR.IRReaches.pure_left fun ⟨_, hs_mod4, hs_le, hs_cap63, hs_req63, hs_ne, hs_al, hs_bnd⟩ => ?_
  simp only [↓reduceIte]
  have hmadd : ab 0 + BitVec.ofNat 64 i * BitVec.zeroExtend 64 (24#32 : BitVec 32) =
      ab 0 + BitVec.ofNat 64 (i * 24) := by
    congr 1; simp [BitVec.ofNat_mul]
  ir_enter
  rw [hmadd]; ir_steps
  ir_branch_bv hcap_old0
  · -- Old slot cap is 0 -> B2!
    have hpair_src : (ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 384#64 + 8#64) .full sBuf) =
        ptsTo (ab 0 + 384#64) .full (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) := by
      unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    have hpair_dst : (ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64) =
        ptsTo (ab 0 + BitVec.ofNat 64 (i * 24)) .full (leBytes64 0#64 ++ leBytes64 2#64) := by
      unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    have h400' : ab 0 + 384#64 + 16#64 = ab 0 + 400#64 := by rw [BitVec.add_assoc]; rfl
    rw [h400']
    ir_sep_rw [hpair_src, hpair_dst]
    ir_enter; ir_steps
    have hq_eq : leBytes128 (word128OfBytesLE
        (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) 0) =
        leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf := by
      have hl : (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf).length = 16 := by simp
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hl]), List.drop_zero,
        List.take_of_length_le (by rw [hl])]
    rw [hq_eq, show (384 : BitVec 64) = 384#64 from rfl, ← hpair_src]
    have hpair_new : ptsTo (ab 0 + BitVec.ofNat 64 (i * 24)) .full
        (leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf) =
        (ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full sBuf) := by
      unfold ptsToU64; rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    rw [hpair_new]
    have hrepack_slot : (ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full sBuf ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full
          (BitVec.ofNat 64 ((ptListLeBytes newSet.vec).length / 4)) ∗
        (if sCap = 0 then emp else
          ptsTo sBuf .full (ptListLeBytes newSet.vec) ∗
          (ptsToUninit (sBuf + BitVec.ofNat 64 ((ptListLeBytes newSet.vec).length / 4 * 4))
              ((sCap - (ptListLeBytes newSet.vec).length / 4) * 4) ∗
            Block sBuf (sCap * 4)))) ⊢
        SortedSetPtOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full newSet := by
      unfold SortedSetPtOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ sCap); refine Entails.trans ?_ (sepExists_intro _ sBuf)
      exact pure_sepConj_intro_left ⟨hslot24, hs_mod4, hs_le, hs_cap63, hs_req63, hs_ne, hs_al, hs_bnd⟩
        (by simp only [↓reduceIte]; sep_cancel)
    have hreclaim24 : (ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 384#64 + 8#64) .full sBuf ∗
        ptsToU64 (ab 0 + 400#64) .full
          (BitVec.ofNat 64 ((ptListLeBytes newSet.vec).length / 4))) ⊢
        |==> ptsToUninit (ab 0 + 384#64) 24 := by
      refine Entails.trans (sepConj_mono (bupd_u64_to_uninit _ _)
        (sepConj_mono (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
          (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      rw [show ab 0 + 400#64 = ab 0 + 384#64 + 8#64 + 8#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
        ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
      exact Entails.rfl
    have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
    ir_branch_bv heq16
    · cases rem with
      | zero =>
        refine VDec.IR.IRReaches.bupd ?_ (hdone rfl)
        refine Entails.trans (by sep_rw [hrepack_slot]; sep_perm)
          (Entails.trans (sepConj_mono hreclaim24 (bupd_intro _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
      | succ r' =>
        exfalso
        rw [hadd1] at heq16
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq16)
        rw [BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega)] at ht; omega
    · cases rem with
      | zero =>
        exfalso
        rw [hadd1, show i + 1 = 16 by omega] at heq16
        exact absurd heq16 (by decide)
      | succ r' =>
        rw [hadd1]
        refine VDec.IR.IRReaches.bupd ?_ (hnext r' rfl)
        refine Entails.trans (by sep_rw [hrepack_slot]; sep_perm)
          (Entails.trans (sepConj_mono hreclaim24 (bupd_intro _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))
  · exfalso; exact absurd hcap_old0 (by decide)

set_option maxHeartbeats 400000 in
private theorem dec_outer_loop_b3_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64) (post : List Val → SepProp)
    (outPtr pbPtr outerBuf : BitVec 64) (outerCap : Nat) (pb : ProtoPolynomialDecoder)
    (pad7 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hab_bnd : (ab 0).toNat + 416 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hall_max : ∀ bs ∈ pb.pts, bs.length ≤ maxReq) (hmax_le : maxReq ≤ MAX_MALLOC_REQ)
    (hHeapMono : ∀ {p1 p2 s1 s2}, p1 ≤ p2 → s1 ≤ s2 → Heap p2 s2 ⊢ Heap p1 s1)
    (hpost : ∀ rv, (match rv with
      | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
          ptsToUninit pbPtr 0x28 ∗
          Heap (physAvail - decFromPbExactCost allocPhys pb)
            (slotsAvail - decFromPbExactCost allocSlots pb)
      | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 416 ∗ emp ⊢ post rv) :
    ∀ (rem i : Nat) (accSets : List SortedSetPt) (restPts : List (List (BitVec 8))) (remP remS : Nat),
      i + (rem + 1) = 16 → accSets.length = i →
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
      IRReaches spqrPolyDecFromPbIR
        (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 3
        [.i64 (BitVec.ofNat 64 i), .i64 24#64, .i64 outerBuf, .i64 outPtr, .i64 pbPtr,
         .i64 16#64, .i64 outerBuf]
        (SortedSetSliceOwn Block (ab 0) .full accSets ∗
          ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 (i * 24)) (rem + 1) ∗
          ptsToUninit (ab 0 + 384#64) 32 ∗
          ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
          SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full restPts ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
          Block outerBuf (outerCap * 24) ∗ Heap remP remS)
        (fun rv => match rv with
          | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
              ptsToUninit pbPtr 0x28 ∗
              Heap (physAvail - decFromPbExactCost allocPhys pb)
                (slotsAvail - decFromPbExactCost allocSlots pb)
          | _ => ⌜False⌝)
  | rem, i, accSets, restPts, remP, remS, hir, hacc_len, hwf_acc, hpb_split, hres_inv, hp_le, hs_le, hp_ge, hs_ge => by
    have hrest_len : restPts.length = rem + 1 := by
      have := congrArg List.length hpb_split
      rw [List.length_append, List.length_take_of_le (by omega), hpb16] at this; omega
    obtain ⟨pts_i, tailPts, rfl⟩ : ∃ x tl, restPts = x :: tl := by
      cases restPts with | nil => simp at hrest_len | cons x tl => exact ⟨x, tl, rfl⟩
    have hmem_i : pts_i ∈ pb.pts := by rw [hpb_split]; simp
    have hmax_i : pts_i.length ≤ maxReq := hall_max pts_i hmem_i
    have hpts_lt63 : pts_i.length < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax_le; omega
    dsimp only [SpqrByteVecSliceOwn, ZeroHdr24SliceOwn]
    rw [bv_add_ofNat_add outerBuf (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega,
      bv_add_ofNat_add (ab 0) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
    refine VDec.IR.IRReaches.conseq
      (by sep_perm : _ ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗ _) ?_
    unfold SpqrByteVecOwn
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inCap => ?_
    rw [sepExists_sepConj_left]; refine VDec.IR.IRReaches.exists_left fun inBuf => ?_
    rw [sepConj_assoc]; refine VDec.IR.IRReaches.pure_left fun ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ => ?_
    simp only [↓reduceIte]
    ir_pure_left hslot24
    have hrepack_in : (ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
        (if inCap = 0 then emp else ptsTo inBuf .full pts_i ∗
          (ptsToUninit (inBuf + BitVec.ofNat 64 pts_i.length) (inCap - pts_i.length) ∗ Block inBuf inCap))) ⊢
        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ inCap); refine Entails.trans ?_ (sepExists_intro _ inBuf)
      exact pure_sepConj_intro_left ⟨hin24, hin_le, hin_cap63, hin_ne, hin_bnd⟩ (by simp only [↓reduceIte]; sep_cancel)
    have hjoin_pb : (SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts) =
        SpqrByteVecSliceOwn Block outerBuf .full pb.pts := by
      conv_rhs => rw [hpb_split]
      rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
      dsimp only [SpqrByteVecSliceOwn]
      rw [bv_add_ofNat_add, show i * 24 + 24 = (i + 1) * 24 by omega]
    have hmadd_in : outerBuf + BitVec.ofNat 64 i * 24#64 = outerBuf + BitVec.ofNat 64 (i * 24) := by
      congr 1; simp [BitVec.ofNat_mul]
    ir_enter; ir_steps
    rw [hmadd_in]
    rw [and3_eq_mod4 (by omega)]
    ir_branch_bv hmod4_ne
    · -- pts_i.length % 4 ≠ 0 -> B37 error exit!
      have hmod4_nz : pts_i.length % 4 ≠ 0 := by
        intro hz
        rw [hz] at hmod4_ne
        exact absurd hmod4_ne (by decide)
      have hval_err : polyDecoderFromPbVal pb = .error .serializationInvalid := by
        rw [← hres_inv]; unfold decodeDecoderPbPtsVal
        simp [hmod4_nz]; rfl
      rw [hval_err] at hpost ⊢
      have hslice16 : (SortedSetSliceOwn Block (ab 0) .full accSets ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
          ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
          SortedSetSliceOwn Block (ab 0) .full (accSets ++ List.replicate (rem + 1) SortedSetPt.new) := by
        rw [sortedSetSliceOwn_append, hacc_len]
        have hz : (ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
            ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
            ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 ((i + 1) * 24)) rem) ⊢
            SortedSetSliceOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full
              (List.replicate (rem + 1) SortedSetPt.new) := by
          refine Entails.trans ?_ (zeroHdr24SliceOwn_to_sortedSetSliceOwn Block (rem + 1) _)
          dsimp only [ZeroHdr24SliceOwn]
          rw [bv_add_ofNat_add (ab 0) (i * 24) 24, show i * 24 + 24 = (i + 1) * 24 by omega]
          exact pure_sepConj_intro_left hslot24 (by sep_cancel)
        sep_rw [hz]; sep_perm
      refine VDec.IR.IRReaches.conseq ?_
        (dec_b37_err_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
          outPtr pbPtr outerBuf outerCap pb pad7 (accSets ++ List.replicate (rem + 1) SortedSetPt.new)
          physAvail slotsAvail remP remS hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd
          (by simp [hacc_len]; omega) hHeapMono
          (Nat.le_trans hp_ge (Nat.sub_le _ _)) (Nat.le_trans hs_ge (Nat.sub_le _ _)) hpost)
      sep_rw [hslice16, hrepack_in, Entails.of_eq hjoin_pb]; sep_perm
    · -- pts_i.length % 4 = 0 -> B4 -> (B32 if 0, else B5 -> B6 -> B7 -> inner -> B33) -> B2
      have hmod4 : pts_i.length % 4 = 0 := by
        simp only [decide_eq_false_iff_not, not_not] at hmod4_ne
        have ht := congrArg BitVec.toNat hmod4_ne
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
      have hsplit32 : ptsToUninit (ab 0 + 384#64) 32 =
          (ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 8) := by
        rw [show ab 0 + 408#64 = ab 0 + 384#64 + 24#64 by rw [BitVec.add_assoc]; rfl,
          ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64)]
      have hrejoin32 : (ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 8) =
          ptsToUninit (ab 0 + 384#64) 32 := hsplit32.symm
      -- Continuation from B33!
      have hstep_b33 : ∀ (remP' remS' : Nat),
          (tailPts.map fun bs => optAllocCost allocPhys bs.length).sum ≤ remP' →
          (tailPts.map fun bs => optAllocCost allocSlots bs.length).sum ≤ remS' →
          physAvail - decFromPbExactCost allocPhys pb ≤
            remP' - (tailPts.map fun bs => optAllocCost allocPhys bs.length).sum →
          slotsAvail - decFromPbExactCost allocSlots pb ≤
            remS' - (tailPts.map fun bs => optAllocCost allocSlots bs.length).sum →
          IRReaches spqrPolyDecFromPbIR
            (decFromPbCalleeEnv pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN) ab post 33
            [.i64 (BitVec.ofNat 64 i), .i64 outerBuf, .i64 outPtr, .i64 pbPtr, .i64 16#64]
            (SortedSetPtOwn Block (ab 0 + 384#64) .full newSet ∗
              ptsToUninit (ab 0 + 408#64) 8 ∗
              SortedSetSliceOwn Block (ab 0) .full accSets ∗
              ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
              ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
              ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
              ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
              ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
              SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i ∗
              SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
              Block outerBuf (outerCap * 24) ∗ Heap remP' remS')
            (fun rv => match rv with
              | [] => PolyDecoderResOwn Block outPtr (polyDecoderFromPbVal pb) ∗
                  ptsToUninit pbPtr 0x28 ∗
                  Heap (physAvail - decFromPbExactCost allocPhys pb)
                    (slotsAvail - decFromPbExactCost allocSlots pb)
              | _ => ⌜False⌝) := by
        intro remP' remS' hp_le' hs_le' hp_ge' hs_ge'
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (dec_b33_b2_ir Block outerBuf outPtr pbPtr i rem newSet _ hslot24 hir ?_ ?_)
        · intro r' hr'; subst hr'
          have htake1 : pb.pts = pb.pts.take (i + 1) ++ tailPts := take_succ_split (by omega) hpb_split
          have hacc_append : (SortedSetSliceOwn Block (ab 0) .full accSets ∗
              SortedSetPtOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full newSet) ⊢
              SortedSetSliceOwn Block (ab 0) .full (accSets ++ [newSet]) := by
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
          refine VDec.IR.IRReaches.conseq (by sep_rw [hacc_append, Entails.of_eq hjoin_in]; rw [← hrejoin32]; sep_perm)
            (dec_outer_loop_b3_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
              outPtr pbPtr outerBuf outerCap pb pad7 physAvail slotsAvail
              hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd hall_max hmax_le hHeapMono hpost
              r' (i + 1) (accSets ++ [newSet]) tailPts remP' remS' (by omega) (by simp [hacc_len])
              (fun s hs => by simp at hs; rcases hs with h1 | rfl; exact hwf_acc s h1; exact hwf_new)
              htake1 hres_next hp_le' hs_le' hp_ge' hs_ge')
        · intro hr0; subst hr0
          have htail_nil : tailPts = [] := by simp at hrest_len; exact hrest_len
          subst htail_nil
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hp_ge' hs_ge'
          simp only [decodeDecoderPbPtsVal, Except.map, List.append_nil] at hres_next
          rw [← hres_next] at hpost ⊢
          dsimp only [ZeroHdr24SliceOwn]
          have hacc_append : (SortedSetSliceOwn Block (ab 0) .full accSets ∗
              SortedSetPtOwn Block (ab 0 + BitVec.ofNat 64 (i * 24)) .full newSet) ⊢
              SortedSetSliceOwn Block (ab 0) .full (accSets ++ [newSet]) := by
            rw [sortedSetSliceOwn_append, hacc_len]; dsimp only [SortedSetSliceOwn]; rw [sepConj_emp]; exact Entails.rfl
          have hjoin_all : (SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
              SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (i * 24)) .full pts_i) =
              SpqrByteVecSliceOwn Block outerBuf .full pb.pts := by
            conv_rhs => rw [hpb_split]
            rw [byteVecSliceOwn_append, List.length_take_of_le (by omega)]
            dsimp only [SpqrByteVecSliceOwn]; rw [sepConj_emp]
          refine VDec.IR.IRReaches.conseq (by
            sep_rw [hacc_append, Entails.of_eq hjoin_all]; rw [← hrejoin32]; sep_perm)
            (dec_b44_ok_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN ab post
              outPtr pbPtr outerBuf outerCap pb pad7 (accSets ++ [newSet])
              physAvail slotsAvail remP' remS' hab_bnd hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd
              (by simp [hacc_len]; omega)
              (fun s hs => by simp at hs; rcases hs with h1 | rfl; exact hwf_acc s h1; exact hwf_new)
              hHeapMono hp_ge' hs_ge' hpost)
      -- Now step B4!
      have hsplit32' : ptsToUninit (ab 0 + 384#64) 32 =
          (ptsToUninit (ab 0 + 384#64) 16 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 408#64) 8) := by
        change ptsToUninit (ab 0 + 384#64) (16 + (8 + 8)) = _
        rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl,
          show ab 0 + 400#64 + 8#64 = ab 0 + 408#64 by rw [BitVec.add_assoc]; rfl]
      ir_enter
      ir_branch_bv hlen0
      · -- pts_i = [] -> B32 -> B33
        have hlenz : pts_i.length = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
        have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hlenz
        have hopt0 : optAllocCost allocPhys pts_i.length = 0 ∧ optAllocCost allocSlots pts_i.length = 0 := by
          simp [optAllocCost, hlenz]
        rw [hsplit32']
        ir_enter; ir_steps
        have hss0 : (ptsToU64 (ab 0 + 384#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 384#64 + 8#64) .full 2#64 ∗
            ptsToU64 (ab 0 + 400#64) .full 0#64) ⊢
            SortedSetPtOwn Block (ab 0 + 384#64) .full newSet := by
          dsimp only [newSet]; rw [hpts_nil]; dsimp only [pushChunksExact4Val, SortedSetPt.new]
          unfold SortedSetPtOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 2#64)
          simp only [ptListLeBytes_nil, List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
          refine pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 384) (n2 := 24) (by omega),
            trivial, Nat.le_refl 0, by decide, by decide, by decide, by decide,
            by have := (2#64 : BitVec 64).isLt; omega⟩ ?_
          rw [show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]; sep_cancel
        refine VDec.IR.IRReaches.conseq ?_
          (hstep_b33 remP remS (by simp [hopt0.1] at hp_le; omega) (by simp [hopt0.2] at hs_le; omega)
            (by simp [hopt0.1] at hp_ge; omega) (by simp [hopt0.2] at hs_ge; omega))
        sep_rw [hss0, hrepack_in]; sep_perm
      · -- pts_i.length > 0 -> B5 (shim + alloc(len, 2)) -> B6 -> B7 -> inner -> B33
        have hpts_pos : 0 < pts_i.length := by
          by_contra h0; have hz : pts_i.length = 0 := by omega
          rw [hz] at hlen0; exact absurd hlen0 (by decide)
        have hchunks_pos : 1 ≤ pts_i.length / 4 := by omega
        have hin_cap_ne0 : inCap ≠ 0 := by omega
        simp only [hin_cap_ne0, ↓reduceIte] at hrepack_in ⊢
        have hopt_p : optAllocCost allocPhys pts_i.length = allocPhys pts_i.length := by
          unfold optAllocCost; simp [show pts_i.length ≠ 0 by omega]
        have hopt_s : optAllocCost allocSlots pts_i.length = allocSlots pts_i.length := by
          unfold optAllocCost; simp [show pts_i.length ≠ 0 by omega]
        ir_enter
        ir_call rustNoAllocShimSpec
        · ir_steps
          ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, remP, remS, allocSN,
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  show (BitVec.zeroExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl]
                exact ⟨by omega, hmax_i, by decide, by omega,
                  by simp [hopt_p] at hp_le; omega, by simp [hopt_s] at hs_le; omega⟩) with newBuf
          refine VDec.IR.wpOps_pure_left fun ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩ => ?_
          dsimp [USER_VA_LIMIT] at hnew_bnd
          have hlen_toNat : (BitVec.ofNat 64 pts_i.length).toNat = pts_i.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hlen_toNat] at hnew_bnd ⊢
          ir_steps
          ir_branch_bv hnull
          · exfalso; exact hnew_ne (beq_iff_eq.mp hnull)
          · rw [hsplit32']
            ir_enter; ir_steps
            have hcap_eq_div : (BitVec.ofNat 64 pts_i.length) >>> 2 = BitVec.ofNat 64 (pts_i.length / 4) := by
              conv_lhs => rw [show pts_i.length = (pts_i.length / 4) * 4 by omega]
              exact lsr2_of_mul4 (by omega)
            have hand_eq : BitVec.ofNat 64 pts_i.length &&& 0xfffffffffffffffc#64 =
                BitVec.ofNat 64 pts_i.length := by
              rw [show pts_i.length = (pts_i.length / 4) * 4 by omega]
              exact and_neg4_of_mul4 (by omega)
            rw [hcap_eq_div, hand_eq]
            ir_branch_bv hlen_z
            · exfalso
              simp only [decide_eq_true_eq] at hlen_z
              have ht := congrArg BitVec.toNat hlen_z
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
            · ir_enter; ir_steps
              have hlen_chunks : pts_i.length = (pts_i.length / 4 - 1 + 1) * 4 := by omega
              have hinner := dec_inner_loop_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN
                ab post _ newBuf outerBuf outPtr pbPtr (pts_i.length / 4) i
                (Block newBuf pts_i.length ∗ ptsToUninit (ab 0 + 408#64) 8 ∗
                  SortedSetSliceOwn Block (ab 0) .full accSets ∗
                  ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24)) .full 0#64 ∗
                  ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 8#64) .full 2#64 ∗
                  ptsToU64 (ab 0 + BitVec.ofNat 64 (i * 24) + 16#64) .full 0#64 ∗
                  ZeroHdr24SliceOwn (ab 0 + BitVec.ofNat 64 ((i + 1) * 24)) rem ∗
                  ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                  SpqrByteVecSliceOwn Block outerBuf .full (pb.pts.take i) ∗
                  ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24)) .full (BitVec.ofNat 64 inCap) ∗
                  ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 8#64) .full inBuf ∗
                  ptsToU64 (outerBuf + BitVec.ofNat 64 (i * 24) + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
                  ptsToUninit (inBuf + BitVec.ofNat 64 pts_i.length) (inCap - pts_i.length) ∗
                  Block inBuf inCap ∗
                  SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 ((i + 1) * 24)) .full tailPts ∗
                  ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                  Block outerBuf (outerCap * 24) ∗
                  Heap (remP - allocPhys pts_i.length) (remS - allocSlots pts_i.length))
                (by omega) (by omega) (pts_i.length / 4 - 1) inBuf pts_i SortedSetPt.new
                hlen_chunks List.Pairwise.nil (by simp [SortedSetPt.new]; omega)
                (by omega)
                (by
                  have hss_new : (DecBufState ab newBuf (pts_i.length / 4) newSet ∗
                        Block newBuf pts_i.length) ⊢
                        SortedSetPtOwn Block (ab 0 + 384#64) .full newSet := by
                    have hlen_le_cap : newSet.vec.length ≤ pts_i.length / 4 := by
                      have h1 := pushChunksExact4Val_len_le pts_i SortedSetPt.new
                      simp only [SortedSetPt.new, List.length_nil, Nat.zero_add] at h1
                      exact h1
                    have hcap_ne0 : pts_i.length / 4 ≠ 0 := by omega
                    unfold DecBufState SortedSetPtOwn SpqrFlatVecOwn
                    refine Entails.trans ?_ (sepExists_intro _ (pts_i.length / 4))
                    refine Entails.trans ?_ (sepExists_intro _ newBuf)
                    dsimp only
                    simp only [ptListLeBytes_length, Nat.mul_div_cancel _ (by decide : 0 < 4),
                      show (pts_i.length / 4) * 4 = pts_i.length by omega, hcap_ne0, ↓reduceIte]
                    refine pure_sepConj_intro_left
                      ⟨add_ofNat_bound (n1 := 384) (n2 := 24) (by omega),
                       trivial, hlen_le_cap, by omega, by omega, hnew_ne, by omega, by omega⟩ ?_
                    rw [show ab 0 + 384#64 + 8#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
                      show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]
                    sep_perm
                  refine VDec.IR.IRReaches.conseq ?_
                    (hstep_b33 (remP - allocPhys pts_i.length) (remS - allocSlots pts_i.length)
                      (by simp [hopt_p] at hp_le; omega) (by simp [hopt_s] at hs_le; omega)
                      (by simp [hopt_p] at hp_ge; omega) (by simp [hopt_s] at hs_ge; omega))
                  sep_rw [hss_new, hrepack_in]; sep_perm)
              rw [← hlen_chunks] at hinner
              refine VDec.IR.IRReaches.conseq ?_ hinner
              unfold DecBufState
              simp only [SortedSetPt.new, List.length_nil, Nat.zero_mul, Nat.sub_zero,
                ptListLeBytes_nil, AtomSep.ptsTo_nil, emp_sepConj, BitVec.add_zero,
                show ab 0 + 384#64 + 8#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
                show (pts_i.length / 4) * 4 = pts_i.length by omega]
              sep_perm

/-! ## 6. Top-Level `AbiCallOk` Theorems (`poly_decoder_from_pb_{unified_,}atom_ok`) -/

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

public section

set_option maxHeartbeats 400000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_s16 : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  let mcs := Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)
  have hcallees : VDec.Lift.CalleeAbiEnvTail onExit polyDecoderFromPbAtom pl ctx mcs
      (spqrPolyDecFromPbHints.layout.frameSize + mcs) spqrPolyDecFromPbMachCFG.symSigs
      (decFromPbCalleeEnv pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        D.A.allocStackNeed D.A.freeStackNeed) spqrPolyDecFromPbMachCFG.sretSyms := by
    apply VDec.Lift.calleeAbiEnvTail_ofList
    intro symIdx P hget
    match symIdx with
    | 0 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0xec] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨p, s', rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_max_left _ _, D.A.alloc_ok p s'⟩)).toTail
        (Nat.le_add_left _ _)
    | 1 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets
        [0x2c0, 0x32c, 0x368, 0x3a0, 0x3b4, 0x3cc, 0x3e0, 0x3f4, 0x408, 0x41c, 0x430, 0x444,
         0x458, 0x46c, 0x480, 0x494, 0x4a8, 0x4bc, 0x4d0] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨_, req, p, s', ptrV, rfl, rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩,
              Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _),
              D.A.dealloc_noRefund_ok ptrV req p s'⟩)).toTail
        (Nat.le_add_left _ _)
    | 2 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0xe0] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ rfl
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, D.shim_ok⟩)).toTail
        (Nat.le_add_left _ _)
    | 3 => cases hget; exact VDec.Lift.calleeEntryOkTail_data
    | 4 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0x384] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨dq, srcBs, rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, D.memcpy_ok dq srcBs⟩)).toTail
        (Nat.le_add_left _ _)
    | 5 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_atOffsets [0x22c] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨base, bufBs, dstOff, srcOff, rfl⟩
            exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _,
              D.memmove_ok base bufBs dstOff srcOff⟩)).toTail
        (Nat.le_add_left _ _)
    | 6 =>
      cases hget
      exact (VDec.Lift.calleeEntryOk_abi_target_atOffsets [0x2fc] rfl
        (fun off hoff => hpl.ven_dec_from_pb off (by revert off hoff; decide))
        (by rintro _ ⟨basePtr, sets, p, s', rfl⟩
            refine ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_max_right _ _, ?_⟩
            dsimp only [AtomSep.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
            exact drop_glue_sorted_set16_unified_atom_ok D.A.Heap D.A.Block basePtr sets p s'
              D.A.freeStackNeed hpl.drop_pl hcode_s16 D.A.dealloc_noRefund_ok)).toTail
        (Nat.le_add_left _ _)
    | _ + 7 => cases hget
  refine liftFnAtom_abi_sound_alloca_tail_ctx
    polyDecoderFromPbAtom spqrPolyDecFromPbMachCFG spqrPolyDecFromPbHints spqrPolyDecFromPbIR
    (decFromPbCalleeEnv pl D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      D.A.allocStackNeed D.A.freeStackNeed)
    (polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    _ 2 0 mcs hcode spqrPolyDecFromPb_decompiled
    GeneratedLean.VDec.SpqrPolyDecFromPbDecomp.spqrPolyDecFromPb_all64 rfl rfl rfl
    (by unfold polyDecoderFromPbUnifiedSpec polyDecoderFromPbStackNeed; rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide)
      (by dsimp only [spqrPolyDecFromPbHints]; omega))
  refine VDec.Lift.irFnOkAlloca_abi2 fun ab r0 r1 hab => ?_
  have hab_bnd0 : (ab 0).toNat + 416 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 416 (by rfl)).2.2 (by decide)
  dsimp only [polyDecoderFromPbUnifiedSpec]
  change IRReaches spqrPolyDecFromPbIR _ ab
    (fun rv => _ ∗ (ptsToUninit (ab 0) 416 ∗ emp)) 0 _
    ((_ ∗ _) ∗ (ptsToUninit (ab 0) 416 ∗ emp)) _
  ir_pure_left ⟨hx0, hx1, hfrom_pb, hout_bnd, hpb_bnd, hmax_ok, hp_cost, hs_cost⟩
  subst hx0 hx1
  have hres_val : polyDecoderFromPbVal pb = res := by
    rw [polyDecoder_fromPb_eq_ok] at hfrom_pb; exact Except.ok.inj hfrom_pb
  -- Unpack ProtoPolyDecoderOwn
  have hopen_pb : ProtoPolyDecoderOwn D.A.Block r1 .full pb ⊢
      ∃ₛ pad7, ⌜r1.toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        SpqrNestedByteVecOwn D.A.Block r1 .full pb.pts ∗
        ptsToU32 (r1 + 0x18#64) .full pb.ptsNeeded ∗
        ptsToU32 (r1 + 0x1c#64) .full pb.polys ∗
        ptsToU8 (r1 + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (r1 + 0x21#64) .full pad7 := Entails.rfl
  have hopen_pts : SpqrNestedByteVecOwn D.A.Block r1 .full pb.pts ⊢
      ∃ₛ outerCap, ∃ₛ outerBuf,
        ⌜r1.toNat + 24 ≤ 2 ^ 64 ∧ pb.pts.length ≤ outerCap ∧ outerCap * 24 < 2 ^ 63 ∧
          outerBuf ≠ 0#64 ∧ outerBuf.toNat % 8 = 0 ∧ outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64⌝ ∗
        ptsToU64 r1 .full (BitVec.ofNat 64 outerCap) ∗ ptsToU64 (r1 + 8#64) .full outerBuf ∗
        ptsToU64 (r1 + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
        (if outerCap = 0 then emp else SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
          (ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24)) ((outerCap - pb.pts.length) * 24) ∗
            D.A.Block outerBuf (outerCap * 24))) := by
    unfold SpqrNestedByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl
  ir_open_inv hopen_pb as [pad7, _, hpad7]
  ir_open_inv hopen_pts as [outerCap, outerBuf, _, hpts_le_cap, hcap24, hbuf_ne, _, hbuf_bnd]
  have hlen63 : pb.pts.length < 2 ^ 63 := by omega
  have hpost_sub : ∀ rv, (match rv with
      | [] => PolyDecoderResOwn D.A.Block r0 res ∗ ptsToUninit r1 0x28 ∗
          D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - decFromPbExactCost D.A.allocSlots pb)
      | _ => ⌜False⌝) ⊢
      VDec.Lift.abiCallPost
        { stackNeed := polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed
          pre := fun rb => ctx ∗ (polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq
            D.A.allocPhys D.A.allocSlots r0 r1 pb res physAvail slotsAvail
            D.A.allocStackNeed D.A.freeStackNeed).pre rb
          post := (polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq
            D.A.allocPhys D.A.allocSlots r0 r1 pb res physAvail slotsAvail
            D.A.allocStackNeed D.A.freeStackNeed).post }
        [Val.i64 r0, Val.i64 r1] 0 rv := fun rv => by
    cases rv with
    | nil =>
      dsimp only [VDec.Lift.abiCallPost, polyDecoderFromPbUnifiedSpec]
      exact Entails.rfl
    | cons _ _ =>
      dsimp only [VDec.Lift.abiCallPost]
      rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim
  refine VDec.IR.IRReaches.mono_posts (fun rv => sepConj_mono_left _ (hpost_sub rv)) hpost_sub ?_
  -- Step B0!
  ir_enter; ir_steps
  ir_branch_bv hbne16
  · -- pb.pts.length ≠ 16 -> B35 -> (B38..B41 | B36) -> B42 -> (B43 | B77)
    have hne16 : pb.pts.length ≠ 16 := by
      intro h16; rw [h16] at hbne16; exact absurd hbne16 (by decide)
    have hres_err : res = .error .serializationInvalid := by
      rw [← hres_val]; unfold polyDecoderFromPbVal; simp [hne16]
    subst hres_err
    have hout_split : ptsToUninit r0 0x190 =
        (ptsToUninit r0 8 ∗ ptsToUninit (r0 + 8#64) 1 ∗ ptsToUninit (r0 + 9#64) (0x190 - 9)) := by
      change ptsToUninit r0 (8 + (1 + (0x190 - 9))) = _
      rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        show r0 + 8#64 + 1#64 = r0 + 9#64 by rw [BitVec.add_assoc]; rfl]
    rw [hout_split]
    ir_enter; ir_steps
    ir_branch_bv hlen_nz
    · -- pb.pts.length > 0 -> B38 -> B40..B41 -> B42
      have hlen_ne0 : pb.pts.length ≠ 0 := by
        intro h0; rw [h0] at hlen_nz; exact absurd hlen_nz (by decide)
      have hc_ne0 : outerCap ≠ 0 := by omega
      obtain ⟨r_rem, hr_rem⟩ : ∃ r', pb.pts.length = r' + 1 := Nat.exists_eq_succ_of_ne_zero hlen_ne0
      simp only [hc_ne0, ↓reduceIte]
      have hmerge_out : (ptsToUninit outerBuf (pb.pts.length * 24) ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
            ((outerCap - pb.pts.length) * 24)) =
          ptsToUninit outerBuf (outerCap * 24) := by
        have hsum : pb.pts.length * 24 + (outerCap - pb.pts.length) * 24 = outerCap * 24 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hpts_le_cap]
        rw [← ptsToUninit_add (by omega), hsum]
      ir_enter
      have hloop := dec_free_pb_pts_loop_ir (pl := pl) D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        D.A.allocStackNeed D.A.freeStackNeed ab _ _ r1 outerBuf pb.pts.length
        (ptsToUninit (ab 0) 416 ∗ ProtoDecFieldsOwn r1 outerBuf outerCap pb pad7 ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
            ((outerCap - pb.pts.length) * 24) ∗
          D.A.Block outerBuf (outerCap * 24) ∗
          PolyDecoderResOwn D.A.Block r0 (.error .serializationInvalid))
        physAvail slotsAvail (by omega) hlen63
        (VDec.IR.IRReaches.conseq (by simp only [hc_ne0, ↓reduceIte, ← hmerge_out]; sep_perm)
          (dec_b42_ir (pl := pl) D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
            D.A.allocStackNeed D.A.freeStackNeed ab _ r1 outerBuf outerCap pb pad7
            (PolyDecoderResOwn D.A.Block r0 (.error .serializationInvalid))
            physAvail slotsAvail physAvail slotsAvail hpad7 hcap24 hbuf_ne
            (fun hp hs => D.A.Heap_mono hp hs) (Nat.sub_le _ _) (Nat.sub_le _ _) (fun _ => Entails.rfl)))
        r_rem 0 pb.pts (by omega) hr_rem
      simp only [Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj, ← hr_rem] at hloop
      refine VDec.IR.IRReaches.conseq ?_ hloop
      unfold ProtoDecFieldsOwn
      sep_rw [fold_dec_err_own D.A.Block r0 hout_bnd]; sep_perm
    · -- pb.pts.length = 0 -> B36 -> B42
      have hlen0 : pb.pts.length = 0 :=
        (cap_ofNat64_eq_zero_iff hlen63).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hlen_nz))
      have hpts_nil : pb.pts = [] := List.eq_nil_of_length_eq_zero hlen0
      have hconv_empty : (if outerCap = 0 then emp
          else SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
            (ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
              ((outerCap - pb.pts.length) * 24) ∗ D.A.Block outerBuf (outerCap * 24))) =
          (if outerCap = 0 then emp
           else ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24)) := by
        by_cases hc0 : outerCap = 0
        · simp [hc0]
        · simp [hc0, hpts_nil, SpqrByteVecSliceOwn, emp_sepConj]
      rw [hconv_empty]
      ir_enter
      refine VDec.IR.IRReaches.conseq ?_
        (dec_b42_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
          D.A.allocStackNeed D.A.freeStackNeed ab _ r1 outerBuf outerCap pb pad7
          (PolyDecoderResOwn D.A.Block r0 (.error .serializationInvalid))
          physAvail slotsAvail physAvail slotsAvail hpad7 hcap24 hbuf_ne
          (fun hp hs => D.A.Heap_mono hp hs) (Nat.sub_le _ _) (Nat.sub_le _ _) (fun _ => Entails.rfl))
      unfold ProtoDecFieldsOwn
      sep_rw [fold_dec_err_own D.A.Block r0 hout_bnd]; sep_cancel
  · -- pb.pts.length = 16 -> B1 -> B3 outer loop!
    have hpb16 : pb.pts.length = 16 := by
      have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbne16)
      rw [BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    have hall_max : ∀ bs ∈ pb.pts, bs.length ≤ D.A.maxReq := hmax_ok hpb16
    have hle16 : 16 ≤ outerCap := hpb16 ▸ hpts_le_cap
    have hc_ne0 : outerCap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte, hpb16]
    subst hres_val
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (dec_b1_init_ir r1 r0 outerBuf _ hab_bnd0 ?_)
    refine VDec.IR.IRReaches.conseq ?_
      (dec_outer_loop_b3_ir D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        D.A.allocStackNeed D.A.freeStackNeed ab _ r0 r1 outerBuf outerCap pb pad7
        physAvail slotsAvail hab_bnd0 hout_bnd hpad7 hpb16 hle16 hcap24 hbuf_ne hbuf_bnd
        hall_max D.A.maxReq_le (fun hp hs => D.A.Heap_mono hp hs) (fun _ => Entails.rfl)
        15 0 [] pb.pts physAvail slotsAvail rfl rfl (fun _ hm => nomatch hm) rfl
        (by
          unfold polyDecoderFromPbVal
          simp only [hpb16, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          cases decodeDecoderPbPtsVal pb.pts <;> simp [Except.map])
        (by unfold decFromPbExactCost at hp_cost; simp only [hpb16, ↓reduceIte] at hp_cost; omega)
        (by unfold decFromPbExactCost at hs_cost; simp only [hpb16, ↓reduceIte] at hs_cost; omega)
        (by unfold decFromPbExactCost; simp only [hpb16, ↓reduceIte]; omega)
        (by unfold decFromPbExactCost; simp only [hpb16, ↓reduceIte]; omega))
    unfold ProtoDecFieldsOwn SortedSetSliceOwn SpqrByteVecSliceOwn
    simp only [Nat.zero_mul, BitVec.add_zero, List.take_zero, hpb16, emp_sepConj]
    sep_cancel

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
