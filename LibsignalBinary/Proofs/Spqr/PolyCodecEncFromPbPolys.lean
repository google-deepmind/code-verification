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
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` 16-`Poly` Outer Loop (`PolyCodecEncFromPbPolys`)

Proves `enc_polys_outer_loop` (`0x490..0x580 -> 0x46c..0x48c / 0x5b4 / 0x5e8 -> 0x600`) for
`EncoderState::Polys` in `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbPolys

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
  bupd_intro
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (readSlice writeSlice readSlice_length writeSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  optAllocCost
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (
  Poly PolyEncoder ProtoPolynomialEncoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes gf16ListLeBytes_length
  PolyOwn PolySliceOwn ProtoPolyEncoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGlueProtoPolyEncoderAtom polyEncoderFromPbAtom
  reclaim_flatVec_buf_gen
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  polySliceOwn_eq_flatVecSliceOwn bupd_rest cap_ofNat64_eq_zero_iff lsl1_cap_toNat
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps
  bytesToGF16Val bytesToGF16Val_length decodePbPolysVal
  encFromPbExactCost PolyEncoderResTag64Own
  mono_rest add_ofNat_bound bv_add_ofNat_add
  byteVecSliceOwn_append flatVecSliceOwn_reloc reaches_materialize_2nd
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop (polys_hdr_shuffle_eq enc_polys_inner_loop)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (
  polyEncoderFromPbStackNeed SavedRegsEncOwn
  polySliceOwn_append getLsbD0_ofNat64 take_succ_split_enc
  merge_scratch64 enc_polys_err_5b4 enc_finish_ok_600
)

attribute [local simp]
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-! ## 1. Pure Byte/Bit & `Reaches` Framing Helpers -/

private theorem lsr1_eq_half {n : Nat} (hn : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 (2 * n)) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  simp

private theorem w64_hdrBs_0 (capW bufPtr lenW : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 capW ++ leBytes64 bufPtr ++ leBytes64 lenW) 0 8) 0 =
      capW := by
  unfold readSlice
  rw [List.drop_zero, List.append_assoc,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simp

private theorem tr8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

private theorem getD0_eq_getElem0 {bs : List (BitVec 8)} (h : 0 < bs.length) :
    bs.getD 0 0#8 = bs[0]'h := by
  cases bs with | nil => simp at h | cons b _ => rfl

private theorem reaches_materialize_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} (addr : BitVec 64) (len : Nat)
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ (ptsTo addr .full bs ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ (ptsToUninit addr len ∗ rest)) post := by
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ ptsToUninit addr len ∗ (regsOwn rb ∗ rest)) ?_
  exact reaches_materialize_2nd addr len fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs)

private theorem reaches_front_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (P ∗ (ctx ∗ regsOwn rb ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ (P ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) h

/-! ## 2. 16-`Poly` Outer Deserialization Loop (`0x490..0x580 -> 0x46c..0x48c / 0x5b4 / 0x5e8`) -/

private theorem enc_polys_free_old {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs)
    (spFrame outSlot : BitVec 64) (initPoly : Poly)
    (remP' remS' stackMax : Nat)
    (frameFree : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0) (hdealloc_le : D.A.freeStackNeed ≤ stackMax)
    (hx26 : rb_cur.x26 = outSlot) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur)
    (hnext : ∀ (oldSlot24 : List (BitVec 8)) (rb46c : MachineRegs),
      outSlot.toNat + 24 ≤ 2 ^ 64 → oldSlot24.length = 24 →
      rb46c.x19 = rb_cur.x19 → rb46c.x20 = rb_cur.x20 → rb46c.x21 = rb_cur.x21 →
      rb46c.x23 = rb_cur.x23 → rb46c.x24 = rb_cur.x24 → rb46c.x26 = outSlot →
      rb46c.x28 = rb_cur.x28 → rb46c.x29 = rb_cur.x29 → rb46c.sp = spFrame →
      SimdCalleeSaved rb rb46c →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x46c)
        (ctx ∗ regsOwn rb46c ∗ StackBelow spFrame stackMax ∗
          ptsTo outSlot .full oldSlot24 ∗ D.A.Heap remP' remS' ∗ frameFree) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x568)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗
        PolyOwn D.A.Block outSlot .full initPoly ∗ D.A.Heap remP' remS' ∗ frameFree) postGoal := by
  refine mono_rest (reaches_front_rest ?_) (by
    sep_perm : _ ⊢ PolyOwn D.A.Block outSlot .full initPoly ∗
      (StackBelow spFrame stackMax ∗ D.A.Heap remP' remS' ∗ frameFree))
  unfold PolyOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oldCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oldBuf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨houtSlot24, _, hold_le, hold_cap63, hold_req63, hne_old, hal_old, hold_bnd⟩ => ?_
  let oldSlot24 := leBytes64 (BitVec.ofNat 64 oldCap) ++ leBytes64 oldBuf ++
    leBytes64 (BitVec.ofNat 64 ((gf16ListLeBytes initPoly.coefficients).length / 2))
  have hold24 : oldSlot24.length = 24 := by dsimp only [oldSlot24]; simp
  have hmerge_old : (ptsToU64 outSlot .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (outSlot + 8#64) .full oldBuf ∗
      ptsToU64 (outSlot + 16#64) .full
        (BitVec.ofNat 64 ((gf16ListLeBytes initPoly.coefficients).length / 2))) ⊢
      ptsTo outSlot .full oldSlot24 := by
    apply Entails.of_eq; dsimp only [oldSlot24]; unfold ptsToU64
    rw [List.append_assoc, ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
      ptsTo_append (by simp), Carbon.Pure.leBytes64_length]
    simp only [bv_add_ofNat_add, Nat.reduceAdd]
  have hrb_c : regsOwn rb_cur = regsOwn { rb_cur with x26 := outSlot, sp := spFrame } := by
    congr 1; cases rb_cur; simp at hx26 hsp_c; subst hx26 hsp_c; rfl
  rw [hrb_c]; clear hrb_c
  sym_steps; sym_branch hcbz_old
  · have hold0 : oldCap = 0 := (cap_ofNat64_eq_zero_iff hold_cap63).mp hcbz_old
    simp only [hold0, ↓reduceIte, emp_sepConj]
    refine mono_rest (hnext oldSlot24 _ houtSlot24 hold24 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
    dsimp only [oldSlot24] at hmerge_old ⊢
    simp only [hold0] at hmerge_old ⊢; sep_rw [hmerge_old]; sep_perm
  · have hold_ne0 : oldCap ≠ 0 := by rintro rfl; simp at hcbz_old
    simp only [hold_ne0, ↓reduceIte]
    have helem_init : (gf16ListLeBytes initPoly.coefficients).length =
        ((gf16ListLeBytes initPoly.coefficients).length / 2) * 2 := by
      rw [gf16ListLeBytes_length]; clear houtSlot24 hold_bnd; omega
    have hrec_old := reclaim_flatVec_buf_gen D.A.Block (bufPtr := oldBuf) helem_init hold_le hold_req63
    refine bupd_rest
      (StackBelow spFrame stackMax ∗
        (ptsToU64 outSlot .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (outSlot + 8#64) .full oldBuf ∗
          ptsToU64 (outSlot + 16#64) .full
            (BitVec.ofNat 64 ((gf16ListLeBytes initPoly.coefficients).length / 2))) ∗
        (ptsToUninit oldBuf (oldCap * 2) ∗ D.A.Block oldBuf (oldCap * 2)) ∗
        D.A.Heap remP' remS' ∗ frameFree)
      (by sep_rw [hrec_old]; sep_frame) ?_
    have _hv57c := hpl.ven_enc_from_pb 0x57c (by decide)
    have _hcap2 := lsl1_cap_toNat hold_req63
    have _hne := hne_old; have _hal := hal_old; have _hbnd := hold_bnd; have _hdle := hdealloc_le
    sym_steps
    sym_call (D.A.dealloc_noRefund_ok oldBuf (oldCap * 2) remP' remS')
    have hcs_df := ‹CalleeSavedPreserved _ _›
    have hsimd_df := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_df) simdCalleeSaved_eq
    sym_steps to 0x46c
    refine mono_rest (hnext oldSlot24 _ houtSlot24 hold24
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCalleeSaved_trans hsimd_df simdCalleeSaved_eq)) ?_
    sep_rw [hmerge_old]
    sep_perm

private theorem enc_polys_done_5e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs)
    (spFrame outPtr pbPtr polysOuterBuf : BitVec 64)
    (pb : ProtoPolynomialEncoder) (decPolys : List Poly) (pbRest : SepProp)
    (physAvail slotsAvail remP' remS' : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hsp_fr_al : spFrame.toNat % 16 = 0) (hsp_fr_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hsp1e0_bnd : (spFrame + 0x1e0#64).toNat + 384 ≤ 2 ^ 64)
    (hdec16 : decPolys.length = 16)
    (hrepack_pb : (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
      ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb)
    (hp_end : physAvail - encFromPbExactCost D.A.allocPhys pb ≤ remP')
    (hs_end : slotsAvail - encFromPbExactCost D.A.allocSlots pb ≤ remS')
    (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x5e8)
      (ctx ∗ regsOwn rb_cur ∗
        (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full decPolys ∗
          StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
          ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
          ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
          ptsToUninit (spFrame + 0x48#64) 384 ∗ ptsToUninit (spFrame + 0x1c8#64) 24 ∗
          ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
          ptsToUninit (spFrame + 0x398#64) 8 ∗ SavedRegsEncOwn rb ∗
          ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
          (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗ pbRest) ∗
          D.A.Heap remP' remS'))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyEncoderResTag64Own D.A.Block outPtr (.ok { idx := pb.idx, s := .polys decPolys }) ∗
          ptsToUninit pbPtr 0x38 ∗
          D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have hrb_c : regsOwn rb_cur = regsOwn { rb_cur with sp := spFrame } := by
    congr 1; cases rb_cur; simp at hsp_c; subst hsp_c; rfl
  rw [hrb_c]; clear hrb_c
  have hreloc16 := flatVecSliceOwn_reloc (block := D.A.Block) (elemSize := 2) (elemAlign := 2)
    (decPolys.map fun p => gf16ListLeBytes p.coefficients) (spFrame + 0x1e0#64)
    (by rw [List.length_map, hdec16]; exact hsp1e0_bnd)
  rw [polySliceOwn_eq_flatVecSliceOwn]
  refine mono_rest (reaches_front_rest ?_) (sepConj_mono_left _ hreloc16)
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdr384 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H384 => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hhdr384_len, hrec384⟩ => ?_
  rw [List.length_map, hdec16] at hhdr384_len
  have _hv5f4 := hpl.ven_enc_from_pb 0x5f4 (by decide)
  have _hmc_sn : 16 ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (by omega : 16 ≤ 32 + D.A.freeStackNeed) (Nat.le_max_right _ _)
  sym_steps
  have _hmc_len : hdr384.length = (384#64 : BitVec 64).toNat := hhdr384_len
  have _hmc_dst : (spFrame + 0x48#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x48) (n2 := 384) (by omega)
  have _hmc_src : (spFrame + 0x1e0#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 := hsp1e0_bnd
  sym_call (D.memcpy_ok .full hdr384)
  have hcs_mc := ‹CalleeSavedPreserved _ _›
  have hsimd_mc := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_mc) simdCalleeSaved_eq
  clear hcs_mc
  rw [← sepConj_assoc (StackBelow _ _), ← sepConj_assoc (StackBelow _ _ ∗ _)]
  refine reaches_pull_pure_4 fun _ => ?_
  rw [sepConj_assoc (StackBelow _ _ ∗ _), sepConj_assoc (StackBelow _ _)]
  sym_steps to 0x600
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
        ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsTo (spFrame + 0x48#64) .full hdr384 ∗
        ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsTo (spFrame + 0x1e0#64) .full hdr384 ∗
        ptsToUninit (spFrame + 0x360#64) 64) ∗
      SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
      ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
      (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗ pbRest) ∗
      H384 ∗ D.A.Heap remP' remS')
    (by sep_rw [merge_scratch64 spFrame pbPtr]; sep_frame) ?_
  exact enc_finish_ok_600 D rb _ spFrame outPtr pbPtr 1#64 pb
    { idx := pb.idx, s := .polys decPolys } hdr384 H384
    (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗ pbRest)
    physAvail slotsAvail remP' remS'
    hpl hcode hcode_drop_pb hsp_align hsp_need hspFrame_eq hsp_fr_al hsp_fr_bnd
    hout_bnd hhdr384_len
    (by refine Entails.trans (by sep_perm) hrepack_pb)
    (fun pad1 hpad1 => by
      dsimp only [PolyEncoderResTag64Own]
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
      have hslice : (ptsTo (outPtr + 8#64) .full hdr384 ∗ H384) ⊢
          PolySliceOwn D.A.Block (outPtr + 8#64) .full decPolys := by
        rw [polySliceOwn_eq_flatVecSliceOwn]
        exact hrec384 (outPtr + 8#64)
          (by rw [List.length_map, hdec16]; exact add_ofNat_bound (n1 := 8) (n2 := 384) (by omega))
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (outPtr + 8#64) .full hdr384 ∗ H384) ∗
        (ptsTo outPtr .full (leBytes64 1#64) ∗
          ptsTo (outPtr + 0x188#64) .full (leBytes32 pb.idx) ∗
          ptsTo (outPtr + 0x18c#64) .full pad1)) ?_
      refine Entails.trans (sepConj_mono_left _ hslice) ?_
      unfold ptsToU64 ptsToU32
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (outPtr + 0x188#64) .full (leBytes32 pb.idx) ∗
        ptsTo (outPtr + 0x18c#64) .full pad1 ∗
        (ptsTo outPtr .full (leBytes64 1#64) ∗
          PolySliceOwn D.A.Block (outPtr + 8#64) .full decPolys)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hdec16 (by sep_cancel))))
    hp_end hs_end rfl rfl rfl (simdCalleeSaved_trans hsimd_mc simdCalleeSaved_eq)

set_option maxHeartbeats 400000 in
/-- Outer loop (`0x490..0x580 -> 0x46c..0x48c / 0x5b4 / 0x5e8`) for `EncoderState::Polys`. -/
theorem enc_polys_outer_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs)
    (spFrame outPtr pbPtr polysOuterBuf : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (pbRest : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hsp_fr_al : spFrame.toNat % 16 = 0) (hsp_fr_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hall_polys_max : ∀ bs ∈ pb.polys, bs.length ≤ D.A.maxReq)
    (hrepack_pb : (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb) :
    ∀ (r_rem i : Nat) (accPolys remInitPolys : List Poly) (remPolys : List (List (BitVec 8)))
      (remP remS : Nat) (rb_cur : MachineRegs),
      i + (r_rem + 1) = 16 → accPolys.length = i → remInitPolys.length = r_rem + 1 →
      pb.polys = pb.polys.take i ++ remPolys → remPolys.length = r_rem + 1 →
      (match decodePbPolysVal remPolys with
       | .error e => res = .error e
       | .ok tail => res = .ok { idx := pb.idx, s := .polys (accPolys ++ tail) }) →
      physAvail - encFromPbExactCost D.A.allocPhys pb +
        (remPolys.map fun bs => optAllocCost D.A.allocPhys bs.length).sum ≤ remP →
      slotsAvail - encFromPbExactCost D.A.allocSlots pb +
        (remPolys.map fun bs => optAllocCost D.A.allocSlots bs.length).sum ≤ remS →
      rb_cur.x22 = BitVec.ofNat 64 i → rb_cur.x23 = spFrame + 0x360#64 →
      rb_cur.x24 = polysOuterBuf → rb_cur.x28 = BitVec.ofNat 64 (i * 24) →
      rb_cur.x29 = spFrame + 0x3a0#64 → rb_cur.sp = spFrame → SimdCalleeSaved rb rb_cur →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x490)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
          (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
            ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
            ptsToUninit (spFrame + 0x1c8#64) 24 ∗
            PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPolys ++ remInitPolys) ∗
            ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
            ptsToUninit (spFrame + 0x398#64) 8) ∗
          SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
          SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
          ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP remS)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
          (PolyEncoderResTag64Own D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
            D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
              (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have _halloc_le : D.A.allocStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) := Nat.le_max_left _ _
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) (Nat.le_max_right _ _)
  have hsp1e0_bnd : (spFrame + 0x1e0#64).toNat + 384 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x1e0) (n2 := 384) (by omega)
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
      (PolyEncoderResTag64Own D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
        D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - encFromPbExactCost D.A.allocSlots pb))
  intro r_rem; induction r_rem using Nat.strongRecOn with
  | ind r_rem ih =>
    intro i accPolys remInitPolys remPolys remP remS rb_cur
      hi_sum hacc_len hinit_len hpb_split hrem_len hres_rel hp_inv hs_inv
      hx22 hx23 hx24 hx28 hx29 hsp_c hsimd
    match remPolys, hrem_len, remInitPolys, hinit_len with
    | [], h, _, _ => simp at h
    | _ :: _, _, [], h => simp at h
    | polyBytes :: tailPolys, hrem_len, initPoly :: tailInitPolys, hinit_len =>
      have htail_len : tailPolys.length = r_rem := by simp [List.length_cons] at hrem_len; omega
      have htail_init_len : tailInitPolys.length = r_rem := by
        simp [List.length_cons] at hinit_len; omega
      have hpb16_len : pb.polys.length = 16 := by
        have h := congrArg List.length hpb_split
        rw [List.length_append, List.length_take, hrem_len] at h; omega
      have htk_len : (pb.polys.take i).length = i := List.length_take_of_le (by omega)
      have hpoly_mem : polyBytes ∈ pb.polys := by
        rw [hpb_split]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hi_max : polyBytes.length ≤ D.A.maxReq := hall_polys_max polyBytes hpoly_mem
      have hi_lt63 : polyBytes.length < 2 ^ 63 := by
        have := D.A.maxReq_le; dsimp [MAX_MALLOC_REQ] at this; omega
      have hfull16_cur : (accPolys ++ (initPoly :: tailInitPolys)).length = 16 := by
        simp [hacc_len, htail_init_len]; omega
      set inSlot := polysOuterBuf + BitVec.ofNat 64 (i * 24)
      have hslice_split : SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys =
          (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full (pb.polys.take i) ∗
            SpqrByteVecOwn D.A.Block inSlot .full polyBytes ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPolys) := by
        conv_lhs => rw [hpb_split]
        rw [byteVecSliceOwn_append, htk_len]; dsimp only [SpqrByteVecSliceOwn]
      rw [hslice_split]
      refine mono_rest (reaches_front_rest ?_) (by
        sep_perm : _ ⊢ SpqrByteVecOwn D.A.Block inSlot .full polyBytes ∗
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
            ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
            ptsToUninit (spFrame + 0x1c8#64) 24 ∗
            PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPolys ++ (initPoly :: tailInitPolys)) ∗
            ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
            ptsToUninit (spFrame + 0x398#64) 8 ∗ SavedRegsEncOwn rb ∗
            ptsToUninit outPtr 0x190 ∗
            SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full (pb.polys.take i) ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPolys ∗
            ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP remS))
      unfold SpqrByteVecOwn
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_i => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun buf_i => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ => ?_
      simp only [↓reduceIte]
      have hrepack_all : (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full (pb.polys.take i) ∗
          (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
            ptsToU64 (inSlot + 8#64) .full buf_i ∗
            ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 polyBytes.length) ∗
            (if cap_i = 0 then emp
             else ptsTo buf_i .full polyBytes ∗
               (ptsToUninit (buf_i + BitVec.ofNat 64 polyBytes.length) (cap_i - polyBytes.length) ∗
                 D.A.Block buf_i cap_i))) ∗
          SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPolys) ⊢
          SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys := by
        rw [hslice_split]
        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
        unfold SpqrByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ cap_i)
        refine Entails.trans ?_ (sepExists_intro _ buf_i)
        simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ (by sep_cancel)
      have hrb_norm : rb_cur = { rb_cur with
          x22 := BitVec.ofNat 64 i, x23 := spFrame + 0x360#64, x24 := polysOuterBuf,
          x28 := BitVec.ofNat 64 (i * 24), x29 := spFrame + 0x3a0#64, sp := spFrame } := by
        cases rb_cur; simp at hx22 hx23 hx24 hx28 hx29 hsp_c
        subst hx22 hx23 hx24 hx28 hx29 hsp_c; rfl
      rw [hrb_norm]; clear hrb_norm
      have hin_eq : polysOuterBuf + BitVec.ofNat 64 (i * 24) = inSlot := rfl
      sym_step; simp only [hin_eq]; sym_steps
      simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
      sym_branch hcbz21
      · -- Error branch 1 (`polyBytes = []`, `49c: cbz x21, 0x5b4`):
        have hlen0 : polyBytes.length = 0 := by
          have htn := congrArg BitVec.toNat (beq_iff_eq.mp hcbz21)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi_lt63 (by decide))] at htn
          exact htn
        have hnil : polyBytes = [] := List.eq_nil_of_length_eq_zero hlen0
        have hres_err : res = .error .serializationInvalid := by
          dsimp only [decodePbPolysVal] at hres_rel; simp [hnil] at hres_rel; exact hres_rel
        subst hres_err
        refine mono_rest (enc_polys_err_5b4 D rb _ spFrame outPtr pbPtr pb
          (accPolys ++ (initPoly :: tailInitPolys)) physAvail slotsAvail remP remS
          hpl hcode hcode_p16 hcode_drop_pb hsp_align hsp_need
          hspFrame_eq hsp_fr_al hsp_fr_bnd hout_bnd hfull16_cur
          (by clear hin24 hbufi_bnd; omega) (by clear hin24 hbufi_bnd; omega)
          rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
        sep_rw [hrepack_all, hrepack_pb]; sep_perm
      · -- `polyBytes ≠ []`: check parity (`4a0: tbnz w21, #0, 0x5b4`):
        have hne0 : polyBytes.length ≠ 0 := by intro h0; simp [h0] at hcbz21
        sym_branch htbnz_odd
        · -- Error branch 2 (`polyBytes.length % 2 = 1`, `4a0 -> 0x5b4`):
          have hodd : polyBytes.length % 2 = 1 := by
            rw [getLsbD0_ofNat64] at htbnz_odd; exact of_decide_eq_true htbnz_odd
          have hres_err : res = .error .serializationInvalid := by
            dsimp only [decodePbPolysVal] at hres_rel; simp [hodd] at hres_rel; exact hres_rel
          subst hres_err
          refine mono_rest (enc_polys_err_5b4 D rb _ spFrame outPtr pbPtr pb
            (accPolys ++ (initPoly :: tailInitPolys)) physAvail slotsAvail remP remS
            hpl hcode hcode_p16 hcode_drop_pb hsp_align hsp_need
            hspFrame_eq hsp_fr_al hsp_fr_bnd hout_bnd hfull16_cur
            (by clear hin24 hbufi_bnd; omega) (by clear hin24 hbufi_bnd; omega)
            rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
          sep_rw [hrepack_all, hrepack_pb]; sep_perm
        · -- Valid polynomial (`polyBytes.length = 2 * (k0 + 1)`, `4a4..580 -> 46c..48c`):
          have heven : polyBytes.length % 2 = 0 := by
            rw [getLsbD0_ofNat64] at htbnz_odd; simp at htbnz_odd; clear hin24 hbufi_bnd; omega
          have hcapi_ne0 : cap_i ≠ 0 := by clear hin24 hbufi_bnd; omega
          obtain ⟨k0, hk0⟩ : ∃ k0, polyBytes.length = 2 * (k0 + 1) := by
            clear hin24 hbufi_bnd
            obtain ⟨m0, hm0⟩ : ∃ m0, polyBytes.length / 2 = m0 + 1 :=
              Nat.exists_eq_succ_of_ne_zero (by omega)
            exact ⟨m0, by omega⟩
          simp only [hcapi_ne0, ↓reduceIte]
          have _hv4a8 := hpl.ven_enc_from_pb 0x4a8 (by decide)
          have _hv4b4 := hpl.ven_enc_from_pb 0x4b4 (by decide)
          sym_step; sym_call D.shim_ok
          have hcs_sh := ‹CalleeSavedPreserved _ _›
          have hsimd_sh := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_sh) simdCalleeSaved_eq
          clear hcs_sh
          sym_steps
          simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
          have hreq_nat : (BitVec.ofNat 64 polyBytes.length).toNat = polyBytes.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi_lt63 (by decide))]
          have hp_cost : D.A.allocPhys polyBytes.length ≤ remP := by
            have hopt_hd : optAllocCost D.A.allocPhys polyBytes.length = D.A.allocPhys polyBytes.length := by
              unfold optAllocCost; simp [hne0]
            clear hin24 hbufi_bnd; rw [List.map_cons, List.sum_cons, hopt_hd] at hp_inv; omega
          have hs_cost : D.A.allocSlots polyBytes.length ≤ remS := by
            have hopt_hd : optAllocCost D.A.allocSlots polyBytes.length = D.A.allocSlots polyBytes.length := by
              unfold optAllocCost; simp [hne0]
            clear hin24 hbufi_bnd; rw [List.map_cons, List.sum_cons, hopt_hd] at hs_inv; omega
          have _ha1 : 1 ≤ (BitVec.ofNat 64 polyBytes.length).toNat := by
            clear hin24 hbufi_bnd; rw [hreq_nat]; omega
          have _ha2 : (BitVec.ofNat 64 polyBytes.length).toNat ≤ D.A.maxReq := by
            rw [hreq_nat]; exact hi_max
          have _ha3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
          have _ha4 : (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 polyBytes.length).toNat := by
            clear hin24 hbufi_bnd; rw [hreq_nat, hk0]; change 2 ≤ 2 * (k0 + 1); omega
          have _ha5 : D.A.allocPhys (BitVec.ofNat 64 polyBytes.length).toNat ≤ remP := by
            rw [hreq_nat]; exact hp_cost
          have _ha6 : D.A.allocSlots (BitVec.ofNat 64 polyBytes.length).toNat ≤ remS := by
            rw [hreq_nat]; exact hs_cost
          sym_call (D.A.alloc_ok remP remS)
          have hcs_al := ‹CalleeSavedPreserved _ _›
          have hsimd_al := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_sh hcs_al) simdCalleeSaved_eq
          clear hcs_al
          rw [hreq_nat]
          refine reaches_pull_pure_4 fun ⟨hnew_ne, hnew_al16, _hnew_va, hnew_bnd⟩ => ?_
          let newBuf := (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne
          sym_branch hcbz_new
          · exfalso; exact hnew_ne (beq_iff_eq.mp hcbz_new)
          · have hhdr380_split : ptsToUninit (spFrame + 0x380#64) 24 =
                (ptsToUninit (spFrame + 0x380#64) 16 ∗ ptsToUninit (spFrame + 0x390#64) 8) := by
              rw [ptsToUninit_add (addr := spFrame + 0x380#64) (m := 16) (n := 8) (by decide),
                bv_add_ofNat_add]
            rw [hhdr380_split]
            sym_steps to 0x4f8
            have hx8_half : BitVec.ofNat 64 polyBytes.length >>> 1 = BitVec.ofNat 64 (k0 + 1) := by
              rw [hk0]; exact lsr1_eq_half (by rw [← hk0]; exact Nat.lt_trans hi_lt63 (by decide))
            have hx28_next : BitVec.ofNat 64 (i * 24) + 24#64 = BitVec.ofNat 64 ((i + 1) * 24) := by
              rw [← BitVec.ofNat_add]; congr 1; clear hin24 hbufi_bnd; omega
            have hx20_next : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
              rw [← BitVec.ofNat_add]
            simp only [hx8_half, hx28_next, hx20_next,
              show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
            have hhdr_pair : ptsTo (spFrame + 0x380#64) .full
                  (leBytes64 (BitVec.ofNat 64 (k0 + 1)) ++ leBytes64 newBuf) =
                (ptsToU64 (spFrame + 0x380#64) .full (BitVec.ofNat 64 (k0 + 1)) ∗
                  ptsToU64 (spFrame + 0x388#64) .full newBuf) := by
              unfold ptsToU64
              rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
            set remP' := remP - D.A.allocPhys polyBytes.length
            set remS' := remS - D.A.allocSlots polyBytes.length
            let frameLoop : SepProp :=
              StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
              D.A.Block newBuf (2 * (k0 + 1)) ∗
              ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
              ptsToU64 (inSlot + 8#64) .full buf_i ∗
              ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
              ptsToUninit (buf_i + BitVec.ofNat 64 (2 * (k0 + 1))) (cap_i - 2 * (k0 + 1)) ∗
              D.A.Block buf_i cap_i ∗
              SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full (pb.polys.take i) ∗
              SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPolys ∗
              ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
              ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
              ptsToUninit (spFrame + 0x1c8#64) 24 ∗
              PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPolys ++ (initPoly :: tailInitPolys)) ∗
              ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x398#64) 8 ∗
              SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
              ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS'
            refine mono_rest (enc_polys_inner_loop rb spFrame buf_i newBuf polyBytes (k0 + 1) postGoal
              hcode hsp_fr_al hk0 (by rw [← hk0]; exact hi_lt63)
              (by rw [← hk0]; clear hin24; omega) (by rw [← hk0]; exact hnew_bnd)
              k0 0 0#64 frameLoop _ (by clear hin24 hbufi_bnd; omega)
              rfl rfl (by simp [hk0]) rfl rfl rfl rfl
              (simdCalleeSaved_trans hsimd_al simdCalleeSaved_eq) ?_) (by
              dsimp only [frameLoop, newBuf]
              simp only [hk0, Nat.mul_zero, Nat.sub_zero,
                show polyBytes.drop 0 = polyBytes from rfl,
                show gf16ListLeBytes (bytesToGF16Val (polyBytes.take 0)) = [] from rfl,
                Carbon.ptsTo_nil, emp_sepConj,
                show (k0 + 1) * 2 = 2 * (k0 + 1) by clear hin24 hbufi_bnd; omega,
                show (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne + BitVec.ofNat 64 0 =
                  (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne by simp,
                show buf_i + BitVec.ofNat 64 0 = buf_i by simp]
              dsimp only [newBuf] at hhdr_pair ⊢
              rw [hhdr_pair]; unfold ptsToU64; sep_perm)
            intro rb_done hd20 hd22 hd23 hd24 hd28 hd29 hdsp hdsimd
            have hrb_d : rb_done = { rb_done with
                x20 := BitVec.ofNat 64 (i + 1), x22 := BitVec.ofNat 64 i,
                x23 := spFrame + 0x360#64, x24 := polysOuterBuf,
                x28 := BitVec.ofNat 64 ((i + 1) * 24), x29 := spFrame + 0x3a0#64, sp := spFrame } := by
              cases rb_done; simp at hd20 hd22 hd23 hd24 hd28 hd29 hdsp
              subst hd20 hd22 hd23 hd24 hd28 hd29 hdsp; rfl
            rw [hrb_d]; clear hrb_d
            dsimp only [frameLoop]
            have hrepack_k0 : (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full (pb.polys.take i) ∗
                (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
                  ptsToU64 (inSlot + 8#64) .full buf_i ∗
                  ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
                  (ptsTo buf_i .full polyBytes ∗
                    (ptsToUninit (buf_i + BitVec.ofNat 64 (2 * (k0 + 1))) (cap_i - 2 * (k0 + 1)) ∗
                      D.A.Block buf_i cap_i))) ∗
                SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPolys) ⊢
                SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys := by
              simpa only [hk0, hcapi_ne0, ↓reduceIte] using hrepack_all
            simp only [show buf_i + BitVec.ofNat 64 0 = buf_i by simp]
            sep_rw [hrepack_k0]
            clear hin24 hbufi_bnd hrepack_all hrepack_k0
            set capW := BitVec.ofNat 64 (k0 + 1)
            have hmerge_hdr24 : (ptsToU64 (spFrame + 0x380#64) .full capW ∗
                ptsToU64 (spFrame + 0x388#64) .full newBuf ∗
                ptsToU64 (spFrame + 0x390#64) .full capW) ⊢
                ptsTo (spFrame + 0x380#64) .full (leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW) := by
              apply Entails.of_eq; unfold ptsToU64
              rw [List.append_assoc, ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
                ptsTo_append (by simp), Carbon.Pure.leBytes64_length]
              simp only [bv_add_ofNat_add, Nat.reduceAdd]
            sep_rw [hmerge_hdr24]; clear hmerge_hdr24
            generalize hhdr_def : leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW = hdrBs
            have hhdr24 : hdrBs.length = 24 := by rw [← hhdr_def]; simp
            have hw21 : word64OfBytesLE (readSlice hdrBs 0 8) 0 = capW := by
              rw [← hhdr_def]; exact w64_hdrBs_0 capW newBuf capW
            set outSlot := (spFrame + 0x1e0#64) + BitVec.ofNat 64 (i * 24)
            have hslice_poly_split :
                PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPolys ++ (initPoly :: tailInitPolys)) =
                  (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                    PolyOwn D.A.Block outSlot .full initPoly ∗
                    PolySliceOwn D.A.Block (outSlot + 24#64) .full tailInitPolys) := by
              rw [polySliceOwn_append, hacc_len]; dsimp only [PolySliceOwn]
            rw [hslice_poly_split]
            refine Reaches.mono_pre (by
              sep_perm : _ ⊢ ctx ∗ regsOwn { rb_done with
                  x20 := BitVec.ofNat 64 (i + 1), x22 := BitVec.ofNat 64 i,
                  x23 := spFrame + 0x360#64, x24 := polysOuterBuf,
                  x28 := BitVec.ofNat 64 ((i + 1) * 24), x29 := spFrame + 0x3a0#64, sp := spFrame } ∗
                (ptsToUninit (spFrame + 0x360#64) 32 ∗
                  (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                    ptsTo (spFrame + 0x380#64) .full hdrBs ∗
                    PolyOwn D.A.Block outSlot .full initPoly ∗
                    PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                    PolySliceOwn D.A.Block (outSlot + 24#64) .full tailInitPolys ∗
                    ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
                    D.A.Block newBuf (2 * (k0 + 1)) ∗
                    ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                    ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                    ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x398#64) 8 ∗
                    SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                    SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
                    ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS'))) ?_
            refine reaches_materialize_rest (spFrame + 0x360#64) 32 fun scratch32 hscr32 => ?_
            sym_step; simp only [hw21]
            sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
            set s1 := writeSlice scratch32 0 (leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0))
            have hs1_len : s1.length = 32 := (writeSlice_length (by rw [hscr32]; simp)).trans hscr32
            sym_step
            set s2 := writeSlice s1 7 (leBytes64 (word64OfBytesLE (readSlice hdrBs 16 8) 0))
            have hs2_len : s2.length = 32 := (writeSlice_length (by rw [hs1_len]; simp)).trans hs1_len
            sym_branch hbeq_cmn
            · exfalso
              have hk0_lt64 : k0 + 2 < 2 ^ 64 := by
                have h := hi_lt63; rw [hk0] at h; omega
              have htn := congrArg BitVec.toNat (beq_iff_eq.mp hbeq_cmn)
              dsimp only [capW] at htn
              rw [show BitVec.ofNat 64 (k0 + 1) + 1#64 = BitVec.ofNat 64 (k0 + 2) by
                rw [← BitVec.ofNat_add], BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hk0_lt64] at htn
              change k0 + 2 = 0 at htn; omega
            · have hmadd_out : (spFrame + 0x1e0#64) + BitVec.ofNat 64 i * 24#64 = outSlot := by
                dsimp only [outSlot]; rw [← BitVec.ofNat_mul]
              sym_step; sym_step; sym_step; sym_step
              simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 from rfl, hmadd_out]
              sym_step; sym_step
              set s3 := writeSlice s2 16 (leBytes64 (word64OfBytesLE (readSlice s2 0 8) 0))
              have hs3_len : s3.length = 32 := (writeSlice_length (by rw [hs2_len]; simp)).trans hs2_len
              sym_step
              set s4 := writeSlice s3 23 (leBytes64 (word64OfBytesLE (readSlice s2 7 8) 0))
              have hs4_len : s4.length = 32 := (writeSlice_length (by rw [hs3_len]; simp)).trans hs3_len
              set b8_raw := (readSlice hdrBs 8 1).getD 0 0#8
              let frameFree : SepProp :=
                ptsTo (spFrame + 0x360#64) .full s4 ∗
                ptsTo (spFrame + 0x380#64) .full hdrBs ∗
                PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                PolySliceOwn D.A.Block (outSlot + 24#64) .full tailInitPolys ∗
                ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
                D.A.Block newBuf (2 * (k0 + 1)) ∗
                ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x398#64) 8 ∗
                SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
                ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest
              refine mono_rest (enc_polys_free_old D rb _ spFrame outSlot initPoly
                remP' remS' (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
                frameFree postGoal hpl hcode hsp_fr_al hdealloc_le rfl rfl
                (simdCalleeSaved_trans hdsimd simdCalleeSaved_eq) ?_) (by
                dsimp only [frameFree]; sep_perm)
              intro oldSlot24 rb46c houtSlot24 hold24
                hx19_46c hx20_46c hx21_46c hx23_46c hx24_46c hx26_46c hx28_46c hx29_46c hsp_46c hsimd_46c
              dsimp only [frameFree]
              have hlen_rs8 : 0 < (readSlice hdrBs 8 1).length := by
                rw [readSlice_length (bs := hdrBs) (off := 8) (len := 1) (by rw [hhdr24]; decide)]
                decide
              have htr8_19 : BitVec.truncate 8 rb46c.x19 = (readSlice hdrBs 8 1)[0]'hlen_rs8 := by
                rw [hx19_46c]; simp only [tr8_zext64, b8_raw, getD0_eq_getElem0 hlen_rs8]
              set x19_cur := rb46c.x19
              have hrb46c : rb46c = { rb46c with
                  x19 := x19_cur, x20 := BitVec.ofNat 64 (i + 1), x21 := capW,
                  x23 := spFrame + 0x360#64, x24 := polysOuterBuf, x26 := outSlot,
                  x28 := BitVec.ofNat 64 ((i + 1) * 24), x29 := spFrame + 0x3a0#64, sp := spFrame } := by
                cases rb46c
                simp at hx20_46c hx21_46c hx23_46c hx24_46c hx26_46c hx28_46c hx29_46c hsp_46c
                subst hx20_46c hx21_46c hx23_46c hx24_46c hx26_46c hx28_46c hx29_46c hsp_46c; rfl
              rw [hrb46c]; clear hrb46c
              sym_step; sym_step; sym_step; sym_step; sym_step
              set d1 := writeSlice oldSlot24 0 (leBytes64 capW)
              have hd1_len : d1.length = 24 := (writeSlice_length (by rw [hold24]; simp)).trans hold24
              sym_step; simp only [htr8_19]
              set d2 := writeSlice d1 8 [(readSlice hdrBs 8 1)[0]'hlen_rs8]
              have hd2_len : d2.length = 24 := (writeSlice_length (by rw [hd1_len]; simp)).trans hd1_len
              sym_step
              set d3 := writeSlice d2 9 (leBytes64 (word64OfBytesLE (readSlice s4 16 8) 0))
              have hd3_len : d3.length = 24 := (writeSlice_length (by rw [hd2_len]; simp)).trans hd2_len
              sym_step
              have hshuf := polys_hdr_shuffle_eq capW newBuf capW scratch32 oldSlot24 hscr32 hold24
              dsimp only at hshuf
              have hd4_eq : writeSlice d3 16 (leBytes64 (word64OfBytesLE (readSlice s4 23 8) 0)) =
                  leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW := by
                dsimp only [d3, d2, d1]; simpa only [hhdr_def] using hshuf.2
              rw [hd4_eq]
              set poly_i : Poly := { coefficients := bytesToGF16Val polyBytes }
              have hfold_polyi : (ptsTo outSlot .full (leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW) ∗
                  ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
                  D.A.Block newBuf (2 * (k0 + 1))) ⊢ PolyOwn D.A.Block outSlot .full poly_i := by
                unfold PolyOwn SpqrFlatVecOwn; dsimp only [poly_i, capW]
                have hgf_len : (gf16ListLeBytes (bytesToGF16Val polyBytes)).length = 2 * (k0 + 1) := by
                  rw [gf16ListLeBytes_length, bytesToGF16Val_length polyBytes heven, hk0]; clear houtSlot24; omega
                refine Entails.trans ?_ (sepExists_intro _ (k0 + 1))
                refine Entails.trans ?_ (sepExists_intro _ newBuf)
                simp only [hgf_len, show 2 * (k0 + 1) / 2 = k0 + 1 by clear houtSlot24; omega,
                  show (k0 + 1) * 2 = 2 * (k0 + 1) by clear houtSlot24; omega,
                  Nat.sub_self, Nat.zero_mul, ptsToUninit_zero,
                  show k0 + 1 ≠ 0 by clear houtSlot24; omega, ↓reduceIte]
                have hsplit24 : ptsTo outSlot .full
                      (leBytes64 (BitVec.ofNat 64 (k0 + 1)) ++ leBytes64 newBuf ++
                        leBytes64 (BitVec.ofNat 64 (k0 + 1))) =
                    (ptsToU64 outSlot .full (BitVec.ofNat 64 (k0 + 1)) ∗
                      ptsToU64 (outSlot + 8#64) .full newBuf ∗
                      ptsToU64 (outSlot + 16#64) .full (BitVec.ofNat 64 (k0 + 1))) := by
                  unfold ptsToU64
                  rw [List.append_assoc, ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
                    ptsTo_append (by simp), Carbon.Pure.leBytes64_length]
                  simp only [bv_add_ofNat_add, Nat.reduceAdd]
                rw [hsplit24]
                refine pure_sepConj_intro_left ⟨houtSlot24, trivial,
                  Nat.le_refl _,
                  by clear houtSlot24; have h := hi_lt63; rw [hk0] at h; omega,
                  by rw [← hk0]; exact hi_lt63,
                  hnew_ne,
                  by clear houtSlot24; dsimp only [newBuf]; omega,
                  by rw [← hk0]; exact hnew_bnd⟩ ?_
                rw [emp_sepConj]; sep_cancel
              have hfold_slice' : (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                  PolyOwn D.A.Block outSlot .full poly_i ∗
                  PolySliceOwn D.A.Block (outSlot + 24#64) .full tailInitPolys) ⊢
                  PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full
                    ((accPolys ++ [poly_i]) ++ tailInitPolys) := by
                apply Entails.of_eq; rw [List.append_assoc, polySliceOwn_append, hacc_len]; rfl
              have hrecl_s4 : ptsTo (spFrame + 0x360#64) .full s4 ⊢
                  |==> ptsToUninit (spFrame + 0x360#64) 32 := by
                simpa [hs4_len] using ptsTo_uninit_of_full (spFrame + 0x360#64) s4
              have hrecl_hdr : ptsTo (spFrame + 0x380#64) .full hdrBs ⊢
                  |==> ptsToUninit (spFrame + 0x380#64) 24 := by
                simpa [hhdr24] using ptsTo_uninit_of_full (spFrame + 0x380#64) hdrBs
              have hp_next : physAvail - encFromPbExactCost D.A.allocPhys pb +
                  (tailPolys.map fun bs => optAllocCost D.A.allocPhys bs.length).sum ≤ remP' := by
                have hopt_hd : optAllocCost D.A.allocPhys polyBytes.length = D.A.allocPhys polyBytes.length := by
                  unfold optAllocCost; simp [hne0]
                clear houtSlot24; dsimp only [remP']
                rw [List.map_cons, List.sum_cons, hopt_hd] at hp_inv; omega
              have hs_next : slotsAvail - encFromPbExactCost D.A.allocSlots pb +
                  (tailPolys.map fun bs => optAllocCost D.A.allocSlots bs.length).sum ≤ remS' := by
                have hopt_hd : optAllocCost D.A.allocSlots polyBytes.length = D.A.allocSlots polyBytes.length := by
                  unfold optAllocCost; simp [hne0]
                clear houtSlot24; dsimp only [remS']
                rw [List.map_cons, List.sum_cons, hopt_hd] at hs_inv; omega
              clear houtSlot24
              sym_branch hbeq384
              · cases r_rem with
                | succ r' =>
                  exfalso
                  have htn := congrArg BitVec.toNat (beq_iff_eq.mp hbeq384)
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
                  change (i + 1) * 24 = 384 at htn; omega
                | zero =>
                  have htail_nil : tailPolys = [] := List.eq_nil_of_length_eq_zero htail_len
                  have htail_init_nil : tailInitPolys = [] :=
                    List.eq_nil_of_length_eq_zero htail_init_len
                  subst htail_nil htail_init_nil
                  set decPolys := accPolys ++ [poly_i]
                  have hdec16 : decPolys.length = 16 := by simp [decPolys, hacc_len]; omega
                  have hnot_bad : (polyBytes.isEmpty || polyBytes.length % 2 == 1) = false := by
                    simp [List.eq_nil_iff_length_eq_zero.not.mpr hne0, heven]
                  have hres_ok : res = .ok { idx := pb.idx, s := .polys decPolys } := by
                    dsimp only [decodePbPolysVal, Except.map] at hres_rel
                    simp [hnot_bad] at hres_rel; exact hres_rel
                  subst hres_ok
                  refine bupd_rest
                    (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full decPolys ∗
                      StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                      ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                      ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
                      ptsToUninit (spFrame + 0x48#64) 384 ∗ ptsToUninit (spFrame + 0x1c8#64) 24 ∗
                      ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
                      ptsToUninit (spFrame + 0x398#64) 8 ∗ SavedRegsEncOwn rb ∗
                      ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                      (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗ pbRest) ∗
                      D.A.Heap remP' remS')
                    (by
                      have hslice_done : (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                          (ptsTo outSlot .full (leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW) ∗
                            ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
                            D.A.Block newBuf (2 * (k0 + 1))) ∗
                          PolySliceOwn D.A.Block (outSlot + 24#64) .full []) ⊢
                          PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full decPolys :=
                        Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hfold_polyi))
                          (by simpa only [List.append_nil] using hfold_slice')
                      sep_rw [Entails.trans hslice_done (bupd_intro _), hrecl_s4, hrecl_hdr]
                      sep_frame) ?_
                  exact enc_polys_done_5e8 D rb _ spFrame outPtr pbPtr polysOuterBuf pb decPolys
                    pbRest physAvail slotsAvail remP' remS'
                    hpl hcode hcode_drop_pb hsp_align hsp_need hspFrame_eq hsp_fr_al hsp_fr_bnd
                    hout_bnd hsp1e0_bnd hdec16 hrepack_pb
                    (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hp_next)
                    (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hs_next)
                    rfl (simdCalleeSaved_trans hsimd_46c simdCalleeSaved_eq)
              · cases r_rem with
                | zero =>
                  exfalso; have hi16 : (i + 1) * 24 = 384 := by omega
                  simp [hi16] at hbeq384
                | succ r' =>
                  refine bupd_rest
                    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                      (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                        ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                        ptsToUninit (spFrame + 0x1c8#64) 24 ∗
                        PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full
                          ((accPolys ++ [poly_i]) ++ tailInitPolys) ∗
                        ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
                        ptsToUninit (spFrame + 0x398#64) 8) ∗
                      SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                      SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
                      ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS')
                    (by
                      have hslice_step : (PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPolys ∗
                          (ptsTo outSlot .full (leBytes64 capW ++ leBytes64 newBuf ++ leBytes64 capW) ∗
                            ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
                            D.A.Block newBuf (2 * (k0 + 1))) ∗
                          PolySliceOwn D.A.Block (outSlot + 24#64) .full tailInitPolys) ⊢
                          PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full
                            ((accPolys ++ [poly_i]) ++ tailInitPolys) :=
                        Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hfold_polyi))
                          hfold_slice'
                      sep_rw [Entails.trans hslice_step (bupd_intro _), hrecl_s4, hrecl_hdr]
                      sep_frame) ?_
                  have hnot_bad : (polyBytes.isEmpty || polyBytes.length % 2 == 1) = false := by
                    simp [List.eq_nil_iff_length_eq_zero.not.mpr hne0, heven]
                  refine ih r' (Nat.lt_succ_self r') (i + 1) (accPolys ++ [poly_i]) tailInitPolys tailPolys
                    remP' remS' _ (by omega) (by simp [hacc_len]) htail_init_len
                    (take_succ_split_enc (by omega) hpb_split) htail_len ?_
                    hp_next hs_next rfl rfl rfl rfl rfl rfl
                    (simdCalleeSaved_trans hsimd_46c simdCalleeSaved_eq)
                  · dsimp only [decodePbPolysVal] at hres_rel
                    simp only [hnot_bad, Bool.false_eq_true, ↓reduceIte] at hres_rel
                    cases htail_val : decodePbPolysVal tailPolys with
                    | error e => rw [htail_val] at hres_rel; exact hres_rel
                    | ok tail =>
                      rw [htail_val] at hres_rel; dsimp only [Except.map] at hres_rel ⊢
                      rw [List.append_assoc]; exact hres_rel

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbPolys
