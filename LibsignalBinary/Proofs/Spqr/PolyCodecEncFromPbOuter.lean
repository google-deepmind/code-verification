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
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` 16-Point Outer Loop (`PolyCodecEncFromPbOuter`)

Proves `enc_pts_outer_loop` (`0x104..0x220 / 0x628 / 0x64c`) for `EncoderState::Points` in
`PolyEncoder::from_pb` (`polyEncoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbOuter

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  optAllocCost
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (
  Point PolyEncoder ProtoPolynomialEncoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes gf16ListLeBytes_length
  PointOwn PointSliceOwn ProtoPolyEncoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGlueProtoPolyEncoderAtom polyEncoderFromPbAtom
  gf16ListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  FlatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn bupd_rest
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_poly16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps
  bytesToGF16Val bytesToGF16Val_length decodePbPointsVal
  encFromPbExactCost PolyEncoderResTag64Own
  mono_rest add_ofNat_bound bv_add_ofNat_add
  byteVecSliceOwn_append flatVecOwn_reloc flatVecSliceOwn_reloc
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
  ZeroHdr24SliceOwn zeroHdr24SliceOwn_to_pointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop (enc_pts_inner_loop)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (
  polyEncoderFromPbStackNeed SavedRegsEncOwn
  pointSliceOwn_append fold_enc_err_own
  getLsbD0_ofNat64 take_succ_split_enc reclaim_enc_spFrame_uninit
  enc_epilogue_590 enc_finish_ok_600
)

attribute [local simp]
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-! ## 16-Point Outer Deserialization Loop (`0x104..0x220 / 0x628 / 0x64c`) -/

private theorem lsr62_eq_zero {n : Nat} (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n) >>> 62 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]
  simp; omega

private theorem ofNat_shl1_eq {n : Nat} (hn : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
  omega

private theorem fold_new_pt_own (block : BitVec 64 → Nat → SepProp)
    (hdrAddr newBuf : BitVec 64) (pts_i : List (BitVec 8)) (k0 : Nat)
    (hhdr24_bnd : hdrAddr.toNat + 24 ≤ 2 ^ 64)
    (heven : pts_i.length % 2 = 0)
    (hk0 : pts_i.length = 2 * (k0 + 1))
    (hi2_lt63 : 2 * pts_i.length < 2 ^ 63)
    (hnew_ne : newBuf ≠ 0#64)
    (hnew_al16 : newBuf.toNat % 16 = 0)
    (hnew_bnd : newBuf.toNat + 2 * pts_i.length ≤ 2 ^ 64) :
    (ptsToU64 hdrAddr .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
      ptsToU64 (hdrAddr + 8#64) .full newBuf ∗
      ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 (k0 + 1)) ∗
      ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k0 + 1))) (2 * (k0 + 1)) ∗
      block newBuf (2 * (2 * (k0 + 1)))) ⊢
      PointOwn block hdrAddr .full { value := bytesToGF16Val pts_i } := by
  unfold PointOwn SpqrFlatVecOwn
  have hgf_len : (gf16ListLeBytes (bytesToGF16Val pts_i)).length = 2 * (k0 + 1) := by
    rw [gf16ListLeBytes_length, bytesToGF16Val_length pts_i heven, hk0]; omega
  have hcap_lt63 : 2 * (k0 + 1) < 2 ^ 63 := by omega
  have hcap2_lt63 : 2 * (k0 + 1) * 2 < 2 ^ 63 := by omega
  have hal2 : newBuf.toNat % 2 = 0 := by omega
  have hbnd : newBuf.toNat + 2 * (k0 + 1) * 2 ≤ 2 ^ 64 := by omega
  refine Entails.trans ?_ (sepExists_intro _ (2 * (k0 + 1)))
  refine Entails.trans ?_ (sepExists_intro _ newBuf)
  simp only [hgf_len,
    show 2 * (k0 + 1) / 2 = k0 + 1 by omega,
    show (k0 + 1) * 2 = 2 * (k0 + 1) by omega,
    show (2 * (k0 + 1) - (k0 + 1)) * 2 = 2 * (k0 + 1) by omega,
    show 2 * (k0 + 1) * 2 = 2 * (2 * (k0 + 1)) by omega,
    show 2 * (k0 + 1) ≠ 0 by omega, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hhdr24_bnd, trivial, by omega, hcap_lt63,
    by rw [show 2 * (2 * (k0 + 1)) = 2 * (k0 + 1) * 2 by omega]; exact hcap2_lt63,
    hnew_ne, hal2,
    by rw [show 2 * (2 * (k0 + 1)) = 2 * (k0 + 1) * 2 by omega]; exact hbnd⟩ (by sep_cancel)

set_option maxHeartbeats 400000 in
/-- Outer loop (`0x104..0x220 / 0x628 / 0x64c`) for `EncoderState::Points` in `PolyEncoder::from_pb`. -/
theorem enc_pts_outer_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs)
    (spFrame outPtr pbPtr ptsOuterBuf : BitVec 64)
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
    (hall_pts_max : ∀ bs ∈ pb.pts, 2 * bs.length ≤ D.A.maxReq)
    (hrepack_pb : (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb) :
    ∀ (r_rem i : Nat) (accPts : List Point) (remPts : List (List (BitVec 8)))
      (remP remS : Nat) (rb_cur : MachineRegs),
      i + (r_rem + 1) = 16 → accPts.length = i →
      pb.pts = pb.pts.take i ++ remPts → remPts.length = r_rem + 1 →
      (match decodePbPointsVal remPts with
       | .error e => res = .error e
       | .ok tail => res = .ok { idx := pb.idx, s := .points (accPts ++ tail) }) →
      physAvail - encFromPbExactCost D.A.allocPhys pb +
        (remPts.map fun bs => optAllocCost D.A.allocPhys (2 * bs.length)).sum ≤ remP →
      slotsAvail - encFromPbExactCost D.A.allocSlots pb +
        (remPts.map fun bs => optAllocCost D.A.allocSlots (2 * bs.length)).sum ≤ remS →
      rb_cur.x1 = pbPtr → rb_cur.x21 = 2#64 → rb_cur.x23 = 24#64 →
      rb_cur.x24 = BitVec.ofNat 64 i → rb_cur.x25 = ptsOuterBuf →
      rb_cur.sp = spFrame → SimdCalleeSaved rb rb_cur →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x104)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
          (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
            ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
            ptsToUninit (spFrame + 0x1c8#64) 24 ∗
            PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
            ZeroHdr24SliceOwn ((spFrame + 0x1e0#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
            ptsToUninit (spFrame + 0x360#64) 64) ∗
          SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
          SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
          ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP remS)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
          (PolyEncoderResTag64Own D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
            D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
              (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have halloc_le : D.A.allocStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) := Nat.le_max_left _ _
  have hdrop16_le : 32 + D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) := Nat.le_max_right _ _
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
      (PolyEncoderResTag64Own D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
        D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - encFromPbExactCost D.A.allocSlots pb))
  have hhdr24_bnd : (spFrame + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x1c8) (n2 := 24) (by omega)
  have hsp1e0_bnd : (spFrame + 0x1e0#64).toNat + 384 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x1e0) (n2 := 384) (by omega)
  intro r_rem; induction r_rem using Nat.strongRecOn with
  | ind r_rem ih =>
    intro i accPts remPts remP remS rb_cur hi_sum hacc_len hpb_split hrem_len hres_rel
      hp_inv hs_inv hx1 hx21 hx23 hx24 hx25 hsp_c hsimd
    match remPts, hrem_len with
    | [], h => simp at h
    | pts_i :: tailPts, hrem_len =>
      have htail_len : tailPts.length = r_rem := by simp [List.length_cons] at hrem_len; omega
      have hpb16_len : pb.pts.length = 16 := by
        have h := congrArg List.length hpb_split
        rw [List.length_append, List.length_take, hrem_len] at h; omega
      have htk_len : (pb.pts.take i).length = i := List.length_take_of_le (by omega)
      have hpts_mem : pts_i ∈ pb.pts := by
        rw [hpb_split]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hi_2max : 2 * pts_i.length ≤ D.A.maxReq := hall_pts_max pts_i hpts_mem
      have hi_lt62 : pts_i.length < 2 ^ 62 := by
        have := D.A.maxReq_le; dsimp [MAX_MALLOC_REQ] at this; omega
      have hi2_lt63 : 2 * pts_i.length < 2 ^ 63 := by omega
      set inSlot := ptsOuterBuf + BitVec.ofNat 64 (i * 24)
      have hslice_split : SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts =
          (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full (pb.pts.take i) ∗
            SpqrByteVecOwn D.A.Block inSlot .full pts_i ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) := by
        conv_lhs => rw [hpb_split]
        rw [byteVecSliceOwn_append, htk_len]; rfl
      rw [hslice_split]
      have hfront_ex : ∀ (P R : SepProp),
          Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x104)
            (P ∗ (ctx ∗ regsOwn rb_cur ∗ R)) postGoal →
          Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x104)
            (ctx ∗ regsOwn rb_cur ∗ (P ∗ R)) postGoal :=
        fun _ _ h => Reaches.mono_pre (by sep_perm) h
      refine mono_rest ?_ (by
        sep_perm : _ ⊢ SpqrByteVecOwn D.A.Block inSlot .full pts_i ∗
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
            ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
            ptsToUninit (spFrame + 0x1c8#64) 24 ∗ PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
            ZeroHdr24SliceOwn ((spFrame + 0x1e0#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
            ptsToUninit (spFrame + 0x360#64) 64 ∗ SavedRegsEncOwn rb ∗
            ptsToUninit outPtr 0x190 ∗
            SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts ∗
            ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP remS))
      apply hfront_ex; clear hfront_ex
      unfold SpqrByteVecOwn
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_i => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun buf_i => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ => ?_
      simp only [↓reduceIte]
      have hrepack_all : (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full (pb.pts.take i) ∗
          (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
            ptsToU64 (inSlot + 8#64) .full buf_i ∗
            ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
            (if cap_i = 0 then emp
             else ptsTo buf_i .full pts_i ∗
               (ptsToUninit (buf_i + BitVec.ofNat 64 pts_i.length) (cap_i - pts_i.length) ∗
                 D.A.Block buf_i cap_i))) ∗
          SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) ⊢
          SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts := by
        rw [hslice_split]
        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
        unfold SpqrByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ cap_i)
        refine Entails.trans ?_ (sepExists_intro _ buf_i)
        simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ (by sep_cancel)
      have hrb_norm : rb_cur = { rb_cur with
          x1 := pbPtr, x21 := 2#64, x23 := 24#64,
          x24 := BitVec.ofNat 64 i, x25 := ptsOuterBuf, sp := spFrame } := by
        cases rb_cur; simp at hx1 hx21 hx23 hx24 hx25 hsp_c
        subst hx1 hx21 hx23 hx24 hx25 hsp_c; rfl
      rw [hrb_norm]; clear hrb_norm
      have hmadd_in : ptsOuterBuf + BitVec.ofNat 64 i * 24#64 = inSlot := by
        dsimp only [inSlot]; rw [← BitVec.ofNat_mul]
      sym_step; simp only [hmadd_in]; sym_steps
      sym_branch htbnz_odd
      · -- Error branch `0x628..0x648 -> 0x590`: `pts_i.length % 2 = 1`
        have hodd : pts_i.length % 2 = 1 := by
          rw [getLsbD0_ofNat64] at htbnz_odd; clear hin24 hbufi_bnd; simp at htbnz_odd; omega
        have hres_err : res = .error .serializationInvalid := by
          dsimp only [decodePbPointsVal] at hres_rel; simp only [hodd] at hres_rel; exact hres_rel
        subst hres_err
        have hout_err_split : ptsToUninit outPtr 0x190 =
            (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
              ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
          change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
          rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 1 + (0x190 - 9)) (by decide),
            ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 0x190 - 9) (by decide),
            show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
        set fullPts := accPts ++ List.replicate (r_rem + 1) ({ value := [] } : Point)
        set fullBss := fullPts.map fun pt => gf16ListLeBytes pt.value
        have _hfull16 : fullBss.length = 16 := by
          clear hin24 hbufi_bnd; simp [fullBss, fullPts, hacc_len]; omega
        have hto_flat16 : (PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
            ZeroHdr24SliceOwn ((spFrame + 0x1e0#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1)) ⊢
            FlatVecSliceOwn D.A.Block 2 2 (spFrame + 0x1e0#64) fullBss := by
          dsimp only [fullBss, fullPts]
          rw [← pointSliceOwn_eq_flatVecSliceOwn, pointSliceOwn_append, hacc_len]
          exact sepConj_mono_right _ (zeroHdr24SliceOwn_to_pointSliceOwn D.A.Block _ _)
        rw [hout_err_split]; sep_rw [hto_flat16, hrepack_all]
        have _hv640 := hpl.ven_enc_from_pb 0x640 (by decide)
        sym_steps
        sym_call (drop_glue_poly16_unified_atom_ok D.A.Heap D.A.Block (spFrame + 0x1e0#64) fullBss
          remP remS D.A.freeStackNeed hpl.drop_pl hcode_p16 D.A.dealloc_noRefund_ok)
        have hcs_d16 := ‹CalleeSavedPreserved _ _›
        have hsimd_d16 := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_d16) simdCalleeSaved_eq
        clear hcs_d16
        sym_steps to 0x590
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl,
          show BitVec.truncate 8 2#64 = 2#8 from rfl]
        refine bupd_rest
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
              ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
              ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x1e0#64) 384 ∗
              ptsToUninit (spFrame + 0x360#64) 64) ∗
            SavedRegsEncOwn rb ∗ ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
            PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
            D.A.Heap remP remS)
          (by
            sep_rw [Entails.trans (fold_enc_err_own D.A.Block outPtr hout_bnd) (bupd_intro _),
              Entails.trans hrepack_pb (bupd_intro _)]
            sep_frame) ?_
        refine bupd_rest
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
            ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
            PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
            D.A.Heap remP remS)
          (by sep_rw [reclaim_enc_spFrame_uninit spFrame outPtr]; sep_frame) ?_
        exact enc_epilogue_590 D spFrame outPtr pbPtr pb (.error .serializationInvalid)
          physAvail slotsAvail remP remS rb _ hpl hcode hcode_drop_pb
          hsp_align hsp_need hspFrame_eq
          (by clear hin24 hbufi_bnd; omega) (by clear hin24 hbufi_bnd; omega)
          rfl rfl (simdCalleeSaved_trans hsimd_d16 simdCalleeSaved_eq)
      · -- Even-length point (`pts_i.length % 2 = 0`):
        have heven : pts_i.length % 2 = 0 := by
          rw [getLsbD0_ofNat64] at htbnz_odd; clear hin24 hbufi_bnd; simp at htbnz_odd; omega
        set pt_i : Point := { value := bytesToGF16Val pts_i }
        set outSlot := (spFrame + 0x1e0#64) + BitVec.ofNat 64 (i * 24)
        sym_step
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
          lsr62_eq_zero hi_lt62]
        sym_steps
        suffices h_at_1dc : ∀ (remP' remS' : Nat) (rb_a : MachineRegs),
            physAvail - encFromPbExactCost D.A.allocPhys pb +
              (tailPts.map fun bs => optAllocCost D.A.allocPhys (2 * bs.length)).sum ≤ remP' →
            slotsAvail - encFromPbExactCost D.A.allocSlots pb +
              (tailPts.map fun bs => optAllocCost D.A.allocSlots (2 * bs.length)).sum ≤ remS' →
            rb_a.x19 = outSlot → rb_a.x21 = 2#64 → rb_a.x23 = 24#64 →
            rb_a.x24 = BitVec.ofNat 64 i → rb_a.x25 = ptsOuterBuf →
            rb_a.x26 = pbPtr → rb_a.sp = spFrame → SimdCalleeSaved rb rb_a →
            Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x1dc)
              (ctx ∗ regsOwn rb_a ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                  ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                  PointOwn D.A.Block (spFrame + 0x1c8#64) .full pt_i ∗
                  PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
                  ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64 ∗
                  ptsToU64 (outSlot + 16#64) .full 0#64 ∗
                  ZeroHdr24SliceOwn (outSlot + 24#64) r_rem ∗
                  ptsToUninit (spFrame + 0x360#64) 64) ∗
                SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
                ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS') postGoal by
          have hunpack_z : ZeroHdr24SliceOwn outSlot (r_rem + 1) ⊢
              ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64 ∗
              ptsToU64 (outSlot + 16#64) .full 0#64 ∗ ZeroHdr24SliceOwn (outSlot + 24#64) r_rem :=
            pure_sepConj_elim_left fun _ => Entails.rfl
          sep_rw [hunpack_z]
          have hmadd_out : (spFrame + 0x1e0#64) + BitVec.ofNat 64 i * 24#64 = outSlot := by
            dsimp only [outSlot]; rw [← BitVec.ofNat_mul]
          have hhdr_split : ptsToUninit (spFrame + 0x1c8#64) 24 =
              (ptsToUninit (spFrame + 0x1c8#64) 16 ∗ ptsToUninit (spFrame + 0x1d8#64) 8) := by
            rw [ptsToUninit_add (addr := spFrame + 0x1c8#64) (m := 16) (n := 8) (by decide),
              bv_add_ofNat_add]
          sym_branch hcbz28
          · -- Empty point (`pts_i = []`, `0x204..0x220 -> 0x1dc`):
            have hpts_len0 : pts_i.length = 0 := by
              have htn := congrArg BitVec.toNat (beq_iff_eq.mp hcbz28)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi_lt62 (by decide))] at htn
              exact htn
            have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hpts_len0
            have hfold_empty : (ptsTo (spFrame + 0x1c8#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
                ptsTo (spFrame + 0x1d8#64) .full (leBytes64 0#64)) ⊢
                PointOwn D.A.Block (spFrame + 0x1c8#64) .full pt_i := by
              dsimp only [pt_i]; rw [hpts_nil]; dsimp only [bytesToGF16Val]
              unfold PointOwn SpqrFlatVecOwn; rw [gf16ListLeBytes_nil, ptsTo_append (by simp)]
              refine Entails.trans ?_ (sepExists_intro _ 0)
              refine Entails.trans ?_ (sepExists_intro _ 2#64)
              simp only [Carbon.Pure.leBytes64_length, bv_add_ofNat_add, Nat.reduceAdd,
                List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
              exact pure_sepConj_intro_left ⟨hhdr24_bnd, trivial, Nat.le_refl 0, by decide, by decide,
                by decide, by decide, by decide⟩ (by unfold ptsToU64; sep_cancel)
            rw [hhdr_split]
            sym_step; sym_step; sym_step; sym_step; sym_step; simp only [hmadd_out]; sym_steps to 0x1dc
            refine mono_rest (h_at_1dc remP remS _
              (by
                clear hin24 hbufi_bnd
                simp only [hpts_nil, List.map_cons, List.sum_cons, List.length_nil, Nat.mul_zero,
                  optAllocCost, ↓reduceIte, Nat.zero_add] at hp_inv; exact hp_inv)
              (by
                clear hin24 hbufi_bnd
                simp only [hpts_nil, List.map_cons, List.sum_cons, List.length_nil, Nat.mul_zero,
                  optAllocCost, ↓reduceIte, Nat.zero_add] at hs_inv; exact hs_inv)
              rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            sep_rw [hfold_empty, hrepack_all]; sep_perm
          · -- Non-empty point (`pts_i.length = 2 * (k0 + 1)`, `0x120..0x1c8 -> 0x1dc`):
            have hpts_ne0 : pts_i.length ≠ 0 := by intro h0; simp [h0] at hcbz28
            have hcapi_ne0 : cap_i ≠ 0 := by clear hin24 hbufi_bnd; omega
            obtain ⟨k0, hk0⟩ : ∃ k0, pts_i.length = 2 * (k0 + 1) := by
              clear hin24 hbufi_bnd
              obtain ⟨m0, hm0⟩ : ∃ m0, pts_i.length / 2 = m0 + 1 :=
                Nat.exists_eq_succ_of_ne_zero (by omega)
              exact ⟨m0, by omega⟩
            simp only [hcapi_ne0, ↓reduceIte]
            sym_step
            simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true from rfl,
              ↓reduceIte, ofNat_shl1_eq (Nat.lt_trans hi2_lt63 (by decide))]
            have _hv124 := hpl.ven_enc_from_pb 0x124 (by decide)
            have _hv130 := hpl.ven_enc_from_pb 0x130 (by decide)
            sym_call D.shim_ok
            have hcs_sh := ‹CalleeSavedPreserved _ _›
            have hsimd_sh := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_sh) simdCalleeSaved_eq
            clear hcs_sh
            sym_steps
            simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
            have hreq_nat : (BitVec.ofNat 64 (2 * pts_i.length)).toNat = 2 * pts_i.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi2_lt63 (by decide))]
            have hp_cost : D.A.allocPhys (2 * pts_i.length) ≤ remP := by
              have hopt_hd : optAllocCost D.A.allocPhys (2 * pts_i.length) = D.A.allocPhys (2 * pts_i.length) := by
                unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by clear hin24 hbufi_bnd; omega]
              clear hin24 hbufi_bnd
              rw [List.map_cons, List.sum_cons, hopt_hd] at hp_inv; omega
            have hs_cost : D.A.allocSlots (2 * pts_i.length) ≤ remS := by
              have hopt_hd : optAllocCost D.A.allocSlots (2 * pts_i.length) = D.A.allocSlots (2 * pts_i.length) := by
                unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by clear hin24 hbufi_bnd; omega]
              clear hin24 hbufi_bnd
              rw [List.map_cons, List.sum_cons, hopt_hd] at hs_inv; omega
            have _ha1 : 1 ≤ (BitVec.ofNat 64 (2 * pts_i.length)).toNat := by
              clear hin24 hbufi_bnd; rw [hreq_nat]; omega
            have _ha2 : (BitVec.ofNat 64 (2 * pts_i.length)).toNat ≤ D.A.maxReq := by
              rw [hreq_nat]; exact hi_2max
            have _ha3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
            have _ha4 : (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * pts_i.length)).toNat := by
              clear hin24 hbufi_bnd; rw [hreq_nat, hk0]; change 2 ≤ 2 * (2 * (k0 + 1)); omega
            have _ha5 : D.A.allocPhys (BitVec.ofNat 64 (2 * pts_i.length)).toNat ≤ remP := by
              rw [hreq_nat]; exact hp_cost
            have _ha6 : D.A.allocSlots (BitVec.ofNat 64 (2 * pts_i.length)).toNat ≤ remS := by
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
            · rw [hhdr_split]
              sym_steps to 0x178
              simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
              have hhdr_pair : ptsTo (spFrame + 0x1c8#64) .full
                    (leBytes64 (BitVec.ofNat 64 (2 * (k0 + 1))) ++ leBytes64 newBuf) =
                  (ptsToU64 (spFrame + 0x1c8#64) .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
                    ptsToU64 (spFrame + 0x1d0#64) .full newBuf) := by
                unfold ptsToU64
                rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
              set remP' := remP - D.A.allocPhys (2 * pts_i.length)
              set remS' := remS - D.A.allocSlots (2 * pts_i.length)
              let frameLoop : SepProp :=
                StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                D.A.Block newBuf (2 * (2 * (k0 + 1))) ∗
                ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
                ptsToUninit (buf_i + BitVec.ofNat 64 (2 * (k0 + 1))) (cap_i - 2 * (k0 + 1)) ∗
                D.A.Block buf_i cap_i ∗
                SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full (pb.pts.take i) ∗
                SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts ∗
                ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
                ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64 ∗
                ptsToU64 (outSlot + 16#64) .full 0#64 ∗
                ZeroHdr24SliceOwn (outSlot + 24#64) r_rem ∗
                ptsToUninit (spFrame + 0x360#64) 64 ∗ SavedRegsEncOwn rb ∗
                ptsToUninit outPtr 0x190 ∗ ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                pbRest ∗ D.A.Heap remP' remS'
              refine mono_rest (enc_pts_inner_loop rb spFrame inSlot buf_i newBuf pts_i (k0 + 1) postGoal
                hcode hsp_fr_al hk0 (by rw [show 4 * (k0 + 1) = 2 * pts_i.length by clear hin24 hbufi_bnd; omega]; exact hi2_lt63)
                (by rw [← hk0]; clear hin24; omega)
                (by rw [show 4 * (k0 + 1) = 2 * pts_i.length by clear hin24 hbufi_bnd; omega]; exact hnew_bnd)
                k0 0 0#64 frameLoop _ (by clear hin24 hbufi_bnd; omega)
                rfl (by simp [hk0]) rfl rfl rfl rfl (simdCalleeSaved_trans hsimd_al simdCalleeSaved_eq) ?_) (by
                dsimp only [frameLoop, newBuf]
                simp only [hk0, Nat.mul_zero, Nat.sub_zero,
                  show pts_i.drop 0 = pts_i from rfl,
                  show gf16ListLeBytes (bytesToGF16Val (pts_i.take 0)) = [] from rfl,
                  Carbon.ptsTo_nil, emp_sepConj,
                  show 2 * (k0 + 1) * 2 = 2 * (2 * (k0 + 1)) by clear hin24 hbufi_bnd; omega,
                  show (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne + BitVec.ofNat 64 0 =
                    (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne by simp,
                  show buf_i + BitVec.ofNat 64 0 = buf_i by simp]
                dsimp only [newBuf] at hhdr_pair ⊢
                rw [hhdr_pair]; unfold ptsToU64; sep_perm)
              intro rb_done hd21 hd24 hd25 hd26 hdsp hdsimd
              have hrb_d : rb_done = { rb_done with
                  x21 := 2#64, x24 := BitVec.ofNat 64 i, x25 := ptsOuterBuf,
                  x26 := pbPtr, sp := spFrame } := by
                cases rb_done; simp at hd21 hd24 hd25 hd26 hdsp
                subst hd21 hd24 hd25 hd26 hdsp; rfl
              rw [hrb_d]; clear hrb_d
              have hx23_24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 := rfl
              dsimp only [frameLoop]
              sym_step; sym_step; sym_step; simp only [hx23_24, hmadd_out]; sym_steps to 0x1dc
              have hfold_pti : (ptsToU64 (spFrame + 0x1c8#64) .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
                  ptsToU64 (spFrame + 0x1d0#64) .full newBuf ∗
                  ptsToU64 (spFrame + 0x1d8#64) .full (BitVec.ofNat 64 (k0 + 1)) ∗
                  ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
                  ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k0 + 1))) (2 * (k0 + 1)) ∗
                  D.A.Block newBuf (2 * (2 * (k0 + 1)))) ⊢
                  PointOwn D.A.Block (spFrame + 0x1c8#64) .full pt_i := by
                simpa only [bv_add_ofNat_add, Nat.reduceAdd] using
                  fold_new_pt_own D.A.Block (spFrame + 0x1c8#64) newBuf pts_i k0
                    hhdr24_bnd heven hk0 hi2_lt63 hnew_ne hnew_al16 hnew_bnd
              have hp_next : physAvail - encFromPbExactCost D.A.allocPhys pb +
                  (tailPts.map fun bs => optAllocCost D.A.allocPhys (2 * bs.length)).sum ≤ remP' := by
                have hopt_hd : optAllocCost D.A.allocPhys (2 * pts_i.length) = D.A.allocPhys (2 * pts_i.length) := by
                  unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by clear hin24 hbufi_bnd; omega]
                clear hin24 hbufi_bnd; dsimp only [remP']
                rw [List.map_cons, List.sum_cons, hopt_hd] at hp_inv; omega
              have hs_next : slotsAvail - encFromPbExactCost D.A.allocSlots pb +
                  (tailPts.map fun bs => optAllocCost D.A.allocSlots (2 * bs.length)).sum ≤ remS' := by
                have hopt_hd : optAllocCost D.A.allocSlots (2 * pts_i.length) = D.A.allocSlots (2 * pts_i.length) := by
                  unfold optAllocCost; simp [show 2 * pts_i.length ≠ 0 by clear hin24 hbufi_bnd; omega]
                clear hin24 hbufi_bnd; dsimp only [remS']
                rw [List.map_cons, List.sum_cons, hopt_hd] at hs_inv; omega
              refine mono_rest (h_at_1dc remP' remS' _ hp_next hs_next
                rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hdsimd simdCalleeSaved_eq)) ?_
              have hrepack_k0 : (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full (pb.pts.take i) ∗
                  (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
                    ptsToU64 (inSlot + 8#64) .full buf_i ∗
                    ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * (k0 + 1))) ∗
                    (ptsTo buf_i .full pts_i ∗
                      (ptsToUninit (buf_i + BitVec.ofNat 64 (2 * (k0 + 1))) (cap_i - 2 * (k0 + 1)) ∗
                        D.A.Block buf_i cap_i))) ∗
                  SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) ⊢
                  SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts := by
                simpa only [hk0, hcapi_ne0, ↓reduceIte] using hrepack_all
              simp only [show buf_i + BitVec.ofNat 64 0 = buf_i by simp]
              sep_rw [hfold_pti, hrepack_k0]; sep_perm
        -- Continuation at `0x1dc`: relocate `pt_i` into `outSlot`
        clear hin24 hbufi_bnd hrepack_all
        intro remP' remS' rb_a hp_a hs_a ha19 ha21 ha23 ha24 ha25 ha26 hasp hasimd
        have houtSlot24 : outSlot.toNat + 24 ≤ 2 ^ 64 :=
          add_ofNat_bound (n1 := i * 24) (n2 := 24) (by omega)
        have hfront_a : ∀ (P R : SepProp),
            Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x1dc)
              (P ∗ (ctx ∗ regsOwn rb_a ∗ R)) postGoal →
            Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x1dc)
              (ctx ∗ regsOwn rb_a ∗ (P ∗ R)) postGoal :=
          fun _ _ h => Reaches.mono_pre (by sep_perm) h
        unfold PointOwn
        refine mono_rest ?_ (by
          sep_rw [flatVecOwn_reloc]
          sep_perm : _ ⊢ (∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
            ⌜hdrBs.length = 24 ∧ (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full hdrBs ∗ H) ⊢
                SpqrFlatVecOwn D.A.Block 2 2 dst .full (gf16ListLeBytes pt_i.value))⌝ ∗
            ptsTo (spFrame + 0x1c8#64) .full hdrBs ∗ H) ∗
            (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
              ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
              ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
              PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
              ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64 ∗
              ptsToU64 (outSlot + 16#64) .full 0#64 ∗
              ZeroHdr24SliceOwn (outSlot + 24#64) r_rem ∗
              ptsToUninit (spFrame + 0x360#64) 64 ∗ SavedRegsEncOwn rb ∗
              ptsToUninit outPtr 0x190 ∗ SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
              ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS'))
        apply hfront_a; clear hfront_a
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdrBs => ?_
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
        rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun ⟨hhdr_len, hrec_pti⟩ => ?_
        have hrb_a : rb_a = { rb_a with
            x19 := outSlot, x21 := 2#64, x23 := 24#64,
            x24 := BitVec.ofNat 64 i, x25 := ptsOuterBuf, x26 := pbPtr, sp := spFrame } := by
          cases rb_a; simp at ha19 ha21 ha23 ha24 ha25 ha26 hasp
          subst ha19 ha21 ha23 ha24 ha25 ha26 hasp; rfl
        rw [hrb_a]; clear hrb_a
        have hhdr_split16 : ptsTo (spFrame + 0x1c8#64) .full hdrBs =
            (ptsTo (spFrame + 0x1c8#64) .full (hdrBs.take 16) ∗
              ptsTo (spFrame + 0x1d8#64) .full (hdrBs.drop 16)) := by
          conv_lhs => rw [← List.take_append_drop 16 hdrBs]
          rw [ptsTo_append (by simp [hhdr_len]), List.length_take_of_le (by omega), bv_add_ofNat_add]
        have hout_pair16 : (ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64) ⊢
            ptsTo outSlot .full (leBytes64 0#64 ++ leBytes64 2#64) := by
          unfold ptsToU64; rw [ptsTo_append (by simp)]; exact Entails.rfl
        have ht16 : (hdrBs.take 16).length = 16 := List.length_take_of_le (by omega)
        have hd8 : (hdrBs.drop 16).length = 8 := by simp [hhdr_len]
        rw [hhdr_split16]; sep_rw [hout_pair16]
        sym_steps
        have hw128 : leBytes128 (word128OfBytesLE (hdrBs.take 16) 0) = hdrBs.take 16 := by
          rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
        have hw64_pts : ptsToU64 (outSlot + 16#64) .full (word64OfBytesLE (hdrBs.drop 16) 0) =
            ptsTo (outSlot + 16#64) .full (hdrBs.drop 16) := by
          unfold ptsToU64
          rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
        simp only [hw128, hw64_pts, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
          rw [← BitVec.ofNat_add]]
        have hfold_acc' : (PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full accPts ∗
            (ptsTo outSlot .full (hdrBs.take 16) ∗
              ptsTo (outSlot + 16#64) .full (hdrBs.drop 16) ∗ H)) ⊢
            PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPts ++ [pt_i]) := by
          rw [pointSliceOwn_append, hacc_len]; dsimp only [PointSliceOwn]; rw [sepConj_emp]
          refine sepConj_mono_right _ ?_
          have hm16 : (ptsTo outSlot .full (hdrBs.take 16) ∗
              ptsTo (outSlot + 16#64) .full (hdrBs.drop 16)) = ptsTo outSlot .full hdrBs := by
            conv_rhs => rw [← List.take_append_drop 16 hdrBs]
            rw [ptsTo_append (by simp [hhdr_len]), ht16]
          rw [← sepConj_assoc, hm16]; exact hrec_pti outSlot houtSlot24
        have hreclaim_hdr : (ptsTo (spFrame + 0x1c8#64) .full (hdrBs.take 16) ∗
            ptsTo (spFrame + 0x1d8#64) .full (hdrBs.drop 16)) ⊢
            |==> ptsToUninit (spFrame + 0x1c8#64) 24 := by
          have hm16 : (ptsTo (spFrame + 0x1c8#64) .full (hdrBs.take 16) ∗
              ptsTo (spFrame + 0x1d8#64) .full (hdrBs.drop 16)) =
              ptsTo (spFrame + 0x1c8#64) .full hdrBs := by
            conv_rhs => rw [← List.take_append_drop 16 hdrBs]
            rw [ptsTo_append (by simp [hhdr_len]), ht16, bv_add_ofNat_add]
          rw [hm16]; simpa [hhdr_len] using ptsTo_uninit_of_full (spFrame + 0x1c8#64) hdrBs
        sym_branch hbne16
        · -- `i + 1 ≠ 16`: recurse (`0x1fc -> 0x104`)
          cases r_rem with
          | zero =>
            exfalso
            have hi1_eq : i + 1 = 16 := by omega
            simp [hi1_eq] at hbne16
          | succ r' =>
            have houtSlot_next : outSlot + 24#64 = (spFrame + 0x1e0#64) + BitVec.ofNat 64 ((i + 1) * 24) := by
              dsimp only [outSlot]; rw [bv_add_ofNat_add, show i * 24 + 24 = (i + 1) * 24 by omega]
            refine bupd_rest
              (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                  ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                  ptsToUninit (spFrame + 0x1c8#64) 24 ∗
                  PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full (accPts ++ [pt_i]) ∗
                  ZeroHdr24SliceOwn ((spFrame + 0x1e0#64) + BitVec.ofNat 64 ((i + 1) * 24)) (r' + 1) ∗
                  ptsToUninit (spFrame + 0x360#64) 64) ∗
                SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
                ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ D.A.Heap remP' remS')
              (by
                rw [← houtSlot_next]
                sep_rw [Entails.trans hfold_acc' (bupd_intro _), hreclaim_hdr]; sep_frame) ?_
            refine ih r' (Nat.lt_succ_self r') (i + 1) (accPts ++ [pt_i]) tailPts remP' remS' _
              (by omega) (by simp [hacc_len])
              (take_succ_split_enc (by omega) hpb_split)
              htail_len ?_ hp_a hs_a rfl rfl rfl rfl rfl rfl
              (simdCalleeSaved_trans hasimd simdCalleeSaved_eq)
            · dsimp only [decodePbPointsVal] at hres_rel
              simp only [heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres_rel
              cases htail_val : decodePbPointsVal tailPts with
              | error e => rw [htail_val] at hres_rel; exact hres_rel
              | ok tail =>
                rw [htail_val] at hres_rel; dsimp only [Except.map] at hres_rel ⊢
                rw [List.append_assoc]; exact hres_rel
        · -- `i + 1 = 16`: finish at `0x200 -> 0x64c -> 0x600`
          cases r_rem with
          | succ r' =>
            exfalso
            rw [bne_eq_false_iff_eq] at hbne16
            have htn := congrArg BitVec.toNat hbne16
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
            change i + 1 = 16 at htn; omega
          | zero =>
            have htail_nil : tailPts = [] := List.eq_nil_of_length_eq_zero htail_len
            subst htail_nil
            set decPts := accPts ++ [pt_i]
            have hdec16 : decPts.length = 16 := by simp [decPts, hacc_len]; omega
            have hres_ok : res = .ok { idx := pb.idx, s := .points decPts } := by
              dsimp only [decodePbPointsVal, Except.map] at hres_rel
              simp [heven] at hres_rel; exact hres_rel
            subst hres_ok
            refine bupd_rest
              (PointSliceOwn D.A.Block (spFrame + 0x1e0#64) .full decPts ∗
                StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
                ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
                ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x360#64) 64 ∗
                SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
                (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗ pbRest) ∗
                D.A.Heap remP' remS')
              (by
                dsimp only [ZeroHdr24SliceOwn, decPts]
                sep_rw [Entails.trans hfold_acc' (bupd_intro _), hreclaim_hdr]; sep_frame) ?_
            sym_steps to 0x64c
            have hreloc16 := flatVecSliceOwn_reloc (block := D.A.Block) (elemSize := 2) (elemAlign := 2)
              (decPts.map fun p => gf16ListLeBytes p.value) (spFrame + 0x1e0#64)
              (by rw [List.length_map, hdec16]; exact hsp1e0_bnd)
            rw [pointSliceOwn_eq_flatVecSliceOwn]
            have hfront64c : ∀ (P R : SepProp) (rb64c : MachineRegs),
                Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x64c)
                  (P ∗ (ctx ∗ regsOwn rb64c ∗ R)) postGoal →
                Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x64c)
                  (ctx ∗ regsOwn rb64c ∗ (P ∗ R)) postGoal :=
              fun _ _ _ h => Reaches.mono_pre (by sep_perm) h
            refine mono_rest ?_ (sepConj_mono_left _ hreloc16)
            apply hfront64c; clear hfront64c
            rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdr384 => ?_
            rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H384 => ?_
            rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun ⟨hhdr384_len, hrec384⟩ => ?_
            rw [List.length_map, hdec16] at hhdr384_len
            have _hv65c := hpl.ven_enc_from_pb 0x65c (by decide)
            have _hmc_sn : 16 ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
              Nat.le_trans (by omega : 16 ≤ 32 + D.A.freeStackNeed) hdrop16_le
            sym_steps
            have _hmc_len : hdr384.length = (384#64 : BitVec 64).toNat := hhdr384_len
            have _hmc_dst : (spFrame + 0x48#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
              add_ofNat_bound (n1 := 0x48) (n2 := 384) (by omega)
            have _hmc_src : (spFrame + 0x1e0#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 := hsp1e0_bnd
            sym_call (D.memcpy_ok .full hdr384)
            have hcs_mc := ‹CalleeSavedPreserved _ _›
            have hsimd_mc := simdCalleeSaved_trans
              (simdCalleeSaved_of_cs (simdCalleeSaved_trans hasimd simdCalleeSaved_eq) hcs_mc)
              simdCalleeSaved_eq
            clear hcs_mc
            rw [← sepConj_assoc (StackBelow _ _), ← sepConj_assoc (StackBelow _ _ ∗ _)]
            refine reaches_pull_pure_4 fun _ => ?_
            rw [sepConj_assoc (StackBelow _ _ ∗ _), sepConj_assoc (StackBelow _ _)]
            sym_steps to 0x600
            refine mono_rest (enc_finish_ok_600 D rb _ spFrame outPtr pbPtr 0#64 pb
              { idx := pb.idx, s := .points decPts } hdr384 H384
              (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗ pbRest)
              physAvail slotsAvail remP' remS'
              hpl hcode hcode_drop_pb hsp_align hsp_need hspFrame_eq hsp_fr_al hsp_fr_bnd
              hout_bnd hhdr384_len
              (by refine Entails.trans (by sep_perm) hrepack_pb)
              (fun pad1 hpad1 => by
                dsimp only [PolyEncoderResTag64Own]
                refine Entails.trans ?_ (sepExists_intro _ pad1)
                refine pure_sepConj_intro_left ⟨hout_bnd, hpad1⟩ ?_
                have hslice : (ptsTo (outPtr + 8#64) .full hdr384 ∗ H384) ⊢
                    PointSliceOwn D.A.Block (outPtr + 8#64) .full decPts := by
                  rw [pointSliceOwn_eq_flatVecSliceOwn]
                  exact hrec384 (outPtr + 8#64)
                    (by rw [List.length_map, hdec16]; exact add_ofNat_bound (n1 := 8) (n2 := 384) (by omega))
                refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (outPtr + 8#64) .full hdr384 ∗ H384) ∗
                  (ptsTo outPtr .full (leBytes64 0#64) ∗
                    ptsTo (outPtr + 0x188#64) .full (leBytes32 pb.idx) ∗
                    ptsTo (outPtr + 0x18c#64) .full pad1)) ?_
                refine Entails.trans (sepConj_mono_left _ hslice) ?_
                unfold ptsToU64 ptsToU32
                refine Entails.trans (by sep_perm : _ ⊢
                  ptsTo (outPtr + 0x188#64) .full (leBytes32 pb.idx) ∗
                  ptsTo (outPtr + 0x18c#64) .full pad1 ∗
                  (ptsTo outPtr .full (leBytes64 0#64) ∗
                    PointSliceOwn D.A.Block (outPtr + 8#64) .full decPts)) ?_
                exact sepConj_mono_right _ (sepConj_mono_right _
                  (pure_sepConj_intro_left hdec16 (by sep_cancel))))
              (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hp_a)
              (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hs_a)
              rfl rfl rfl (simdCalleeSaved_trans hsimd_mc simdCalleeSaved_eq)) ?_
            sep_perm

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbOuter
