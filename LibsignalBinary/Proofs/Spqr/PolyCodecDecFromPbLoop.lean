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
public import LibsignalBinary.Proofs.Spqr.PolySortedSet -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` Binary-Search & 4-Byte Chunk Loops (`PolyCodecDecFromPbLoop`)

Proves the inlined midpoint binary search (`0x1c8..0x1ec`), `SortedSet<Pt>::replace` insertion/shift
path (`0x1b0..0x244 -> 0x128`), and 4-byte point-deserialization inner loop (`0x130..0x2a0`) for
`PolyDecoder::from_pb` (`polyDecoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt SortedSetPt u16FromBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (
  ptListLeBytes ptListLeBytes_length reaches_perm_from_2nd reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderFromPbAtom SortedSetPtWf SortedSetPtWf.push
  hwBisectLoop hwBinarySearch_eq_spec ptListLeBytes_cons ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (cap_ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (
  SortedSetPtWf.length_le_65536 ptListLeBytes_snoc ptListLeBytes_getElem ptListLeBytes_set
  ptListLeBytes_insert writeSlice_memmove_shift
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps pushChunksExact4Val mono_rest add_ofNat_bound bv_add_ofNat_add
  reaches_materialize_2nd write_pt_bytes chunk4_split rev16_lo16_quad rev16_hi16_quad
  sortedSetPt_push_len_le SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
)

/-! ## 1. Inlined Midpoint Binary Search (`0x1c8..0x1ec`) -/

@[expose] def DecBufState (hdrPtr bufPtr : BitVec 64) (cap : Nat) (s : SortedSetPt) : SepProp :=
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
  ptsTo bufPtr .full (ptListLeBytes s.vec) ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 (s.vec.length * 4)) ((cap - s.vec.length) * 4)

private theorem lsl2_eq_mul4 {k : Nat} (hk : k * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 k) <<< 2 = BitVec.ofNat 64 (k * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.shiftLeft_eq,
    show k * 2 ^ 2 = k * 4 by omega, Nat.mod_eq_of_lt hk]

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

private theorem split_bs4_2_2 (p : BitVec 64) (bs4 : List (BitVec 8)) (h : bs4.length = 4) :
    ptsTo p .full bs4 = (ptsTo p .full (bs4.take 2) ∗ ptsTo (p + 2#64) .full (bs4.drop 2)) := by
  conv_lhs => rw [← List.take_append_drop 2 bs4]
  rw [ptsTo_append (by rw [← List.take_append_drop 2 bs4, List.length_append] at h; omega),
    List.length_take_of_le (by omega)]

private theorem dec_bisect_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (vec : List Pt) (targetW : BitVec 64)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hvec65536 : vec.length ≤ 65536) (hbuf_bnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ∀ (size base : Nat) (rb_cur : MachineRegs),
      1 < size → base + size ≤ vec.length →
      rb_cur.x22 = bufPtr → rb_cur.x8 = BitVec.ofNat 64 base →
      rb_cur.x9 = BitVec.ofNat 64 size → rb_cur.x27 = targetW →
      (∀ rb_done : MachineRegs, CalleeSavedPreserved rb_cur rb_done →
        rb_done.x8 = BitVec.ofNat 64 (hwBisectLoop vec (targetW.truncate 16) base size) →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x1ec)
          (ctx ∗ regsOwn rb_done ∗ ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x1c8)
        (ctx ∗ regsOwn rb_cur ∗ ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) postGoal := by
  intro size; induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base rb_cur h1 hbnd hx22 hx8 hx9 hx27 hdone
    set half := size / 2; set mid := base + half; set size' := size - half; set targetX := targetW.truncate 16
    have hmid_lt : mid < vec.length := by omega
    have hsplit_pts := focus_pt_at bufPtr vec mid hmid_lt hbuf_bnd
    have hlsr : (BitVec.ofNat 64 size) >>> 1 = BitVec.ofNat 64 half := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : size < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    have hadd_mid : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by
      rw [← BitVec.ofNat_add, show half + base = mid by omega]
    have hsub_sz : BitVec.ofNat 64 size - BitVec.ofNat 64 half = BitVec.ofNat 64 size' := by
      rw [show size = size' + half by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hmid4_lt : mid * 4 < 2 ^ 64 := by dsimp only [mid, half]; omega
    rw [hsplit_pts]
    have hrb_norm : rb_cur = { rb_cur with
        x22 := bufPtr, x8 := BitVec.ofNat 64 base, x9 := BitVec.ofNat 64 size, x27 := targetW } := by
      cases rb_cur; simp at hx22 hx8 hx9 hx27; subst hx22 hx8 hx9 hx27; rfl
    rw [hrb_norm]; sym_steps
    simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl,
      decide_true, Bool.true_and, ↓reduceIte, hlsr, hadd_mid, hsub_sz, lsl2_eq_mul4 hmid4_lt]
    sym_steps
    have hbisect_step : hwBisectLoop vec targetX base size = hwBisectLoop vec targetX
        (if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid) size' := by
      conv_lhs => unfold hwBisectLoop
      have hg : vec.getD (base + size / 2) default = vec[mid]'hmid_lt := by
        change vec.getD mid default = _; simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      simp only [h1, ↓reduceDIte]; rw [hg]
    set base' := if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid
    have hx8_eq : (if decide (targetX.zeroExtend 32 < (vec[mid]'hmid_lt).x.value.zeroExtend 32) = true
        then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 base' := by
      dsimp only [base']; generalize targetX = tx
      have hlt_iff : (tx.zeroExtend 32 < (vec[mid]'hmid_lt).x.value.zeroExtend 32) ↔
          tx.toNat < (vec[mid]'hmid_lt).x.value.toNat := by
        have := (vec[mid]'hmid_lt).x.value.isLt; have := tx.isLt
        rw [BitVec.lt_def, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hgt : tx.toNat < (vec[mid]'hmid_lt).x.value.toNat <;> simp [hgt, hlt_iff]
    sym_branch hbr_hi
    · refine reaches_perm_from_2nd (Q_rest := ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR)
        ?_ (by rw [hsplit_pts]; sep_perm)
      have hsz'_gt1 : 1 < size' := by
        have hlt_bv : 1#64 < BitVec.ofNat 64 size' := by simpa using hbr_hi
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt_bv; omega
      refine ih size' (by omega) base' _ hsz'_gt1 (by dsimp only [base']; split <;> omega) rfl hx8_eq rfl rfl ?_
      intro rb_done hcs_done hx8_done; rw [← hbisect_step] at hx8_done; clear hrb_norm
      rcases hcs_done with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp_e,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      exact hdone rb_done ⟨h19, h20, h21, h22.trans hx22.symm, h23, h24, h25, h26,
        h27.trans hx27.symm, h28, h29, hsp_e, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ hx8_done
    · refine reaches_perm_from_2nd (Q_rest := ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR)
        ?_ (by rw [hsplit_pts]; sep_perm)
      have hsz'_eq1 : size' = 1 := by
        have hnlt : ¬ (1#64 < BitVec.ofNat 64 size') := by simpa using hbr_hi
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnlt; omega
      clear hrb_norm
      refine hdone _ ⟨rfl, rfl, rfl, hx22.symm, rfl, rfl, rfl, rfl, hx27.symm, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
      rw [hbisect_step, hsz'_eq1]; unfold hwBisectLoop; simpa using hx8_eq

/-! ## 2. `SortedSet<Pt>::replace` Insertion Path (`0x1b0..0x244 -> 0x128`) -/

set_option maxHeartbeats 380000 in
private theorem dec_insert_lt_1b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (spFrame hdrPtr bufPtr : BitVec 64) (curSet : SortedSetPt) (pt : Pt)
    (cap stackMax : Nat) (frameR : SepProp)
    (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hwf_cur : SortedSetPtWf curSet) (hlen_pos : 1 ≤ curSet.vec.length) (hcap_gt : curSet.vec.length < cap)
    (hc63 : cap < 2 ^ 63) (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64)
    (hlt_last : pt.x.value.toNat < (curSet.vec[curSet.vec.length - 1]'(by omega)).x.value.toNat)
    (hx19 : rb_cur.x19 = 1#64) (hx20 : rb_cur.x20.truncate 16 = pt.y.value) (hx22 : rb_cur.x22 = bufPtr)
    (hx26 : rb_cur.x26 = BitVec.ofNat 64 curSet.vec.length) (hx27 : rb_cur.x27.truncate 16 = pt.x.value)
    (hx29 : rb_cur.x29 = hdrPtr + 0x20#64) (hsp_c : rb_cur.sp = spFrame)
    (hsp_al : spFrame.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ rb_done : MachineRegs, rb_done.x19 = 1#64 → rb_done.x21 = rb_cur.x21 → rb_done.x22 = bufPtr →
      rb_done.x24 = rb_cur.x24 → rb_done.x25 = rb_cur.x25 →
      rb_done.x26 = BitVec.ofNat 64 (curSet.replace pt).1.vec.length →
      rb_done.x28 = rb_cur.x28 → rb_done.x29 = hdrPtr + 0x20#64 → rb_done.sp = spFrame →
      SimdCalleeSaved rb rb_done →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x128)
        (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackMax ∗
          DecBufState hdrPtr bufPtr cap (curSet.replace pt).1 ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x1b0)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗
        DecBufState hdrPtr bufPtr cap curSet ∗ frameR) postGoal := by
  unfold DecBufState at hk ⊢
  have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
  obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_cur hlen_pos pt
  generalize hb_eq : hwBisectLoop curSet.vec pt.x.value 0 curSet.vec.length = b at hb_lt hbs_eq
  suffices hat_1ec : ∀ rb_m : MachineRegs, CalleeSavedPreserved rb_cur rb_m → rb_m.x8 = BitVec.ofNat 64 b →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x1ec)
        (ctx ∗ regsOwn rb_m ∗ StackBelow spFrame stackMax ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
          ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
          frameR) postGoal by
    have hrb_norm : rb_cur = { rb_cur with
        x22 := bufPtr, x26 := BitVec.ofNat 64 curSet.vec.length, sp := spFrame } := by
      cases rb_cur; simp at hx22 hx26 hsp_c; subst hx22 hx26 hsp_c; rfl
    rw [hrb_norm]; sym_steps; sym_branch hbr_ne1
    · clear hrb_norm
      have hgt1 : 1 < curSet.vec.length := by
        by_contra hle; have heq1 : curSet.vec.length = 1 := by omega
        rw [heq1] at hbr_ne1; simp at hbr_ne1
      sym_steps to 0x1c8
      refine mono_rest ?_ (by sep_perm : _ ⊢ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
        (StackBelow spFrame stackMax ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗ frameR))
      refine dec_bisect_loop bufPtr curSet.vec rb_cur.x27 _ postGoal hcode hlen65536 (by omega)
        curSet.vec.length 0 _ hgt1 (by omega) rfl rfl rfl rfl fun rb_b hcs_b hb8 => ?_
      rw [hx27, hb_eq] at hb8
      rcases hcs_b with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp_e,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      exact mono_rest (hat_1ec rb_b ⟨h19, h20, h21, h22.trans hx22.symm, h23, h24, h25,
        h26.trans hx26.symm, h27, h28, h29, hsp_e.trans hsp_c.symm, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ hb8)
        (by sep_perm)
    · clear hrb_norm
      have heq1 : curSet.vec.length = 1 := by
        rw [bne_eq_false_iff_eq] at hbr_ne1; have ht := congrArg BitVec.toNat hbr_ne1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hb0 : b = 0 := by rw [← hb_eq, heq1]; unfold hwBisectLoop; rfl
      sym_steps to 0x1ec
      exact hat_1ec _ ⟨rfl, rfl, rfl, hx22.symm, rfl, rfl, rfl, hx26.symm, rfl, rfl, rfl, hsp_c.symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [hb0])
  intro rb_m hcs_m hm8
  have hm19 : rb_m.x19 = 1#64 := hcs_m.x19_eq.trans hx19
  have hm22 : rb_m.x22 = bufPtr := hcs_m.x22_eq.trans hx22
  have hm26 : rb_m.x26 = BitVec.ofNat 64 curSet.vec.length := hcs_m.x26_eq.trans hx26
  have hm29 : rb_m.x29 = hdrPtr + 0x20#64 := hcs_m.x29_eq.trans hx29
  have hm20 : rb_m.x20.truncate 16 = pt.y.value := by rw [hcs_m.x20_eq]; exact hx20
  have hm27 : rb_m.x27.truncate 16 = pt.x.value := by rw [hcs_m.x27_eq]; exact hx27
  have hmsimd := simdCalleeSaved_of_cs hsimd hcs_m
  have hfocus_b := focus_pt_at bufPtr curSet.vec b hb_lt (by omega)
  have hlsl_b := lsl2_eq_mul4 (k := b) (by omega)
  have hpre_b : (ptListLeBytes (curSet.vec.take b)).length = b * 4 := by
    rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hb_lt)]
  have hsuf_b1 : (ptListLeBytes (curSet.vec.drop (b + 1))).length = (curSet.vec.length - (b + 1)) * 4 := by
    simp [ptListLeBytes_length]
  rw [hfocus_b]
  set w27m := rb_m.x27; set w20m := rb_m.x20
  have hm_sp : rb_m.sp = spFrame := hcs_m.sp_eq.trans hsp_c
  have hm_norm : rb_m = { rb_m with
      x8 := BitVec.ofNat 64 b, x19 := 1#64, x20 := w20m, x22 := bufPtr,
      x26 := BitVec.ofNat 64 curSet.vec.length, x27 := w27m, x29 := hdrPtr + 0x20#64, sp := spFrame } := by
    cases rb_m; simp at hm8 hm19 hm22 hm26 hm29 hm_sp; subst hm8 hm19 hm22 hm26 hm29 hm_sp; rfl
  rw [hm_norm, ← hlsl_b]; sym_steps
  sym_branch hbr_ne
  · clear hm_norm
    have hne_bx : (curSet.vec[b]'hb_lt).x.value ≠ pt.x.value := fun he => by
      rw [he, hm27] at hbr_ne; simp at hbr_ne
    set ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
    have hrep_eq : (curSet.replace pt).1 = { vec := curSet.vec.take ins ++ (pt :: curSet.vec.drop ins) } := by
      unfold SortedSetPt.replace; rw [hbs_eq]
      by_cases hlt_b : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat <;> simp [hne_bx, hlt_b, ins]
    have hins_lt : ins < curSet.vec.length := by
      dsimp only [ins]; split
      · rename_i hlt_b; by_contra hge
        have hbeq : b = curSet.vec.length - 1 := by omega
        have hsame : curSet.vec[b]'hb_lt = curSet.vec[curSet.vec.length - 1]'(by omega) := by congr 1
        rw [hsame] at hlt_b; omega
      · exact hb_lt
    rw [hlsl_b]
    refine mono_rest ?_ (by rw [hfocus_b]; sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
      ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗ frameR)
    sym_steps
    have hcinc_le : (if decide ((w27m.truncate 16).zeroExtend 32 ≤ (curSet.vec[b]'hb_lt).x.value.zeroExtend 32) = true
        then BitVec.ofNat 64 b else BitVec.ofNat 64 b + 1#64) = BitVec.ofNat 64 ins := by
      rw [hm27]; dsimp only [ins]; generalize pt.x.value = px
      have := (curSet.vec[b]'hb_lt).x.value.isLt; have := px.isLt
      have hle_iff : (px.zeroExtend 32 ≤ (curSet.vec[b]'hb_lt).x.value.zeroExtend 32) ↔
          ¬ ((curSet.vec[b]'hb_lt).x.value.toNat < px.toNat) := by
        rw [BitVec.le_def, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases hlt_b : (curSet.vec[b]'hb_lt).x.value.toNat < px.toNat <;>
        simp [hlt_b, hle_iff, ← @BitVec.ofNat_add 64 b 1]
    simp only [hcinc_le]; sym_branch hbr_full
    · exfalso; rw [beq_iff_eq] at hbr_full; have ht := congrArg BitVec.toNat hbr_full
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    · have hlsl_ins := lsl2_eq_mul4 (k := ins) (by omega)
      have hsub_ins : BitVec.ofNat 64 curSet.vec.length - BitVec.ofNat 64 ins =
          BitVec.ofNat 64 (curSet.vec.length - ins) := by
        conv_lhs => rw [show curSet.vec.length = (curSet.vec.length - ins) + ins by omega]
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      sym_steps; simp only [hlsl_ins, hsub_ins]; sym_branch hbr_ls
      · exfalso
        have hle_bv : BitVec.ofNat 64 curSet.vec.length ≤ BitVec.ofNat 64 ins := by simpa using hbr_ls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle_bv; omega
      · rw [show (cap - curSet.vec.length) * 4 = 4 + (cap - (curSet.vec.length + 1)) * 4 by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add,
          show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
        refine mono_rest ?_ (by sep_perm : _ ⊢ ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 ∗
          (StackBelow spFrame stackMax ∗ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
            ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
            ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4)) ((cap - (curSet.vec.length + 1)) * 4) ∗
            frameR))
        rw [← sepConj_assoc ctx]
        refine reaches_materialize_2nd (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) 4 fun extra4 hex4 => ?_
        rw [sepConj_assoc ctx]
        have hjoin_ex : (ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) .full extra4) =
            ptsTo bufPtr .full (ptListLeBytes curSet.vec ++ extra4) := by
          rw [ptsTo_append (by rw [ptListLeBytes_length, hex4]; omega), ptListLeBytes_length]
        refine mono_rest ?_ (by rw [← hjoin_ex]; sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
          ptsTo bufPtr .full (ptListLeBytes curSet.vec ++ extra4) ∗
          (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
            ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4)) ((cap - (curSet.vec.length + 1)) * 4) ∗
            frameR))
        have _hv22c := hpl.ven_dec_from_pb 0x22c (by decide); sym_steps
        have hlsl_rem := lsl2_eq_mul4 (k := curSet.vec.length - ins) (by omega)
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl,
          decide_true, Bool.true_and, ↓reduceIte, hlsl_rem]
        have hrem_tn : (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat = (curSet.vec.length - ins) * 4 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcur_len : (ptListLeBytes curSet.vec).length = curSet.vec.length * 4 := ptListLeBytes_length curSet.vec
        have _hx0 : bufPtr + BitVec.ofNat 64 (ins * 4 + 4) = bufPtr + BitVec.ofNat 64 ((ins + 1) * 4) := by
          rw [show ins * 4 + 4 = (ins + 1) * 4 by omega]
        have _h1a : (ins + 1) * 4 + (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat ≤
            (ptListLeBytes curSet.vec).length + extra4.length := by rw [hrem_tn, hcur_len, hex4]; omega
        have _h1b : (ins + 1) * 4 + (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat ≤
            (ptListLeBytes curSet.vec ++ extra4).length := by rw [List.length_append]; exact _h1a
        have _h2a : ins * 4 + (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat ≤
            (ptListLeBytes curSet.vec).length + extra4.length := by omega
        have _h2b : ins * 4 + (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat ≤
            (ptListLeBytes curSet.vec ++ extra4).length := by rw [List.length_append]; exact _h2a
        have _h3 : (BitVec.ofNat 64 ((curSet.vec.length - ins) * 4)).toNat < 2 ^ 63 := by rw [hrem_tn]; omega
        have _h4a : bufPtr.toNat + ((ptListLeBytes curSet.vec).length + extra4.length) ≤ 2 ^ 64 := by
          rw [hcur_len, hex4]; omega
        have _h4b : bufPtr.toNat + (ptListLeBytes curSet.vec ++ extra4).length ≤ 2 ^ 64 := by
          rw [List.length_append]; exact _h4a
        sym_call (D.memmove_ok bufPtr (ptListLeBytes curSet.vec ++ extra4) ((ins + 1) * 4) (ins * 4))
        have hcs_mm := ‹CalleeSavedPreserved _ _›; have hsimd_mm := simdCalleeSaved_of_cs hmsimd hcs_mm
        rw [← sepConj_assoc (StackBelow spFrame stackMax)]; refine reaches_pull_pure_4 fun _ => ?_
        rw [sepConj_assoc (StackBelow spFrame stackMax)]
        obtain ⟨mid4, hmid4_len, hshift⟩ := writeSlice_memmove_shift curSet.vec ins hins_lt extra4 hex4
        rw [hrem_tn, hshift]
        have hpre_ins : (ptListLeBytes (curSet.vec.take ins)).length = ins * 4 := by
          rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
        have hsuf_ins : (ptListLeBytes (curSet.vec.drop ins)).length = (curSet.vec.length - ins) * 4 := by
          simp [ptListLeBytes_length]
        have hsplit3 : ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins) ++ mid4 ++ ptListLeBytes (curSet.vec.drop ins)) =
            (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
              (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (mid4.take 2) ∗
                ptsTo ((bufPtr + BitVec.ofNat 64 (ins * 4)) + 2#64) .full (mid4.drop 2)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) := by
          rw [List.append_assoc, ptsTo_append (by simp [hpre_ins, hmid4_len, hsuf_ins]; omega), hpre_ins,
            ptsTo_append (by simp [hmid4_len, hsuf_ins]; omega), hmid4_len,
            bv_add_ofNat_add, show ins * 4 + 4 = (ins + 1) * 4 by omega,
            split_bs4_2_2 _ mid4 hmid4_len, sepConj_assoc]
        rw [hsplit3]
        have hm1 : (mid4.take 2).length = 2 := List.length_take_of_le (by omega)
        have hm2 : (mid4.drop 2).length = 2 := by simp [hmid4_len]
        have hcs23 := hcs_mm.x23_eq; have hcs26 := hcs_mm.x26_eq; have hcs29 := hcs_mm.x29_eq; have hcs_sp := hcs_mm.sp_eq
        generalize hinsP : bufPtr + BitVec.ofNat 64 (ins * 4) = insPtr at hcs23 ⊢
        sym_steps to 0x128
        simp only [hm20, hm27, ← @BitVec.ofNat_add 64 curSet.vec.length 1]
        have hvec'_len : (curSet.vec.take ins ++ (pt :: curSet.vec.drop ins)).length = curSet.vec.length + 1 := by
          rw [List.length_append, List.length_cons, List.length_take_of_le (Nat.le_of_lt hins_lt), List.length_drop]; omega
        have hjoin3 : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins)) ∗
            (ptsTo insPtr .full (leBytes16 pt.x.value) ∗
              ptsTo (insPtr + 2#64) .full (leBytes16 pt.y.value)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop ins))) =
            ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take ins ++ (pt :: curSet.vec.drop ins))) := by
          subst hinsP; rw [write_pt_bytes]
          conv_rhs => rw [ptListLeBytes_insert, List.append_assoc,
            ptsTo_append (by simp [leBytes16, hpre_ins, hsuf_ins]; omega), hpre_ins,
            ptsTo_append (by simp [leBytes16, hsuf_ins]; omega)]
          simp only [leBytes16, List.length_cons, List.length_nil, List.length_append,
            bv_add_ofNat_add, show ins * 4 + 4 = (ins + 1) * 4 by omega]
        refine mono_rest (hk _ rfl hcs_m.x21_eq rfl hcs_m.x24_eq hcs_m.x25_eq
          (by rw [hrep_eq]; dsimp only; rw [hvec'_len]) hcs_m.x28_eq rfl rfl
          (simdCalleeSaved_trans hsimd_mm simdCalleeSaved_eq)) ?_
        rw [hrep_eq]; dsimp only; rw [hvec'_len, ← hjoin3]; sep_perm
  · clear hm_norm
    have heq_bx : (curSet.vec[b]'hb_lt).x.value = pt.x.value := by
      rw [bne_eq_false_iff_eq, hm27] at hbr_ne
      apply BitVec.eq_of_toNat_eq; have ht := congrArg BitVec.toNat hbr_ne
      have := (curSet.vec[b]'hb_lt).x.value.isLt; have := pt.x.value.isLt
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at ht; omega
    have hrep_eq : (curSet.replace pt).1 = { vec := curSet.vec.set b pt } := by
      unfold SortedSetPt.replace; rw [hbs_eq]; simp [heq_bx]
    sym_steps to 0x128
    have hjoin_set : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
        (ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full pt.x.value ∗
          ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4) + 2#64) .full pt.y.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1)))) =
        ptsTo bufPtr .full (ptListLeBytes (curSet.vec.set b pt)) := by
      unfold ptsToU16; rw [write_pt_bytes]
      conv_rhs => rw [ptListLeBytes_set curSet.vec b hb_lt pt, List.append_assoc,
        ptsTo_append (by simp [leBytes16, hpre_b, hsuf_b1]; omega), hpre_b,
        ptsTo_append (by simp [leBytes16, hsuf_b1]; omega)]
      simp only [leBytes16, List.length_cons, List.length_nil, List.length_append,
        bv_add_ofNat_add, show b * 4 + 4 = (b + 1) * 4 by omega]
    refine mono_rest (hk _ rfl hcs_m.x21_eq rfl hcs_m.x24_eq hcs_m.x25_eq
      (by rw [hrep_eq]; dsimp only; rw [List.length_set])
      hcs_m.x28_eq rfl rfl (simdCalleeSaved_trans hmsimd simdCalleeSaved_eq)) ?_
    rw [hrep_eq]; dsimp only; rw [List.length_set]
    simp only [hlsl_b, hm20, heq_bx, ← hjoin_set]; sep_perm

/-! ## 3. 4-Byte Point-Chunk Loop (`0x130..0x2a0`) -/

private theorem hw_ord_cmp_w9 (w27 : BitVec 64) (b : BitVec 16) :
    let w10 := BitVec.truncate 32 (w27 &&& 281470681808895#64)
    let z64 := BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
    let cset := if decide (w10 ≤ b.zeroExtend 32) = true then z64 else z64 + 1#64
    let csinv := if decide (b.zeroExtend 32 ≤ w10) = true
      then BitVec.zeroExtend 64 (BitVec.truncate 32 cset) else 18446744073709551615#64
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 csinv) &&& 1095216660735#64) =
      (if (w27.truncate 16).toNat = b.toNat then 0#32
       else if b.toNat < (w27.truncate 16).toNat then 1#32 else 0xff#32) := by
  dsimp only
  have hmask : BitVec.truncate 32 (w27 &&& 281470681808895#64) = (w27.truncate 32) &&& 0xffff#32 := by
    change BitVec.setWidth 32 (w27 &&& 281470681808895#64) = _
    rw [BitVec.setWidth_and]; rfl
  have hw10 : (BitVec.truncate 32 (w27 &&& 281470681808895#64)).toNat = (w27.truncate 16).toNat := by
    rw [hmask, BitVec.toNat_and, show (0xffff#32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (by decide)]
  have hle_ba : (b.zeroExtend 32 ≤ BitVec.truncate 32 (w27 &&& 281470681808895#64)) ↔
      b.toNat ≤ (w27.truncate 16).toNat := by
    rw [BitVec.le_def, hw10, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
  have hle_ab : (BitVec.truncate 32 (w27 &&& 281470681808895#64) ≤ b.zeroExtend 32) ↔
      (w27.truncate 16).toNat ≤ b.toNat := by
    rw [BitVec.le_def, hw10, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
  by_cases h1 : b.toNat ≤ (w27.truncate 16).toNat
  · have hd1 : decide (b.zeroExtend 32 ≤ BitVec.truncate 32 (w27 &&& 281470681808895#64)) = true :=
      decide_eq_true (hle_ba.mpr h1)
    by_cases h2 : (w27.truncate 16).toNat ≤ b.toNat
    · have hd2 : decide (BitVec.truncate 32 (w27 &&& 281470681808895#64) ≤ b.zeroExtend 32) = true :=
        decide_eq_true (hle_ab.mpr h2)
      have heq : (w27.truncate 16).toNat = b.toNat := by omega
      simp only [hd1, hd2, heq, ↓reduceIte]; decide
    · have hd2 : decide (BitVec.truncate 32 (w27 &&& 281470681808895#64) ≤ b.zeroExtend 32) = false :=
        decide_eq_false (mt hle_ab.mp h2)
      have hne : (w27.truncate 16).toNat ≠ b.toNat := by omega
      have hlt : b.toNat < (w27.truncate 16).toNat := by omega
      simp only [hd1, hd2, hne, hlt, ↓reduceIte, Bool.false_eq_true]; decide
  · have hd1 : decide (b.zeroExtend 32 ≤ BitVec.truncate 32 (w27 &&& 281470681808895#64)) = false :=
      decide_eq_false (mt hle_ba.mp h1)
    have hne : (w27.truncate 16).toNat ≠ b.toNat := by omega
    have hnl : ¬ b.toNat < (w27.truncate 16).toNat := by omega
    simp only [hd1, hne, hnl, ↓reduceIte, Bool.false_eq_true]; decide

set_option maxHeartbeats 400000 in
/-- 4-byte chunk inner loop (`0x130..0x12c -> 0x2a0`) decoding `bs_rem` into `DecBufState`. -/
theorem dec_inner_chunk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs) (spFrame hdrPtr bufPtr : BitVec 64)
    (cap stackMax : Nat) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0) (hc63 : cap < 2 ^ 63) (_hc4_63 : cap * 4 < 2 ^ 63)
    (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64) :
    ∀ (k_rem : Nat) (srcPtr : BitVec 64) (bs_rem : List (BitVec 8))
      (curSet : SortedSetPt) (frameR : SepProp) (rb_cur : MachineRegs),
      bs_rem.length = (k_rem + 1) * 4 → srcPtr.toNat + bs_rem.length ≤ 2 ^ 64 →
      SortedSetPtWf curSet → curSet.vec.length + (k_rem + 1) ≤ cap →
      rb_cur.x19 = 1#64 → rb_cur.x21 = BitVec.ofNat 64 ((k_rem + 1) * 4) → rb_cur.x22 = bufPtr →
      rb_cur.x26 = BitVec.ofNat 64 curSet.vec.length → rb_cur.x28 = srcPtr →
      rb_cur.x29 = hdrPtr + 0x20#64 → rb_cur.sp = spFrame → SimdCalleeSaved rb rb_cur →
      (∀ rb_done : MachineRegs, rb_done.x24 = rb_cur.x24 → rb_done.x25 = rb_cur.x25 →
        rb_done.x29 = hdrPtr + 0x20#64 → rb_done.sp = spFrame → SimdCalleeSaved rb rb_done →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x2a0)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackMax ∗ ptsTo srcPtr .full bs_rem ∗
            DecBufState hdrPtr bufPtr cap (pushChunksExact4Val bs_rem curSet) ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x130)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗ ptsTo srcPtr .full bs_rem ∗
          DecBufState hdrPtr bufPtr cap curSet ∗ frameR) postGoal := by
  intro k_rem; induction k_rem using Nat.strongRecOn with
  | ind k_rem ih =>
    intro srcPtr bs_rem curSet frameR rb_cur hbs_len hsrc_bnd hwf hcap_le hx19 hx21 hx22 hx26 hx28 hx29 hsp_c hsimd hdone
    match bs_rem, hbs_len with
    | [], h => simp at h
    | [_], h | [_, _], h | [_, _, _], h => simp [List.length_cons] at h; omega
    | b0 :: b1 :: b2 :: b3 :: tail, hbs_len =>
      have htail_len : tail.length = k_rem * 4 := by simp [List.length_cons] at hbs_len; omega
      have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf
      set pt : Pt := { x := GF16.new (u16FromBeBytes b0 b1), y := GF16.new (u16FromBeBytes b2 b3) }
      set curSet' := (curSet.push pt).1
      have hstep_val : pushChunksExact4Val (b0 :: b1 :: b2 :: b3 :: tail) curSet =
          pushChunksExact4Val tail curSet' := rfl
      have hx_lo := rev16_lo16_quad b0 b1 b2 b3
      have hy_hi := rev16_hi16_quad b0 b1 b2 b3
      rw [chunk4_split srcPtr b0 b1 b2 b3 tail hsrc_bnd]
      have h_at_128 : ∀ rb_j : MachineRegs, rb_j.x19 = 1#64 →
          rb_j.x21 = BitVec.ofNat 64 ((k_rem + 1) * 4) → rb_j.x22 = bufPtr →
          rb_j.x24 = rb_cur.x24 → rb_j.x25 = rb_cur.x25 →
          rb_j.x26 = BitVec.ofNat 64 curSet'.vec.length →
          rb_j.x28 = srcPtr + 4#64 → rb_j.x29 = hdrPtr + 0x20#64 → rb_j.sp = spFrame →
          SimdCalleeSaved rb rb_j →
          Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x128)
            (ctx ∗ regsOwn rb_j ∗ StackBelow spFrame stackMax ∗
              ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full tail ∗
              DecBufState hdrPtr bufPtr cap curSet' ∗ frameR) postGoal := by
        intro rb_j hj19 hj21 hj22 hj24 hj25 hj26 hj28 hj29 hjsp hjsimd
        have hrb_j : rb_j = { rb_j with
            x19 := 1#64, x21 := BitVec.ofNat 64 ((k_rem + 1) * 4), x22 := bufPtr,
            x26 := BitVec.ofNat 64 curSet'.vec.length, x28 := srcPtr + 4#64,
            x29 := hdrPtr + 0x20#64, sp := spFrame } := by
          cases rb_j; simp at hj19 hj21 hj22 hj26 hj28 hj29 hjsp
          subst hj19 hj21 hj22 hj26 hj28 hj29 hjsp; rfl
        rw [hrb_j]; clear hrb_j
        have hsub4 : BitVec.ofNat 64 ((k_rem + 1) * 4) - 4#64 = BitVec.ofNat 64 (k_rem * 4) := by
          rw [show (k_rem + 1) * 4 = k_rem * 4 + 4 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
        sym_steps; simp only [hsub4]; sym_branch hcbz21
        · cases k_rem with
          | zero =>
            have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero htail_len
            subst htail_nil
            refine mono_rest (hdone _ hj24 hj25 rfl rfl (simdCalleeSaved_trans hjsimd simdCalleeSaved_eq)) ?_
            rw [hstep_val]; dsimp only [pushChunksExact4Val]
            rw [chunk4_split srcPtr b0 b1 b2 b3 [] hsrc_bnd]; sep_perm
          | succ k' =>
            exfalso
            have h0 : (k' + 1) * 4 = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz21
            omega
        · cases k_rem with
          | zero => exfalso; simp at hcbz21
          | succ k' =>
            have hlen_le := sortedSetPt_push_len_le curSet pt
            refine mono_rest ?_ (by sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
              ptsTo (srcPtr + 4#64) .full tail ∗ DecBufState hdrPtr bufPtr cap curSet' ∗
              (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ frameR))
            apply ih k' (Nat.lt_succ_self k') (srcPtr + 4#64) tail curSet'
              (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ frameR)
            · exact htail_len
            · exact add_ofNat_bound (n1 := 4) (n2 := tail.length) (by simp [List.length_cons] at hsrc_bnd; omega)
            · exact SortedSetPtWf.push hwf pt
            · dsimp only [curSet']; omega
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · exact simdCalleeSaved_trans hjsimd simdCalleeSaved_eq
            · intro rb_f hf24 hf25 hf29 hfsp hfsimd
              refine mono_rest (hdone rb_f (hf24.trans hj24) (hf25.trans hj25) hf29 hfsp hfsimd) ?_
              rw [hstep_val, chunk4_split srcPtr b0 b1 b2 b3 tail hsrc_bnd]; sep_perm
      focus
        unfold DecBufState
        have hrb_norm : rb_cur = { rb_cur with
            x19 := 1#64, x21 := BitVec.ofNat 64 ((k_rem + 1) * 4), x22 := bufPtr,
            x26 := BitVec.ofNat 64 curSet.vec.length, x28 := srcPtr,
            x29 := hdrPtr + 0x20#64, sp := spFrame } := by
          cases rb_cur; simp at hx19 hx21 hx22 hx26 hx28 hx29 hsp_c
          subst hx19 hx21 hx22 hx26 hx28 hx29 hsp_c; rfl
        rw [hrb_norm]; clear hrb_norm
        sym_steps; sym_branch hcbz26
        · have hn0 : curSet.vec.length = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz26
          have hvec_nil : curSet.vec = [] := List.eq_nil_of_length_eq_zero hn0
          have hcur_eq : curSet' = { vec := [pt] } := by
            dsimp only [curSet']; unfold SortedSetPt.push; rw [hvec_nil]; rfl
          sym_steps; sym_branch hcbz_cap
          · exact absurd ((cap_ofNat64_eq_zero_iff hc63).mp hcbz_cap) (by omega)
          · rw [hn0, hvec_nil, ptListLeBytes_nil, Carbon.ptsTo_nil,
              show BitVec.ofNat 64 (0 * 4) = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
              show cap * 4 = 4 + (cap - 1) * 4 by omega, ptsToUninit_add (by omega)]
            refine mono_rest ?_ (by sep_perm : _ ⊢ ptsToUninit bufPtr 4 ∗
              (StackBelow spFrame stackMax ∗ ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗
                ptsTo (srcPtr + 4#64) .full tail ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 4) ((cap - 1) * 4) ∗ frameR))
            rw [← sepConj_assoc ctx]; refine reaches_materialize_2nd bufPtr 4 fun bs4 hbs4 => ?_
            rw [sepConj_assoc ctx]
            have hm1 : (bs4.take 2).length = 2 := List.length_take_of_le (by omega)
            have hm2 : (bs4.drop 2).length = 2 := by simp [hbs4]
            rw [split_bs4_2_2 bufPtr bs4 hbs4]; sym_steps to 0x128
            have hpt1 : (ptsTo bufPtr .full (leBytes16 pt.x.value) ∗
                ptsTo (bufPtr + 2#64) .full (leBytes16 pt.y.value)) =
                ptsTo bufPtr .full (ptListLeBytes [pt]) := by
              rw [write_pt_bytes, ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]
            refine mono_rest (h_at_128 _ rfl rfl rfl rfl rfl (by rw [hcur_eq]; rfl) rfl rfl rfl
              (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            unfold DecBufState
            simp only [hx_lo, hy_hi, hcur_eq, List.length_cons, List.length_nil, ← hpt1]
            sep_perm
        · have hn_pos : 1 ≤ curSet.vec.length := by
            by_contra h0; have heq0 : curSet.vec.length = 0 := by omega
            rw [heq0] at hcbz26; simp at hcbz26
          set last := curSet.vec[curSet.vec.length - 1]'(by omega)
          have hgetLast : curSet.vec.getLast? = some last := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          have hfocus_last := focus_pt_at bufPtr curSet.vec (curSet.vec.length - 1) (by omega) (by omega)
          rw [show curSet.vec.length - 1 + 1 = curSet.vec.length by omega,
            List.drop_length, ptListLeBytes_nil, Carbon.ptsTo_nil] at hfocus_last
          have hlsl_n := lsl2_eq_mul4 (k := curSet.vec.length) (by omega)
          have hlast_plus4 : (bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4)) + 4#64 =
              bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4) := by
            rw [bv_add_ofNat_add, show (curSet.vec.length - 1) * 4 + 4 = curSet.vec.length * 4 by omega]
          rw [hfocus_last]
          generalize hlastP : bufPtr + BitVec.ofNat 64 ((curSet.vec.length - 1) * 4) = lastPtr at hfocus_last hlast_plus4 ⊢
          sym_steps to 0x14c
          simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
            hlsl_n, ← hlast_plus4]
          sym_steps
          simp only [hw_ord_cmp_w9, hx_lo, show u16FromBeBytes b0 b1 = pt.x.value from rfl,
            show curSet.vec[curSet.vec.length - 1]'(by omega) = last from rfl]
          sym_branch hbr_eq
          · have heq_x : pt.x.value.toNat = last.x.value.toNat := by
              by_contra hne_x
              by_cases hgt_x : last.x.value.toNat < pt.x.value.toNat <;> simp [hne_x, hgt_x] at hbr_eq
            have hcmp_eq : Pt.cmp pt last = .eq := by
              unfold Pt.cmp; simp [compare, compareOfLessAndEq, BitVec.eq_of_toNat_eq heq_x]
            have hcur_eq : curSet' = { vec := curSet.vec.dropLast ++ [pt] } := by
              dsimp only [curSet']; unfold SortedSetPt.push; rw [hgetLast]; dsimp only; rw [hcmp_eq]
            sym_steps to 0x128
            have hdl_len : (curSet.vec.dropLast ++ [pt]).length = curSet.vec.length := by
              rw [List.length_append, List.length_dropLast, List.length_singleton]; omega
            have hpre_nm1 : (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))).length =
                (curSet.vec.length - 1) * 4 := by
              rw [ptListLeBytes_length, List.length_take_of_le (by omega)]
            have hjoin_dl : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
                (ptsToU16 lastPtr .full pt.x.value ∗ ptsToU16 (lastPtr + 2#64) .full pt.y.value)) =
                ptsTo bufPtr .full (ptListLeBytes (curSet.vec.dropLast ++ [pt])) := by
              unfold ptsToU16; rw [write_pt_bytes]
              conv_rhs => rw [List.dropLast_eq_take, ptListLeBytes_snoc,
                ptsTo_append (by simp [leBytes16, hpre_nm1]; omega), hpre_nm1, hlastP]
            refine mono_rest (h_at_128 _ rfl rfl rfl rfl rfl (by rw [hcur_eq, hdl_len]) rfl rfl rfl
              (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            unfold DecBufState
            simp only [hx_lo, hy_hi, hcur_eq, hdl_len, ← hlast_plus4, ← hjoin_dl]
            sep_perm
          · have hne_x : pt.x.value.toNat ≠ last.x.value.toNat := by
              intro he; rw [he] at hbr_eq; simp at hbr_eq
            sym_steps; sym_branch hbr_lt
            · have hnlt_gt : ¬ (last.x.value.toNat < pt.x.value.toNat) := by
                intro hg; simp [hne_x, hg] at hbr_lt
              have hlt_x : pt.x.value.toNat < last.x.value.toNat := by omega
              have hcmp_lt : Pt.cmp pt last = .lt := by
                unfold Pt.cmp; simp [compare, compareOfLessAndEq, hlt_x]
              have hcur_lt : curSet' = (curSet.replace pt).1 := by
                dsimp only [curSet']; unfold SortedSetPt.push; rw [hgetLast]; dsimp only; rw [hcmp_lt]
              refine mono_rest ?_ (by
                unfold DecBufState; rw [hfocus_last, ← hlast_plus4]
                change _ ⊢ StackBelow spFrame stackMax ∗
                  (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
                    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
                    (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
                      ptsToU16 lastPtr .full last.x.value ∗ ptsToU16 (lastPtr + 2#64) .full last.y.value ∗ Carbon.emp) ∗
                    ptsToUninit (lastPtr + 4#64) ((cap - curSet.vec.length) * 4)) ∗
                  (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full tail ∗ frameR)
                sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
                  DecBufState hdrPtr bufPtr cap curSet ∗
                  (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full tail ∗ frameR))
              apply (dec_insert_lt_1b0 D spFrame hdrPtr bufPtr curSet pt cap stackMax
                (ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗ ptsTo (srcPtr + 4#64) .full tail ∗ frameR) rb
                (hlen_pos := hn_pos))
              · exact hpl
              · exact hcode
              · exact hwf
              · omega
              · exact hc63
              · exact hbnd
              · exact hlt_x
              · rfl
              · dsimp only [pt, GF16.new]; simpa [BitVec.truncate_eq_setWidth] using hy_hi
              · rfl
              · rfl
              · exact hx_lo
              · rfl
              · rfl
              · exact hsp_al
              · exact simdCalleeSaved_trans hsimd simdCalleeSaved_eq
              · intro rb_d hd19 hd21 hd22 hd24 hd25 hd26 hd28 hd29 hdsp hdsimd
                exact mono_rest (h_at_128 rb_d hd19 hd21 hd22 hd24 hd25
                  (by rw [hcur_lt]; exact hd26) hd28 hd29 hdsp hdsimd)
                  (by rw [hcur_lt]; sep_perm)
            · have hgt_x : last.x.value.toNat < pt.x.value.toNat := by
                by_contra hng; simp [hne_x, hng] at hbr_lt
              have hcmp_gt : Pt.cmp pt last = .gt := by
                unfold Pt.cmp; exact compare_gt_iff_gt.mpr hgt_x
              have hcur_gt : curSet' = { vec := curSet.vec ++ [pt] } := by
                dsimp only [curSet']; unfold SortedSetPt.push; rw [hgetLast]; dsimp only; rw [hcmp_gt]
              sym_steps; sym_branch hbr_full
              · exfalso; rw [beq_iff_eq] at hbr_full; have ht := congrArg BitVec.toNat hbr_full
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)] at ht; omega
              · generalize hendP : lastPtr + 4#64 = endPtr at hlast_plus4 ⊢
                have hend_plus4 : endPtr + 4#64 = bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4) := by
                  rw [hlast_plus4, bv_add_ofNat_add,
                    show curSet.vec.length * 4 + 4 = (curSet.vec.length + 1) * 4 by omega]
                rw [show (cap - curSet.vec.length) * 4 = 4 + (cap - (curSet.vec.length + 1)) * 4 by omega,
                  ptsToUninit_add (by omega), show BitVec.ofNat 64 4 = 4#64 from rfl, hend_plus4]
                refine mono_rest ?_ (by sep_perm : _ ⊢ ptsToUninit endPtr 4 ∗
                  (StackBelow spFrame stackMax ∗ ptsToU32 srcPtr .full (b3 ++ b2 ++ b1 ++ b0) ∗
                    ptsTo (srcPtr + 4#64) .full tail ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
                    ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
                    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
                    ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
                    ptsToU16 lastPtr .full last.x.value ∗ ptsToU16 (lastPtr + 2#64) .full last.y.value ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 ((curSet.vec.length + 1) * 4))
                      ((cap - (curSet.vec.length + 1)) * 4) ∗ frameR))
                rw [← sepConj_assoc ctx]; refine reaches_materialize_2nd endPtr 4 fun ex4 hex4 => ?_
                rw [sepConj_assoc ctx]
                have hm1 : (ex4.take 2).length = 2 := List.length_take_of_le (by omega)
                have hm2 : (ex4.drop 2).length = 2 := by simp [hex4]
                rw [split_bs4_2_2 endPtr ex4 hex4]; sym_steps; sym_branch hbr_lo
                · have hsnoc_len : (curSet.vec ++ [pt]).length = curSet.vec.length + 1 := by simp
                  have hjoin_gt : (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
                      ptsToU16 lastPtr .full last.x.value ∗ ptsToU16 (lastPtr + 2#64) .full last.y.value ∗
                      (ptsTo endPtr .full (leBytes16 pt.x.value) ∗
                        ptsTo (endPtr + 2#64) .full (leBytes16 pt.y.value))) =
                      ptsTo bufPtr .full (ptListLeBytes (curSet.vec ++ [pt])) := by
                    have hf0 : ptsTo bufPtr .full (ptListLeBytes curSet.vec) =
                        (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (curSet.vec.length - 1))) ∗
                          ptsToU16 lastPtr .full last.x.value ∗ ptsToU16 (lastPtr + 2#64) .full last.y.value) := by
                      simpa [emp_sepConj] using hfocus_last
                    rw [write_pt_bytes, hlast_plus4]
                    conv_rhs => rw [ptListLeBytes_snoc,
                      ptsTo_append (by rw [ptListLeBytes_length]; simp [leBytes16]; omega),
                      ptListLeBytes_length, hf0]
                    simp only [sepConj_assoc]
                  refine mono_rest (h_at_128 _ rfl rfl rfl rfl rfl
                    (by rw [hcur_gt, hsnoc_len, ← @BitVec.ofNat_add 64 curSet.vec.length 1]) rfl rfl rfl
                    (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
                  unfold DecBufState; unfold ptsToU16 at hjoin_gt ⊢
                  simp only [hx_lo, hy_hi, ← @BitVec.ofNat_add 64 curSet.vec.length 1,
                    hcur_gt, hsnoc_len, ← hjoin_gt]
                  sep_perm
                · exfalso
                  simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr_lo; omega

end LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbLoop
