/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` `.polys` Outer Loop (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPolys`)

Proves the 16-slot `.polys` outer serialization loop (`0xc4 .. 0xc0 -> 0x270`) of
`spqr::encoding::polynomial::PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPolys

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (GF16)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes gf16ListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderIntoPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  bupd_rest cap_ofNat64_eq_zero_iff callee_saved_regs_eq
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  mono_rest reaches_contradict_false leBytes128_pair64
  bv_mul24_eq bv_lsl1_eq bv_lsl1_toNat slot_off24_next outer_split24 outer_slot_bnd24
  k_ne_16_of_lt k_succ_eq reclaim_hdr24_at
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop (
  out_q0_split spqrByteVecSliceOwn_cons ubfm_ite_true ptrOfNeZero
  d8To15_of_cs cs_of_d8To15
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  Gf16VecSliceOwn gf16SerializeBe enc_polys_inner_loop
  fold_out_byteVec_empty fold_out_byteVec_nonempty
  fold_src_gf16Vec_empty fold_src_gf16Vec_nonempty
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. `.polys` Outer 16-Slot Loop (`0xc4 .. 0xc0 -> 0x270`) -/

private theorem reclaim_sp68_at78 (spFrame w0 w1 w2 : BitVec 64)
    (hbnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 0x68#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsToU64 (spFrame + 0x78#64) .full w2) ⊢
      |==> ptsToUninit (spFrame + 0x68#64) 24 := by
  have ha78 : spFrame + 0x78#64 = (spFrame + 0x68#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha78]
  exact reclaim_hdr24_at (spFrame + 0x68#64) w0 w1 w2 hbnd

private theorem reclaim_sp50_q0 (spFrame w0 w1 w2 : BitVec 64)
    (hbnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 0x50#64) .full (leBytes128 (w1 ++ w0)) ∗
      ptsToU64 ((spFrame + 0x50#64) + 16#64) .full w2) ⊢
      |==> ptsToUninit (spFrame + 0x50#64) 24 := by
  rw [leBytes128_pair64 w0 w1]
  exact reclaim_hdr24_at (spFrame + 0x50#64) w0 w1 w2 hbnd

private theorem sp68_add16 (spFrame : BitVec 64) :
    (spFrame + 0x68#64) + 16#64 = spFrame + 0x78#64 := by
  rw [BitVec.add_assoc]; rfl

set_option maxHeartbeats 300000 in
private theorem enc_polys_outer_last {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr outPtr baseSlicePtr bufPolys spFrame : BitVec 64) (allocSN stackCap : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hven_d8 : pl.veneerAt polyEncoderIntoPbAtom.id 0xd8 = none)
    (hven_e4 : pl.veneerAt polyEncoderIntoPbAtom.id 0xe4 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap) (houter_bnd : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0)
    (hsp50_bnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64)
    (hsp68_bnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64)
    (xs : List GF16) (k physCur slotsCur : Nat) (frameR : SepProp) (rb_cur : MachineRegs)
    (hk16 : k + ([] : List (List GF16)).length + 1 = 16)
    (hmax : ∀ b ∈ [xs], b.length * 2 ≤ maxReq)
    (hphys : intoPbCostGen allocPhys ([xs].map (fun b => b.length * 2)) ≤ physCur)
    (hslots : intoPbCostGen allocSlots ([xs].map (fun b => b.length * 2)) ≤ slotsCur)
    (hx19 : rb_cur.x19 = selfPtr) (hx20 : rb_cur.x20 = outPtr)
    (hx22 : rb_cur.x22 = baseSlicePtr) (hx23 : rb_cur.x23 = BitVec.ofNat 64 k)
    (hx24 : rb_cur.x24 = spFrame) (hx25 : rb_cur.x25 = 24#64)
    (hx26 : rb_cur.x26 = 1#64) (hx28 : rb_cur.x28 = BitVec.ofNat 64 k)
    (hx29 : rb_cur.x29 = spFrame + 0x80#64) (hsp_eq : rb_cur.sp = spFrame)
    (hdone : ∀ rb_done : MachineRegs,
      CalleeSavedPreserved
        { rb_cur with
          x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
          x22 := baseSlicePtr, x23 := 16#64, x24 := spFrame,
          x25 := 24#64, x26 := 1#64, x27 := rb_done.x27, x28 := 16#64,
          x29 := spFrame + 0x80#64, sp := spFrame }
        rb_done →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
        (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) [xs] ∗
          SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full
            ([xs].map gf16SerializeBe) ∗
          Heap (physCur - intoPbCostGen allocPhys ([xs].map (fun b => b.length * 2)))
            (slotsCur - intoPbCostGen allocSlots ([xs].map (fun b => b.length * 2))) ∗ frameR)
        postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc4)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
        ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) [xs] ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) ((([] : List (List GF16)).length + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR)
      postGoal := by
  dsimp only [List.length_nil] at hk16 ⊢
  have hk_val : k = 15 := by omega
  subst hk_val
  have hrb_eq : rb_cur = { rb_cur with
      x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := 15#64,
      x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := 15#64,
      x29 := spFrame + 0x80#64, sp := spFrame } := by
    cases rb_cur; dsimp only at *
    subst hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq; rfl
  rw [hrb_eq]; clear hrb_eq hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq hk16
  simp only [Gf16VecSliceOwn, sepConj_emp]
  have hpull_s :
      (ctx ∗ regsOwn { rb_cur with
          x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := 15#64,
          x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := 15#64,
          x29 := spFrame + 0x80#64, sp := spFrame } ∗
        StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
        ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 15) ∗
        ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (15 * 24)) .full
          (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (15 * 24)) ((0 + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR) =
      (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (15 * 24)) .full
          (gf16ListLeBytes xs) ∗
        (ctx ∗ regsOwn { rb_cur with
            x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := 15#64,
            x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := 15#64,
            x29 := spFrame + 0x80#64, sp := spFrame } ∗
          StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
          ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full 15#64 ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          ptsToUninit (bufPolys + 360#64) 24 ∗ Heap physCur slotsCur ∗ frameR)) := by sep_perm
  rw [hpull_s]; clear hpull_s
  unfold SpqrFlatVecOwn; simp only [↓reduceIte]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_s => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun srcBuf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hhdr_s, _, hle_s, hcap_s63, hreq_s63, hne_s, hal_s, hbnd_s⟩ => ?_
  have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hdiv2] at hle_s ⊢
  have hmax_s : xs.length * 2 ≤ maxReq := hmax xs (List.Mem.head _)
  have hslot_out_bnd := outer_slot_bnd24 houter_bnd (k := 15) (by decide)
  have ha8_15 : (baseSlicePtr + 360#64) + 8#64 = baseSlicePtr + 368#64 := by rw [BitVec.add_assoc]; rfl
  have ha16_15 : (baseSlicePtr + 360#64) + 16#64 = baseSlicePtr + 376#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb_cur with
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := 15#64,
        x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := 15#64,
        x29 := spFrame + 0x80#64, sp := spFrame } ∗
      StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
      ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full 15#64 ∗
      ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
      ptsToU64 (baseSlicePtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
      ptsToU64 (baseSlicePtr + 368#64) .full srcBuf ∗
      ptsToU64 (baseSlicePtr + 376#64) .full (BitVec.ofNat 64 xs.length) ∗
      (if cap_s = 0 then emp
       else ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
         Block srcBuf (cap_s * 2)) ∗
      ptsToUninit (bufPolys + 360#64) 24 ∗ Heap physCur slotsCur ∗ frameR)
    (by rw [show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl, ha8_15, ha16_15]; sep_perm) ?_
  sym_steps
  sym_branch hcbz_n
  · have hn0 : xs.length = 0 := (cap_ofNat64_eq_zero_iff (by clear hdone hhdr_s; omega)).mp hcbz_n
    have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero hn0
    sym_steps to 0x270
    refine bupd_rest
      (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
        ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗
        ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (15 * 24)) [xs] ∗
        SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (15 * 24)) .full
          ([xs].map gf16SerializeBe) ∗
        Heap (physCur - intoPbCostGen allocPhys ([xs].map (fun b => b.length * 2)))
          (slotsCur - intoPbCostGen allocSlots ([xs].map (fun b => b.length * 2))) ∗ frameR) ?_
      (hdone _ (by constructor <;> rfl))
    have hrec68 := reclaim_hdr24_at (spFrame + 0x68#64) 0#64 1#64 0#64 hsp68_bnd
    have hrec50 := reclaim_sp50_q0 spFrame 0#64 1#64 0#64 hsp50_bnd
    have hout_bv := fold_out_byteVec_empty Block (bufPolys + 360#64) hslot_out_bnd
    have hsrc_fold := fold_src_gf16Vec_empty Block (baseSlicePtr + 360#64) srcBuf cap_s xs
      hhdr_s hn0 hcap_s63 hreq_s63 hne_s hal_s hbnd_s
    rw [ha8_15, ha16_15] at hsrc_fold
    have hmap_nil : [xs].map gf16SerializeBe = [[]] := by simp [hxs_nil, gf16SerializeBe]
    have hreqs_nil : [xs].map (fun b => b.length * 2) = [0] := by simp [hxs_nil]
    rw [hmap_nil, hreqs_nil]
    simp only [intoPbCostGen, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
      Gf16VecSliceOwn, SpqrByteVecSliceOwn,
      show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl]
    rw [hn0, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl, out_q0_split (bufPolys + 360#64)]
    change _ ⊢ _; sep_rw [hrec68, hrec50, hout_bv, hsrc_fold]; sep_frame
  · have hn_ne : xs.length ≠ 0 := by intro h0; simp [h0] at hcbz_n
    have hcap_s_ne : cap_s ≠ 0 := by clear hdone hhdr_s; omega
    obtain ⟨g0, gs_rest, hvec_eq⟩ : ∃ g0 gs_rest, xs = g0 :: gs_rest := by
      cases h : xs with
      | nil => exact absurd (congrArg List.length h) hn_ne
      | cons x rest_xs => exact ⟨x, rest_xs, rfl⟩
    simp only [hcap_s_ne, ↓reduceIte]
    have _hv1 := hven_d8; have _hv2 := hven_e4
    sym_steps; sym_call hshim_ok
    have hcs1 := ‹CalleeSavedPreserved _ _›
    sym_steps
    rw [ubfm_ite_true, bv_lsl1_eq (by clear hdone hhdr_s; omega : xs.length * 2 < 2 ^ 63)]
    have hreq_toNat := bv_lsl1_toNat (n := xs.length) (by clear hdone hhdr_s; omega)
    have hreq_ne0 : xs.length * 2 ≠ 0 := by clear hdone hhdr_s; omega
    simp only [List.map_cons, List.map_nil, intoPbCostGen,
      hreq_ne0, ↓reduceIte, Nat.add_zero] at hphys hslots
    have halloc_pre :
        1 ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
          (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ maxReq ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧
          (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
          allocPhys (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ physCur ∧
          allocSlots (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ slotsCur := by
      rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact ⟨by clear hdone hhdr_s; omega, hmax_s, by decide, by clear hdone hhdr_s; omega, hphys, hslots⟩
    have halloc_s := halloc_ok physCur slotsCur
    sym_call halloc_s
    have hcs2 := ‹CalleeSavedPreserved _ _›
    rw [hreq_toNat]
    sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_pure_4th fun ⟨hne_in, _hal16_in, _huva_in, hbnd_in⟩ => ?_
      let innerBuf := ptrOfNeZero hne_in
      sym_steps to 0xf8
      have hn_eq : xs.length = 0 + gs_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
      apply mono_rest
      · apply (enc_polys_inner_loop selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame 15
          postGoal hcode hsp_frame gs_rest g0 0
          (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
            ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full 15#64 ∗
            ptsToUninit (spFrame + 0x50#64) 24 ∗
            ptsToU64 (baseSlicePtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
            ptsToU64 (baseSlicePtr + 368#64) .full srcBuf ∗
            ptsToU64 (baseSlicePtr + 376#64) .full (BitVec.ofNat 64 xs.length) ∗
            ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
            Block srcBuf (cap_s * 2) ∗ Block innerBuf (xs.length * 2) ∗
            ptsToUninit (bufPolys + 360#64) 24 ∗
            Heap (physCur - allocPhys (xs.length * 2))
              (slotsCur - allocSlots (xs.length * 2)) ∗ frameR))
        · clear hdone hhdr_s; omega
        · clear hdone hhdr_s; omega
        · rw [← hn_eq]; exact hbnd_in
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only; rw [hn_eq, Nat.zero_add]
        · change srcBuf = srcBuf + 0#64; rw [BitVec.add_zero]
        · rfl
        · rfl
        · intro rb_loop hcs_loop
          rw [← callee_saved_regs_eq hcs_loop]
          sym_steps to 0x270
          have hd1 := d8To15_of_cs hcs1
          have hd2 := d8To15_of_cs hcs2
          have hdl := d8To15_of_cs hcs_loop
          have hd_last := hdl.trans (hd2.trans hd1)
          refine bupd_rest
            (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
              ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗
              ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
              Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (15 * 24)) [xs] ∗
              SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (15 * 24)) .full
                ([xs].map gf16SerializeBe) ∗
              Heap (physCur - intoPbCostGen allocPhys ([xs].map (fun b => b.length * 2)))
                (slotsCur - intoPbCostGen allocSlots ([xs].map (fun b => b.length * 2))) ∗ frameR) ?_
            (hdone _ (cs_of_d8To15 hd_last))
          have hrec68 := reclaim_sp68_at78 spFrame
            (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2)) hsp68_bnd
          have hrec50 := reclaim_sp50_q0 spFrame
            (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2)) hsp50_bnd
          have hout_bv := fold_out_byteVec_nonempty Block (bufPolys + 360#64) innerBuf xs
            hslot_out_bnd hreq_ne0 (by clear hdone hhdr_s; omega) hne_in hbnd_in
          have hsrc_fold := fold_src_gf16Vec_nonempty Block (baseSlicePtr + 360#64) srcBuf
            cap_s xs hhdr_s hcap_s_ne hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s
          rw [ha8_15, ha16_15] at hsrc_fold
          simp only [List.map_cons, List.map_nil, intoPbCostGen,
            hreq_ne0, ↓reduceIte, Nat.add_zero, Gf16VecSliceOwn, SpqrByteVecSliceOwn,
            Nat.zero_mul, BitVec.add_zero,
            show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl]
          rw [← hn_eq, ← hvec_eq, out_q0_split (bufPolys + 360#64)]
          sep_rw [hrec68, hrec50, hout_bv, hsrc_fold]; sep_frame
      · have hsp78 : ptsTo ((spFrame + 0x68#64) + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 (0 * 2)) := by rw [sp68_add16]; rfl
        rw [hsp78, ← hn_eq, hvec_eq]
        simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

set_option maxHeartbeats 300000 in
/-- Outer 16-slot `.polys` serialization loop (`0xc4 .. 0xc0 -> 0x270`) of `PolyEncoder::into_pb`. -/
theorem enc_polys_outer_loop_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr outPtr baseSlicePtr bufPolys spFrame : BitVec 64) (allocSN stackCap : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hven_d8 : pl.veneerAt polyEncoderIntoPbAtom.id 0xd8 = none)
    (hven_e4 : pl.veneerAt polyEncoderIntoPbAtom.id 0xe4 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap)
    (houter_bnd : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0)
    (hsp50_bnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64)
    (hsp68_bnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k physCur slotsCur : Nat)
      (frameR : SepProp) (rb_cur : MachineRegs),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (xs :: rest), b.length * 2 ≤ maxReq) →
      intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ physCur →
      intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slotsCur →
      rb_cur.x19 = selfPtr →
      rb_cur.x20 = outPtr →
      rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k →
      rb_cur.x24 = spFrame →
      rb_cur.x25 = 24#64 →
      rb_cur.x26 = 1#64 →
      rb_cur.x28 = BitVec.ofNat 64 k →
      rb_cur.x29 = spFrame + 0x80#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
            x22 := baseSlicePtr, x23 := 16#64, x24 := spFrame,
            x25 := 24#64, x26 := 1#64, x27 := rb_done.x27, x28 := 16#64,
            x29 := spFrame + 0x80#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
            ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
            ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
            ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗
            ptsToUninit (spFrame + 0x50#64) 24 ∗
            ptsToUninit (spFrame + 0x68#64) 24 ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
            SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full
              ((xs :: rest).map gf16SerializeBe) ∗
            Heap (physCur - intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)))
              (slotsCur - intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗
            frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc4)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
          ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗
          ptsToUninit (spFrame + 0x68#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
          Heap physCur slotsCur ∗
          frameR)
        postGoal := by
  intro rest
  induction rest with
  | nil =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq hdone
    exact enc_polys_outer_last Heap Block maxReq allocPhys allocSlots selfPtr outPtr baseSlicePtr bufPolys spFrame allocSN stackCap postGoal
      hven_d8 hven_e4 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp50_bnd hsp68_bnd
      xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq hdone
  | cons xs' rest' ih =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hk16 ⊢
    have hk_lt16 : k < 16 := by omega
    have hk1_lt16 : k + 1 < 16 := by omega
    have hrb_eq : rb_cur = { rb_cur with
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
        x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
        x28 := BitVec.ofNat 64 k, x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq
    have hout_split := outer_split24 houter_bnd hk16
    have hslot_out_bnd := outer_slot_bnd24 houter_bnd hk_lt16
    have hmax_s : xs.length * 2 ≤ maxReq := hmax xs (List.Mem.head _)
    have hmax_rest : ∀ b ∈ (xs' :: rest'), b.length * 2 ≤ maxReq :=
      fun b hb => hmax b (List.Mem.tail _ hb)
    have hne16 := k_ne_16_of_lt hk_lt16
    have hslice_cons :
        Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
          (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
              (gf16ListLeBytes xs) ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      change (SpqrFlatVecOwn Block 2 2 _ .full _ ∗ _) = _
      rw [slot_off24_next baseSlicePtr k]
    rw [hout_split, hslice_cons]; clear hslice_cons
    have hpull_s :
        (ctx ∗ regsOwn { rb_cur with
            x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
            x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
            x28 := BitVec.ofNat 64 k, x29 := spFrame + 0x80#64, sp := spFrame } ∗
          StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
          ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
              (gf16ListLeBytes xs) ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) ∗
          (ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
            ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24)) ∗
          Heap physCur slotsCur ∗ frameR) =
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
            (gf16ListLeBytes xs) ∗
          (ctx ∗ regsOwn { rb_cur with
              x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
              x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
              x28 := BitVec.ofNat 64 k, x29 := spFrame + 0x80#64, sp := spFrame } ∗
            StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
            ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
            ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
            ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
            ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
            ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
            Heap physCur slotsCur ∗ frameR)) := by sep_perm
    rw [hpull_s]; clear hpull_s
    unfold SpqrFlatVecOwn; simp only [↓reduceIte]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_s => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun srcBuf => ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hhdr_s, _, hle_s, hcap_s63, hreq_s63, hne_s, hal_s, hbnd_s⟩ => ?_
    have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by
      rw [gf16ListLeBytes_length]; clear ih hdone hhdr_s; omega
    rw [hdiv2] at hle_s ⊢
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn { rb_cur with
          x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
          x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
          x28 := BitVec.ofNat 64 k, x29 := spFrame + 0x80#64, sp := spFrame } ∗
        StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
        ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
        ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
        ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
        (if cap_s = 0 then emp
         else ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
           ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
           Block srcBuf (cap_s * 2)) ∗
        Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR)
      (by sep_perm) ?_
    sym_step; rw [bv_mul24_eq k]
    generalize hsl : baseSlicePtr + BitVec.ofNat 64 (k * 24) = srcSlot
    sym_steps
    sym_branch hcbz_n
    · have hn0 : xs.length = 0 :=
        (cap_ofNat64_eq_zero_iff (by clear ih hdone hhdr_s; omega)).mp hcbz_n
      have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero hn0
      sym_steps
      sym_branch hbne16
      · sym_step; sym_step; sym_step; sym_step
        rw [bv_mul24_eq k, k_succ_eq k]
        generalize hout : bufPolys + BitVec.ofNat 64 (k * 24) = outSlot
        sym_steps to 0xc0
        sym_branch hbeq16
        · exfalso; rw [k_ne_16_of_lt hk1_lt16] at hbeq16; exact Bool.noConfusion hbeq16
        · rw [k_succ_eq k]; subst hsl hout
          refine bupd_rest
            (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
              ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
              ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
              ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
              Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
              ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
              Heap physCur slotsCur ∗
              (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                  (gf16ListLeBytes xs) ∗
                SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full [] ∗ frameR)) ?_ ?_
          · have hrec68 := reclaim_hdr24_at (spFrame + 0x68#64) 0#64 1#64 0#64 hsp68_bnd
            have hrec50 := reclaim_sp50_q0 spFrame 0#64 1#64 0#64 hsp50_bnd
            have hout_bv := fold_out_byteVec_empty Block (bufPolys + BitVec.ofNat 64 (k * 24)) hslot_out_bnd
            have hsrc_fold := fold_src_gf16Vec_empty Block
              (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
              hhdr_s hn0 hcap_s63 hreq_s63 hne_s hal_s hbnd_s
            simp only [ubfm_ite_true]
            rw [hn0, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl,
              out_q0_split (bufPolys + BitVec.ofNat 64 (k * 24))]
            change _ ⊢ _; sep_rw [hrec68, hrec50, hout_bv, hsrc_fold]; sep_frame
          · simp only [List.map_cons, hxs_nil, List.length_nil, Nat.zero_mul,
              intoPbCostGen, ↓reduceIte, Nat.zero_add] at hphys hslots
            refine ih xs' (k + 1) physCur slotsCur
              (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                  (gf16ListLeBytes xs) ∗
                SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full [] ∗ frameR)
              _ (by clear ih hdone hhdr_s; omega) hmax_rest hphys hslots
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            intro rb_done hcs_done
            have hd_nil := d8To15_of_cs hcs_done
            refine mono_rest (hdone rb_done
              (cs_of_d8To15 hd_nil
                (hx19 := hcs_done.x19_eq) (hx20 := hcs_done.x20_eq)
                (hx22 := hcs_done.x22_eq) (hx23 := hcs_done.x23_eq)
                (hx24 := hcs_done.x24_eq) (hx25 := hcs_done.x25_eq)
                (hx26 := hcs_done.x26_eq) (hx28 := hcs_done.x28_eq)
                (hx29 := hcs_done.x29_eq) (hsp := hcs_done.sp_eq))) ?_
            have hgf_cons :
                Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
                (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                    (gf16ListLeBytes xs) ∗
                  Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
              change (SpqrFlatVecOwn Block 2 2 _ .full _ ∗ _) = _; rw [slot_off24_next baseSlicePtr k]
            rw [hgf_cons]
            simp only [List.map_cons, hxs_nil, List.length_nil, Nat.zero_mul,
              intoPbCostGen, ↓reduceIte, Nat.zero_add, gf16SerializeBe, List.flatMap_nil]
            rw [spqrByteVecSliceOwn_cons _ _ _ [], slot_off24_next bufPolys k]; sep_perm
      · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
    · have hn_ne : xs.length ≠ 0 := by intro h0; simp [h0] at hcbz_n
      have hcap_s_ne : cap_s ≠ 0 := by clear ih hdone hhdr_s; omega
      obtain ⟨g0, gs_rest, hvec_eq⟩ : ∃ g0 gs_rest, xs = g0 :: gs_rest := by
        cases h : xs with
        | nil => exact absurd (congrArg List.length h) hn_ne
        | cons x rest_xs => exact ⟨x, rest_xs, rfl⟩
      simp only [hcap_s_ne, ↓reduceIte]
      have _hv1 := hven_d8; have _hv2 := hven_e4
      sym_steps; sym_call hshim_ok
      have hcs1 := ‹CalleeSavedPreserved _ _›
      sym_steps
      rw [ubfm_ite_true, bv_lsl1_eq (by clear ih hdone hhdr_s; omega : xs.length * 2 < 2 ^ 63)]
      have hreq_toNat := bv_lsl1_toNat (n := xs.length) (by clear ih hdone hhdr_s; omega)
      have hreq_ne0 : xs.length * 2 ≠ 0 := by clear ih hdone hhdr_s; omega
      simp only [List.map_cons, intoPbCostGen, hreq_ne0, ↓reduceIte] at hphys hslots
      have halloc_pre :
          1 ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
            (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ maxReq ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
            allocPhys (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ physCur ∧
            allocSlots (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ slotsCur := by
        rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact ⟨by clear ih hdone hhdr_s; omega, hmax_s, by decide,
          by clear ih hdone hhdr_s; omega,
          by clear ih hdone hhdr_s; omega, by clear ih hdone hhdr_s; omega⟩
      have halloc_s := halloc_ok physCur slotsCur
      sym_call halloc_s
      have hcs2 := ‹CalleeSavedPreserved _ _›
      rw [hreq_toNat]
      sym_branch hcbz_oom
      · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · refine reaches_pure_4th fun ⟨hne_in, _hal16_in, _huva_in, hbnd_in⟩ => ?_
        let innerBuf := ptrOfNeZero hne_in
        sym_steps to 0xf8; subst hsl
        have hn_eq : xs.length = 0 + gs_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
        apply mono_rest
        · apply (enc_polys_inner_loop selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame k
            postGoal hcode hsp_frame gs_rest g0 0
            (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
              ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
              ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
              ptsToUninit (spFrame + 0x50#64) 24 ∗
              ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
              ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
              ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
              ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
              Block srcBuf (cap_s * 2) ∗ Block innerBuf (xs.length * 2) ∗
              Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
              ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
              ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
              Heap (physCur - allocPhys (xs.length * 2))
                (slotsCur - allocSlots (xs.length * 2)) ∗ frameR))
          · clear ih hdone hhdr_s; omega
          · clear ih hdone hhdr_s; omega
          · rw [← hn_eq]; exact hbnd_in
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · dsimp only; rw [hn_eq, Nat.zero_add]
          · change srcBuf = srcBuf + 0#64; rw [BitVec.add_zero]
          · rfl
          · rfl
          · intro rb_loop hcs_loop
            rw [← callee_saved_regs_eq hcs_loop]
            sym_steps
            sym_branch hbne16
            · sym_step; sym_step; sym_step; sym_step
              rw [bv_mul24_eq k, k_succ_eq k]
              generalize hout : bufPolys + BitVec.ofNat 64 (k * 24) = outSlot
              sym_steps to 0xc0
              sym_branch hbeq16
              · exfalso; rw [k_ne_16_of_lt hk1_lt16] at hbeq16; exact Bool.noConfusion hbeq16
              · rw [k_succ_eq k]; subst hout
                refine bupd_rest
                  (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
                    ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
                    ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
                    ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
                    Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
                    ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
                    Heap (physCur - allocPhys (xs.length * 2))
                      (slotsCur - allocSlots (xs.length * 2)) ∗
                    (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                        (gf16ListLeBytes xs) ∗
                      SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full
                        (gf16SerializeBe xs) ∗ frameR)) ?_ ?_
                · have hrec68 := reclaim_sp68_at78 spFrame
                    (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2)) hsp68_bnd
                  have hrec50 := reclaim_sp50_q0 spFrame
                    (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2)) hsp50_bnd
                  have hout_bv := fold_out_byteVec_nonempty Block
                    (bufPolys + BitVec.ofNat 64 (k * 24)) innerBuf xs
                    hslot_out_bnd hreq_ne0 (by clear ih hdone hhdr_s; omega) hne_in hbnd_in
                  have hsrc_fold := fold_src_gf16Vec_nonempty Block
                    (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
                    hhdr_s hcap_s_ne hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s
                  simp only [Nat.zero_mul, BitVec.add_zero]
                  rw [← hn_eq, ← hvec_eq, out_q0_split (bufPolys + BitVec.ofNat 64 (k * 24))]
                  change _ ⊢ _; sep_rw [hrec68, hrec50, hout_bv, hsrc_fold]; sep_frame
                · refine ih xs' (k + 1)
                    (physCur - allocPhys (xs.length * 2))
                    (slotsCur - allocSlots (xs.length * 2))
                    (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                        (gf16ListLeBytes xs) ∗
                      SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full
                        (gf16SerializeBe xs) ∗ frameR)
                    _ (by clear ih hdone hhdr_s; omega) hmax_rest
                    (by simp only [List.map_cons, intoPbCostGen]; clear ih hdone hhdr_s; omega)
                    (by simp only [List.map_cons, intoPbCostGen]; clear ih hdone hhdr_s; omega)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
                  intro rb_done hcs_done
                  have hd1 := d8To15_of_cs hcs1
                  have hd2 := d8To15_of_cs hcs2
                  have hdl := d8To15_of_cs hcs_loop
                  have hdd := d8To15_of_cs hcs_done
                  have hd := hdd.trans (hdl.trans (hd2.trans hd1))
                  refine mono_rest (hdone rb_done
                    (cs_of_d8To15 hd
                      (hx19 := hcs_done.x19_eq) (hx20 := hcs_done.x20_eq)
                      (hx22 := hcs_done.x22_eq) (hx23 := hcs_done.x23_eq)
                      (hx24 := hcs_done.x24_eq) (hx25 := hcs_done.x25_eq)
                      (hx26 := hcs_done.x26_eq) (hx28 := hcs_done.x28_eq)
                      (hx29 := hcs_done.x29_eq) (hsp := hcs_done.sp_eq))) ?_
                  have hgf_cons :
                      Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
                      (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full
                          (gf16ListLeBytes xs) ∗
                        Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
                    change (SpqrFlatVecOwn Block 2 2 _ .full _ ∗ _) = _; rw [slot_off24_next baseSlicePtr k]
                  simp only [List.map_cons, intoPbCostGen, hreq_ne0, ↓reduceIte, Nat.sub_sub]
                  rw [hgf_cons, spqrByteVecSliceOwn_cons _ _ _ (gf16SerializeBe xs), slot_off24_next bufPolys k]; sep_perm
            · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
        · have hsp78 : ptsTo ((spFrame + 0x68#64) + 16#64) .full (leBytes64 0#64) =
              ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 (0 * 2)) := by rw [sp68_add16]; rfl
          rw [hsp78, ← hn_eq, hvec_eq]
          simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPolys
