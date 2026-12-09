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
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` Inner & Outer Loops (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase`)

Shared `Gf16VecSliceOwn` definitions, `REV16` halfword serialization lemmas, both inner `GF16`
serialization loops (`.polys` at `0xf8..0x124 -> 0x158` and `.points` at `0x200..0x22c -> 0x254`),
and both 16-slot outer serialization loops (`0xc4..0xc0 -> 0x270` and `0x1cc..0x1c8 -> 0x270`)
for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_emp emp_sepConj sepExists_intro pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsToUninit_zero bupd_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder u16ToBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn gf16ListLeBytes gf16ListLeBytes_length
  PolyOwn PointOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom gf16ListLeBytes_cons gf16ListLeBytes_nil leBytes16_rev16_eq_u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement FlatVecSliceOwn cap_ofNat64_eq_zero_iff callee_saved_regs_eq
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen mono_rest reaches_bupd_in reaches_unpack_flatVec_in reaches_contradict_false
  flatMap_u16ToBeBytes_length leBytes128_pair64 out_q0_split
  bv_mul24_eq bv_lsl1_eq bv_lsl1_toNat slot_off24_next outer_split24 outer_slot_bnd24
  k_ne_16_of_lt k_succ_eq reclaim_hdr24_at spqrByteVecSliceOwn_cons ubfm_ite_true
  ptrOfNeZero d8To15 d8To15_of_cs cs_of_d8To15
  fold_out_byteVec_empty_gen fold_out_byteVec_nonempty_gen
  fold_src_flatVec_empty_gen fold_src_flatVec_nonempty_gen
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. Shared `PolyEncoder::into_pb` Definitions & `REV16` Helpers -/

/-- Byte lengths `2 * len` allocated by `PolyEncoder::into_pb` across the 16 `Point`s or `Poly`s. -/
@[expose] def encIntoPbReqs (enc : PolyEncoder) : List Nat :=
  match enc.s with
  | .points pts => pts.map (fun pt => pt.value.length * 2)
  | .polys polys => polys.map (fun p => p.coefficients.length * 2)

/-- Placement obligations for `PolyEncoder::into_pb` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure EncIntoPbPlacement (pl : LinkPlacement) : Prop extends SpqrDropPlacement pl where
  ven_enc_into_pb : ∀ off ∈ ([0x2c, 0x38, 0x44, 0x50, 0xd8, 0xe4, 0x1dc, 0x1e8, 0x28c] : List Nat),
    pl.veneerAt polyEncoderIntoPbAtom.id off = none := by decide

/-- Uniform 24-byte-stride slice of `Vec<GF16>` headers (`elemSize = 2, align = 2`). -/
@[expose] def Gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) : List (List GF16) → SepProp
  | [] => emp
  | xs :: rest => SpqrFlatVecOwn block 2 2 basePtr .full (gf16ListLeBytes xs) ∗ Gf16VecSliceOwn block (basePtr + 24#64) rest

theorem polySliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys = Gf16VecSliceOwn block basePtr (polys.map Poly.coefficients) := by
  induction polys generalizing basePtr with | nil => rfl | cons p ps ih => simp only [PolySliceOwn, List.map_cons, Gf16VecSliceOwn, PolyOwn, ih]

theorem pointSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts = Gf16VecSliceOwn block basePtr (pts.map Point.value) := by
  induction pts generalizing basePtr with | nil => rfl | cons p ps ih => simp only [PointSliceOwn, List.map_cons, Gf16VecSliceOwn, PointOwn, ih]

theorem flatVecSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (xss : List (List GF16)) :
    FlatVecSliceOwn block 2 2 basePtr (xss.map gf16ListLeBytes) = Gf16VecSliceOwn block basePtr xss := by
  induction xss generalizing basePtr with | nil => rfl | cons xs rest ih => simp only [List.map_cons, FlatVecSliceOwn, Gf16VecSliceOwn, ih]

/-- Big-endian byte serialization of `List GF16`. -/
@[expose] def gf16SerializeBe (xs : List GF16) : List (BitVec 8) := xs.flatMap (fun g => u16ToBeBytes g.value)

theorem leBytes16_rev16_w32_eq (g : GF16) :
    leBytes16 ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) = u16ToBeBytes g.value := by
  have ht : ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      (Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16; simp [BitVec.truncate_eq_setWidth, hi16, show i < 64 by omega]
  have hv : (g.value.zeroExtend 64).truncate 16 = g.value := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16; simp [BitVec.truncate_eq_setWidth, hi16]
  rw [ht, leBytes16_rev16_eq_u16ToBeBytes, hv]

theorem leBytes16_rev16_w32_raw_eq (g : GF16) :
    leBytes16 ((((Arm64.rev16_64 (((g.value.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      u16ToBeBytes g.value := by
  have hz : ((g.value.zeroExtend 64).truncate 32).zeroExtend 64 = g.value.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    by_cases hi16 : i < 16
    · simp [BitVec.truncate_eq_setWidth, hi64, hi16]
    · simp [BitVec.truncate_eq_setWidth, hi64, BitVec.getLsbD_of_ge g.value i (by omega)]
  rw [hz, leBytes16_rev16_w32_eq]

private theorem gf16_rem_not_le_one {j rem : Nat} (hlt : (j + rem + 1) * 2 < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 ((j + rem + 1) * 2) - BitVec.ofNat 64 (j * 2) ≤ 1#64) := by
  have heq : BitVec.ofNat 64 ((j + rem + 1) * 2) - BitVec.ofNat 64 (j * 2) = BitVec.ofNat 64 ((rem + 1) * 2) := by
    rw [show (j + rem + 1) * 2 = j * 2 + (rem + 1) * 2 by omega, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (j * 2)), BitVec.add_sub_cancel]
  rw [heq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (rem + 1) * 2 < 2 ^ 64)]
  change ¬ ((rem + 1) * 2 ≤ 1); omega

private theorem gf16_off_add2 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 2) + 2#64 = base + BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [BitVec.add_assoc, show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem gf16_x1_next (j : Nat) : BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem gf16_src_split (srcBuf : BitVec 64) (j : Nat) (g g' : GF16) (rest' : List GF16)
    (hlt : (j + (rest'.length + 1) + 1) * 2 < 2 ^ 63) :
    ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: g' :: rest')) =
      (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
        ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest'))) := by
  rw [gf16ListLeBytes_cons]
  have hl2 := gf16ListLeBytes_length (g' :: rest'); simp only [List.length_cons] at hl2
  rw [ptsTo_append (by change 2 + _ ≤ _; rw [hl2]; omega),
    show (leBytes16 g.value).length = 2 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 srcBuf j]; rfl

private theorem gf16_dst_merge (innerBuf : BitVec 64) (j : Nat) (g g' : GF16) (rest' : List GF16)
    (hlt : (j + (rest'.length + 1) + 1) * 2 < 2 ^ 63) :
    (ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗
      ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16SerializeBe (g' :: rest'))) =
      ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: g' :: rest')) := by
  unfold gf16SerializeBe; rw [List.flatMap_cons (x := g)]
  have hl2 := flatMap_u16ToBeBytes_length (g' :: rest'); simp only [List.length_cons] at hl2
  rw [ptsTo_append (by change 2 + _ ≤ _; rw [hl2]; omega),
    show (u16ToBeBytes g.value).length = 2 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]

private theorem gf16_cnt_ne1 {r : Nat} (hlt : r + 1 < 2 ^ 63) : BitVec.ofNat 64 (r + 2) ≠ 1#64 := by
  have hsub1 : BitVec.ofNat 64 (r + 2) - 1#64 = BitVec.ofNat 64 (r + 1) := by
    change BitVec.ofNat 64 ((r + 1) + 1) - BitVec.ofNat 64 1 = _; rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  intro heq
  have h0 : BitVec.ofNat 64 (r + 1) = 0#64 := by rw [← hsub1, heq]; rfl
  have := (cap_ofNat64_eq_zero_iff hlt).mp (beq_iff_eq.mpr h0); omega

theorem fold_out_byteVec_empty (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗ ptsToU64 (slotPtr + 8#64) .full 1#64 ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢ SpqrByteVecOwn block slotPtr .full [] :=
  fold_out_byteVec_empty_gen block slotPtr hbnd

theorem fold_out_byteVec_nonempty (block : BitVec 64 → Nat → SepProp)
    (slotPtr innerBuf : BitVec 64) (xs : List GF16)
    (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64) (hreq_ne0 : xs.length * 2 ≠ 0)
    (hlt63 : xs.length * 2 < 2 ^ 63) (hne_in : innerBuf ≠ 0#64)
    (hbnd_in : innerBuf.toNat + xs.length * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 (xs.length * 2)) ∗
      ptsToU64 (slotPtr + 8#64) .full innerBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
      ptsTo innerBuf .full (gf16SerializeBe xs) ∗ block innerBuf (xs.length * 2)) ⊢
      SpqrByteVecOwn block slotPtr .full (gf16SerializeBe xs) :=
  fold_out_byteVec_nonempty_gen block slotPtr innerBuf (gf16SerializeBe xs) (xs.length * 2)
    (flatMap_u16ToBeBytes_length xs) hbnd hreq_ne0 hlt63 hne_in hbnd_in

theorem fold_src_gf16Vec_empty (block : BitVec 64 → Nat → SepProp)
    (slotPtr srcBuf : BitVec 64) (cap_s : Nat) (xs : List GF16)
    (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64) (hn0 : xs.length = 0)
    (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * 2 < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % 2 = 0)
    (hbnd : srcBuf.toNat + cap_s * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗ ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
      (if cap_s = 0 then emp
       else ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (0 * 2)) ((cap_s - 0) * 2) ∗
         block srcBuf (cap_s * 2))) ⊢ SpqrFlatVecOwn block 2 2 slotPtr .full (gf16ListLeBytes xs) :=
  fold_src_flatVec_empty_gen block 2 2 slotPtr srcBuf cap_s (gf16ListLeBytes xs)
    (by rw [gf16ListLeBytes_length, hn0]) hhdr hcap63 hreq63 hne hal hbnd

theorem fold_src_gf16Vec_nonempty (block : BitVec 64 → Nat → SepProp)
    (slotPtr srcBuf : BitVec 64) (cap_s : Nat) (xs : List GF16)
    (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64) (hcap_ne : cap_s ≠ 0)
    (hle : xs.length ≤ cap_s) (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * 2 < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % 2 = 0)
    (hbnd : srcBuf.toNat + cap_s * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗ ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
      ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
      ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
      block srcBuf (cap_s * 2)) ⊢ SpqrFlatVecOwn block 2 2 slotPtr .full (gf16ListLeBytes xs) :=
  fold_src_flatVec_nonempty_gen block 2 2 slotPtr srcBuf cap_s xs.length (gf16ListLeBytes xs)
    (gf16ListLeBytes_length xs) (by decide) hhdr hcap_ne hle hcap63 hreq63 hne hal hbnd

/-! ## 2. Inner `GF16` Loops (`.polys` at `0xf8..0x158` and `.points` at `0x200..0x254`) -/

set_option maxHeartbeats 300000 in
/-- Inner `GF16` `REV16` serialization loop (`0xf8 .. 0x124 -> 0x158`) of `PolyEncoder::into_pb` (`.polys`). -/
theorem enc_polys_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 2) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf → rb_cur.x1 = BitVec.ofNat 64 (j * 2) →
      rb_cur.x19 = selfPtr → rb_cur.x20 = outPtr → rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k → rb_cur.x24 = spFrame → rb_cur.x25 = 24#64 →
      rb_cur.x26 = 1#64 → rb_cur.x27 = BitVec.ofNat 64 (rest.length + 1) →
      rb_cur.x28 = srcBuf + BitVec.ofNat 64 (j * 2) → rb_cur.x29 = spFrame + 0x80#64 → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with 
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21, x22 := baseSlicePtr,
            x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
            x27 := rb_done.x27, x28 := rb_done.x28, x29 := spFrame + 0x80#64, sp := spFrame } rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x158)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xf8)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗ frameR)
        postGoal := by
  intro rest; induction rest with
  | nil =>
    intro g j frameR rb_cur hlt63 _ _ hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlt63 hx27 ⊢
    have hrb : rb_cur = 
      { rb_cur with 

        
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2), x19 := selfPtr, x20 := outPtr,
        x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
        x27 := 1#64, x28 := srcBuf + BitVec.ofNat 64 (j * 2), x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    rw [hsrc]; generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact gf16_rem_not_le_one (j := j) (rem := 0) (by omega) hls
    · sym_steps to 0x158; subst hgs
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [hsrc, gf16_x1_next j]; simp only [gf16SerializeBe, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      try rw [leBytes16_rev16_w32_raw_eq]
      try rw [leBytes16_rev16_w32_eq]
      sep_perm
  | cons g' rest' ih =>
    intro g j frameR rb_cur hlt63 hsrc_bnd hdst_bnd hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hx27 ⊢
    have hrb : rb_cur = 
      { rb_cur with 

        
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2), x19 := selfPtr, x20 := outPtr,
        x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
        x27 := BitVec.ofNat 64 (rest'.length + 2), x28 := srcBuf + BitVec.ofNat 64 (j * 2),
        x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq
    have hsrc := gf16_src_split srcBuf j g g' rest' hlt63
    have hdst : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 2) * 2) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗ ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 2) * 2 = 2 + (rest'.length + 1) * 2 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega), show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 2) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      change BitVec.ofNat 64 ((rest'.length + 1) + 1) - BitVec.ofNat 64 1 = _; rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    rw [hsrc, hdst]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact gf16_rem_not_le_one (j := j) (rem := rest'.length + 1) hlt63 hls
    · sym_steps; sym_branch hbne
      · subst hcnt hgs
        refine mono_rest (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗ frameR)
            _ (by rwa [hidx]) (by rwa [hidx]) (by rwa [hidx])
            rfl (gf16_x1_next j) rfl rfl rfl rfl rfl rfl rfl hsub1 (gf16_off_add2 srcBuf j) rfl rfl ?_)
          (by rw [hidx, gf16_x1_next j]
              try rw [leBytes16_rev16_w32_raw_eq]
              try rw [leBytes16_rev16_w32_eq]
              sep_perm)
        intro rb_done hcs_done
        refine mono_rest (hdone rb_done (by cases hcs_done; constructor <;> first | rfl | simp only [*])) ?_
        rw [hidx, hsrc]; sep_rw [Entails.of_eq (gf16_dst_merge innerBuf j g g' rest' hlt63)]; sep_perm
      · exfalso; subst hcnt; simp only [bne_eq_false_iff_eq] at hbne
        exact gf16_cnt_ne1 (by clear hdone ih; omega) hbne

set_option maxHeartbeats 300000 in
/-- Inner `GF16` `REV16` serialization loop (`0x200 .. 0x22c -> 0x254`) of `PolyEncoder::into_pb` (`.points`). -/
theorem enc_pts_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 2) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf → rb_cur.x1 = BitVec.ofNat 64 (j * 2) →
      rb_cur.x19 = selfPtr → rb_cur.x20 = outPtr →
      rb_cur.x21 = srcBuf + BitVec.ofNat 64 (j * 2) → rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k → rb_cur.x24 = 24#64 → rb_cur.x25 = 1#64 →
      rb_cur.x26 = BitVec.ofNat 64 (rest.length + 1) → rb_cur.x29 = spFrame + 0x80#64 → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with 
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21, x22 := baseSlicePtr,
            x23 := BitVec.ofNat 64 k, x24 := 24#64, x25 := 1#64, x26 := rb_done.x26, x27 := rb_done.x27,
            x29 := spFrame + 0x80#64, sp := spFrame } rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x254)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x48#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x200)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x48#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗ frameR)
        postGoal := by
  intro rest; induction rest with
  | nil =>
    intro g j frameR rb_cur hlt63 _ _ hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlt63 hx26 ⊢
    have hrb : rb_cur = 
      { rb_cur with 

        
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2), x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 2), x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
        x24 := 24#64, x25 := 1#64, x26 := 1#64, x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    rw [hsrc]; generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact gf16_rem_not_le_one (j := j) (rem := 0) (by omega) hls
    · sym_steps to 0x254; subst hgs
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [hsrc, gf16_x1_next j]; simp only [gf16SerializeBe, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      try rw [leBytes16_rev16_w32_raw_eq]
      try rw [leBytes16_rev16_w32_eq]
      sep_perm
  | cons g' rest' ih =>
    intro g j frameR rb_cur hlt63 hsrc_bnd hdst_bnd hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hx26 ⊢
    have hrb : rb_cur = 
      { rb_cur with 

        
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2), x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 2), x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
        x24 := 24#64, x25 := 1#64, x26 := BitVec.ofNat 64 (rest'.length + 2),
        x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *; subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq; rfl
    rw [hrb]; clear hrb hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq
    have hsrc := gf16_src_split srcBuf j g g' rest' hlt63
    have hdst : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 2) * 2) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗ ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 2) * 2 = 2 + (rest'.length + 1) * 2 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega), show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 2) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      change BitVec.ofNat 64 ((rest'.length + 1) + 1) - BitVec.ofNat 64 1 = _; rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    rw [hsrc, hdst]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps; sym_branch hls
    · exfalso; simp at hls; exact gf16_rem_not_le_one (j := j) (rem := rest'.length + 1) hlt63 hls
    · sym_steps; sym_branch hbne
      · subst hcnt hgs
        refine mono_rest (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗ frameR)
            _ (by rwa [hidx]) (by rwa [hidx]) (by rwa [hidx])
            rfl (gf16_x1_next j) rfl rfl (gf16_off_add2 srcBuf j) rfl rfl rfl rfl hsub1 rfl rfl ?_)
          (by rw [hidx, gf16_x1_next j]
              try rw [leBytes16_rev16_w32_raw_eq]
              try rw [leBytes16_rev16_w32_eq]
              sep_perm)
        intro rb_done hcs_done
        refine mono_rest (hdone rb_done (by cases hcs_done; constructor <;> first | rfl | simp only [*])) ?_
        rw [hidx, hsrc]; sep_rw [Entails.of_eq (gf16_dst_merge innerBuf j g g' rest' hlt63)]; sep_perm
      · exfalso; subst hcnt; simp only [bne_eq_false_iff_eq] at hbne
        exact gf16_cnt_ne1 (by clear hdone ih; omega) hbne

/-! ## 3. Outer 16-Slot `.polys` Loop (`0xc4 .. 0xc0 -> 0x270`) -/

private theorem sp68_add16 (spFrame : BitVec 64) : (spFrame + 0x68#64) + 16#64 = spFrame + 0x78#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp38_add16 (spFrame : BitVec 64) : (spFrame + 0x38#64) + 16#64 = spFrame + 0x48#64 := by rw [BitVec.add_assoc]; rfl

private theorem reclaim_sp68_sp50 (spFrame w0 w1 w2 : BitVec 64)
    (h50 : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64) (h68 : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64) :
    ((ptsTo (spFrame + 0x68#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsToU64 (spFrame + 0x78#64) .full w2) ∗
      (ptsTo (spFrame + 0x50#64) .full (leBytes128 (w1 ++ w0)) ∗ ptsToU64 ((spFrame + 0x50#64) + 16#64) .full w2)) ⊢
      |==> (ptsToUninit (spFrame + 0x68#64) 24 ∗ ptsToUninit (spFrame + 0x50#64) 24) := by
  have h1 : (ptsTo (spFrame + 0x68#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsToU64 (spFrame + 0x78#64) .full w2) ⊢
      |==> ptsToUninit (spFrame + 0x68#64) 24 := by rw [← sp68_add16 spFrame]; exact reclaim_hdr24_at _ w0 w1 w2 h68
  have h2 : (ptsTo (spFrame + 0x50#64) .full (leBytes128 (w1 ++ w0)) ∗ ptsToU64 ((spFrame + 0x50#64) + 16#64) .full w2) ⊢
      |==> ptsToUninit (spFrame + 0x50#64) 24 := by rw [leBytes128_pair64]; exact reclaim_hdr24_at _ w0 w1 w2 h50
  exact Entails.trans (AtomSep.sepConj_mono h1 h2) (bupd_sepConj _ _)

set_option maxHeartbeats 350000 in
private theorem enc_polys_outer_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hsp50_bnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64) (hsp68_bnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64)
    (xs : List GF16) (k physCur slotsCur : Nat) (frameR : SepProp) (rb_cur : MachineRegs)
    (hk_lt16 : k < 16) (hmax_s : xs.length * 2 ≤ maxReq)
    (hphys_s : (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) ≤ physCur)
    (hslots_s : (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) ≤ slotsCur)
    (hx19 : rb_cur.x19 = selfPtr) (hx20 : rb_cur.x20 = outPtr) (hx22 : rb_cur.x22 = baseSlicePtr)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 k) (hx24 : rb_cur.x24 = spFrame) (hx25 : rb_cur.x25 = 24#64)
    (hx26 : rb_cur.x26 = 1#64) (hx28 : rb_cur.x28 = BitVec.ofNat 64 k)
    (hx29 : rb_cur.x29 = spFrame + 0x80#64) (hsp_eq : rb_cur.sp = spFrame)
    (hcont_exit : k + 1 = 16 → ∀ rb_e : MachineRegs,
      CalleeSavedPreserved
        { rb_cur with 
          x19 := selfPtr, x20 := outPtr, x21 := rb_e.x21, x22 := baseSlicePtr, x23 := 16#64,
          x24 := spFrame, x25 := 24#64, x26 := 1#64, x27 := rb_e.x27, x28 := 16#64,
          x29 := spFrame + 0x80#64, sp := spFrame } rb_e →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
        (ctx ∗ regsOwn rb_e ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal)
    (hcont_next : k + 1 < 16 → ∀ rb_n : MachineRegs,
      d8To15 rb_n = d8To15 rb_cur →
      rb_n.x19 = selfPtr → rb_n.x20 = outPtr → rb_n.x22 = baseSlicePtr → rb_n.x23 = BitVec.ofNat 64 (k + 1) →
      rb_n.x24 = spFrame → rb_n.x25 = 24#64 → rb_n.x26 = 1#64 → rb_n.x28 = BitVec.ofNat 64 (k + 1) →
      rb_n.x29 = spFrame + 0x80#64 → rb_n.sp = spFrame →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc4)
        (ctx ∗ regsOwn rb_n ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc4)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
        ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗ Heap physCur slotsCur ∗ frameR)
      postGoal := by
  have hrb : rb_cur = 
    { rb_cur with 

      
      x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
      x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := BitVec.ofNat 64 k, x29 := spFrame + 0x80#64, sp := spFrame } := by
    cases rb_cur; dsimp only at *; subst hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx28 hx29 hsp_eq; rfl
  rw [hrb]
  have hslot_out_bnd := outer_slot_bnd24 houter_bnd hk_lt16
  have hne16 := k_ne_16_of_lt hk_lt16
  refine reaches_unpack_flatVec_in Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (gf16ListLeBytes xs)
    (by sep_cancel; exact Entails.rfl)
    fun cap_s srcBuf hhdr_s _ hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s => ?_
  have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hdiv2] at hle_s ⊢
  let hatc0 : ∀ (rb_j : MachineRegs) (wCap wPtr wLen : BitVec 64) (extraOut : SepProp),
      d8To15 rb_j = d8To15 rb_cur →
      rb_j.x19 = selfPtr → rb_j.x20 = outPtr → rb_j.x22 = baseSlicePtr → rb_j.x23 = BitVec.ofNat 64 (k + 1) →
      rb_j.x24 = spFrame → rb_j.x25 = 24#64 → rb_j.x26 = 1#64 → rb_j.x28 = BitVec.ofNat 64 (k + 1) →
      rb_j.x29 = spFrame + 0x80#64 → rb_j.sp = spFrame →
      rb_j.pstate = AtomSep.subPState (BitVec.ofNat 64 (k + 1)) 16#64 →
      ((ptsToU64 (bufPolys + BitVec.ofNat 64 (k * 24)) .full wCap ∗
        ptsToU64 ((bufPolys + BitVec.ofNat 64 (k * 24)) + 8#64) .full wPtr ∗
        ptsToU64 ((bufPolys + BitVec.ofNat 64 (k * 24)) + 16#64) .full wLen ∗ extraOut) ⊢
        SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc0)
        (ctx ∗ regsOwn rb_j ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
          ptsTo (spFrame + 0x50#64) .full (leBytes128 (wPtr ++ wCap)) ∗
          ptsToU64 ((spFrame + 0x50#64) + 16#64) .full wLen ∗
          ptsTo (spFrame + 0x68#64) .full (leBytes64 wCap ++ leBytes64 wPtr) ∗
          ptsToU64 (spFrame + 0x78#64) .full wLen ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          ptsTo (bufPolys + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (wPtr ++ wCap)) ∗
          ptsToU64 ((bufPolys + BitVec.ofNat 64 (k * 24)) + 16#64) .full wLen ∗ extraOut ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal := by
    intro rb_j wCap wPtr wLen extraOut hdj h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp_j hpst hout_bv
    have hrb_j : rb_j =
      { rb_j with
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := BitVec.ofNat 64 (k + 1),
        x24 := spFrame, x25 := 24#64, x26 := 1#64, x28 := BitVec.ofNat 64 (k + 1),
        x29 := spFrame + 0x80#64, sp := spFrame, pstate := AtomSep.subPState (BitVec.ofNat 64 (k + 1)) 16#64 } := by
      cases rb_j; dsimp only at *; subst h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp_j hpst; rfl
    rw [hrb_j]
    have hrec := reclaim_sp68_sp50 spFrame wCap wPtr wLen hsp50_bnd hsp68_bnd
    sym_branch hbeq16
    · have hk1_16 : k + 1 = 16 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbeq16)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht; exact ht
      rw [hk1_16, out_q0_split (bufPolys + BitVec.ofNat 64 (k * 24))]
      refine reaches_bupd_in hrec (by sep_rw [hout_bv]; sep_cancel; exact Entails.rfl) ?_
      exact mono_rest (hcont_exit hk1_16 _ (cs_of_d8To15 hdj)) (by sep_perm)
    · have hk1_lt : k + 1 < 16 := by
        have hne := beq_eq_false_iff_ne.mp hbeq16; by_contra hge; exact hne (by rw [show k + 1 = 16 by omega])
      rw [out_q0_split (bufPolys + BitVec.ofNat 64 (k * 24))]
      refine reaches_bupd_in hrec (by sep_rw [hout_bv]; sep_cancel; exact Entails.rfl) ?_
      exact mono_rest (hcont_next hk1_lt _ hdj rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
  sym_step; rw [bv_mul24_eq k]
  generalize hsl : baseSlicePtr + BitVec.ofNat 64 (k * 24) = srcSlot
  sym_steps; sym_branch hcbz_n
  · have hn0 : xs.length = 0 := (cap_ofNat64_eq_zero_iff (by clear hatc0 hcont_exit hcont_next; omega)).mp hcbz_n
    have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero hn0
    sym_steps; sym_branch hbne16
    · sym_step; sym_step; sym_step; sym_step
      rw [bv_mul24_eq k, k_succ_eq k]
      generalize hout : bufPolys + BitVec.ofNat 64 (k * 24) = outSlot
      sym_steps to 0xc0; rw [k_succ_eq k]; subst hsl hout
      have hsrc_f := fold_src_gf16Vec_empty Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
        hhdr_s hn0 hcap_s63 hreq_s63 hne_s hal_s hbnd_s
      have hout_f : (ptsToU64 (bufPolys + BitVec.ofNat 64 (k * 24)) .full 0#64 ∗
          ptsToU64 ((bufPolys + BitVec.ofNat 64 (k * 24)) + 8#64) .full 1#64 ∗
          ptsToU64 ((bufPolys + BitVec.ofNat 64 (k * 24)) + 16#64) .full 0#64 ∗ emp) ⊢
          SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) := by
        rw [hxs_nil, sepConj_emp]; exact fold_out_byteVec_empty Block _ hslot_out_bnd
      refine mono_rest (hatc0 _ 0#64 1#64 0#64 emp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hout_f) ?_
      try simp only [ubfm_ite_true]
      rw [hn0, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl, sp68_add16 spFrame]
      simp only [Nat.zero_mul, ↓reduceIte, Nat.sub_zero]; sep_rw [hsrc_f]; sep_perm
    · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
  · have hn_ne : xs.length ≠ 0 := fun h0 => by simp [h0] at hcbz_n
    have hcap_s_ne : cap_s ≠ 0 := by clear hatc0 hcont_exit hcont_next; omega
    obtain ⟨g0, gs_rest, hvec_eq⟩ : ∃ g0 gs_rest, xs = g0 :: gs_rest := by
      cases h : xs with | nil => exact absurd (congrArg List.length h) hn_ne | cons x rs => exact ⟨x, rs, rfl⟩
    simp only [hcap_s_ne, ↓reduceIte]
    have _hv1 := hven_d8; have _hv2 := hven_e4
    sym_steps; sym_call hshim_ok; have hcs1 := ‹CalleeSavedPreserved _ _›
    sym_steps
    rw [ubfm_ite_true, bv_lsl1_eq (by clear hatc0 hcont_exit hcont_next; omega : xs.length * 2 < 2 ^ 63)]
    have hreq_toNat := bv_lsl1_toNat (n := xs.length) (by clear hatc0 hcont_exit hcont_next; omega)
    have hreq_ne0 : xs.length * 2 ≠ 0 := by clear hatc0 hcont_exit hcont_next; omega
    simp only [hreq_ne0, ↓reduceIte] at hphys_s hslots_s
    have halloc_pre : 1 ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
        (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ maxReq ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
        allocPhys (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ physCur ∧
        allocSlots (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ slotsCur := by
      rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact ⟨by clear hatc0 hcont_exit hcont_next; omega, hmax_s, by decide,
        by clear hatc0 hcont_exit hcont_next; omega, hphys_s, hslots_s⟩
    sym_call (halloc_ok physCur slotsCur); have hcs2 := ‹CalleeSavedPreserved _ _›
    rw [hreq_toNat]; sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_pure_4th fun ⟨hne_in, _, _, hbnd_in⟩ => ?_
      let innerBuf := ptrOfNeZero hne_in
      sym_steps to 0xf8; subst hsl
      have hn_eq : xs.length = 0 + gs_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
      apply mono_rest
      · apply enc_polys_inner_loop selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame k postGoal hcode hsp_frame gs_rest g0 0
          (StackBelow spFrame stackCap ∗ ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
            ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗ ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
            ptsToUninit (spFrame + 0x50#64) 24 ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
            ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
            ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
            ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
            Block srcBuf (cap_s * 2) ∗ ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
            Block innerBuf (xs.length * 2) ∗
            Heap (physCur - allocPhys (xs.length * 2)) (slotsCur - allocSlots (xs.length * 2)) ∗ frameR)
        · clear hatc0 hcont_exit hcont_next; omega
        · clear hatc0 hcont_exit hcont_next; omega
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
          sym_steps; sym_branch hbne16
          · sym_step; sym_step; sym_step; sym_step
            rw [bv_mul24_eq k, k_succ_eq k]
            generalize hout : bufPolys + BitVec.ofNat 64 (k * 24) = outSlot
            sym_steps to 0xc0; rw [k_succ_eq k]; subst hout
            have hsrc_f := fold_src_gf16Vec_nonempty Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
              hhdr_s hcap_s_ne hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s
            have hout_f := fold_out_byteVec_nonempty Block (bufPolys + BitVec.ofNat 64 (k * 24)) innerBuf xs
              hslot_out_bnd hreq_ne0 (by clear hatc0 hcont_exit hcont_next; omega) hne_in hbnd_in
            have hd_j : d8To15 rb_loop = d8To15 rb_cur := by
              have h1 := d8To15_of_cs hcs_loop; have h2 := d8To15_of_cs hcs2; have h3 := d8To15_of_cs hcs1
              dsimp only [d8To15] at h1 h2 h3 ⊢; exact h1.trans (h2.trans h3)
            refine mono_rest (hatc0 _ (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2))
              (ptsTo innerBuf .full (gf16SerializeBe xs) ∗ Block innerBuf (xs.length * 2)) hd_j
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by refine Entails.trans (by sep_perm) hout_f)) ?_
            simp only [hreq_ne0, ↓reduceIte, Nat.zero_mul, BitVec.add_zero]
            rw [← hn_eq, ← hvec_eq]; sep_rw [hsrc_f]; sep_perm
          · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
      · rw [show ptsTo ((spFrame + 0x68#64) + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 (0 * 2)) by rw [sp68_add16]; rfl,
          ← hn_eq, hvec_eq]
        simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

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
    (hstack_cap : allocSN ≤ stackCap) (houter_bnd : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0)
    (hsp50_bnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64) (hsp68_bnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k physCur slotsCur : Nat)
      (frameR : SepProp) (rb_cur : MachineRegs),
      k + rest.length + 1 = 16 → (∀ b ∈ (xs :: rest), b.length * 2 ≤ maxReq) →
      intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ physCur →
      intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slotsCur →
      rb_cur.x19 = selfPtr → rb_cur.x20 = outPtr → rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k → rb_cur.x24 = spFrame → rb_cur.x25 = 24#64 →
      rb_cur.x26 = 1#64 → rb_cur.x28 = BitVec.ofNat 64 k → rb_cur.x29 = spFrame + 0x80#64 → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with 
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21, x22 := baseSlicePtr, x23 := 16#64,
            x24 := spFrame, x25 := 24#64, x26 := 1#64, x27 := rb_done.x27, x28 := 16#64,
            x29 := spFrame + 0x80#64, sp := spFrame } rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
            ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
            ptsToU64 (spFrame + 0x28#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
            SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full ((xs :: rest).map gf16SerializeBe) ∗
            Heap (physCur - intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)))
              (slotsCur - intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xc4)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗ ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗ Heap physCur slotsCur ∗ frameR)
        postGoal := by
  intro rest; induction rest with
  | nil =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp hdone
    simp only [List.length_nil, List.map_cons, List.map_nil, intoPbCostGen, Nat.add_zero] at hk16 hphys hslots ⊢
    refine mono_rest (enc_polys_outer_step Heap Block maxReq allocPhys allocSlots selfPtr outPtr baseSlicePtr bufPolys spFrame allocSN stackCap postGoal
        hven_d8 hven_e4 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp50_bnd hsp68_bnd
        xs k physCur slotsCur frameR rb_cur (by omega) (hmax xs (List.Mem.head _)) hphys hslots
        h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp
        (fun _ rb_e hcs_e => mono_rest (hdone rb_e hcs_e) (by simp only [Gf16VecSliceOwn, SpqrByteVecSliceOwn, List.map_cons, List.map_nil, intoPbCostGen, Nat.add_zero]; sep_perm))
        (fun hlt => by omega))
      (by simp only [Gf16VecSliceOwn, Nat.zero_add, Nat.one_mul]; sep_perm)
  | cons xs' rest' ih =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp hdone
    simp only [List.map_cons, intoPbCostGen] at hphys hslots
    have hgf : Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      change (SpqrFlatVecOwn Block 2 2 _ .full _ ∗ _) = _; rw [slot_off24_next baseSlicePtr k]
    rw [outer_split24 houter_bnd hk16, hgf]
    refine mono_rest (enc_polys_outer_step Heap Block maxReq allocPhys allocSlots selfPtr outPtr baseSlicePtr bufPolys spFrame allocSN stackCap postGoal
        hven_d8 hven_e4 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp50_bnd hsp68_bnd
        xs k physCur slotsCur
        (Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ frameR)
        rb_cur (by simp at hk16; omega) (hmax xs (List.Mem.head _)) (by omega) (by omega)
        h19 h20 h22 h23 h24 h25 h26 h28 h29 hsp
        (fun heq => by simp at hk16; omega)
        (fun _ rb_n hdn h19' h20' h22' h23' h24' h25' h26' h28' h29' hsp' =>
          mono_rest (ih xs' (k + 1)
            (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)))
            (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
              SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗ frameR)
            rb_n (by simp at hk16; omega) (fun b hb => hmax b (List.Mem.tail _ hb))
            (by simp only [List.map_cons, intoPbCostGen] at hphys ⊢; omega)
            (by simp only [List.map_cons, intoPbCostGen] at hslots ⊢; omega)
            h19' h20' h22' h23' h24' h25' h26' h28' h29' hsp' fun rb_done hcs_done =>
            mono_rest (hdone rb_done (cs_of_d8To15 ((d8To15_of_cs hcs_done).trans hdn)
              (hx19 := hcs_done.x19_eq) (hx20 := hcs_done.x20_eq) (hx22 := hcs_done.x22_eq)
              (hx23 := hcs_done.x23_eq) (hx24 := hcs_done.x24_eq) (hx25 := hcs_done.x25_eq)
              (hx26 := hcs_done.x26_eq) (hx28 := hcs_done.x28_eq) (hx29 := hcs_done.x29_eq) (hsp := hcs_done.sp_eq)))
              (by simp only [List.map_cons, intoPbCostGen, Nat.sub_sub]
                  rw [hgf, spqrByteVecSliceOwn_cons _ _ _ (gf16SerializeBe xs), slot_off24_next bufPolys k]; sep_perm))
            (by sep_perm)))
      (by simp only [List.length_cons]; sep_perm)

/-! ## 4. Outer 16-Slot `.points` Loop (`0x1cc .. 0x1c8 -> 0x270`) -/

set_option maxHeartbeats 350000 in
private theorem enc_pts_outer_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr outPtr baseSlicePtr bufPts spFrame : BitVec 64) (allocSN stackCap : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hven_1dc : pl.veneerAt polyEncoderIntoPbAtom.id 0x1dc = none)
    (hven_1e8 : pl.veneerAt polyEncoderIntoPbAtom.id 0x1e8 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap) (houter_bnd : bufPts.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0) (hsp38_bnd : (spFrame + 0x38#64).toNat + 24 ≤ 2 ^ 64)
    (xs : List GF16) (k physCur slotsCur : Nat) (frameR : SepProp) (rb_cur : MachineRegs)
    (hk_lt16 : k < 16) (hmax_s : xs.length * 2 ≤ maxReq)
    (hphys_s : (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) ≤ physCur)
    (hslots_s : (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) ≤ slotsCur)
    (hx19 : rb_cur.x19 = selfPtr) (hx20 : rb_cur.x20 = outPtr) (hx22 : rb_cur.x22 = baseSlicePtr)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 k) (hx24 : rb_cur.x24 = 24#64) (hx25 : rb_cur.x25 = 1#64)
    (hx29 : rb_cur.x29 = spFrame + 0x80#64) (hsp_eq : rb_cur.sp = spFrame)
    (hcont_exit : k + 1 = 16 → ∀ rb_e : MachineRegs,
      CalleeSavedPreserved
        { rb_cur with 
          x19 := selfPtr, x20 := outPtr, x21 := rb_e.x21, x22 := baseSlicePtr, x23 := 16#64,
          x24 := 24#64, x25 := 1#64, x26 := rb_e.x26, x27 := rb_e.x27, x28 := rb_e.x28,
          x29 := spFrame + 0x80#64, sp := spFrame } rb_e →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
        (ctx ∗ regsOwn rb_e ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x38#64) 24 ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal)
    (hcont_next : k + 1 < 16 → ∀ rb_n : MachineRegs,
      d8To15 rb_n = d8To15 rb_cur →
      rb_n.x19 = selfPtr → rb_n.x20 = outPtr → rb_n.x22 = baseSlicePtr → rb_n.x23 = BitVec.ofNat 64 (k + 1) →
      rb_n.x24 = 24#64 → rb_n.x25 = 1#64 → rb_n.x29 = spFrame + 0x80#64 → rb_n.sp = spFrame →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x1cc)
        (ctx ∗ regsOwn rb_n ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗ ptsToUninit (spFrame + 0x38#64) 24 ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x1cc)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
        ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (spFrame + 0x38#64) 24 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗ Heap physCur slotsCur ∗ frameR)
      postGoal := by
  have hrb : rb_cur = 
    { rb_cur with 

      
      x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
      x24 := 24#64, x25 := 1#64, x29 := spFrame + 0x80#64, sp := spFrame } := by
    cases rb_cur; dsimp only at *; subst hx19 hx20 hx22 hx23 hx24 hx25 hx29 hsp_eq; rfl
  rw [hrb]
  have hslot_out_bnd := outer_slot_bnd24 houter_bnd hk_lt16
  have hne16 := k_ne_16_of_lt hk_lt16
  refine reaches_unpack_flatVec_in Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (gf16ListLeBytes xs)
    (by sep_cancel; exact Entails.rfl)
    fun cap_s srcBuf hhdr_s _ hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s => ?_
  have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hdiv2] at hle_s ⊢
  let hat254 : ∀ (rb_j : MachineRegs) (wCap wPtr wLen : BitVec 64) (extraOut : SepProp),
      d8To15 rb_j = d8To15 rb_cur →
      rb_j.x19 = selfPtr → rb_j.x20 = outPtr → rb_j.x22 = baseSlicePtr → rb_j.x23 = BitVec.ofNat 64 k →
      rb_j.x24 = 24#64 → rb_j.x25 = 1#64 → rb_j.x29 = spFrame + 0x80#64 → rb_j.sp = spFrame →
      ((ptsToU64 (bufPts + BitVec.ofNat 64 (k * 24)) .full wCap ∗
        ptsToU64 ((bufPts + BitVec.ofNat 64 (k * 24)) + 8#64) .full wPtr ∗
        ptsToU64 ((bufPts + BitVec.ofNat 64 (k * 24)) + 16#64) .full wLen ∗ extraOut) ⊢
        SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x254)
        (ctx ∗ regsOwn rb_j ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsTo (spFrame + 0x38#64) .full (leBytes64 wCap ++ leBytes64 wPtr) ∗
          ptsToU64 (spFrame + 0x48#64) .full wLen ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗ extraOut ∗
          Heap (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))) ∗ frameR)
        postGoal := by
    intro rb_j wCap wPtr wLen extraOut hdj h19 h20 h22 h23 h24 h25 h29 hsp_j hout_bv
    have hrb_j : rb_j = 
      { rb_j with 

        
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
        x24 := 24#64, x25 := 1#64, x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_j; dsimp only at *; subst h19 h20 h22 h23 h24 h25 h29 hsp_j; rfl
    rw [hrb_j]; sym_steps; sym_branch hbne16
    · sym_step; sym_step; sym_step; sym_step
      rw [bv_mul24_eq k, k_succ_eq k]
      generalize hout : bufPts + BitVec.ofNat 64 (k * 24) = outSlot
      sym_steps to 0x1c8
      have hrec38 : (ptsTo (spFrame + 0x38#64) .full (leBytes64 wCap ++ leBytes64 wPtr) ∗
          ptsToU64 (spFrame + 0x48#64) .full wLen) ⊢ |==> ptsToUninit (spFrame + 0x38#64) 24 := by
        rw [← sp38_add16 spFrame]; exact reclaim_hdr24_at _ wCap wPtr wLen hsp38_bnd
      sym_branch hbeq16
      · have hk1_16 : k + 1 = 16 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbeq16)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht; exact ht
        subst hout; rw [k_succ_eq k, hk1_16, out_q0_split (bufPts + BitVec.ofNat 64 (k * 24))]
        refine reaches_bupd_in hrec38 (by sep_rw [hout_bv]; sep_cancel; exact Entails.rfl) ?_
        exact mono_rest (hcont_exit hk1_16 _ (cs_of_d8To15 hdj)) (by sep_perm)
      · have hk1_lt : k + 1 < 16 := by
          have hne := beq_eq_false_iff_ne.mp hbeq16; by_contra hge; exact hne (by rw [show k + 1 = 16 by omega])
        subst hout; rw [k_succ_eq k, out_q0_split (bufPts + BitVec.ofNat 64 (k * 24))]
        refine reaches_bupd_in hrec38 (by sep_rw [hout_bv]; sep_cancel; exact Entails.rfl) ?_
        exact mono_rest (hcont_next hk1_lt _ hdj rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
  sym_step; rw [bv_mul24_eq k]
  generalize hsl : baseSlicePtr + BitVec.ofNat 64 (k * 24) = srcSlot
  sym_steps; sym_branch hcbz_n
  · have hn0 : xs.length = 0 := (cap_ofNat64_eq_zero_iff (by clear hat254 hcont_exit hcont_next; omega)).mp hcbz_n
    have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero hn0
    sym_steps to 0x254; subst hsl
    have hsrc_f := fold_src_gf16Vec_empty Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
      hhdr_s hn0 hcap_s63 hreq_s63 hne_s hal_s hbnd_s
    have hout_f : (ptsToU64 (bufPts + BitVec.ofNat 64 (k * 24)) .full 0#64 ∗
        ptsToU64 ((bufPts + BitVec.ofNat 64 (k * 24)) + 8#64) .full 1#64 ∗
        ptsToU64 ((bufPts + BitVec.ofNat 64 (k * 24)) + 16#64) .full 0#64 ∗ emp) ⊢
        SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) := by
      rw [hxs_nil, sepConj_emp]; exact fold_out_byteVec_empty Block _ hslot_out_bnd
    refine mono_rest (hat254 _ 0#64 1#64 0#64 emp rfl rfl rfl rfl rfl rfl rfl rfl rfl hout_f) ?_
    try simp only [ubfm_ite_true]
    rw [hn0, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl, sp38_add16 spFrame]
    simp only [Nat.zero_mul, ↓reduceIte, Nat.sub_zero]; sep_rw [hsrc_f]; sep_perm
  · have hn_ne : xs.length ≠ 0 := fun h0 => by simp [h0] at hcbz_n
    have hcap_s_ne : cap_s ≠ 0 := by clear hat254 hcont_exit hcont_next; omega
    obtain ⟨g0, gs_rest, hvec_eq⟩ : ∃ g0 gs_rest, xs = g0 :: gs_rest := by
      cases h : xs with | nil => exact absurd (congrArg List.length h) hn_ne | cons x rs => exact ⟨x, rs, rfl⟩
    simp only [hcap_s_ne, ↓reduceIte]
    have _hv1 := hven_1dc; have _hv2 := hven_1e8
    sym_call hshim_ok; have hcs1 := ‹CalleeSavedPreserved _ _›
    sym_steps
    rw [ubfm_ite_true, bv_lsl1_eq (by clear hat254 hcont_exit hcont_next; omega : xs.length * 2 < 2 ^ 63)]
    have hreq_toNat := bv_lsl1_toNat (n := xs.length) (by clear hat254 hcont_exit hcont_next; omega)
    have hreq_ne0 : xs.length * 2 ≠ 0 := by clear hat254 hcont_exit hcont_next; omega
    simp only [hreq_ne0, ↓reduceIte] at hphys_s hslots_s
    have halloc_pre : 1 ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
        (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ maxReq ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (xs.length * 2)).toNat ∧
        allocPhys (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ physCur ∧
        allocSlots (BitVec.ofNat 64 (xs.length * 2)).toNat ≤ slotsCur := by
      rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact ⟨by clear hat254 hcont_exit hcont_next; omega, hmax_s, by decide,
        by clear hat254 hcont_exit hcont_next; omega, hphys_s, hslots_s⟩
    sym_call (halloc_ok physCur slotsCur); have hcs2 := ‹CalleeSavedPreserved _ _›
    rw [hreq_toNat]; sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_pure_4th fun ⟨hne_in, _, _, hbnd_in⟩ => ?_
      let innerBuf := ptrOfNeZero hne_in
      sym_steps to 0x200; subst hsl
      have hn_eq : xs.length = 0 + gs_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
      apply mono_rest
      · apply enc_pts_inner_loop selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame k postGoal hcode hsp_frame gs_rest g0 0
          (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
            ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
            ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
            ptsToU64 ((baseSlicePtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
            ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
            Block srcBuf (cap_s * 2) ∗ ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗
            Block innerBuf (xs.length * 2) ∗
            Heap (physCur - allocPhys (xs.length * 2)) (slotsCur - allocSlots (xs.length * 2)) ∗ frameR)
        · clear hat254 hcont_exit hcont_next; omega
        · clear hat254 hcont_exit hcont_next; omega
        · rw [← hn_eq]; exact hbnd_in
        · rfl
        · rfl
        · rfl
        · rfl
        · change srcBuf = srcBuf + 0#64; rw [BitVec.add_zero]
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only; rw [hn_eq, Nat.zero_add]
        · rfl
        · rfl
        · intro rb_loop hcs_loop
          have hsrc_f := fold_src_gf16Vec_nonempty Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) srcBuf cap_s xs
            hhdr_s hcap_s_ne hle_s hcap_s63 hreq_s63 hne_s hal_s hbnd_s
          have hout_f := fold_out_byteVec_nonempty Block (bufPts + BitVec.ofNat 64 (k * 24)) innerBuf xs
            hslot_out_bnd hreq_ne0 (by clear hat254 hcont_exit hcont_next; omega) hne_in hbnd_in
          have hd_j : d8To15 rb_loop = d8To15 rb_cur := by
            have h1 := d8To15_of_cs hcs_loop; have h2 := d8To15_of_cs hcs2; have h3 := d8To15_of_cs hcs1
            dsimp only [d8To15] at h1 h2 h3 ⊢; exact h1.trans (h2.trans h3)
          refine mono_rest (hat254 rb_loop (BitVec.ofNat 64 (xs.length * 2)) innerBuf (BitVec.ofNat 64 (xs.length * 2))
            (ptsTo innerBuf .full (gf16SerializeBe xs) ∗ Block innerBuf (xs.length * 2)) hd_j
            hcs_loop.x19_eq hcs_loop.x20_eq hcs_loop.x22_eq hcs_loop.x23_eq hcs_loop.x24_eq
            hcs_loop.x25_eq hcs_loop.x29_eq hcs_loop.sp_eq
            (by refine Entails.trans (by sep_perm) hout_f)) ?_
          simp only [hreq_ne0, ↓reduceIte, Nat.zero_mul, BitVec.add_zero]
          rw [← hn_eq, ← hvec_eq]; sep_rw [hsrc_f]; sep_perm
      · rw [show ptsTo ((spFrame + 0x38#64) + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (spFrame + 0x48#64) .full (BitVec.ofNat 64 (0 * 2)) by rw [sp38_add16]; rfl,
          ← hn_eq, hvec_eq]
        simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

/-- Outer 16-slot `.points` serialization loop (`0x1cc .. 0x1c8 -> 0x270`) of `PolyEncoder::into_pb`. -/
theorem enc_pts_outer_loop_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr outPtr baseSlicePtr bufPts spFrame : BitVec 64) (allocSN stackCap : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hven_1dc : pl.veneerAt polyEncoderIntoPbAtom.id 0x1dc = none)
    (hven_1e8 : pl.veneerAt polyEncoderIntoPbAtom.id 0x1e8 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap) (houter_bnd : bufPts.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0) (hsp38_bnd : (spFrame + 0x38#64).toNat + 24 ≤ 2 ^ 64) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k physCur slotsCur : Nat)
      (frameR : SepProp) (rb_cur : MachineRegs),
      k + rest.length + 1 = 16 → (∀ b ∈ (xs :: rest), b.length * 2 ≤ maxReq) →
      intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ physCur →
      intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slotsCur →
      rb_cur.x19 = selfPtr → rb_cur.x20 = outPtr → rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k → rb_cur.x24 = 24#64 → rb_cur.x25 = 1#64 →
      rb_cur.x29 = spFrame + 0x80#64 → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with 
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21, x22 := baseSlicePtr, x23 := 16#64,
            x24 := 24#64, x25 := 1#64, x26 := rb_done.x26, x27 := rb_done.x27, x28 := rb_done.x28,
            x29 := spFrame + 0x80#64, sp := spFrame } rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
            ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
            ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x38#64) 24 ∗
            Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
            SpqrByteVecSliceOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full ((xs :: rest).map gf16SerializeBe) ∗
            Heap (physCur - intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)))
              (slotsCur - intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x1cc)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (spFrame + 0x38#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗ Heap physCur slotsCur ∗ frameR)
        postGoal := by
  intro rest; induction rest with
  | nil =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots h19 h20 h22 h23 h24 h25 h29 hsp hdone
    simp only [List.length_nil, List.map_cons, List.map_nil, intoPbCostGen, Nat.add_zero] at hk16 hphys hslots ⊢
    refine mono_rest (enc_pts_outer_step Heap Block maxReq allocPhys allocSlots selfPtr outPtr baseSlicePtr bufPts spFrame allocSN stackCap postGoal
        hven_1dc hven_1e8 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp38_bnd
        xs k physCur slotsCur frameR rb_cur (by omega) (hmax xs (List.Mem.head _)) hphys hslots
        h19 h20 h22 h23 h24 h25 h29 hsp
        (fun _ rb_e hcs_e => mono_rest (hdone rb_e hcs_e) (by simp only [Gf16VecSliceOwn, SpqrByteVecSliceOwn, List.map_cons, List.map_nil, intoPbCostGen, Nat.add_zero]; sep_perm))
        (fun hlt => by omega))
      (by simp only [Gf16VecSliceOwn, Nat.zero_add, Nat.one_mul]; sep_perm)
  | cons xs' rest' ih =>
    intro xs k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots h19 h20 h22 h23 h24 h25 h29 hsp hdone
    simp only [List.map_cons, intoPbCostGen] at hphys hslots
    have hgf : Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      change (SpqrFlatVecOwn Block 2 2 _ .full _ ∗ _) = _; rw [slot_off24_next baseSlicePtr k]
    rw [outer_split24 houter_bnd hk16, hgf]
    refine mono_rest (enc_pts_outer_step Heap Block maxReq allocPhys allocSlots selfPtr outPtr baseSlicePtr bufPts spFrame allocSN stackCap postGoal
        hven_1dc hven_1e8 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp38_bnd
        xs k physCur slotsCur
        (Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ frameR)
        rb_cur (by simp at hk16; omega) (hmax xs (List.Mem.head _)) (by omega) (by omega)
        h19 h20 h22 h23 h24 h25 h29 hsp
        (fun heq => by simp at hk16; omega)
        (fun _ rb_n hdn h19' h20' h22' h23' h24' h25' h29' hsp' =>
          mono_rest (ih xs' (k + 1)
            (physCur - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)))
            (slotsCur - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)))
            (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
              SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗ frameR)
            rb_n (by simp at hk16; omega) (fun b hb => hmax b (List.Mem.tail _ hb))
            (by simp only [List.map_cons, intoPbCostGen] at hphys ⊢; omega)
            (by simp only [List.map_cons, intoPbCostGen] at hslots ⊢; omega)
            h19' h20' h22' h23' h24' h25' h29' hsp' fun rb_done hcs_done =>
            mono_rest (hdone rb_done (cs_of_d8To15 ((d8To15_of_cs hcs_done).trans hdn)
              (hx19 := hcs_done.x19_eq) (hx20 := hcs_done.x20_eq) (hx22 := hcs_done.x22_eq)
              (hx23 := hcs_done.x23_eq) (hx24 := hcs_done.x24_eq) (hx25 := hcs_done.x25_eq)
              (hx29 := hcs_done.x29_eq) (hsp := hcs_done.sp_eq)))
              (by simp only [List.map_cons, intoPbCostGen, Nat.sub_sub]
                  rw [hgf, spqrByteVecSliceOwn_cons _ _ _ (gf16SerializeBe xs), slot_off24_next bufPts k]; sep_perm))
            (by sep_perm)))
      (by simp only [List.length_cons]; sep_perm)

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase
