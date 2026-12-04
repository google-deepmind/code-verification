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
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Bisect, `compute_at` & BE-Append Helpers (`PolyDecodedMsgEvalStep`)

Proves the hardware midpoint binary search (`0x248 .. 0x26c`), the big-endian `u16` output byte
append (`0x5c0 .. 0x220`), and the `Poly::compute_at` + byte-append tail (`0x594 .. 0x220`) inside
`<PolyDecoder as Decoder>::decoded_message` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
  ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly u16ToBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes
  ptListLeBytes_length PolyOwn SpqrFlatVecOwn)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyComputeAtAtom
  hwBisectLoop ptListLeBytes_cons ptListLeBytes_append)
open LibsignalBinary.Proofs.Spqr.PolyEval (polyComputeAtVal polyComputeAtPhysNeedGen
  polyComputeAtPhysCostGen polyComputeAtSlotsCostGen)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement
  OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus d8To15 d8To15_of_cs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (u64_pair_eq ldp_pair_fst ldp_pair_snd
  bv_add_ofNat_add reaches_frame_regs)

/-! ## 1. Parametric `compute_at` Contract & Pure Bit/Slice Algebra -/

@[expose] def evalStepAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (coeffsPtr : BitVec 64) (p : Poly) (x : GF16)
    (physAvail slotsAvail evalSN : Nat) (storageInv : SepProp) : AbiSpec where
  stackNeed := evalSN
  pre := fun rb =>
    let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ A.maxReq ∧ 2 * len ≤ A.maxReq ∧
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys len ≤ physAvail ∧
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len ≤ slotsAvail⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ storageInv ∗ A.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ storageInv ∗
    A.Heap (physAvail - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund len)
      (slotsAvail - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len)

@[local simp] theorem evalStepAbiSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (cP : BitVec 64) (p : Poly) (x : GF16)
    (pA sA eSN : Nat) (sI : SepProp) :
    (evalStepAbiSpec A cP p x pA sA eSN sI).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] theorem evalStepAbiSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (cP : BitVec 64) (p : Poly) (x : GF16)
    (pA sA eSN : Nat) (sI : SepProp) :
    (evalStepAbiSpec A cP p x pA sA eSN sI).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem zeroExtend32_u16_lt_eq (a b : BitVec 16) :
    (BitVec.setWidth 32 a < BitVec.setWidth 32 b) ↔ a.toNat < b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]

theorem umaddl24_eq (base : BitVec 64) {poly : Nat} (hp : poly < 16) :
    base + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 poly)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) =
    base + BitVec.ofNat 64 (poly * 24) := by
  congr 1; revert poly hp; decide

theorem lsr4_w32_trunc16 (idx : Nat) :
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 idx)) >>> 4)).truncate 16 =
      BitVec.ofNat 16 (idx / 16) := by
  rw [show idx / 16 = idx >>> 4 by rw [Nat.shiftRight_eq_div_pow]]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem lsr4_x64_trunc16 (idx : Nat) :
    ((BitVec.ofNat 64 idx) >>> 4).truncate 16 = BitVec.ofNat 16 (idx / 16) := by
  rw [show idx / 16 = idx >>> 4 by rw [Nat.shiftRight_eq_div_pow]]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem lsr8_w32_u16_trunc8 (v : BitVec 16) :
    (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 v)) >>> 8)).truncate 8 =
      (v >>> 8).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem zext64_u16_trunc8 (v : BitVec 16) :
    (BitVec.zeroExtend 64 v).truncate 8 = v.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem mov_w_trunc8 {w0 : BitVec 64} {v : BitVec 16} (hw : w0.truncate 16 = v) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 w0)))).truncate 8 = v.setWidth 8 := by
  rw [← hw, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem ubfx_8_8_trunc8 {w0 : BitVec 64} {v : BitVec 16} (hw : w0.truncate 16 = v) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 w0) >>> 8 &&&
       BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)))).truncate 8 =
      (v >>> 8).setWidth 8 := by
  rw [← hw, show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 from rfl]
  have h255 : ∀ j < 8, (255#64).getLsbD j = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h255 k hk, Bool.and_true]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

theorem ptsTo_pt_focus (bufPtr : BitVec 64) (dq : Dfrac) (vec : List Pt) (idx : Nat)
    (hidx : idx < vec.length) (hbnd : vec.length * 4 ≤ 2 ^ 64) :
    ptsTo bufPtr dq (ptListLeBytes vec) =
      (ptsTo bufPtr dq (ptListLeBytes (vec.take idx)) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (idx * 4)) dq (vec[idx]'hidx).x.value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (idx * 4 + 2)) dq (vec[idx]'hidx).y.value ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((idx + 1) * 4)) dq (ptListLeBytes (vec.drop (idx + 1)))) := by
  have hpre_len : (ptListLeBytes (vec.take idx)).length = idx * 4 := by
    rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hidx)]
  have hsuf_len : (ptListLeBytes (vec.drop (idx + 1))).length = (vec.length - (idx + 1)) * 4 := by
    rw [ptListLeBytes_length, List.length_drop]
  have hget : ptListLeBytes vec =
      (ptListLeBytes (vec.take idx) ++
        (leBytes16 (vec[idx]'hidx).x.value ++ leBytes16 (vec[idx]'hidx).y.value)) ++
        ptListLeBytes (vec.drop (idx + 1)) := by
    conv => lhs; rw [← List.take_append_drop idx vec, List.drop_eq_getElem_cons hidx]
    rw [ptListLeBytes_append, ptListLeBytes_cons]
    simp only [List.append_assoc]
  rw [hget]
  have h1 := ptsTo_append (addr := bufPtr) (dq := dq)
    (bs1 := ptListLeBytes (vec.take idx) ++
      (leBytes16 (vec[idx]'hidx).x.value ++ leBytes16 (vec[idx]'hidx).y.value))
    (bs2 := ptListLeBytes (vec.drop (idx + 1))) (by simp [hpre_len, hsuf_len]; omega)
  have h2 := ptsTo_append (addr := bufPtr) (dq := dq)
    (bs1 := ptListLeBytes (vec.take idx))
    (bs2 := leBytes16 (vec[idx]'hidx).x.value ++ leBytes16 (vec[idx]'hidx).y.value)
    (by simp [hpre_len]; omega)
  have h3 := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (idx * 4)) (dq := dq)
    (bs1 := leBytes16 (vec[idx]'hidx).x.value) (bs2 := leBytes16 (vec[idx]'hidx).y.value)
    (by simp [Arm64.leBytes16])
  have hlen_pre4 : (ptListLeBytes (vec.take idx) ++
      (leBytes16 (vec[idx]'hidx).x.value ++ leBytes16 (vec[idx]'hidx).y.value)).length =
      (idx + 1) * 4 := by simp [hpre_len]; omega
  rw [h1, hlen_pre4, h2, hpre_len, h3]
  simp only [ptsToU16, show BitVec.ofNat 64 (leBytes16 _).length = 2#64 from rfl,
    bv_add_ofNat_add, sepConj_assoc]

/-! ## 2. Hardware Midpoint Binary Search (`0x248 .. 0x26c`) -/

theorem decoded_msg_bisect_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb0 : MachineRegs)
    (bufPtr : BitVec 64) (dqDec : Dfrac) (vec : List Pt) (targetX : BitVec 16)
    (rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hvec_bnd : vec.length * 4 < 2 ^ 64) :
    ∀ (size base : Nat) (rb_cur : MachineRegs),
      1 < size → base + size ≤ vec.length →
      rb_cur.x8 = bufPtr →
      rb_cur.x9.truncate 16 = targetX →
      rb_cur.x10 = BitVec.ofNat 64 size →
      rb_cur.x11 = BitVec.ofNat 64 base →
      d8To15 rb_cur = d8To15 rb0 →
      (∀ rb_done : MachineRegs,
        rb_done.x0 = rb_cur.x0 →
        rb_done.x8 = bufPtr →
        rb_done.x9 = rb_cur.x9 →
        rb_done.x11 = BitVec.ofNat 64 (hwBisectLoop vec targetX base size) →
        rb_done.x19 = rb_cur.x19 → rb_done.x20 = rb_cur.x20 →
        rb_done.x21 = rb_cur.x21 → rb_done.x22 = rb_cur.x22 →
        rb_done.x23 = rb_cur.x23 → rb_done.x24 = rb_cur.x24 →
        rb_done.x25 = rb_cur.x25 → rb_done.x26 = rb_cur.x26 →
        rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp →
        d8To15 rb_done = d8To15 rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x26c)
          (ctx ∗ regsOwn rb_done ∗ (ptsTo bufPtr dqDec (ptListLeBytes vec) ∗ rest))
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x248)
        (ctx ∗ regsOwn rb_cur ∗ (ptsTo bufPtr dqDec (ptListLeBytes vec) ∗ rest))
        postGoal := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base rb_cur h1 hbnd hx8 hx9 hx10 hx11 hd8 hdone
    have hrb_eq : rb_cur = { rb_cur with
        x8 := bufPtr, x10 := BitVec.ofNat 64 size, x11 := BitVec.ofNat 64 base } := by
      clear ih hd8 hdone hx9
      cases rb_cur; dsimp only at hx8 hx10 hx11; subst hx8 hx10 hx11; rfl
    set half := size / 2
    set mid := base + half
    set size' := size - half
    have hsz'_lt : size' < size := by omega
    have hmid_lt : mid < vec.length := by omega
    have hsplit_pts := ptsTo_pt_focus bufPtr dqDec vec mid hmid_lt (by omega)
    have hlsr : (BitVec.ofNat 64 size) >>> 1 = BitVec.ofNat 64 half := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : size < 2 ^ 64), Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : half < 2 ^ 64)]
    have hadd_mid : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by
      rw [← BitVec.ofNat_add, show half + base = mid by omega]
    have hsub_sz : BitVec.ofNat 64 size - BitVec.ofNat 64 half = BitVec.ofNat 64 size' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlsl2 : (BitVec.ofNat 64 mid) <<< 2 = BitVec.ofNat 64 (mid * 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64), Nat.shiftLeft_eq,
        show mid * 2 ^ 2 = mid * 4 by omega, Nat.mod_eq_of_lt (by omega : mid * 4 < 2 ^ 64)]
    have hbisect_step : hwBisectLoop vec targetX base size =
        hwBisectLoop vec targetX
          (if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid) size' := by
      (conv_lhs => unfold hwBisectLoop)
      have hgetD_mid : vec.getD (base + size / 2) default = vec[mid]'hmid_lt := by
        change vec.getD mid default = _; simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      simp only [h1, ↓reduceDIte]; rw [hgetD_mid]
    set base' := if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid
    have hx11_eq :
        (if decide (BitVec.zeroExtend 32 targetX < BitVec.zeroExtend 32 (vec[mid]'hmid_lt).x.value) = true
         then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 base' := by
      simp only [zeroExtend32_u16_lt_eq]; dsimp only [base']
      by_cases hgt : targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat <;> simp [hgt]
    have hbnd' : base' + size' ≤ vec.length := by dsimp only [base']; split <;> omega
    rw [hrb_eq, hsplit_pts]; clear hrb_eq
    sym_steps to 0x258
    rw [hlsr, hadd_mid, hsub_sz, hlsl2]
    sym_steps
    rw [hx9, hx11_eq]
    sym_branch hbr_hi
    · have hsz'_gt1 : 1 < size' := by
        have hlt_bv : 1#64 < BitVec.ofNat 64 size' := by simpa using hbr_hi
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hlt_bv; omega
      refine reaches_frame_regs
        (by rw [hsplit_pts]; sep_perm)
        (ih size' hsz'_lt base' _ hsz'_gt1 hbnd' rfl hx9 rfl rfl hd8
          (fun rb_d hx0d hx8d hx9d hx11d h19d h20d h21d h22d h23d h24d h25d h26d h29d hspd hd8d => by
            rw [← hbisect_step] at hx11d
            exact hdone rb_d hx0d hx8d hx9d hx11d h19d h20d h21d h22d h23d h24d h25d h26d h29d hspd hd8d))
    · have hsz'_eq1 : size' = 1 := by
        have hnlt : ¬ (1#64 < BitVec.ofNat 64 size') := by simpa using hbr_hi
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hnlt; omega
      have hbisect_end : hwBisectLoop vec targetX base size = base' := by
        rw [hbisect_step, hsz'_eq1]; unfold hwBisectLoop; simp
      refine reaches_frame_regs ?_
        (hdone _ rfl rfl rfl (by dsimp only; rw [hbisect_end])
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8)
      rw [hsplit_pts]; sep_perm

/-! ## 3. Big-Endian `u16` Byte Append (`0x5c0 .. 0x220`) & `compute_at` Step (`0x594 .. 0x220`) -/

set_option maxHeartbeats 350000 in
/-- Appends `u16ToBeBytes yVal` to `out` (`0x5c0 .. 0x220`) and branches to `0x608` or `0x224`. -/
theorem decoded_msg_push_be_from_5c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb_cur : MachineRegs) (selfPtr outBufPtr : BitVec 64)
    (idx decPtsNeeded : Nat) (yVal : BitVec 16) (out : List (BitVec 8))
    (rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hidx_lt : idx < decPtsNeeded) (hreq : 2 * decPtsNeeded ≤ MAX_MALLOC_REQ)
    (hout_bnd : outBufPtr.toNat + 2 * decPtsNeeded ≤ 2 ^ 64)
    (hout_len : out.length = 2 * idx)
    (hx19 : rb_cur.x19.truncate 8 = (yVal >>> 8).setWidth 8)
    (hx20 : rb_cur.x20 = selfPtr)
    (hx21 : rb_cur.x21.truncate 8 = yVal.setWidth 8)
    (hx22 : rb_cur.x22 = BitVec.ofNat 64 idx)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 (2 * idx))
    (hx24 : rb_cur.x24 = BitVec.ofNat 64 decPtsNeeded)
    (hx25 : rb_cur.x25 = 24#64)
    (hx26 : rb_cur.x26 = (rb0.sp - 720#64) + 0x78#64)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0)
    (h_more : idx + 1 < decPtsNeeded → ∀ rb_next : MachineRegs,
      rb_next.x20 = selfPtr →
      rb_next.x22 = BitVec.ofNat 64 (idx + 1) →
      rb_next.x23 = BitVec.ofNat 64 (2 * (idx + 1)) →
      rb_next.x24 = BitVec.ofNat 64 decPtsNeeded →
      rb_next.x25 = 24#64 →
      rb_next.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_next.x29 = rb0.sp - 96#64 → rb_next.sp = rb0.sp - 720#64 →
      d8To15 rb_next = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
        (ctx ∗ regsOwn rb_next ∗
          (ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
            ptsTo outBufPtr .full (out ++ u16ToBeBytes yVal) ∗
            ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * (idx + 1)))
              (2 * (decPtsNeeded - (idx + 1))) ∗ rest))
        postGoal)
    (h_done : idx + 1 = decPtsNeeded → ∀ rb_end : MachineRegs,
      rb_end.x29 = rb0.sp - 96#64 → rb_end.sp = rb0.sp - 720#64 →
      d8To15 rb_end = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x608)
        (ctx ∗ regsOwn rb_end ∗
          (ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
            ptsTo outBufPtr .full (out ++ u16ToBeBytes yVal) ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x5c0)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
          ptsTo outBufPtr .full out ∗
          ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (decPtsNeeded - idx)) ∗ rest))
      postGoal := by
  have hrb_eq : rb_cur = { rb_cur with
      x20 := selfPtr, x22 := BitVec.ofNat 64 idx, x23 := BitVec.ofNat 64 (2 * idx),
      x24 := BitVec.ofNat 64 decPtsNeeded, x25 := 24#64,
      x26 := (rb0.sp - 720#64) + 0x78#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 h_more h_done hx19 hx21
    cases rb_cur; dsimp only at hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp
    subst hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp; rfl
  have hreq63 : 2 * decPtsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hreq; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have hun_split :
      ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (decPtsNeeded - idx)) =
      (ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) 1 ∗
        ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx + 1)) 1 ∗
        ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * (idx + 1)))
          (2 * (decPtsNeeded - (idx + 1)))) := by
    rw [show 2 * (decPtsNeeded - idx) = 1 + (1 + 2 * (decPtsNeeded - (idx + 1))) by omega,
      ptsToUninit_add (by omega), bv_add_ofNat_add,
      ptsToUninit_add (by omega), bv_add_ofNat_add,
      show 2 * idx + 1 + 1 = 2 * (idx + 1) by omega]
  have hadd_2i1 : BitVec.ofNat 64 (2 * idx) + 1#64 = BitVec.ofNat 64 (2 * idx + 1) := by
    rw [← BitVec.ofNat_add]
  have hne_cap1 : BitVec.ofNat 64 (2 * idx + 1) ≠ BitVec.ofNat 64 (2 * decPtsNeeded) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hadd_i1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by rw [← BitVec.ofNat_add]
  have hadd_2i2 : BitVec.ofNat 64 (2 * idx) + 2#64 = BitVec.ofNat 64 (2 * (idx + 1)) := by
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 2 * idx + 2 = 2 * (idx + 1) by omega]
  have hout_join :
      (ptsTo outBufPtr .full out ∗
        ptsTo (outBufPtr + BitVec.ofNat 64 (2 * idx)) .full [(yVal >>> 8).setWidth 8] ∗
        ptsTo (outBufPtr + BitVec.ofNat 64 (2 * idx + 1)) .full [yVal.setWidth 8]) =
      ptsTo outBufPtr .full (out ++ u16ToBeBytes yVal) := by
    dsimp only [u16ToBeBytes]
    have h1 := ptsTo_append (addr := outBufPtr) (dq := .full)
      (bs1 := out) (bs2 := [(yVal >>> 8).setWidth 8, yVal.setWidth 8]) (by simp [hout_len]; omega)
    have h2 := ptsTo_append (addr := outBufPtr + BitVec.ofNat 64 (2 * idx)) (dq := .full)
      (bs1 := [(yVal >>> 8).setWidth 8]) (bs2 := [yVal.setWidth 8]) (by simp)
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h2
    rw [h1, hout_len, h2, bv_add_ofNat_add]
  rw [hrb_eq, hun_split]; clear hrb_eq
  sym_steps to 0x5c8
  rw [hx19]
  sym_steps to 0x5d0
  rw [hadd_2i1]
  sym_steps; sym_branch hbr_ne208
  · sym_steps to 0x214
    rw [hadd_i1, hadd_2i2]
    sym_steps to 0x21c
    rw [hx21]
    sym_steps; sym_branch hbr_eq608
    · have hi_end : idx + 1 = decPtsNeeded := by
        have hb : BitVec.ofNat 64 (idx + 1) = BitVec.ofNat 64 decPtsNeeded := by simpa using hbr_eq608
        have ht := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      refine reaches_frame_regs ?_ (h_done hi_end _ rfl rfl hd8)
      rw [show 2 * (decPtsNeeded - (idx + 1)) = 0 by omega, Carbon.ptsToUninit_zero]
      sep_rw [hout_join]; sep_perm
    · have hi_more : idx + 1 < decPtsNeeded := by
        have hneb : BitVec.ofNat 64 (idx + 1) ≠ BitVec.ofNat 64 decPtsNeeded := by simpa using hbr_eq608
        by_contra hge
        exact hneb (by rw [show idx + 1 = decPtsNeeded by omega])
      refine reaches_frame_regs ?_
        (h_more hi_more _ rfl rfl rfl rfl rfl rfl rfl rfl hd8)
      sep_rw [hout_join]; sep_perm
  · exact False.elim (hne_cap1 (by simpa using hbr_ne208))

theorem with_optPolyOwn_some {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64) (p : Poly)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ OptPolyOwn block slotPtr (some p) ∗ frame)
    (hk : ∀ (cap : Nat) (coeffsPtr : BitVec 64),
      (slotPtr.toNat + 24 ≤ 2 ^ 64 ∧
        (gf16ListLeBytes p.coefficients).length = (gf16ListLeBytes p.coefficients).length / 2 * 2 ∧
        (gf16ListLeBytes p.coefficients).length / 2 ≤ cap ∧
        cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧ coeffsPtr ≠ 0#64 ∧
        coeffsPtr.toNat % 2 = 0 ∧ coeffsPtr.toNat + cap * 2 ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full coeffsPtr ∗
          ptsToU64 (slotPtr + 16#64) .full
            (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2)) ∗
          (if cap = 0 then Carbon.emp
           else ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗
             ptsToUninit (coeffsPtr + BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2 * 2))
               ((cap - (gf16ListLeBytes p.coefficients).length / 2) * 2) ∗
             block coeffsPtr (cap * 2)) ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre (P' := OptPolyOwn block slotPtr (some p) ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
  simp only [↓reduceIte]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun coeffsPtr => ?_
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hpure => ?_
  have hdrop : (⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (gf16ListLeBytes p.coefficients).length = (gf16ListLeBytes p.coefficients).length / 2 * 2 ∧
      (gf16ListLeBytes p.coefficients).length / 2 ≤ cap ∧
      cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧ coeffsPtr ≠ 0#64 ∧
      coeffsPtr.toNat % 2 = 0 ∧ coeffsPtr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
      ptsToU64 slotPtr .full (BitVec.ofNat 64 cap)) ⊢
      ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk cap coeffsPtr hpure)

set_option maxHeartbeats 350000 in
/-- Evaluates `polys[poly]` at `GF16.new (BitVec.ofNat 16 (idx / 16))` (`0x594 .. 0x220`) and appends BE bytes. -/
theorem decoded_msg_eval_and_push_from_594 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (selfPtr outBufPtr : BitVec 64)
    (idx decPtsNeeded : Nat) (p : Poly) (polys : List (Option Poly)) (out : List (BitVec 8))
    (physCur slotsCur stackRem evalSN : Nat) (storageInv rest : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (heval_ok : ∀ coeffsPtr,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec A coeffsPtr p (GF16.new (BitVec.ofNat 16 (idx / 16)))
          physCur slotsCur evalSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_eval : evalSN ≤ stackRem)
    (hidx_lt : idx < decPtsNeeded) (hreq : 2 * decPtsNeeded ≤ MAX_MALLOC_REQ)
    (hout_bnd : outBufPtr.toNat + 2 * decPtsNeeded ≤ 2 ^ 64)
    (hout_len : out.length = 2 * idx)
    (hpl16 : polys.length = 16)
    (h78_bnd : ((rb0.sp - 720#64) + 0x78#64).toNat + 16 * 24 ≤ 2 ^ 64)
    (hp_get : polys.getD (idx % 16) none = some p)
    (hmax8 : 8 ≤ A.maxReq) (hp_req : 2 * p.coefficients.length ≤ A.maxReq)
    (hphys_ev : polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys p.coefficients.length ≤ physCur)
    (hslots_ev : polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length ≤ slotsCur)
    (hx19 : rb_cur.x19 = ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 ((idx % 16) * 24))
    (hx20 : rb_cur.x20 = selfPtr)
    (hx22 : rb_cur.x22 = BitVec.ofNat 64 idx)
    (hx24 : rb_cur.x24 = BitVec.ofNat 64 decPtsNeeded)
    (hx25 : rb_cur.x25 = 24#64)
    (hx26 : rb_cur.x26 = (rb0.sp - 720#64) + 0x78#64)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0)
    (h_more : idx + 1 < decPtsNeeded → ∀ rb_next : MachineRegs,
      rb_next.x20 = selfPtr →
      rb_next.x22 = BitVec.ofNat 64 (idx + 1) →
      rb_next.x23 = BitVec.ofNat 64 (2 * (idx + 1)) →
      rb_next.x24 = BitVec.ofNat 64 decPtsNeeded →
      rb_next.x25 = 24#64 →
      rb_next.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_next.x29 = rb0.sp - 96#64 → rb_next.sp = rb0.sp - 720#64 →
      d8To15 rb_next = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
        (ctx ∗ regsOwn rb_next ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            OptPolySliceOwn A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
            ptsTo outBufPtr .full
              (out ++ u16ToBeBytes (polyComputeAtVal p (GF16.new (BitVec.ofNat 16 (idx / 16)))).value) ∗
            ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * (idx + 1)))
              (2 * (decPtsNeeded - (idx + 1))) ∗
            storageInv ∗
            A.Heap (physCur - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length)
              (slotsCur - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length) ∗ rest))
        postGoal)
    (h_done : idx + 1 = decPtsNeeded → ∀ rb_end : MachineRegs,
      rb_end.x29 = rb0.sp - 96#64 → rb_end.sp = rb0.sp - 720#64 →
      d8To15 rb_end = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x608)
        (ctx ∗ regsOwn rb_end ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            OptPolySliceOwn A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
            ptsTo outBufPtr .full
              (out ++ u16ToBeBytes (polyComputeAtVal p (GF16.new (BitVec.ofNat 16 (idx / 16)))).value) ∗
            storageInv ∗
            A.Heap (physCur - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length)
              (slotsCur - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length) ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x594)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          OptPolySliceOwn A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * decPtsNeeded)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
          ptsTo outBufPtr .full out ∗
          ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (decPtsNeeded - idx)) ∗
          storageInv ∗ A.Heap physCur slotsCur ∗ rest))
      postGoal := by
  let poly := idx % 16
  let slotPtr := ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)
  have hpoly16 : poly < 16 := Nat.mod_lt idx (by decide)
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have _hven59c := hpl.ven_decoded_msg 0x59c (by decide)
  have hrb_eq : rb_cur = { rb_cur with
      x19 := slotPtr, x20 := selfPtr, x22 := BitVec.ofNat 64 idx,
      x24 := BitVec.ofNat 64 decPtsNeeded, x25 := 24#64,
      x26 := (rb0.sp - 720#64) + 0x78#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 h_more h_done; dsimp only [slotPtr, poly] at hx19 ⊢; cases rb_cur
    dsimp only at hx19 hx20 hx22 hx24 hx25 hx26 hx29 hsp
    subst hx19 hx20 hx22 hx24 hx25 hx26 hx29 hsp; rfl
  have hpl_foc := optPolySliceOwn_focus A.Block polys ((rb0.sp - 720#64) + 0x78#64) poly
    (by omega) (by rw [hpl16]; exact h78_bnd)
  rw [hp_get] at hpl_foc
  rw [hrb_eq, hpl_foc]; clear hrb_eq
  refine with_optPolyOwn_some A.Block slotPtr p (by dsimp only [slotPtr, poly]; sep_cancel; exact Entails.rfl)
    fun cap coeffsPtr hpure_flat => ?_
  have ⟨_, _, hle_cap, _, _, _, _, hc_bnd⟩ := hpure_flat
  have hlen_div : (gf16ListLeBytes p.coefficients).length / 2 = p.coefficients.length := by
    rw [gf16ListLeBytes_length]; omega
  have hpair_slot :
      (ptsToU64 (slotPtr + 8#64) .full coeffsPtr ∗
        ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2))) =
      ptsTo (slotPtr + 8#64) .full
        (leBytes64 coeffsPtr ++ leBytes64 (BitVec.ofNat 64 p.coefficients.length)) := by
    rw [hlen_div, u64_pair_eq, show (slotPtr + 8#64) + 8#64 = slotPtr + 16#64 by
      dsimp only [slotPtr]; rw [bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]]
  have hrepack_poly :
      (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (slotPtr + 8#64) .full
          (leBytes64 coeffsPtr ++ leBytes64 (BitVec.ofNat 64 p.coefficients.length)) ∗
        ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗
        (if cap = 0 then Carbon.emp
         else ptsToUninit (coeffsPtr + BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2 * 2))
           ((cap - (gf16ListLeBytes p.coefficients).length / 2) * 2) ∗ A.Block coeffsPtr (cap * 2))) ⊢
      OptPolyOwn A.Block slotPtr (some p) := by
    rw [← hpair_slot]
    unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ coeffsPtr)
    refine pure_sepConj_intro_left hpure_flat ?_
    by_cases hc0 : cap = 0
    · subst hc0
      have hp_nil : p.coefficients = [] := by
        rw [hlen_div] at hle_cap
        exact List.eq_nil_of_length_eq_zero (by omega)
      simp only [↓reduceIte, hp_nil, gf16ListLeBytes]; sep_perm
    · simp only [hc0, ↓reduceIte]; sep_perm
  have hsplit_cap :
      (if cap = 0 then Carbon.emp
       else ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗
         ptsToUninit (coeffsPtr + BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2 * 2))
           ((cap - (gf16ListLeBytes p.coefficients).length / 2) * 2) ∗ A.Block coeffsPtr (cap * 2)) =
      (ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗
        (if cap = 0 then Carbon.emp
         else ptsToUninit (coeffsPtr + BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2 * 2))
           ((cap - (gf16ListLeBytes p.coefficients).length / 2) * 2) ∗ A.Block coeffsPtr (cap * 2))) := by
    by_cases hc0 : cap = 0
    · subst hc0
      have hp_nil : p.coefficients = [] := by
        rw [hlen_div] at hle_cap
        exact List.eq_nil_of_length_eq_zero (by omega)
      simp [hp_nil, gf16ListLeBytes, Carbon.ptsTo_nil]
    · simp [hc0]
  rw [hsplit_cap]
  sep_rw [hpair_slot]
  sym_steps to 0x59c
  try simp only [ldp_pair_fst, ldp_pair_snd]
  have hx2_ev : ((BitVec.ofNat 64 idx) >>> 4).truncate 16 =
      (GF16.new (BitVec.ofNat 16 (idx / 16))).value := lsr4_x64_trunc16 idx
  have hpure_ev : coeffsPtr.toNat + 2 * p.coefficients.length ≤ 2 ^ 64 ∧
      8 ≤ A.maxReq ∧ 2 * p.coefficients.length ≤ A.maxReq ∧
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys p.coefficients.length ≤ physCur ∧
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length ≤ slotsCur := by
    rw [hlen_div] at hle_cap
    exact ⟨by omega, hmax8, hp_req, hphys_ev, hslots_ev⟩
  sym_call (heval_ok coeffsPtr)
  have hcs_ev := ‹CalleeSavedPreserved _ _›
  have hd_ev := (d8To15_of_cs hcs_ev).trans hd8
  refine reaches_pure_4th fun hy_ret => ?_
  have hreq63 : 2 * decPtsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hreq; omega
  have hne_cap : BitVec.ofNat 64 (2 * idx) ≠ BitVec.ofNat 64 (2 * decPtsNeeded) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  sym_steps; sym_branch hbr_ne5c0
  · have hx21_be := mov_w_trunc8 hy_ret
    have hx19_be := ubfx_8_8_trunc8 hy_ret
    let pushRest : SepProp :=
      StackBelow (rb0.sp - 720#64) stackRem ∗
      OptPolySliceOwn A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
      storageInv ∗
      A.Heap (physCur - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length)
        (slotsCur - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length) ∗ rest
    refine reaches_frame_regs
      (by sep_rw [hrepack_poly, ← hpl_foc]; dsimp only [pushRest]; sep_perm)
      (decoded_msg_push_be_from_5c0 rb0 _ selfPtr outBufPtr idx decPtsNeeded
        (polyComputeAtVal p (GF16.new (BitVec.ofNat 16 (idx / 16)))).value out pushRest postGoal
        hcode hsp0_align hsp0_bnd hidx_lt hreq hout_bnd hout_len
        hx19_be rfl hx21_be rfl rfl rfl rfl rfl rfl rfl hd_ev
        (fun hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n => by
          refine reaches_frame_regs (by dsimp only [pushRest]; sep_perm)
            (h_more hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n))
        (fun hi_end rb_e h29e hspe hd8e => by
          refine reaches_frame_regs (by dsimp only [pushRest]; sep_perm)
            (h_done hi_end rb_e h29e hspe hd8e)))
  · exact False.elim (hne_cap (by simpa using hbr_ne5c0))

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep
