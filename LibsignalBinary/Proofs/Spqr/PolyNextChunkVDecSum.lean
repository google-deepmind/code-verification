/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.CpuCheck
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` V5 Lagrange Sum & Slot Writeback (`B98..B99`, `B104..B145`)

Proves:
- `v5_slot_writeback_140` (`B140..B145 → B35 / B146`): frees the dummy 1-element staging `Poly`
  at `ab 0 + 480 + 24*j`, writes the new `PolyOwn`, optionally frees `ptPtr`, and branches to
  `B35` (`j + 1 < 16`) or `B146` (`j + 1 = 16`).
- `v5_empty_sum_98` (`B98..B99 → B140`): empty-point (`n = 0`) `Poly.zero` path.
- `v5_lagrange_sum_104` (`B104..B139 → B140`): clones each basis row, multiplies by `ys[k]` via
  `PMULL` + `REDUCE_BYTES` (`B109..B125`), XOR-accumulates into `sum` (`B127..B132`), frees the
  temporary row and all basis rows (`B105`, `B134..B139`), and joins `v5_slot_writeback_140`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim sepExists_intro pers_dup
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open ProofLib.V4 (Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx)
open ProofLib.Arm64.V5 (
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder parallelMult)
open CryptoVerification.LibsignalSpqrV1.reduce (polyReduce reduceByteEntry)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  storageAtom initAtom forceVtableAtom accelFlagByte_hw SpqrCpuStorageReadyAt
  spqrWritableInit_unpack
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv SpqrOnceStorageAt SpqrCpuStorageHwReady
  spqrOnceStorageInv_of_ready spqrCpuStorageReadyAt_hw
  mul2UnreducedOut polyReduce_polyMul_comm lsr56_unred_eq lsr32_unred_eq trunc32_unred_eq
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom roData_reduceBytes_entry)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  completeBasisPolys completeBasisPolys_lengths fromCompletePointsVal fromCompletePointsVal_length
  addAssignCoeffs_length_eq parallelMult_length enumeratePts_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnProg pnExt pnCtx pnRetPost pnSymAddr pnRegsOfGpr
  pnExt_alloc pnExt_dealloc pnExt_noAlloc pnExt_once pnExt_memcpy pnExt_mul2
  SimdRegsOk simdRegsOk_of_preserveLow64 DummyPoly1Own OptPtVecBlock
  polySliceOwn_focus
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  basisMaxPhysCost basisMaxSlotsCost lagrangeSumPhysCost lagrangeSumSlotsCost BasisDoneCont
  ptsTo_weaken_uninit ptsToU64_weaken_uninit ptsToU64_3_weaken_uninit polyOwn_of_exact
)
open LibsignalBinary.Generated.Spqr (cst16_off250Atom cst16_off260Atom cst16_off270Atom)

/-! ## 1. Pure List, BitVec, Atomic Load & Fast External Call Helpers -/

private theorem gf16ListLeBytes_append (xs ys : List GF16) :
    gf16ListLeBytes (xs ++ ys) = gf16ListLeBytes xs ++ gf16ListLeBytes ys := by
  simp [gf16ListLeBytes]

private theorem ptsTo_u128_pair64 (addr w0 w1 : BitVec 64) :
    ptsToU128 addr .full (w1 ++ w0) = (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  have hb : leBytes128 (w1 ++ w0) = leBytes64 w0 ++ leBytes64 w1 := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro b hb
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
       simp [show b < 64 by omega, show 8 + b < 64 by omega, show 16 + b < 64 by omega,
         show 24 + b < 64 by omega, show 32 + b < 64 by omega, show 40 + b < 64 by omega,
         show 48 + b < 64 by omega, show 56 + b < 64 by omega,
         show ¬ (64 + b < 64) by omega, show ¬ (64 + (8 + b) < 64) by omega,
         show ¬ (64 + (16 + b) < 64) by omega, show ¬ (64 + (24 + b) < 64) by omega,
         show ¬ (64 + (32 + b) < 64) by omega, show ¬ (64 + (40 + b) < 64) by omega,
         show ¬ (64 + (48 + b) < 64) by omega, show ¬ (64 + (56 + b) < 64) by omega])
  unfold ptsToU128 ptsToU64; rw [hb, ptsTo_append (by simp), show (leBytes64 w0).length = 8 by simp]

private theorem ptsTo_gf16_focus (base : BitVec 64) (cs : List GF16) {i : Nat}
    (hi : i < cs.length) (hbnd : cs.length ≤ 65536) :
    ptsTo base .full (gf16ListLeBytes cs) =
      (ptsTo base .full (gf16ListLeBytes (cs.take i)) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * i)) .full (cs[i]'hi).value ∗
       ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (cs.drop (i + 1)))) := by
  have hsp : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i cs]
    rw [List.drop_eq_getElem_cons hi, List.append_assoc]; rfl
  conv_lhs => rw [hsp, List.append_assoc, gf16ListLeBytes_append,
    ptsTo_append (by simp [gf16ListLeBytes_length]; omega)]
  rw [gf16ListLeBytes_length, List.length_take_of_le (by omega), show i * 2 = 2 * i by omega]
  congr 1
  rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega)]
  rw [gf16ListLeBytes_length, show ([cs[i]'hi] : List GF16).length * 2 = 2 by rfl,
      BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
  simp [gf16ListLeBytes, ptsToU16]

private theorem ptsTo_gf16_pair_focus (base : BitVec 64) (cs : List GF16) {i : Nat}
    (hi : i + 1 < cs.length) (hbnd : cs.length ≤ 65536) :
    ptsTo base .full (gf16ListLeBytes cs) =
      (ptsTo base .full (gf16ListLeBytes (cs.take i)) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
       ptsToU16 ((base + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi).value ∗
       ptsTo (base + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) := by
  have h1 := ptsTo_gf16_focus base cs (i := i) (by omega) hbnd
  have h2 := ptsTo_gf16_focus (base + BitVec.ofNat 64 (2 * (i + 1))) (cs.drop (i + 1)) (i := 0) (by simp; omega)
    (by simp; omega)
  simp only [List.take_zero, List.drop_drop, List.getElem_drop, Nat.add_zero,
    show gf16ListLeBytes [] = [] from rfl, ptsTo_nil, emp_sepConj, Nat.mul_zero, BitVec.add_zero,
    show (2 * (0 + 1) : Nat) = 2 by rfl,
    show i + 1 + 1 = i + 2 by omega] at h2
  rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add, show 2 * (i + 1) + 2 = 2 * (i + 2) by omega] at h2
  rw [h2, show base + BitVec.ofNat 64 (2 * (i + 1)) = (base + BitVec.ofNat 64 (2 * i)) + 2#64 by
    rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
        ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]] at h1
  exact h1

private theorem ptListLeBytes_append (xs ys : List Pt) :
    ptListLeBytes (xs ++ ys) = ptListLeBytes xs ++ ptListLeBytes ys := by
  simp [ptListLeBytes]

private theorem ptsTo_pt_y_focus (base : BitVec 64) (ys : List GF16) {k : Nat}
    (hk : k < ys.length) (hbnd : ys.length ≤ 65536) :
    ptsTo base .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
      (ptsTo base .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
       ptsToU16 (base + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
       ptsToU16 ((base + BitVec.ofNat 64 (4 * k)) + 2#64) .full (ys[k]'hk).value ∗
       ptsTo (base + BitVec.ofNat 64 (4 * (k + 1))) .full
         (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1))))) := by
  have hsp : ys = ys.take k ++ [ys[k]'hk] ++ ys.drop (k + 1) := by simp
  have he_app : ∀ (s : Nat) (a b : List GF16),
      PolyEncoder.enumeratePts s (a ++ b) = PolyEncoder.enumeratePts s a ++ PolyEncoder.enumeratePts (s + a.length) b := by
    intro s a; induction a generalizing s with
    | nil => intro b; simp [PolyEncoder.enumeratePts]
    | cons x xs ih => intro b; simp [PolyEncoder.enumeratePts, ih (s + 1), Nat.add_assoc, Nat.add_comm 1]
  conv_lhs => rw [hsp, List.append_assoc, he_app, ptListLeBytes_append,
    ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
  rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega), Nat.zero_add,
      show k * 4 = 4 * k by omega]
  congr 1
  rw [he_app, ptListLeBytes_append,
      ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega),
      ptListLeBytes_length, enumeratePts_length, List.length_singleton,
      show 1 * 4 = 4 by rfl,
      show (base + BitVec.ofNat 64 (4 * k)) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]]
  have h1 : ptsTo (base + BitVec.ofNat 64 (4 * k)) .full
      (ptListLeBytes (PolyEncoder.enumeratePts k [ys[k]'hk])) =
      (ptsToU16 (base + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
       ptsToU16 ((base + BitVec.ofNat 64 (4 * k)) + 2#64) .full (ys[k]'hk).value) := by
    simp only [PolyEncoder.enumeratePts, ptListLeBytes, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, GF16.new, ptsToU16]
    rw [ptsTo_append (by simp), length_leBytes16]
  rw [h1, sepConj_assoc]

private theorem vdec_lsr56_shl1 (a b1 b2 : BitVec 16) :
    ((mul2UnreducedOut a b1 b2 >>> 56) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 ((((polyMul b1 a) >>> 24).truncate 8).toNat * 2) := by
  have h56 : mul2UnreducedOut a b1 b2 >>> 56 =
      BitVec.zeroExtend 64 (((polyMul b1 a) >>> 24).truncate 8) := by
    simpa [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide] using lsr56_unred_eq a b1 b2
  rw [h56]; apply BitVec.eq_of_toNat_eq
  have hlt : (((polyMul b1 a) >>> 24).truncate 8).toNat < 256 := BitVec.isLt _
  simp [BitVec.toNat_shiftLeft]; omega

private theorem vdec_lsr32_trunc32 (a b1 b2 : BitVec 16) :
    BitVec.truncate 32 (mul2UnreducedOut a b1 b2 >>> 32) = polyMul b1 a := by
  have h32 : mul2UnreducedOut a b1 b2 >>> 32 = BitVec.zeroExtend 64 (polyMul b1 a) := by
    simpa [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide] using lsr32_unred_eq a b1 b2
  rw [h32]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem vdec_reduce32_idx1 (p : BitVec 32) :
    (BitVec.zeroExtend 64 (p >>> 24) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 (((p >>> 24).truncate 8).toNat * 2) := by
  have hlt : (p >>> 24).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight]; have := p.isLt; omega
  have htr : ((p >>> 24).truncate 8).toNat = (p >>> 24).toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt
  apply BitVec.eq_of_toNat_eq; rw [htr]; simp [BitVec.toNat_shiftLeft]; omega

private theorem vdec_reduce32_idx2 (v1 : BitVec 32) :
    (BitVec.zeroExtend 64 (v1 >>> 16 &&& 0xff#32) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 (((v1 >>> 16).truncate 8).toNat * 2) := by
  have heq : (v1 >>> 16 &&& 0xff#32) = ((v1 >>> 16).truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : (0xff#32 : BitVec 32).getLsbD k = decide (k < 8) := by
      have hall : ∀ i : Fin 32, (0xff#32 : BitVec 32).getLsbD i.val = decide (i.val < 8) := by decide
      exact hall ⟨k, hk⟩
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hm, hk,
      decide_true, Bool.true_and]
    cases decide (k < 8) <;> simp
  rw [heq]
  have hlt : ((v1 >>> 16).truncate 8).toNat < 256 := BitVec.isLt _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]; omega

private theorem vdec_reduce32_val (p : BitVec 32) :
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    (BitVec.zeroExtend 32 (reduceByteEntry i2) ^^^ v1).truncate 16 = polyReduce p := by
  dsimp only [polyReduce]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk, show k < 32 by omega, Bool.xor_comm]

private theorem parallelMult_take_pair (a : GF16) (cs : List GF16) {i : Nat}
    (heven : i % 2 = 0) (hi : i + 1 < cs.length) :
    parallelMult a (cs.take i) ++
      [⟨polyReduce (polyMul (cs[i]'(by omega)).value a.value)⟩,
       ⟨polyReduce (polyMul (cs[i + 1]'hi).value a.value)⟩] =
      parallelMult a (cs.take (i + 2)) := by
  induction i using Nat.strong_induction_on generalizing cs with
  | ind k ih =>
    rcases k with _ | _ | k'
    · rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hi
      · simp at hi
      · simp only [List.take_zero, parallelMult, List.nil_append, List.take_succ_cons, List.getElem_cons_zero,
          List.getElem_cons_succ, CryptoVerification.LibsignalSpqrV1.mul2U16,
          CryptoVerification.LibsignalSpqrV1.unaccelerated.mul, List.cons.injEq, GF16.mk.injEq, and_true]
        exact ⟨polyReduce_polyMul_comm a.value c0.value, polyReduce_polyMul_comm a.value c1.value⟩
    · omega
    · rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hi
      · simp at hi
      · simp only [List.take_succ_cons, parallelMult, List.cons_append, List.getElem_cons_succ]
        congr 2; exact ih k' (by omega) rest (by omega) (by simp at hi; omega)

private theorem parallelMult_take_last (a : GF16) (cs : List GF16)
    (hodd : cs.length % 2 = 1) :
    parallelMult a (cs.take (cs.length - 1)) ++
      [⟨polyReduce (polyMul (cs[cs.length - 1]'(by omega)).value a.value)⟩] =
      parallelMult a cs := by
  have hpos : 0 < cs.length := by omega
  have hsp : cs = cs.take (cs.length - 1) ++ [cs[cs.length - 1]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (i := cs.length - 1) (l := cs) (by omega)
    rw [show cs.length - 1 + 1 = cs.length by omega, List.take_length] at h; exact h
  have hgo : ∀ (xs ys : List GF16), xs.length % 2 = 0 →
      parallelMult a (xs ++ ys) = parallelMult a xs ++ parallelMult a ys := by
    intro xs; induction xs using List.twoStepInduction with
    | nil => intro ys _; rfl
    | singleton x => intro _ h; simp at h
    | cons_cons x1 x2 rest ih =>
      intro ys h
      simp only [List.cons_append, parallelMult, List.cons.injEq, true_and]
      exact ih ys (by simp at h; omega)
  conv_rhs => rw [hsp]
  rw [hgo _ _ (by rw [List.length_take_of_le (by omega)]; omega)]
  rfl

private theorem addAssignCoeffs_take_succ (xs ys : List GF16) {i : Nat}
    (hx : i < xs.length) (hy : i < ys.length) :
    Poly.addAssignCoeffs (xs.take i) (ys.take i) ++ [GF16.add (xs[i]'hx) (ys[i]'hy)] =
      Poly.addAssignCoeffs (xs.take (i + 1)) (ys.take (i + 1)) := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [List.take_succ_cons, Poly.addAssignCoeffs, List.getElem_cons_succ, List.cons_append,
          List.cons.injEq, true_and]
        exact ih ys (by simp at hx; omega) (by simp at hy; omega)

private theorem polyOwn_zero_of_raw (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (hslot : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗
     ptsToU64 (slotPtr + 8#64) .full 2#64 ∗
     ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢
      PolyOwn block slotPtr .full Poly.zero := by
  unfold PolyOwn SpqrFlatVecOwn Poly.zero
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  dsimp only [gf16ListLeBytes, List.flatMap_nil]
  exact pure_sepConj_intro_left
    ⟨hslot, rfl, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩
    (by simp only [↓reduceIte, sepConj_emp]; sep_perm)

private theorem bjoin {A B A' B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    A ∗ B ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)

private theorem sepConj_pure_pull_r (A : SepProp) (φ : Prop) (B : SepProp) :
    (A ∗ (⌜φ⌝ ∗ B)) = (⌜φ⌝ ∗ (A ∗ B)) := by
  rw [← sepConj_assoc, AtomSep.sepConj_comm A ⌜φ⌝, sepConj_assoc]

private theorem sepConj_pure_pull_r' (A : SepProp) (φ : Prop) :
    (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) := AtomSep.sepConj_comm _ _

private theorem reduceBytes_dup_pair (pl : LinkPlacement) (i1 i2 : BitVec 8) :
    RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i1.toNat * 2)) .discarded (reduceByteEntry i1) ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i2.toNat * 2)) .discarded (reduceByteEntry i2) := by
  have h1 : RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i1.toNat * 2)) .discarded (reduceByteEntry i1) :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (roData_reduceBytes_entry pl i1))
  have h2 : RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i2.toNat * 2)) .discarded (reduceByteEntry i2) :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (roData_reduceBytes_entry pl i2))
  exact Entails.trans h1 (Entails.trans (sepConj_mono_left _ h2) (by sep_perm))

/-- Scratch area `ab 0 + 336..448` (112 B) written by `B111` and discarded at `B105`. -/
private abbrev Scratch112OrUninit (a0 : BitVec 64) : SepProp :=
  ∃ₛ b : Bool, if b then ptsToUninit (a0 + 336#64) 112 else
    (∃ₛ v0 v1 v2 v3 v4 v5 v6 : BitVec 128,
      ptsToU128 (a0 + 336#64) .full v0 ∗
      ptsToU128 (a0 + 352#64) .full v1 ∗
      ptsToU128 (a0 + 368#64) .full v2 ∗
      ptsToU128 (a0 + 384#64) .full v3 ∗
      ptsToU128 (a0 + 400#64) .full v4 ∗
      ptsToU128 (a0 + 416#64) .full v5 ∗
      ptsToU128 (a0 + 432#64) .full v6)

private theorem scratch112_weaken (a0 : BitVec 64) :
    Scratch112OrUninit a0 ⊢ |==> ptsToUninit (a0 + 336#64) 112 := by
  unfold Scratch112OrUninit
  refine sepExists_elim fun b => ?_
  cases b with
  | true => exact bupd_intro _
  | false =>
    refine sepExists_elim fun v0 => sepExists_elim fun v1 => sepExists_elim fun v2 =>
      sepExists_elim fun v3 => sepExists_elim fun v4 => sepExists_elim fun v5 => sepExists_elim fun v6 => ?_
    have h112 : ptsToUninit (a0 + 336#64) 112 =
        (ptsToUninit (a0 + 336#64) 16 ∗ ptsToUninit (a0 + 352#64) 16 ∗
         ptsToUninit (a0 + 368#64) 16 ∗ ptsToUninit (a0 + 384#64) 16 ∗
         ptsToUninit (a0 + 400#64) 16 ∗ ptsToUninit (a0 + 416#64) 16 ∗
         ptsToUninit (a0 + 432#64) 16) := by
      rw [show (112 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have h16 (a : BitVec 64) (v : BitVec 128) : ptsToU128 a .full v ⊢ |==> ptsToUninit a 16 :=
      (length_leBytes128 v).symm ▸ ptsTo_uninit_of_full a _
    rw [h112]
    exact bjoin (h16 _ _) (bjoin (h16 _ _) (bjoin (h16 _ _) (bjoin (h16 _ _) (bjoin (h16 _ _) (bjoin (h16 _ _) (h16 _ _))))))

private theorem sum_call_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (pa sa : Nat) (szBv alignBv : BitVec 64) (sz : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 szBv, .int .w64 alignBv])
    (hsz_eq : szBv.toNat = sz) (hsz_pos : 1 ≤ sz) (hsz_max : sz ≤ MAX_MALLOC_REQ)
    (hal_le16 : alignBv.toNat ≤ 16) (hal_le : alignBv.toNat ≤ sz)
    (hpa : mallocPhysCost sz ≤ pa) (hsa : mallocSlotsCost sz ≤ sa)
    (hCont : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      (ptr.toNat + sz ≤ USER_VA_LIMIT ∧ ptr.toNat + sz ≤ 2 ^ 64) →
      (ptsToUninit ptr sz ∗ m.Block ptr sz ∗
        m.Heap (pa - mallocPhysCost sz) (sa - mallocSlotsCost sz) ∗ F) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
          (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
        rest (.int .w64 ptr :: env) k) :
    (m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
      (.call 1 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1
    (P := pnProg) (ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (cfg := {}) (onExit := onExit) (sym := 1) (cc := 2) (nArgs := 2)
    (xs := [szBv, alignBv]) (F := F) rfl
    (pnExt_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa)
    hArgs rfl ?_ ?_
  · simp only [pnRegsOfGpr, VerifiedLibraries.RustStd.rdlAllocSpec, List.getD_cons_zero, List.getD_cons_succ, hsz_eq]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hsz_pos, hsz_max, hal_le16, hal_le, hpa, hsa⟩ Entails.rfl)
  · intro ptr
    simp only [pnRegsOfGpr, VerifiedLibraries.RustStd.rdlAllocSpec, List.getD_cons_zero, List.getD_cons_succ, hsz_eq, sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨hne, hal, hbnd1, hbnd2⟩ => hCont ptr hne hal ⟨hbnd1, hbnd2⟩

private theorem sum_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (ptr szBv alignBv : BitVec 64) (req pa sa : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr, .int .w64 szBv, .int .w64 alignBv])
    (hptr_ne : ptr ≠ 0#64) (_hsz_eq : szBv.toNat = req)
    (hCont : (m.Heap (pa + freePhysRefund req) sa ∗ F) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
          (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
        rest env k) :
    (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
      (.call 22 6 argVars :: rest) env k := by
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ F) ?_
  refine wpProgOps_call_ext_gpr0
    (P := pnProg) (ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (cfg := {}) (onExit := onExit) (sym := 22) (cc := 6) (nArgs := 3)
    (xs := [ptr, szBv, alignBv]) (F := F) rfl
    (pnExt_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ptr req pa sa)
    hArgs rfl ?_ ?_
  · simp only [pnRegsOfGpr, VerifiedLibraries.Mallocng.freeBlockBudgetSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨trivial, hptr_ne⟩ Entails.rfl)
  · simp only [pnRegsOfGpr, VerifiedLibraries.Mallocng.freeBlockBudgetSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact hCont

private theorem sum_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (dst src lenBv : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8))
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 lenBv])
    (hlen : srcBs.length = lenBv.toNat)
    (hdst_bnd : dst.toNat + lenBv.toNat ≤ 2 ^ 64) (hsrc_bnd : src.toNat + lenBv.toNat ≤ 2 ^ 64)
    (hCont : ∀ mcRet : BitVec 64,
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
          (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
        rest (.int .w64 mcRet :: env) k) :
    (ptsToUninit dst lenBv.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
    ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
      (.call 23 3 argVars :: rest) env k := by
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dst lenBv.toNat ∗ ptsTo src dq srcBs) ∗ F) ?_
  refine wpProgOps_call_ext_gpr1
    (P := pnProg) (ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (cfg := {}) (onExit := onExit) (sym := 23) (cc := 3) (nArgs := 3)
    (xs := [dst, src, lenBv]) (F := F) rfl
    (pnExt_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv dq srcBs)
    hArgs rfl ?_ ?_
  · simp only [pnRegsOfGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hlen, hdst_bnd, hsrc_bnd⟩ Entails.rfl)
  · intro mcRet
    simp only [pnRegsOfGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec, List.getD_cons_zero, List.getD_cons_succ]
    refine Entails.trans (by sep_perm :
        (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜mcRet = dst⌝) ∗ F ⊢
        ⌜mcRet = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F))
      (pure_sepConj_elim_left fun _ => hCont mcRet)

private theorem sum_call_mul2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (a b1 b2 : BitVec 64)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 a, .int .w64 b1, .int .w64 b2])
    (hCont : ∀ r0 r1 : BitVec 64,
      r0 = mul2UnreducedOut (a.truncate 16) (b1.truncate 16) (b2.truncate 16) →
      r1 = 0#64 →
      F ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
          (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
        rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    F ⊢
    ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
      (.call 27 7 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr2
    (P := pnProg) (ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (cfg := {}) (onExit := onExit) (sym := 27) (cc := 7) (nArgs := 3)
    (xs := [a, b1, b2]) (F := F) rfl
    (pnExt_mul2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    hArgs rfl ?_ ?_
  · simp only [pnRegsOfGpr, LibsignalBinary.Proofs.Spqr.Gf16Accel.gf16Mul2UnreducedSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_intro_left trivial Entails.rfl
  · intro r0 r1
    simp only [pnRegsOfGpr, LibsignalBinary.Proofs.Spqr.Gf16Accel.gf16Mul2UnreducedSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => hCont r0 r1 hr0 hr1

private theorem sum_call_once {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (closurePtr optSlotPtr x0 x1 x3 x4 : BitVec 64)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 x0, .int .w64 x1, .int .w64 closurePtr, .int .w64 x3, .int .w64 x4])
    (hx0 : x0 = pl.atomAddr storageAtom.id + 16#64)
    (hx3 : x3 = pl.atomAddr forceVtableAtom.id)
    (hstor_al : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hstor_bnd : (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48)
    (hCont :
      (ptsToU8 lseAddr dqLse lseFlag ∗
       ptsToU64 closurePtr .full optSlotPtr ∗
       ptsToU64 optSlotPtr .full 0#64 ∗
       SpqrCpuStorageHwReady pl ∗
       hwcapInv ∗ F) ⊢
      ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
          (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
        rest env k) :
    (ptsToU8 lseAddr dqLse lseFlag ∗
     ptsToU64 closurePtr .full optSlotPtr ∗
     ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
     ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
     ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
     ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
     ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
     ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
     hwcapInv ∗ F) ⊢
    ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab (fun o _ => onExit o)
      (.call 31 8 argVars :: rest) env k := by
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 lseAddr dqLse lseFlag ∗
       ptsToU64 closurePtr .full optSlotPtr ∗
       ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
       ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
       ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
       ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
       ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
       ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
       hwcapInv) ∗ F) ?_
  refine wpProgOps_call_ext_gpr0
    (P := pnProg) (ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (cfg := {}) (onExit := onExit) (sym := 31) (cc := 8) (nArgs := 5)
    (xs := [x0, x1, closurePtr, x3, x4]) (F := F) rfl
    (pnExt_once m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv closurePtr optSlotPtr)
    hArgs rfl ?_ ?_
  · simp only [pnRegsOfGpr, LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceCallUnpackedSpec, List.getD_cons_zero, List.getD_cons_succ]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hx0, trivial, hx3, hstor_al, hstor_bnd⟩ Entails.rfl)
  · simp only [pnRegsOfGpr, LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceCallUnpackedSpec, List.getD_cons_zero, List.getD_cons_succ,
      spqrCpuStorageReadyAt_hw]
    exact Entails.trans (by sep_perm) hCont

private theorem pn_symAddr_24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)).symAddr
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) 24 =
      pl.atomAddr reduceBytesAtom.id := rfl

private theorem pn_symAddr_25 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)).symAddr
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) 25 =
      pl.atomAddr storageAtom.id + 16#64 := rfl

private theorem pn_symAddr_26 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)).symAddr
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) 26 =
      pl.atomAddr storageAtom.id := rfl

private theorem pn_symAddr_28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)).symAddr
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) 28 =
      pl.atomAddr storageAtom.id + 8#64 := rfl

private theorem pn_symAddr_29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)).symAddr
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) 29 =
      pl.atomAddr forceVtableAtom.id := rfl

private theorem storage_hi_lo (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hlo : (a &&& 0x0000000000000fff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and, show (0x0000000000000fff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = a.toNat - a.toNat % 4096 := by
    have h1 : (a &&& 0xfffffffffffff000#64) = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD k = decide (12 ≤ k) := by
        have hall : ∀ j : Fin 64, (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = decide (12 ≤ j.val) := by decide
        exact hall ⟨k, hk⟩
      rw [BitVec.getLsbD_and, hm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases h12 : 12 ≤ k
      · simp [h12, hk]
      · simp [h12]
    rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq]
    have := a.isLt; omega
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hhi, hlo]; have := a.isLt; omega

/-! ## 2. Slot Writeback (`B140..B145 → B35 / B146`) & Empty Path (`B98..B99`) -/

/-- Continuation after writing `fromCompletePointsVal ys` into staging slot `j` (`0 ≤ j < 16`)
and freeing `ptPtr` (when `n > 0`): enters `B35` for `j + 1 < 16`, or `B146` for `j + 1 = 16`. -/
@[expose] def SlotWritebackCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : SepProp)
    (fp : BitVec 64) (j : Nat) (selfPtr : BitVec 64) (ys : List GF16)
    (pEnd sEnd : Nat) (R : SepProp) : Prop :=
  ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
    (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
     ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
     ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
     ptsToUninit (ab 0 + 864#64) 16 ∗
     PolyOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys) ∗
     m.Heap pEnd sEnd ∗ R) ⊢
    if j + 1 < 16 then
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35
        [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (selfPtr + 8#64),
         .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10',
         .int .w64 (BitVec.ofNat 64 (j + 1)),
         .v128 0x00080008000800080008000800080008#128]
    else
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 146
        [.int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64,
         .v128 v8', .v128 v9', .v128 v10']

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : SepProp)

theorem v5_slot_writeback_140 (fp : BitVec 64) (j : Nat) (selfPtr ptPtr sumPtr : BitVec 64) (ys : List GF16)
    (v8 v9 v10 : BitVec 128) (pEnd sEnd : Nat) (R : SepProp)
    (hj : j < 16) (hn65536 : ys.length ≤ 65536) (hsimd : SimdRegsOk v8 v9 v10)
    (hsum_ok : if ys.length = 0 then sumPtr = 2#64
      else sumPtr ≠ 0#64 ∧ sumPtr.toNat % 2 = 0 ∧ sumPtr.toNat + 2 * ys.length ≤ 2 ^ 64)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j selfPtr ys pEnd sEnd R) :
    let n := ys.length
    (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
     ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
     ptsTo (ab 0 + 864#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
     DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
     (if n = 0 then emp else ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys))) ∗
     OptPtVecBlock m.Block ptPtr n ∗
     (if n = 0 then emp else
       ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n)) ∗
     m.Heap pEnd sEnd ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 140
      [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (BitVec.ofNat 64 n),
       .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .v128 0x00080008000800080008000800080008#128] := by
  intro n
  unfold DummyPoly1Own
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun dummyPtr => ?_
  simp only [sepConj_assoc, sepConj_pure_pull_r]
  refine pure_sepConj_elim_left fun ⟨hslot_bnd, hdum_ne, _hdum_al, _hdum_bnd⟩ => ?_
  prog_steps_block
  prog_branch_false by
    simp only [beq_eq_false_iff_ne]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hslot_eq : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  prog_steps_block
  rw [hslot_eq]
  prog_steps_block
  refine Entails.trans (by sep_perm) (sum_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab dummyPtr 2#64 2#64 2 pEnd sEnd rfl hdum_ne rfl ?_)
  have hhm : m.Heap (pEnd + freePhysRefund 2) sEnd ⊢ m.Heap pEnd sEnd :=
    m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
  refine Entails.trans (sepConj_mono_left _ hhm) ?_
  prog_steps_block
  rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
  have hs1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
  let sl := ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)
  have hsl8_pair : (ptsToU64 (sl + 8#64) .full dummyPtr ∗ ptsToU64 (sl + 16#64) .full 0#64) =
      ptsToU128 (sl + 8#64) .full (0#64 ++ dummyPtr) := by
    rw [ptsTo_u128_pair64, show sl + 8#64 + 8#64 = sl + 16#64 by rw [BitVec.add_assoc]; rfl]
  have ha864 : ab 0 + 480#64 + 0x180#64 = ab 0 + 864#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha864]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsl8_pair)) ?_)
  prog_steps_block
  rw [ha864]
  have h864_back : ptsTo (ab 0 + 864#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ⊢
      |==> ptsToUninit (ab 0 + 864#64) 16 :=
    (length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _
  have hpoly_own :
      (ptsToU64 sl .full (BitVec.ofNat 64 n) ∗
       ptsTo (sl + 8#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
       (if n = 0 then emp else
         ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n))) ⊢
      PolyOwn m.Block sl .full (fromCompletePointsVal ys) := by
    have hp128 : ptsTo (sl + 8#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) =
        (ptsToU64 (sl + 8#64) .full sumPtr ∗ ptsToU64 (sl + 16#64) .full (BitVec.ofNat 64 n)) := by
      have h := ptsTo_u128_pair64 (sl + 8#64) sumPtr (BitVec.ofNat 64 n)
      rw [show sl + 8#64 + 8#64 = sl + 16#64 by rw [BitVec.add_assoc]; rfl] at h
      exact h
    rw [hp128]
    by_cases hn0 : n = 0
    · have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hn0
      have hsum0 : sumPtr = 2#64 := by simpa [hys0] using hsum_ok
      subst hys0; subst hsum0
      have hz : fromCompletePointsVal [] = Poly.zero := by
        simp [fromCompletePointsVal, PolyEncoder.enumeratePts, Poly.lagrangeSum]
      dsimp only [n]
      simp only [List.length_nil, ↓reduceIte]
      rw [hz]
      exact Entails.trans (by sep_perm) (polyOwn_zero_of_raw m.Block sl hslot_bnd)
    · have hsum_pos : sumPtr ≠ 0#64 ∧ sumPtr.toNat % 2 = 0 ∧ sumPtr.toNat + 2 * ys.length ≤ 2 ^ 64 := by
        simpa [show ys.length ≠ 0 by omega] using hsum_ok
      rcases hsum_pos with ⟨hs_ne, hs_al, hs_bnd⟩
      simp only [hn0, ↓reduceIte]
      exact Entails.trans (by sep_perm) (polyOwn_of_exact m.Block sl sumPtr (fromCompletePointsVal ys) n
        (fromCompletePointsVal_length ys) (by omega) hn65536 hslot_bnd hs_ne hs_al hs_bnd)
  have hfin145 : ∀ (v8c v9c v10c : BitVec 128), SimdRegsOk v8c v9c v10c →
      (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
       (|==> ptsToUninit (ab 0 + 864#64) 16) ∗
       PolyOwn m.Block sl .full (fromCompletePointsVal ys) ∗
       m.Heap pEnd sEnd ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 145
        [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 24#64,
         .v128 v8c, .v128 v9c, .v128 v10c,
         .v128 0x00080008000800080008000800080008#128] := by
    intro v8c v9c v10c hsc
    prog_enter
    prog_steps_block 1
    refine Entails.trans (Entails.trans (by sep_perm) (bupd_frame_r (ptsToUninit (ab 0 + 864#64) 16) _))
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _))
    prog_steps_block
    by_cases hlt16 : j + 1 < 16
    · prog_branch_true by
        simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hc := hcont v8c v9c v10c hsc
      simp only [hlt16, ↓reduceIte] at hc
      exact Entails.trans (by sep_perm) hc
    · prog_branch_false by
        simp only [bne_eq_false_iff_eq]; rw [show j + 1 = 16 by omega]
      have hc := hcont v8c v9c v10c hsc
      simp only [hlt16, ↓reduceIte] at hc
      exact Entails.trans (by sep_perm) hc
  by_cases hn0 : n = 0
  · prog_branch_true by simp [hn0]
    simp only [OptPtVecBlock, hn0, ↓reduceIte] at hpoly_own h864_back hfin145 ⊢
    refine Entails.trans ?_ (hfin145 v8_1 v9_1 v10_1 hs1)
    simp only [Val.encodeLE]
    unfold ptsToU64 at hpoly_own
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ h864_back) |>.trans
      (Entails.trans (by sep_perm) (sepConj_mono_left _ hpoly_own)) |>.trans (by sep_perm)
  · prog_branch_false by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [OptPtVecBlock, hn0, ↓reduceIte, sepConj_assoc, sepConj_pure_pull_r]
    refine pure_sepConj_elim_left fun ⟨hpt_ne, _hpt_al⟩ => ?_
    prog_steps_block
    have hpt_un : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ⊢
        |==> ptsToUninit ptPtr (4 * n) :=
      ptsTo_weaken_uninit ptPtr _ (4 * n) (by rw [ptListLeBytes_length, enumeratePts_length]; omega)
    have h4n_shl : (BitVec.ofNat 64 n <<< 2).toNat = 4 * n := by simp; omega
    refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
    refine Entails.trans (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hpt_un) (bupd_frame_r _ _)))
      (bupd_mono ?_)
    refine Entails.trans (by sep_perm) (sum_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab ptPtr (BitVec.ofNat 64 n <<< 2) 2#64 (4 * n) pEnd sEnd rfl hpt_ne h4n_shl ?_)
    have hhm2 : m.Heap (pEnd + freePhysRefund (4 * n)) sEnd ⊢ m.Heap pEnd sEnd :=
      m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
    refine Entails.trans (sepConj_mono_left _ hhm2) ?_
    prog_steps_block
    rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
    have hs2 := simdRegsOk_of_preserveLow64 hs1 hv8_2 hv9_2 hv10_2
    simp only [hn0, ↓reduceIte] at hpoly_own
    refine Entails.trans ?_ (hfin145 v8_2 v9_2 v10_2 hs2)
    simp only [Val.encodeLE]
    unfold ptsToU64 at hpoly_own
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ h864_back) |>.trans
      (Entails.trans (by sep_perm) (sepConj_mono_left _ hpoly_own)) |>.trans (by sep_perm)

theorem v5_empty_sum_98 (fp : BitVec 64) (j : Nat) (selfPtr basisPtr ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pEnd sEnd : Nat) (R : SepProp)
    (hj : j < 16) (hsimd : SimdRegsOk v8 v9 v10)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j selfPtr [] pEnd sEnd (ptsToUninit (ab 0 + 880#64) 24 ∗ R)) :
    (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
     ptsToU64 (ab 0 + 88#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
     ptsToUninit (ab 0 + 864#64) 16 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
     m.Heap pEnd sEnd ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 98
      [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 0#64, .int .w64 basisPtr,
       .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .v128 0x00080008000800080008000800080008#128] := by
  have h880_sp : ptsToUninit (ab 0 + 880#64) 24 =
      (ptsToUninit (ab 0 + 880#64) 8 ∗ ptsToUninit (ab 0 + 888#64) 8 ∗ ptsToUninit (ab 0 + 896#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h880_sp]
  prog_steps_block
  -- Merge ab 0 + 888 and ab 0 + 896 into a 16B cell for load.w128(ab 0 + 880 + 8)
  have hpair :
      (ptsTo (ab 0 + 888#64) .full (Val.encodeLE .w64 (.int .w64 2#64)) ∗
       ptsTo (ab 0 + 896#64) .full (Val.encodeLE .w64 (.int .w64 0#64))) =
      ptsToU128 (ab 0 + 880#64 + 8#64) .full (0#64 ++ 2#64) := by
    rw [show ab 0 + 880#64 + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_u128_pair64, show ab 0 + 888#64 + 8#64 = ab 0 + 896#64 by rw [BitVec.add_assoc]; rfl]
    rfl
  have ha864 : ab 0 + 480#64 + 0x180#64 = ab 0 + 864#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha864]
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hpair)) ?_)
  prog_steps_block 1
  have h880_back :
      (ptsToUninit (ab 0 + 880#64) 8 ∗
       ptsToU128 (ab 0 + 880#64 + 8#64) .full (0#64 ++ 2#64)) ⊢
      |==> ptsToUninit (ab 0 + 880#64) 24 := by
    rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
    exact bjoin (bupd_intro _) ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
  refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
  refine Entails.trans (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h880_back) (bupd_frame_r _ _)))
    (bupd_mono ?_)
  prog_steps_block
  prog_steps_block
  rw [ha864]
  have h140 := v5_slot_writeback_140 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab post fp j selfPtr ptPtr 2#64 [] v8 v9 v10 pEnd sEnd
    (ptsToUninit (ab 0 + 880#64) 24 ∗ R)
    hj (by decide) hsimd rfl hcont
  refine Entails.trans ?_ h140
  simp only [List.length_nil, ↓reduceIte, OptPtVecBlock]
  sep_perm

/-! ## 3. Parallel `GF(2^16)` Row Multiplication (`B109..B125 → B127`) -/

private theorem storage_align4_bv {pl : LinkPlacement}
    (hstor_al : (pl.atomAddr storageAtom.id).toNat % 8 = 0) :
    (pl.atomAddr storageAtom.id + 16#64 &&& 3#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  simp at hstor_al ⊢; omega

private theorem v5_pmult_tail_122 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (idx k n : Nat) (y : GF16) (cs : List GF16)
    (tmpPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hcs_len : cs.length = n) (hidx : idx < n) (hn65536 : n ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk127 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      (ptsTo tmpPtr .full (gf16ListLeBytes (cs.take idx)) ∗
       ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * idx)) .full
         (polyReduce (polyMul (cs[idx]'(by omega)).value y.value)) ∗
       ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (cs.drop (idx + 1))) ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 127
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr]) :
    (ptsTo tmpPtr .full (gf16ListLeBytes cs) ∗
     ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
     RODataAtomLoaded reduceBytesAtom pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 122
      [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
       .int .w64 fp, .int .w64 (BitVec.ofNat 64 idx), .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 (BitVec.zeroExtend 64 y.value), .int .w64 ptPtr] := by
  have h2idx : (BitVec.ofNat 64 idx <<< 1) = BitVec.ofNat 64 (2 * idx) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have h124 : ∀ (v8c v9c v10c : BitVec 128), SimdRegsOk v8c v9c v10c →
      (ptsTo tmpPtr .full (gf16ListLeBytes (cs.take idx)) ∗
       ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * idx)) .full (cs[idx]'(by omega)).value ∗
       ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (cs.drop (idx + 1))) ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 124
        [.int .w64 (BitVec.zeroExtend 64 (cs[idx]'(by omega)).value),
         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 (BitVec.ofNat 64 idx), .int .w64 24#64,
         .v128 v8c, .v128 v9c, .v128 v10c,
         .int .w64 (BitVec.zeroExtend 64 y.value), .int .w64 ptPtr] := by
    intro v8c v9c v10c hsc
    prog_steps_block
    refine sum_call_mul2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab
      (BitVec.zeroExtend 64 (cs[idx]'(by omega)).value) (BitVec.zeroExtend 64 y.value) 0#64 rfl
      fun mulLo mulHi hmulLo _hmulHi => ?_
    have htr_c : (BitVec.zeroExtend 64 (cs[idx]'(by omega)).value).truncate 16 = (cs[idx]'(by omega)).value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    have htr_y : (BitVec.zeroExtend 64 y.value).truncate 16 = y.value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    have htr_0 : (0#64 : BitVec 64).truncate 16 = 0#16 := by decide
    rw [htr_c, htr_y, htr_0] at hmulLo
    subst hmulLo
    let p := polyMul y.value (cs[idx]'(by omega)).value
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (reduceBytes_dup_pair pl i1 i2)) ?_)
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    have hs1 := simdRegsOk_of_preserveLow64 hsc hv8_1 hv9_1 hv10_1
    rw [vdec_lsr56_shl1]
    prog_steps_block
    rw [vdec_lsr32_trunc32, vdec_reduce32_idx2]
    prog_steps_block
    have hred_eq : (BitVec.zeroExtend 32 (reduceByteEntry i2) ^^^ v1).truncate 16 =
        polyReduce (polyMul (cs[idx]'(by omega)).value y.value) := by
      rw [vdec_reduce32_val p, polyReduce_polyMul_comm]; rfl
    dsimp only [v1, p] at hred_eq
    refine Entails.trans ?_ (hk127 v8_1 v9_1 v10_1 hs1)
    rw [hred_eq]
    have hstor := spqrOnceStorageInv_of_ready pl
    unfold ptsToU16
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hstor) |>.trans (by sep_perm)
  have hfc := ptsTo_gf16_focus tmpPtr cs (i := idx) (by omega) (by omega)
  unfold SpqrOnceStorageInv
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun init => ?_
  cases init with
  | false =>
    dsimp only [SpqrOnceStorageAt]
    rw [hfc]
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (spqrWritableInit_unpack pl halign_stor)) ?_)
    dsimp only
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hstor_al, hstor_bnd⟩ => ?_
    prog_enter
    prog_steps_block 1
    refine ProofLib.V4.Tactics.wpOps_assert_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg _ {} _)
      (by simp only [ProofLib.V4.envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]; exact storage_align4_bv hstor_al) ?_
    prog_steps_block
    have hne : (VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE != 0#32) = true := by decide
    simp only [hne, ↓reduceIte]
    rw [hfp]
    prog_steps_block
    have ha16 : pl.atomAddr storageAtom.id + 8#64 + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    simp only [Val.encodeLE, Val.as64]
    refine Entails.trans (by sep_perm) (sum_call_once m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab (ab 0 + 1264#64) (ab 0 + 1296#64)
      (pl.atomAddr storageAtom.id + 8#64 + 8#64) 1#64 (pl.atomAddr forceVtableAtom.id)
      (pnSymAddr pl 30) rfl ha16 rfl hstor_al hstor_bnd ?_)
    rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
      CpuCheck.spqrCpuStorageReadyAt_one_eq]
    simp only [sepConj_assoc, sepConj_pure_pull_r]
    refine pure_sepConj_elim_left fun ⟨hstor_al', hstor_bnd'⟩ => ?_
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    have hs1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
    have h1264_un := ptsToU64_weaken_uninit (ab 0 + 1264#64) (ab 0 + 1296#64)
    have h1296_un := ptsToU64_weaken_uninit (ab 0 + 1296#64) 0#64
    have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
        AtomSep.cpuPmull) ⊢
        SpqrCpuStorageHwReady pl := by
      rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
        CpuCheck.spqrCpuStorageReadyAt_one_eq]
      exact pure_sepConj_intro_left ⟨hstor_al', hstor_bnd'⟩ Entails.rfl
    have hy_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value)) =
        BitVec.zeroExtend 64 y.value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    rw [hy_eq, ← hfp]
    have habs124 : ProofLib.Core.V5.blockAbsorbsBupd
        GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 124 false = true := by decide
    refine Entails.trans ?_ (Entails.trans (bupd_mono (h124 v8_1 v9_1 v10_1 hs1))
      (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs124))
    have hall := bjoin h1264_un (bjoin h1296_un (Entails.trans hpack (bupd_intro _)))
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  | true =>
    dsimp only [SpqrOnceStorageAt]
    rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
      CpuCheck.spqrCpuStorageReadyAt_one_eq, hfc]
    simp only [sepConj_assoc, sepConj_pure_pull_r]
    refine pure_sepConj_elim_left fun ⟨hstor_al, hstor_bnd⟩ => ?_
    prog_enter
    prog_steps_block 1
    refine ProofLib.V4.Tactics.wpOps_assert_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg _ {} _)
      (by simp only [ProofLib.V4.envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq]; exact storage_align4_bv hstor_al) ?_
    prog_steps_block
    have hne : (VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE != 0#32) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
        AtomSep.cpuPmull) ⊢
        SpqrCpuStorageHwReady pl := by
      rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
        CpuCheck.spqrCpuStorageReadyAt_one_eq]
      exact pure_sepConj_intro_left ⟨hstor_al, hstor_bnd⟩ Entails.rfl
    have hy_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value)) =
        BitVec.zeroExtend 64 y.value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    rw [hy_eq]
    refine Entails.trans ?_ (h124 v8 v9 v10 hsimd)
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack) |>.trans (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem v5_pmult_loop2_115 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (k n : Nat) (y : GF16) (cs : List GF16)
    (tmpPtr ptPtr : BitVec 64) (p5_115 p6_115 p12_115 : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hcs_len : cs.length = n) (hn2 : 2 ≤ n) (hn65536 : n ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk127 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y cs)) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 127
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr]) :
    (ptsTo tmpPtr .full (gf16ListLeBytes cs) ∗
     ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
     ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
     RODataAtomLoaded reduceBytesAtom pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 115
      [.int .w64 tmpPtr, .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr, .int .w64 fp,
       .int .w64 (BitVec.ofNat 64 n), .int .w64 p5_115, .int .w64 p6_115,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 2#64, .int .w64 (BitVec.zeroExtend 64 y.value),
       .int .w64 p12_115, .int .w64 (pl.atomAddr reduceBytesAtom.id)] := by
  suffices hloop : ∀ (iters i : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ iters → i % 2 = 0 → i + 2 * iters = 2 * (n / 2) → SimdRegsOk v8c v9c v10c →
      (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i) ++ cs.drop i)) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 115
        [.int .w64 (tmpPtr + BitVec.ofNat 64 (2 * i)), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 (BitVec.ofNat 64 n), .int .w64 p5_115, .int .w64 p6_115,
         .v128 v8c, .v128 v9c, .v128 v10c, .int .w64 (BitVec.ofNat 64 (i + 2)),
         .int .w64 (BitVec.zeroExtend 64 y.value), .int .w64 p12_115,
         .int .w64 (pl.atomAddr reduceBytesAtom.id)] by
    simpa [parallelMult] using hloop (n / 2) 0 v8 v9 v10 (by omega) (by omega) (by omega) hsimd
  intro iters; induction iters with
  | zero => intro _ _ _ _ h1; omega
  | succ it' ih =>
    intro i v8c v9c v10c _ heven hsum hsc
    have hi1 : i + 1 < cs.length := by omega
    let curCs := parallelMult y (cs.take i) ++ cs.drop i
    have hcur_len : curCs.length = n := by simp [curCs, parallelMult_length]; omega
    have hcur_i : curCs[i]'(by omega) = cs[i]'(by omega) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      simp [curCs, List.getElem_append_right (by omega : hlen_l ▸ Nat.le_refl i), hlen_l]
    have hcur_i1 : curCs[i + 1]'(by omega) = cs[i + 1]'hi1 := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      simp [curCs, List.getElem_append_right (by omega : hlen_l ▸ Nat.le_succ i), hlen_l,
        show i + 1 - i = 1 by omega]
    have hcur_take : curCs.take i = parallelMult y (cs.take i) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : curCs.drop (i + 2) = cs.drop (i + 2) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      dsimp only [curCs]
      rw [List.drop_append, hlen_l, show i + 2 - i = 2 by omega,
          List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, show i + 2 = 2 + i by omega]
    have hfc : ptsTo tmpPtr .full (gf16ListLeBytes curCs) =
        (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
         ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
         ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi1).value ∗
         ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) := by
      have h := ptsTo_gf16_pair_focus tmpPtr curCs (i := i) (by omega) (by omega)
      rw [hcur_i, hcur_i1, hcur_take, hcur_drop] at h; exact h
    have hsub2 : BitVec.ofNat 64 (i + 2) - 2#64 = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    prog_steps_block
    rw [hsub2]
    prog_branch_false by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    have h118 : ∀ (v8d v9d v10d : BitVec 128), SimdRegsOk v8d v9d v10d →
        (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
         ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
         ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi1).value ∗
         ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2))) ∗
         ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ R) ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 118
          [.int .w64 (tmpPtr + BitVec.ofNat 64 (2 * i)), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
           .int .w64 fp, .int .w64 (BitVec.zeroExtend 64 (BitVec.signExtend 32 (cs[i + 1]'hi1).value)),
           .int .w64 (BitVec.ofNat 64 n), .int .w64 p5_115, .int .w64 p6_115,
           .v128 v8d, .v128 v9d, .v128 v10d,
           .int .w64 (BitVec.ofNat 64 (i + 2)), .int .w64 (BitVec.zeroExtend 64 y.value),
           .int .w64 (BitVec.zeroExtend 64 (cs[i]'(by omega)).value), .int .w64 p12_115] := by
      intro v8d v9d v10d hsd
      prog_steps_block
      refine sum_call_mul2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value)))
        (BitVec.zeroExtend 64 (cs[i]'(by omega)).value)
        (BitVec.zeroExtend 64 (BitVec.signExtend 32 (cs[i + 1]'hi1).value))
        rfl fun mulLo mulHi hmulLo _hmulHi => ?_
      have htr_y : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value))).truncate 16 = y.value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      have htr_c0 : (BitVec.zeroExtend 64 (cs[i]'(by omega)).value).truncate 16 = (cs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      have htr_c1 : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (cs[i + 1]'hi1).value)).truncate 16 =
          (cs[i + 1]'hi1).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.truncate_eq_setWidth, BitVec.getElem_signExtend, hb, show b < 32 by omega]
      rw [htr_y, htr_c0, htr_c1] at hmulLo
      subst hmulLo
      let p0 := polyMul (cs[i]'(by omega)).value y.value
      let p1 := polyMul (cs[i + 1]'hi1).value y.value
      let i1_0 := (p0 >>> 24).truncate 8
      let v1_0 := p0 ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1_0) <<< 8)
      let i2_0 := (v1_0 >>> 16).truncate 8
      let i1_1 := (p1 >>> 24).truncate 8
      let v1_1 := p1 ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1_1) <<< 8)
      let i2_1 := (v1_1 >>> 16).truncate 8
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (reduceBytes_dup_pair pl i1_0 i2_0)) ?_)
      prog_steps_block
      rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
      have hs1 := simdRegsOk_of_preserveLow64 hsd hv8_1 hv9_1 hv10_1
      rw [vdec_lsr56_shl1]
      prog_steps_block
      rw [vdec_lsr32_trunc32, vdec_reduce32_idx2]
      prog_steps_block
      -- Enter B114
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (reduceBytes_dup_pair pl i1_1 i2_1)) ?_)
      prog_steps_block
      rw [trunc32_unred_eq, vdec_reduce32_idx1]
      prog_steps_block
      rw [trunc32_unred_eq, vdec_reduce32_idx2]
      prog_steps_block
      have hr0 : (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0))) =
          polyReduce p0 := by
        have h1 : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0)) =
            (BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0).truncate 16 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
        rw [h1, vdec_reduce32_val p0]
      have hr1 : (BitVec.zeroExtend 32 (reduceByteEntry i2_1) ^^^ v1_1).truncate 16 = polyReduce p1 :=
        vdec_reduce32_val p1
      have hjoin_next :
          (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
           ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (polyReduce p0) ∗
           ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (polyReduce p1) ∗
           ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) =
          ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take (i + 2)) ++ cs.drop (i + 2))) := by
        rw [← parallelMult_take_pair y cs heven hi1, List.append_assoc, gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length, parallelMult_length]; omega),
            gf16ListLeBytes_length, parallelMult_length, List.length_take_of_le (by omega),
            show i * 2 = 2 * i by omega]
        congr 1
        rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, show ([_, _] : List GF16).length * 2 = 4 by rfl,
            show (tmpPtr + BitVec.ofNat 64 (2 * i)) + 4#64 = tmpPtr + BitVec.ofNat 64 (2 * (i + 2)) by
              rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
                  ← BitVec.ofNat_add, show 2 * i + 4 = 2 * (i + 2) by omega]]
        simp only [gf16ListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, ptsToU16]
        rw [ptsTo_append (by simp), length_leBytes16, sepConj_assoc]
      have hadd2 : BitVec.ofNat 64 (i + 2) + 2#64 = BitVec.ofNat 64 (i + 2 + 2) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
      have hadd4 : (tmpPtr + BitVec.ofNat 64 (2 * i)) + 4#64 = tmpPtr + BitVec.ofNat 64 (2 * (i + 2)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            ← BitVec.ofNat_add, show 2 * i + 4 = 2 * (i + 2) by omega]
      cases it' with
      | zero =>
        prog_branch_true by
          rw [hadd2]; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
        prog_steps_block
        dsimp only [v1_0, v1_1, p0, p1] at hr0 hr1
        by_cases heven_n : n % 2 = 0
        · have hule : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 (i + 2)) = true := by
            simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
          simp only [hule, ↓reduceIte]
          have hfin_eq : parallelMult y (cs.take (i + 2)) ++ cs.drop (i + 2) = parallelMult y cs := by
            rw [show i + 2 = n by omega, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
          rw [hfin_eq] at hjoin_next
          refine Entails.trans ?_ (hk127 v8_1 v9_1 v10_1 hs1)
          simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, hr0, hr1]
          unfold ptsToU16 at hjoin_next
          rw [← hjoin_next]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
        · have hule : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 (i + 2)) = false := by
            simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
          simp only [hule, Bool.false_eq_true, ↓reduceIte]
          have hlast_idx : i + 2 = n - 1 := by omega
          let csTail := parallelMult y (cs.take (n - 1)) ++ cs.drop (n - 1)
          have hcsTail_len : csTail.length = n := by simp [csTail, parallelMult_length]; omega
          have hcsTail_last : csTail[n - 1]'(by omega) = cs[n - 1]'(by omega) := by
            have hl : (parallelMult y (cs.take (n - 1))).length = n - 1 := by
              rw [parallelMult_length, List.length_take_of_le (by omega)]
            simp [csTail, List.getElem_append_right (by omega : hl ▸ Nat.le_refl _), hl]
          have hcsTail_take : csTail.take (n - 1) = parallelMult y (cs.take (n - 1)) := by
            have hl : (parallelMult y (cs.take (n - 1))).length = n - 1 := by
              rw [parallelMult_length, List.length_take_of_le (by omega)]
            dsimp only [csTail]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hcsTail_drop : csTail.drop ((n - 1) + 1) = [] :=
            List.drop_of_length_le (by rw [hcsTail_len]; omega)
          rw [hlast_idx] at hjoin_next ⊢
          refine Entails.trans ?_ (v5_pmult_tail_122 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post fp hfp (n - 1) k n y csTail tmpPtr ptPtr v8_1 v9_1 v10_1
            (ptsToU64 (ab 0 + 128#64) .full ptPtr ∗ ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
             ptsToUninit (ab 0 + 12#64) 4 ∗ R)
            halign_stor hcsTail_len (by omega) hn65536 hs1
            (fun v8e v9e v10e hse => by
              refine Entails.trans ?_ (hk127 v8e v9e v10e hse)
              have hfin : (ptsTo tmpPtr .full (gf16ListLeBytes (csTail.take (n - 1))) ∗
                  ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * (n - 1))) .full
                    (polyReduce (polyMul (csTail[n - 1]'(by omega)).value y.value)) ∗
                  ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (n - 1 + 1))) .full (gf16ListLeBytes (csTail.drop (n - 1 + 1)))) =
                  ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y cs)) := by
                rw [hcsTail_take, hcsTail_last, hcsTail_drop, show gf16ListLeBytes [] = [] from rfl, ptsTo_nil, sepConj_emp]
                have hpl := parallelMult_take_last y cs (by omega)
                simp only [hcs_len] at hpl
                rw [← hpl, gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length, parallelMult_length]; omega),
                    gf16ListLeBytes_length, parallelMult_length, List.length_take_of_le (by omega),
                    show (n - 1) * 2 = 2 * (n - 1) by omega]
                simp [gf16ListLeBytes, ptsToU16]
              rw [← hfin]; sep_perm))
          simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, hr0, hr1]
          unfold ptsToU16 at hjoin_next
          rw [← hjoin_next]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
      | succ it'' =>
        prog_branch_false by
          rw [hadd2]; simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
        dsimp only [v1_0, v1_1, p0, p1] at hr0 hr1
        rw [hadd2, hadd4]
        refine Entails.trans ?_ (ih (i + 2) v8_1 v9_1 v10_1 (by omega) (by omega) (by omega) hs1)
        simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, hr0, hr1]
        unfold ptsToU16 at hjoin_next
        rw [← hjoin_next]
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
    -- Dispatch B116 on SpqrOnceStorageInv pl
    unfold SpqrOnceStorageInv
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun init => ?_
    cases init with
    | false =>
      dsimp only [SpqrOnceStorageAt]
      rw [hfc]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (spqrWritableInit_unpack pl halign_stor)) ?_)
      dsimp only
      simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hstor_al, hstor_bnd⟩ => ?_
      prog_enter
      prog_steps_block 5
      refine ProofLib.V4.Tactics.wpOps_assert_erased
        (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg _ {} _)
        (by
          change ((pl.atomAddr storageAtom.id + 16#64 &&& 3#64) == 0#64) = true
          rw [beq_iff_eq]; exact storage_align4_bv hstor_al) ?_
      prog_steps_block
      have hne : (VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE != 0#32) = true := by decide
      simp only [hne, ↓reduceIte]
      -- B119: store c0 at ab 0 + 12, call Once::call, reload c0, check flag == 1 → B118
      rw [hfp]
      prog_steps_block
      have ha16 : pl.atomAddr storageAtom.id + 8#64 + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      simp only [Val.encodeLE, Val.as64, Val.asInt, ↓reduceDIte]
      refine Entails.trans (by sep_perm) (sum_call_once m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab (ab 0 + 1264#64) (ab 0 + 1296#64)
        (pl.atomAddr storageAtom.id + 8#64 + 8#64) 1#64 (pl.atomAddr forceVtableAtom.id)
        (pnSymAddr pl 30) rfl ha16 rfl hstor_al hstor_bnd ?_)
      rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
        CpuCheck.spqrCpuStorageReadyAt_one_eq]
      simp only [sepConj_assoc, sepConj_pure_pull_r]
      refine pure_sepConj_elim_left fun ⟨hstor_al', hstor_bnd'⟩ => ?_
      prog_steps_block
      rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
      have hs1 := simdRegsOk_of_preserveLow64 hsc hv8_1 hv9_1 hv10_1
      have h12_un : ptsTo (ab 0 + 12#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (cs[i]'(by omega)).value))) ⊢
          |==> ptsToUninit (ab 0 + 12#64) 4 :=
        (length_leBytes32 _).symm ▸ ptsTo_uninit_of_full _ _
      have h1264_un := ptsToU64_weaken_uninit (ab 0 + 1264#64) (ab 0 + 1296#64)
      have h1296_un := ptsToU64_weaken_uninit (ab 0 + 1296#64) 0#64
      have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
          AtomSep.cpuPmull) ⊢
          SpqrCpuStorageHwReady pl := by
        rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
          CpuCheck.spqrCpuStorageReadyAt_one_eq]
        exact pure_sepConj_intro_left ⟨hstor_al', hstor_bnd'⟩ Entails.rfl
      have hc0_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (cs[i]'(by omega)).value)) =
          BitVec.zeroExtend 64 (cs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      rw [hc0_eq, ← hfp]
      have habs118 : ProofLib.Core.V5.blockAbsorbsBupd
          GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 118 false = true := by decide
      refine Entails.trans ?_ (Entails.trans (bupd_mono (h118 v8_1 v9_1 v10_1 hs1))
        (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs118))
      have hall := bjoin h12_un (bjoin h1264_un (bjoin h1296_un (Entails.trans hpack (bupd_intro _))))
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    | true =>
      dsimp only [SpqrOnceStorageAt]
      rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
        CpuCheck.spqrCpuStorageReadyAt_one_eq, hfc]
      simp only [sepConj_assoc, sepConj_pure_pull_r]
      refine pure_sepConj_elim_left fun ⟨hstor_al, hstor_bnd⟩ => ?_
      prog_enter
      prog_steps_block 5
      refine ProofLib.V4.Tactics.wpOps_assert_erased
        (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg _ {} _)
        (by
          change ((pl.atomAddr storageAtom.id + 16#64 &&& 3#64) == 0#64) = true
          rw [beq_iff_eq]; exact storage_align4_bv hstor_al) ?_
      prog_steps_block
      have hne : (VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE != 0#32) = false := by decide
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
          AtomSep.cpuPmull) ⊢
          SpqrCpuStorageHwReady pl := by
        rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
          CpuCheck.spqrCpuStorageReadyAt_one_eq]
        exact pure_sepConj_intro_left ⟨hstor_al, hstor_bnd⟩ Entails.rfl
      refine Entails.trans ?_ (h118 v8c v9c v10c hsc)
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack) |>.trans (by sep_perm)

@[local prog_isa_raw 0x858]
private theorem wpOps_isaRaw_ext16_8 {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn vm : BitVec 128}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (ProofLib.Arm64.V4.evalSimdExtVal true 8#4 vn vm) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x858 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change ProofLib.Arm64.V4.arm64RawSimdEval (ProofLib.Arm64.V4.SimdRawKey.ext true 8#4).toRawId
      [.v128 vn, .v128 vm] = _
    simp [ProofLib.Arm64.V4.arm64RawSimdEval, ProofLib.Arm64.V4.SimdRawKey.ofRawId?_toRawId,
      ProofLib.Arm64.V4.simdExtValid]) hCont

private theorem v5_parallel_mult_109 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (k n : Nat) (ys : List GF16) (cs : List GF16)
    (rowPtr tmpPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hys_len : ys.length = n) (hcs_len : cs.length = n) (hk : k < n) (hn65536 : n ≤ 65536)
    (hrow_bnd : rowPtr.toNat + 2 * n ≤ 2 ^ 64) (htmp_bnd : tmpPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk127 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
       ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult (ys[k]'(by omega)) cs)) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ Scratch112OrUninit (ab 0) ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 127
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 24#64, .v128 v8', .v128 v9', .v128 v10', .int .w64 ptPtr]) :
    (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
     ptsToUninit tmpPtr (2 * n) ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
     ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
     ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToUninit (ab 0 + 1336#64) 8 ∗
     ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
     ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
     ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
     ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
     ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
     RODataAtomLoaded reduceBytesAtom pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 109
      [.int .w64 tmpPtr, .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k),
       .int .w64 fp, .int .w64 rowPtr, .int .w64 (BitVec.ofNat 64 n), .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 (BitVec.ofNat 64 (2 * n)), .int .w64 ptPtr] := by
  have h2n_un : ptsToUninit tmpPtr (2 * n) = ptsToUninit tmpPtr (BitVec.ofNat 64 (2 * n)).toNat := by
    congr 1; simp; omega
  have h4k : (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  rw [h2n_un, hfp]
  prog_steps_block
  refine Entails.trans (by sep_perm) (sum_call_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab tmpPtr rowPtr (BitVec.ofNat 64 (2 * n)) .full (gf16ListLeBytes cs) rfl
    (by rw [gf16ListLeBytes_length, hcs_len]; simp; omega)
    (by simp; omega) (by simp; omega) fun _mcRet => ?_)
  have hpt_f := ptsTo_pt_y_focus ptPtr ys (k := k) (by omega) (by omega)
  rw [hpt_f]
  prog_steps_block
  rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
  have hs1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
  rw [← hpt_f]
  by_cases hn1 : n = 1
  · prog_branch_false by simp [hn1]
    prog_steps_block
    rw [← hfp]
    refine Entails.trans ?_ (v5_pmult_tail_122 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab post fp hfp 0 k n (ys[k]'(by omega)) cs tmpPtr ptPtr v8_1 v9_1 v10_1
      (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗ ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ Scratch112OrUninit (ab 0) ∗ R)
      halign_stor hcs_len (by omega) hn65536 hs1
      (fun v8e v9e v10e hse => by
        refine Entails.trans ?_ (hk127 v8e v9e v10e hse)
        rcases cs with _ | ⟨c0, _ | ⟨c1, _⟩⟩ <;> simp [hn1] at hcs_len
        simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, gf16ListLeBytes,
          List.flatMap_nil, List.flatMap_cons, List.append_nil, ptsTo_nil, emp_sepConj,
          parallelMult, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul,
          List.getElem_cons_zero]
        rw [show (2 * 0 : Nat) = 0 from rfl, BitVec.add_zero]
        unfold ptsToU16; sep_perm))
    have hscr : ptsToUninit (ab 0 + 336#64) 112 ⊢ Scratch112OrUninit (ab 0) :=
      sepExists_intro (fun b : Bool => if b then ptsToUninit (ab 0 + 336#64) 112 else
        ∃ₛ v0 v1 v2 v3 v4 v5 v6 : BitVec 128,
          ptsToU128 (ab 0 + 336#64) .full v0 ∗ ptsToU128 (ab 0 + 352#64) .full v1 ∗
          ptsToU128 (ab 0 + 368#64) .full v2 ∗ ptsToU128 (ab 0 + 384#64) .full v3 ∗
          ptsToU128 (ab 0 + 400#64) .full v4 ∗ ptsToU128 (ab 0 + 416#64) .full v5 ∗
          ptsToU128 (ab 0 + 432#64) .full v6) true
    unfold ptsToU64
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hscr) |>.trans (by sep_perm)
  · prog_branch_true by
      simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    -- B111: reads ab 0 + 144/160/176, writes ab 0 + 336..448 (7 × 16B), jumps to B115
    have h112_sp : ptsToUninit (ab 0 + 336#64) 112 =
        (ptsToUninit (ab 0 + 336#64) 16 ∗ ptsToUninit (ab 0 + 352#64) 16 ∗
         ptsToUninit (ab 0 + 368#64) 16 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
         ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 16 ∗
         ptsToUninit (ab 0 + 432#64) 16) := by
      rw [show (112 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    rw [h112_sp]
    prog_steps_block 250
    rw [← hfp]
    refine Entails.trans ?_ (v5_pmult_loop2_115 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab post fp hfp k n (ys[k]'(by omega)) cs tmpPtr ptPtr _ _ _ v8_1 v9_1 v10_1
      (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       Scratch112OrUninit (ab 0) ∗ R)
      halign_stor hcs_len (by omega) hn65536 hs1
      (fun v8e v9e v10e hse => Entails.trans (by sep_perm) (hk127 v8e v9e v10e hse)))
    have hpack_scr : ∀ (v0 v4 v3 v2 v1 v6 v5 : BitVec 128) (F : SepProp),
        (ptsTo (ab 0 + 336#64) .full (leBytes128 v0) ∗
         ptsTo (ab 0 + 400#64) .full (leBytes128 v4) ∗
         ptsTo (ab 0 + 384#64) .full (leBytes128 v3) ∗
         ptsTo (ab 0 + 368#64) .full (leBytes128 v2) ∗
         ptsTo (ab 0 + 352#64) .full (leBytes128 v1) ∗
         ptsTo (ab 0 + 432#64) .full (leBytes128 v6) ∗
         ptsTo (ab 0 + 416#64) .full (leBytes128 v5) ∗ F) ⊢
        Scratch112OrUninit (ab 0) ∗ F := by
      intro v0 v4 v3 v2 v1 v6 v5 F
      have hcore :
          (ptsTo (ab 0 + 336#64) .full (leBytes128 v0) ∗
           ptsTo (ab 0 + 400#64) .full (leBytes128 v4) ∗
           ptsTo (ab 0 + 384#64) .full (leBytes128 v3) ∗
           ptsTo (ab 0 + 368#64) .full (leBytes128 v2) ∗
           ptsTo (ab 0 + 352#64) .full (leBytes128 v1) ∗
           ptsTo (ab 0 + 432#64) .full (leBytes128 v6) ∗
           ptsTo (ab 0 + 416#64) .full (leBytes128 v5)) ⊢ Scratch112OrUninit (ab 0) := by
        refine Entails.trans ?_ (sepExists_intro (fun b : Bool => if b then ptsToUninit (ab 0 + 336#64) 112 else
          ∃ₛ v0 v1 v2 v3 v4 v5 v6 : BitVec 128,
            ptsToU128 (ab 0 + 336#64) .full v0 ∗ ptsToU128 (ab 0 + 352#64) .full v1 ∗
            ptsToU128 (ab 0 + 368#64) .full v2 ∗ ptsToU128 (ab 0 + 384#64) .full v3 ∗
            ptsToU128 (ab 0 + 400#64) .full v4 ∗ ptsToU128 (ab 0 + 416#64) .full v5 ∗
            ptsToU128 (ab 0 + 432#64) .full v6) false)
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ v0)
        refine Entails.trans ?_ (sepExists_intro _ v1)
        refine Entails.trans ?_ (sepExists_intro _ v2)
        refine Entails.trans ?_ (sepExists_intro _ v3)
        refine Entails.trans ?_ (sepExists_intro _ v4)
        refine Entails.trans ?_ (sepExists_intro _ v5)
        refine Entails.trans ?_ (sepExists_intro _ v6)
        unfold ptsToU128; sep_perm
      exact Entails.trans (by sep_perm) (sepConj_mono_left F hcore)
    simp only [Val.encodeLE, Val.as128]
    unfold ptsToU64
    exact Entails.trans (hpack_scr _ _ _ _ _ _ _ _) (by sep_perm)

/-! ## 4. Polynomial `add_assign` (`B127..B132 → B105`) & Master Lagrange Sum (`B104..B139`) -/

private theorem v5_add_assign_127 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (k n : Nat) (accCs tmpCs : List GF16)
    (sumPtr tmpPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (hn1 : 1 ≤ n) (hn65536 : n ≤ 65536) (htmp_len : tmpCs.length = n)
    (hacc_len : accCs.length = 0 ∨ accCs.length = n)
    (hk105 :
      (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
       ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
       ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs accCs tmpCs)) ∗
       ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 105
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
         .int .w64 fp, .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10,
         .int .w64 (BitVec.ofNat 64 (2 * n)), .int .w64 ptPtr]) :
    (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
     ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 accCs.length) ∗
     ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
     (if accCs.length = 0 then ptsToUninit sumPtr (2 * n) else ptsTo sumPtr .full (gf16ListLeBytes accCs)) ∗
     ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 127
      [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
       .int .w64 fp, .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr] := by
  rw [hfp]
  prog_steps_block
  rcases hacc_len with h0 | hn
  · have hacc_nil : accCs = [] := List.eq_nil_of_length_eq_zero h0
    subst hacc_nil
    simp only [List.length_nil, ↓reduceIte]
    suffices hcopy : ∀ (rem i : Nat), 1 ≤ rem → i + rem = n →
        (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 i) ∗
         ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
         ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take i)) ∗
         ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) (2 * rem) ∗
         ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R) ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 129
          [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
           .int .w64 (ab 0 + 1360#64), .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 (2 * rem)), .int .w64 24#64,
           .v128 v8, .v128 v9, .v128 v10, .int .w64 (BitVec.ofNat 64 (2 * n)), .int .w64 ptPtr] by
      refine Entails.trans ?_ (hcopy n 0 hn1 (by omega))
      simp [gf16ListLeBytes, ptsTo_nil]; sep_perm
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ rem' ih =>
      intro i _ hsum
      have h2i : (BitVec.ofNat 64 i <<< 1) = BitVec.ofNat 64 (2 * i) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      have htf := ptsTo_gf16_focus tmpPtr tmpCs (i := i) (by omega) (by omega)
      have hun_sp : ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) =
          (ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) 2 ∗
           ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * rem')) := by
        rw [show 2 * (rem' + 1) = 2 + 2 * rem' by omega, ptsToUninit_add (by omega),
            BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
      prog_steps_block
      prog_branch_false by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [htf]
      prog_steps_block
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hun_sp]
      prog_steps_block
      have htr : (BitVec.zeroExtend 64 (tmpCs[i]'(by omega)).value).truncate 16 = (tmpCs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      have hjoin_s :
          (ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take i)) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (tmpCs[i]'(by omega)).value) =
          ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take (i + 1))) := by
        rw [List.take_succ_eq_append_getElem (by omega), gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, List.length_take_of_le (by omega), show i * 2 = 2 * i by omega]
        simp [gf16ListLeBytes, ptsToU16]
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [hi1]
      cases rem' with
      | zero =>
        prog_branch_false by decide
        prog_steps_block
        have hadd_nil : Poly.addAssignCoeffs [] tmpCs = tmpCs := by cases tmpCs <;> rfl
        rw [show i + 1 = n by omega] at hjoin_s htf ⊢
        rw [show tmpCs.take n = tmpCs from List.take_of_length_le (by omega)] at hjoin_s
        rw [← hfp]
        refine Entails.trans ?_ hk105
        simp only [Val.encodeLE, Val.as64]
        unfold ptsToU16 at hjoin_s ⊢; unfold ptsToU64
        rw [hadd_nil, htf, ← hjoin_s, show 2 * 0 = 0 from rfl, ptsToUninit_zero]; sep_perm
      | succ rem'' =>
        have hsub2 : BitVec.ofNat 64 (2 * (rem'' + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (rem'' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        prog_branch_true by
          simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [hsub2]
        refine Entails.trans ?_ (ih (i + 1) (by omega) (by omega))
        simp only [Val.encodeLE, Val.as64]
        unfold ptsToU16 at hjoin_s ⊢; unfold ptsToU64
        rw [htf, ← hjoin_s]; sep_perm
  · rw [hn]; simp only [show n ≠ 0 by omega, ↓reduceIte]
    suffices hxor : ∀ (rem i : Nat), 1 ≤ rem → i + rem = n →
        (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 1336#64) .full (BitVec.ofNat 64 (2 * n)) ∗
         ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) ++ accCs.drop i)) ∗
         ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R) ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 129
          [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 tmpPtr,
           .int .w64 (ab 0 + 1360#64), .int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 n),
           .int .w64 (BitVec.ofNat 64 (2 * rem)), .int .w64 24#64,
           .v128 v8, .v128 v9, .v128 v10, .int .w64 (BitVec.ofNat 64 (2 * n)), .int .w64 ptPtr] by
      refine Entails.trans ?_ (hxor n 0 hn1 (by omega))
      simp [Poly.addAssignCoeffs]; sep_perm
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ rem' ih =>
      intro i _ hsum
      have h2i : (BitVec.ofNat 64 i <<< 1) = BitVec.ofNat 64 (2 * i) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      let curS := Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) ++ accCs.drop i
      have hpre_len : (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i)).length = i := by
        rw [addAssignCoeffs_length_eq _ _ (.inr (by simp [hn, htmp_len])), List.length_take_of_le (by omega)]
      have hcur_len : curS.length = n := by simp [curS, hpre_len, hn]; omega
      have hcur_i : curS[i]'(by omega) = accCs[i]'(by omega) := by
        simp [curS, List.getElem_append_right (by omega : hpre_len ▸ Nat.le_refl _), hpre_len]
      have hcur_take : curS.take i = Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hcur_drop : curS.drop (i + 1) = accCs.drop (i + 1) := by
        dsimp only [curS]
        rw [List.drop_append, hpre_len, show i + 1 - i = 1 by omega,
            List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
            show i + 1 = 1 + i by omega]
      have hsf : ptsTo sumPtr .full (gf16ListLeBytes curS) =
          (ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i))) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (accCs[i]'(by omega)).value ∗
           ptsTo (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (accCs.drop (i + 1)))) := by
        have h := ptsTo_gf16_focus sumPtr curS (i := i) (by omega) (by omega)
        rw [hcur_i, hcur_take, hcur_drop] at h; exact h
      have htf := ptsTo_gf16_focus tmpPtr tmpCs (i := i) (by omega) (by omega)
      prog_steps_block
      prog_branch_true by simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
      rw [hsf, htf]
      prog_steps_block
      have hxor_val : (BitVec.zeroExtend 32 (accCs[i]'(by omega)).value ^^^
          BitVec.zeroExtend 32 (tmpCs[i]'(by omega)).value).truncate 16 =
          (GF16.add (accCs[i]'(by omega)) (tmpCs[i]'(by omega))).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [GF16.add, BitVec.truncate_eq_setWidth, hb]
      have hjoin_s :
          (ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i))) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (GF16.add (accCs[i]'(by omega)) (tmpCs[i]'(by omega))).value ∗
           ptsTo (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (accCs.drop (i + 1)))) =
          ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take (i + 1)) (tmpCs.take (i + 1)) ++ accCs.drop (i + 1))) := by
        rw [← addAssignCoeffs_take_succ accCs tmpCs (by omega) (by omega), List.append_assoc, gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length, hpre_len]; omega),
            gf16ListLeBytes_length, hpre_len, show i * 2 = 2 * i by omega]
        congr 1
        rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, show ([GF16.add _ _] : List GF16).length * 2 = 2 by rfl,
            show (sumPtr + BitVec.ofNat 64 (2 * i)) + 2#64 = sumPtr + BitVec.ofNat 64 (2 * (i + 1)) by
              rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                  ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]]
        simp [gf16ListLeBytes, ptsToU16]
      cases rem' with
      | zero =>
        prog_branch_true by decide
        have hfin : Poly.addAssignCoeffs (accCs.take (i + 1)) (tmpCs.take (i + 1)) ++ accCs.drop (i + 1) =
            Poly.addAssignCoeffs accCs tmpCs := by
          rw [show i + 1 = n by omega, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
              List.drop_of_length_le (by omega), List.append_nil]
        rw [hfin] at hjoin_s
        rw [← hfp]
        refine Entails.trans ?_ hk105
        simp only [hxor_val]
        unfold ptsToU16 at hjoin_s
        rw [htf, ← hjoin_s]; sep_perm
      | succ rem'' =>
        have hsub2 : BitVec.ofNat 64 (2 * (rem'' + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (rem'' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [hsub2, hi1]
        refine Entails.trans ?_ (ih (i + 1) (by omega) (by omega))
        simp only [hxor_val]
        unfold ptsToU16 at hjoin_s
        rw [htf, ← hjoin_s]; sep_perm

set_option maxHeartbeats 600000 in
/-- Master Lagrange-sum theorem (`B104..B139 → B140`), directly discharging `BasisDoneCont`. -/
theorem v5_lagrange_sum_104 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j : Nat) (selfPtr ptPtr : BitVec 64) (ys : List GF16)
    (pa sa : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hj : j < 16) (hn1 : 1 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hpa_sum : lagrangeSumPhysCost ys.length ≤ pa - basisMaxPhysCost ys.length)
    (hsa_sum : lagrangeSumSlotsCost ys.length ≤ sa - basisMaxSlotsCost ys.length)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j selfPtr ys
      (pa - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
      (sa - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length)
      (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       ptsToUninit (ab 0 + 880#64) 24 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OptPtVecBlock m.Block ptPtr ys.length ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) := by
  intro basisPtr sumPtr v8 v9 v10 hsimd hb_ne _hb_al _hb_bnd hs_ne hs_al hs_bnd
  let n := ys.length
  let pts := PolyEncoder.enumeratePts 0 ys
  let basis := completeBasisPolys pts
  have hpts_len : pts.length = n := enumeratePts_length 0 ys
  have hbasis_len : basis.length = n := by
    dsimp only [basis]; rw [(completeBasisPolys_lengths pts).1, hpts_len]
  have hbasis_each : ∀ p ∈ basis, p.coefficients.length = n := by
    intro p hp; have h := (completeBasisPolys_lengths pts).2 p hp; rw [hpts_len] at h; exact h
  let pBase := pa - basisMaxPhysCost n
  let sBase := sa - basisMaxSlotsCost n
  let pEnd := pBase - lagrangeSumPhysCost n
  let sEnd := sBase - lagrangeSumSlotsCost n
  -- Step 1: B134..B139 basis cleanup → B140
  have h134 : ∀ (v8f v9f v10f : BitVec 128), SimdRegsOk v8f v9f v10f →
      (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
       ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
       ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗
       PolySliceOwn m.Block basisPtr .full basis ∗ m.Block basisPtr (24 * n) ∗
       ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n) ∗
       DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
       ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pEnd sEnd ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 134
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 fp, .int .w64 basisPtr, .int .w64 24#64,
         .v128 v8f, .v128 v9f, .v128 v10f, .int .w64 ptPtr,
         .v128 0x00080008000800080008000800080008#128] := by
    intro v8f v9f v10f hsf
    have h888_pair :
        (ptsToU64 (ab 0 + 888#64) .full sumPtr ∗ ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n)) =
        ptsToU128 (ab 0 + 880#64 + 8#64) .full (BitVec.ofNat 64 n ++ sumPtr) := by
      rw [show ab 0 + 880#64 + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl,
          ptsTo_u128_pair64, show ab 0 + 888#64 + 8#64 = ab 0 + 896#64 by rw [BitVec.add_assoc]; rfl]
    have ha864 : ab 0 + 480#64 + 0x180#64 = ab 0 + 864#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha864]
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq h888_pair)) ?_)
    prog_steps_block
    rw [ha864, ← h888_pair]
    -- Loop B136..B137..B135 freeing each basis[i] buffer
    suffices hfree_basis : ∀ (rem i : Nat) (v8b v9b v10b : BitVec 128),
        1 ≤ rem → i + rem = n → SimdRegsOk v8b v9b v10b →
        (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
         ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
         ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo (ab 0 + 864#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
         ptsToUninit basisPtr (24 * i) ∗
         PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * i)) .full (basis.drop i) ∗
         m.Block basisPtr (24 * n) ∗
         ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n) ∗
         DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
         ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
         ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
         ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
         ptsToUninit (ab 0 + 1336#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pEnd sEnd ∗ R) ⊢
        (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 136
          [.int .w64 (BitVec.ofNat 64 rem), .int .w64 0x7ffffffffffffffe#64, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 n), .int .w64 (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64),
           .int .w64 basisPtr, .int .w64 24#64, .v128 v8b, .v128 v9b, .v128 v10b,
           .int .w64 ptPtr, .v128 0x00080008000800080008000800080008#128] by
      have h0 := hfree_basis n 0 v8f v9f v10f hn1 (by omega) hsf
      simp only [Nat.mul_zero, BitVec.add_zero, ptsToUninit_zero, List.drop_zero] at h0
      exact Entails.trans (by sep_perm) h0
    intro rem; induction rem with
    | zero => intro _ _ _ _ h1; omega
    | succ rem' ih =>
      intro i v8b v9b v10b _ hsum hsb
      have hdrop_eq : basis.drop i = basis[i]'(by omega) :: basis.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop_eq, PolySliceOwn, PolyOwn, SpqrFlatVecOwn]
      simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      refine sepExists_elim fun rCap => sepExists_elim fun rPtr => ?_
      simp only [sepConj_assoc, sepConj_pure_pull_r]
      refine pure_sepConj_elim_left fun ⟨_hsl_b, _hlen_d, hle_c, hcap_max, _hcap_m, hr_ne, _hr_al, _hr_bnd⟩ => ?_
      have hblen : (basis[i]'(by omega)).coefficients.length = n := hbasis_each _ (List.getElem_mem _)
      have hcap_pos : 1 ≤ rCap := by rw [gf16ListLeBytes_length, hblen] at hle_c; omega
      simp only [show rCap ≠ 0 by omega, ↓reduceIte]
      have hnext_slot : (basisPtr + BitVec.ofNat 64 (24 * i)) + 24#64 = basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
      rw [hnext_slot]
      prog_steps_block
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at hcap_max this; omega
      prog_steps_block
      have hrow_un : (ptsTo rPtr .full (gf16ListLeBytes (basis[i]'(by omega)).coefficients) ∗
          ptsToUninit (rPtr + BitVec.ofNat 64 ((gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2 * 2))
            ((rCap - (gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2) * 2)) ⊢
          |==> ptsToUninit rPtr (rCap * 2) := by
        have hl : (gf16ListLeBytes (basis[i]'(by omega)).coefficients).length = 2 * n := by
          rw [gf16ListLeBytes_length, hblen]; omega
        rw [hl, show 2 * n / 2 = n by omega, show n * 2 = 2 * n by omega,
            show (rCap - n) * 2 = rCap * 2 - 2 * n by omega]
        have hsp : ptsToUninit rPtr (rCap * 2) =
            (ptsToUninit rPtr (2 * n) ∗ ptsToUninit (rPtr + BitVec.ofNat 64 (2 * n)) (rCap * 2 - 2 * n)) := by
          conv_lhs => rw [show rCap * 2 = 2 * n + (rCap * 2 - 2 * n) by omega, ptsToUninit_add (by omega)]
        rw [hsp]; exact bjoin (ptsTo_weaken_uninit rPtr _ (2 * n) hl) (bupd_intro _)
      have hslot_un : (ptsToUninit basisPtr (24 * i) ∗
          ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64) .full rPtr ∗
          ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i) + 16#64) .full
            (BitVec.ofNat 64 ((gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2))) ⊢
          |==> ptsToUninit basisPtr (24 * (i + 1)) := by
        rw [show 24 * (i + 1) = 24 * i + 24 by omega, ptsToUninit_add (by omega)]
        exact bjoin (bupd_intro _) (ptsToU64_3_weaken_uninit _ _ _ _)
      have h2rcap : (BitVec.ofNat 64 rCap <<< 1).toNat = rCap * 2 := by
        simp [BitVec.toNat_shiftLeft] at hcap_max ⊢; omega
      -- Weaken both row buffer and slot header before `call dealloc rPtr` (absorbs bupd!)
      refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
      refine Entails.trans (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (bjoin hrow_un hslot_un)) (bupd_frame_r _ _)))
        (bupd_mono ?_)
      refine Entails.trans (by sep_perm) (sum_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab rPtr (BitVec.ofNat 64 rCap <<< 1) 2#64 (rCap * 2) pEnd sEnd rfl hr_ne h2rcap ?_)
      have hhm : m.Heap (pEnd + freePhysRefund (rCap * 2)) sEnd ⊢ m.Heap pEnd sEnd :=
        m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
      refine Entails.trans (sepConj_mono_left _ hhm) ?_
      prog_steps_block
      rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
      have hs1 := simdRegsOk_of_preserveLow64 hsb hv8_1 hv9_1 hv10_1
      prog_steps_block
      cases rem' with
      | zero =>
        prog_branch_true by decide
        -- B138 → B139: dealloc basisPtr (24 * n), jump B140
        prog_steps_block
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        prog_steps_block
        have h24n : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 : BitVec 64) = BitVec.ofNat 64 (24 * n) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_add]; omega
        rw [h24n, show i + 1 = n by omega, List.drop_of_length_le (by omega), PolySliceOwn]
        have h880_back : (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
            ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
            ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 n)) ⊢
            |==> ptsToUninit (ab 0 + 880#64) 24 := by
          have h := ptsToU64_3_weaken_uninit (ab 0 + 880#64) (BitVec.ofNat 64 n) sumPtr (BitVec.ofNat 64 n)
          rw [BitVec.add_assoc, BitVec.add_assoc] at h; exact h
        have h40_un := ptsToU64_weaken_uninit (ab 0 + 40#64) (BitVec.ofNat 64 n)
        have h128_un := ptsToU64_weaken_uninit (ab 0 + 128#64) ptPtr
        have h280_un := ptsToU64_weaken_uninit (ab 0 + 280#64) basisPtr
        have hall_un := bjoin h880_back (bjoin h40_un (bjoin h128_un h280_un))
        refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
        refine Entails.trans (Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hall_un) (bupd_frame_r _ _)))
          (bupd_mono ?_)
        refine Entails.trans (by sep_perm) (sum_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab basisPtr (BitVec.ofNat 64 (24 * n)) 8#64 (24 * n) pEnd sEnd rfl hb_ne
          (by simp; omega) ?_)
        have hhm2 : m.Heap (pEnd + freePhysRefund (24 * n)) sEnd ⊢ m.Heap pEnd sEnd :=
          m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
        refine Entails.trans (sepConj_mono_left _ hhm2) ?_
        prog_steps_block
        rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
        have hs2 := simdRegsOk_of_preserveLow64 hs1 hv8_2 hv9_2 hv10_2
        refine Entails.trans ?_ (v5_slot_writeback_140 m allocSN deallocSN reallocSN
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post fp j selfPtr ptPtr sumPtr ys
          v8_2 v9_2 v10_2 pEnd sEnd _ hj hn65536 hs2
          (by simp only [show ys.length ≠ 0 by omega, ↓reduceIte]; exact ⟨hs_ne, hs_al, hs_bnd⟩) hcont)
        simp only [show ys.length ≠ 0 by omega, ↓reduceIte]; sep_perm
      | succ rem'' =>
        have hsub1 : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        have hp_next : basisPtr + BitVec.ofNat 64 (24 * i) + 32#64 =
            basisPtr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 := by
          rw [show (32#64 : BitVec 64) = 24#64 + 8#64 from rfl,
              ← BitVec.add_assoc (basisPtr + BitVec.ofNat 64 (24 * i)), hnext_slot]
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        rw [hsub1, hp_next]
        exact Entails.trans (by sep_perm) (ih (i + 1) v8_1 v9_1 v10_1 (by omega) (by omega) hs1)
  -- Step 2: B104 setup + outer loop B107..B108..B109..B127..B105..B106
  have h880_sp : ptsToUninit (ab 0 + 880#64) 24 =
      (ptsToUninit (ab 0 + 880#64) 8 ∗ ptsToUninit (ab 0 + 888#64) 8 ∗ ptsToUninit (ab 0 + 896#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h880_sp]
  prog_steps_block
  -- Loop invariant for B107 (k = 0..n-1)
  let accAt : Nat → Poly := fun k =>
    ((pts.zip basis).take k).foldl (fun out (pt, poly) => out.addAssign (poly.multAssign pt.y)) (Poly.zero n)
  have hacc_len : ∀ k ≤ n, (accAt k).coefficients.length = 0 ∨ (accAt k).coefficients.length = n := by
    intro k hk; induction k with
    | zero => left; rfl
    | succ k' ih =>
      right
      have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
      have htk : (pts.zip basis).take (k' + 1) = (pts.zip basis).take k' ++ [(pts[k']'(by omega), basis[k']'(by omega))] := by
        rw [List.take_succ_eq_append_getElem (by omega)]; simp
      change (Poly.coefficients (((pts.zip basis).take (k' + 1)).foldl _ _)).length = n
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [Poly.addAssign, Poly.multAssign]
      have hp : (parallelMult (pts[k']'(by omega)).y (basis[k']'(by omega)).coefficients).length = n := by
        rw [parallelMult_length]; exact hbasis_each _ (List.getElem_mem _)
      rw [addAssignCoeffs_length_eq _ _ (hp ▸ ih (by omega)), hp]
  have hacc_fin : accAt n = fromCompletePointsVal ys := by
    have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
    dsimp only [accAt, fromCompletePointsVal, Poly.lagrangeSum]
    rw [List.take_of_length_le (by omega), hpts_len]
  suffices houter : ∀ (rem k : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ rem → k + rem = n → SimdRegsOk v8c v9c v10c →
      (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
       ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
       ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
       ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 (accAt k).coefficients.length) ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗
       PolySliceOwn m.Block basisPtr .full basis ∗ m.Block basisPtr (24 * n) ∗
       (if (accAt k).coefficients.length = 0 then ptsToUninit sumPtr (2 * n)
        else ptsTo sumPtr .full (gf16ListLeBytes (accAt k).coefficients)) ∗
       m.Block sumPtr (2 * n) ∗
       DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
       ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
       ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pEnd + rem * mallocPhysCost (2 * n)) (sEnd + rem * mallocSlotsCost (2 * n)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 107
        [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 k), .int .w64 fp,
         .int .w64 basisPtr, .int .w64 24#64, .v128 v8c, .v128 v9c, .v128 v10c,
         .int .w64 ptPtr, .v128 0x00080008000800080008000800080008#128] by
    refine Entails.trans ?_ (houter n 0 v8 v9 v10 hn1 (by omega) hsimd)
    have hpe : pEnd + n * mallocPhysCost (2 * n) ≤ pBase := by
      dsimp only [pEnd, pBase, n, lagrangeSumPhysCost] at hpa_sum ⊢; omega
    have hse : sEnd + n * mallocSlotsCost (2 * n) ≤ sBase := by
      dsimp only [sEnd, sBase, n, lagrangeSumSlotsCost] at hsa_sum ⊢; omega
    have hm := m.Heap_mono hpe hse
    simp only [accAt, List.take_zero, List.foldl_nil, Poly.zero, List.length_nil, ↓reduceIte,
      Val.encodeLE, Val.as64]
    unfold ptsToU64
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hm) |>.trans (by sep_perm)
  intro rem; induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro k v8c v9c v10c _ hsum hsc
    have hk_lt : k < n := by omega
    have hbf : PolySliceOwn m.Block basisPtr .full basis =
        (PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
         PolyOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * k)) .full (basis[k]'(by omega)) ∗
         PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1))) :=
      polySliceOwn_focus m.Block basisPtr .full basis (by omega)
    have hbk_len : (basis[k]'(by omega)).coefficients.length = n := hbasis_each _ (List.getElem_mem _)
    have hpt_y : (pts[k]'(by omega)).y = ys[k]'(by omega) := by
      have hgen : ∀ (s : Nat) (xs : List GF16) (i : Nat) (hi : i < xs.length),
          ((PolyEncoder.enumeratePts s xs)[i]'(by rw [enumeratePts_length]; exact hi)).y = xs[i]'hi := by
        intro s xs; induction xs generalizing s with
        | nil => intro i hi; simp at hi
        | cons x xs ih => intro i hi; cases i with
          | zero => rfl
          | succ i' => exact ih (s + 1) i' (by simp at hi; omega)
      exact hgen 0 ys k hk_lt
    have hacc_step : accAt (k + 1) = (accAt k).addAssign ((basis[k]'(by omega)).multAssign (ys[k]'(by omega))) := by
      have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
      have htk : (pts.zip basis).take (k + 1) = (pts.zip basis).take k ++ [(pts[k]'(by omega), basis[k]'(by omega))] := by
        rw [List.take_succ_eq_append_getElem (by omega)]; simp
      dsimp only [accAt]
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hpt_y]
    rw [hbf]
    unfold PolyOwn SpqrFlatVecOwn
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun rCap => sepExists_elim fun rowPtr => ?_
    simp only [sepConj_assoc, sepConj_pure_pull_r]
    refine pure_sepConj_elim_left fun ⟨hsl_b, hlen_d, hle_c, hcap_max, hcap_m, hrow_ne, hrow_al, hrow_bnd⟩ => ?_
    have hbytes_len : (gf16ListLeBytes (basis[k]'(by omega)).coefficients).length = 2 * n := by
      rw [gf16ListLeBytes_length, hbk_len]; omega
    have hdiv2 : (gf16ListLeBytes (basis[k]'(by omega)).coefficients).length / 2 = n := by rw [hbytes_len]; omega
    rw [hdiv2]
    prog_steps_block
    have hne0 : (BitVec.ofNat 64 n == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    have hs1 := simdRegsOk_of_preserveLow64 hsc hv8_1 hv9_1 hv10_1
    have h2n_shl : (BitVec.ofNat 64 n <<< 1 : BitVec 64) = BitVec.ofNat 64 (2 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [h2n_shl]
    have h2n_nat : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by simp; omega
    refine Entails.trans (by sep_perm) (sum_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab
      (pEnd + (rem' + 1) * mallocPhysCost (2 * n)) (sEnd + (rem' + 1) * mallocSlotsCost (2 * n))
      (BitVec.ofNat 64 (2 * n)) 2#64 (2 * n) rfl h2n_nat
      (by omega) (by simp [MAX_MALLOC_REQ]; omega) (by decide) (by simp; omega)
      (by simp [Nat.add_mul]; omega) (by simp [Nat.add_mul]; omega)
      fun tmpPtr htmp_ne _htmp_al htmp_bnd => ?_)
    prog_steps_block
    rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
    have hs2 := simdRegsOk_of_preserveLow64 hs1 hv8_2 hv9_2 hv10_2
    prog_branch_false by simp [htmp_ne]
    have hk_b : k < basis.length := by omega
    have hr_pos : rCap ≠ 0 := by rw [hbytes_len] at hle_c; omega
    simp only [hr_pos, ↓reduceIte]
    have hpoly_i :
        (ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
         ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
         m.Block rowPtr (rCap * 2)) ⊢
        PolyOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * k)) .full (basis[k]'hk_b) := by
      unfold PolyOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ rCap)
      refine Entails.trans ?_ (sepExists_intro _ rowPtr)
      dsimp only; rw [hdiv2]; simp only [hr_pos, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hsl_b, by rw [← hdiv2]; exact hlen_d, by rw [← hdiv2]; exact hle_c,
        hcap_max, hcap_m, hrow_ne, hrow_al, hrow_bnd⟩ (by sep_perm)
    have hrepack_basis :
        (PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
         ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
         m.Block rowPtr (rCap * 2) ∗
         PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1))) ⊢
        PolySliceOwn m.Block basisPtr .full basis := by
      rw [hbf]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpoly_i))
    have hp_dec : pEnd + (rem' + 1) * mallocPhysCost (2 * n) - mallocPhysCost (2 * n) =
        pEnd + rem' * mallocPhysCost (2 * n) := by simp [Nat.add_mul]; omega
    have hs_dec : sEnd + (rem' + 1) * mallocSlotsCost (2 * n) - mallocSlotsCost (2 * n) =
        sEnd + rem' * mallocSlotsCost (2 * n) := by simp [Nat.add_mul]; omega
    rw [hp_dec, hs_dec]
    refine Entails.trans (by dsimp only [pts]; sep_perm)
      (v5_parallel_mult_109 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        ab post fp hfp k n ys (basis[k]'hk_b).coefficients rowPtr tmpPtr ptPtr v8_2 v9_2 v10_2
        (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
         ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
         ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 888#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 896#64) .full (BitVec.ofNat 64 (accAt k).coefficients.length) ∗
         ptsToUninit (ab 0 + 864#64) 16 ∗
         PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
         ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
         m.Block rowPtr (rCap * 2) ∗
         PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1)) ∗
         m.Block basisPtr (24 * n) ∗
         (if (accAt k).coefficients.length = 0 then ptsToUninit sumPtr (2 * n)
          else ptsTo sumPtr .full (gf16ListLeBytes (accAt k).coefficients)) ∗
         m.Block sumPtr (2 * n) ∗ m.Block tmpPtr (2 * n) ∗
         DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
         OptPtVecBlock m.Block ptPtr n ∗
         m.Heap (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)) ∗ R)
        halign_stor rfl hbk_len hk_lt hn65536
        (by rw [hbytes_len] at hle_c; omega) htmp_bnd.2 hs2
        (fun v8p v9p v10p hsp => by
          refine Entails.trans (by dsimp only [pts]; sep_perm)
            (v5_add_assign_127 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
              ab post fp hfp k n (accAt k).coefficients (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients)
              sumPtr tmpPtr ptPtr v8p v9p v10p
              (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
               ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
               ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
               ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 n) ∗
               ptsToU64 (ab 0 + 128#64) .full ptPtr ∗
               ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
               ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
               ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
               ptsToUninit (ab 0 + 864#64) 16 ∗
               PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
               ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
               ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
               ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
               ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
               ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
               m.Block rowPtr (rCap * 2) ∗
               PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1)) ∗
               m.Block basisPtr (24 * n) ∗ m.Block sumPtr (2 * n) ∗ m.Block tmpPtr (2 * n) ∗
               DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
               ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
               ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
               ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
               ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
               ptsToUninit (ab 0 + 12#64) 4 ∗ Scratch112OrUninit (ab 0) ∗
               ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
               RODataAtomLoaded reduceBytesAtom pl ∗
               ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
               m.Heap (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)) ∗ R)
              hn1 hn65536 (by rw [parallelMult_length, hbk_len]) (hacc_len k (by omega))
              (by
                -- B105: weaken tmpPtr, scratch112, ab 0 + 1336, then dealloc tmpPtr → B106
                prog_steps_block
                have htmp_un : ptsTo tmpPtr .full
                    (gf16ListLeBytes (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients)) ⊢
                    |==> ptsToUninit tmpPtr (2 * n) :=
                  ptsTo_weaken_uninit tmpPtr _ (2 * n)
                    (by rw [gf16ListLeBytes_length, parallelMult_length, hbk_len]; omega)
                have h1336_un := ptsToU64_weaken_uninit (ab 0 + 1336#64) (BitVec.ofNat 64 (2 * n))
                have hall_un := bjoin htmp_un (bjoin (scratch112_weaken (ab 0)) h1336_un)
                refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
                refine Entails.trans (Entails.trans (by sep_perm)
                    (Entails.trans (sepConj_mono_left _ hall_un) (bupd_frame_r _ _)))
                  (bupd_mono ?_)
                refine Entails.trans (by sep_perm) (sum_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
                  hwcapStackNeed hwcapInv ab tmpPtr (BitVec.ofNat 64 (2 * n)) 2#64 (2 * n)
                  (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n))
                  rfl htmp_ne h2n_nat ?_)
                have hhm : m.Heap (pEnd + rem' * mallocPhysCost (2 * n) + freePhysRefund (2 * n))
                    (sEnd + rem' * mallocSlotsCost (2 * n)) ⊢
                    m.Heap (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)) :=
                  m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
                refine Entails.trans (sepConj_mono_left _ hhm) ?_
                prog_steps_block
                rename_i v8_3 hv8_3 v9_3 hv9_3 v10_3 hv10_3
                have hs3 := simdRegsOk_of_preserveLow64 hsp hv8_3 hv9_3 hv10_3
                prog_steps_block
                have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
                  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
                rw [hk1]
                have hsum_eq : Poly.addAssignCoeffs (accAt k).coefficients
                    (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients) =
                    (accAt (k + 1)).coefficients := by
                  rw [hacc_step]; rfl
                rw [hsum_eq]
                cases rem' with
                | zero =>
                  prog_branch_true by rw [show k + 1 = n by omega]; simp
                  rw [show k + 1 = n by omega] at hrepack_basis ⊢
                  rw [hacc_fin]
                  refine Entails.trans ?_ (h134 v8_3 v9_3 v10_3 hs3)
                  simp only [Nat.zero_mul, Nat.add_zero]
                  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hrepack_basis) |>.trans (by sep_perm)
                | succ rem'' =>
                  prog_branch_false by
                    simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
                  have hlen_next : (accAt (k + 1)).coefficients.length = n := by
                    rw [hacc_step]; dsimp only [Poly.addAssign, Poly.multAssign]
                    have hp : (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients).length = n := by
                      rw [parallelMult_length, hbk_len]
                    rw [addAssignCoeffs_length_eq _ _ (hp ▸ hacc_len k (by omega)), hp]
                  refine Entails.trans ?_ (ih (k + 1) v8_3 v9_3 v10_3 (by omega) (by omega) hs3)
                  simp only [hlen_next, show n ≠ 0 by omega, ↓reduceIte]
                  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hrepack_basis) |>.trans (by sep_perm)))))

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum
