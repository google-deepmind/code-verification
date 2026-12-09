/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolyInterp
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.SimdLib

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` VDec General-`N` Basis Generation (`B80..B82`, `B154..B183 → B104`)

Proves the general-`N` Lagrange basis path (`n ≥ 2`, `n ∉ {3, 5, 30, 34, 36}`):
1. Allocates `ones : Vec<Pt>` (`B80`) and builds `ones = pts.map (fun pt => { x := pt.x, y := 1 })`
   via the 16-wide (`B156..B158`), 4-wide (`B159..B160`), and scalar (`B161..B162`) loops.
2. Restores `OnesSimdSlots` (`B164`), allocates `basis : Vec<Poly>` (`B165..B168`), runs the
   `lagrange_interpolate_prepare` + `lagrange_interpolate_complete` + head-strip loop (`B169..B181`),
   frees `ones`, allocates `sumBuf`, and joins `BasisDoneCont` at `B104` (`B182`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim sepExists_intro
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv SpqrCpuStorageHwReady spqrOnceStorageInv_of_ready
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length PolyLagrangePrepRawPost
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (
  polyLagrangeCompVal polyLagrangeCompVal_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  polyLagrangePtVal polyLagrangePtVal_length completeBasisPolys enumeratePts_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnIR pnCallees pnRetPost pnTailPost
  pnCallees_alloc pnCallees_dealloc pnCallees_noAlloc pnCallees_memcpy
  pnCallees_lagrangePrep pnCallees_lagrangeComp
  SimdRegsOk simdRegsOk_fmov bv_add_ofNat_add ptsTo_u64_pair polySliceOwn_append
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum (
  pack4h pack8h lane16 pack8h_lane16 pack4h_lane16
  eq_pack8h_of_lane16 trunc64_eq_pack4h_of_lane16
  leBytes128_interleave_8h leBytes64_interleave_4h
  enumeratePts_append ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  basisMaxPhysCost basisMaxSlotsCost BasisDoneCont
  ptsToU64_weaken_uninit ptsToU64_3_weaken_uninit polyOwn_of_exact
)
open VDec.IR (IRReaches Val encodeVecN evalSimdThreeSameVal evalSimdInsDupVecVal)

/-! ## 1. Pure `completeOnes`, `OnesSimdSlots`, & NEON Gather Algebra -/

/-- `[{x := start, y := 1}, ..., {x := start + m - 1, y := 1}]`. -/
@[expose] def completeOnes (start : Nat) : Nat → List Pt
  | 0 => []
  | m + 1 => { x := GF16.new (BitVec.ofNat 16 start), y := GF16.ONE } :: completeOnes (start + 1) m

theorem completeOnes_length : ∀ (start m : Nat), (completeOnes start m).length = m
  | _, 0 => rfl
  | s, m + 1 => by simp [completeOnes, completeOnes_length (s + 1) m]

theorem enumeratePts_map_ones :
    ∀ (start : Nat) (ys : List GF16),
      (PolyEncoder.enumeratePts start ys).map (fun pt => { x := pt.x, y := GF16.ONE }) =
        completeOnes start ys.length
  | _, [] => rfl
  | s, _ :: rest => by simp [PolyEncoder.enumeratePts, completeOnes, enumeratePts_map_ones (s + 1) rest]

theorem completeOnes_append :
    ∀ (start a b : Nat),
      completeOnes start (a + b) = completeOnes start a ++ completeOnes (start + a) b
  | _, 0, _ => by simp [completeOnes]
  | s, a + 1, b => by
    simp only [Nat.succ_add, completeOnes, List.cons_append,
      completeOnes_append (s + 1) a b, show s + 1 + a = s + (a + 1) by omega]

/-- Stack-saved NEON `{v2, v3=1.8h}` at `[ab 0 + 196..228]` and `{v0, v1=1.4h}` at `[ab 0 + 228..260]`. -/
@[expose] def OnesSimdSlots (a0 : BitVec 64) : SepProp :=
  (∃ₛ q0 : BitVec 128, ptsToU128 (a0 + 196#64) .full q0) ∗
  ptsToU128 (a0 + 212#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
  (∃ₛ q2 : BitVec 128, ptsToU128 (a0 + 228#64) .full q2) ∗
  ptsToU128 (a0 + 244#64) .full (pack4h 1#16 1#16 1#16 1#16)

private theorem ptsTo_u128_pair (addr : BitVec 64) (q0 q1 : BitVec 128) :
    ptsTo addr .full (leBytes128 q0 ++ leBytes128 q1) =
      (ptsToU128 addr .full q0 ∗ ptsToU128 (addr + 16#64) .full q1) := by
  rw [ptsTo_append (by simp), length_leBytes128]; rfl

private theorem ptsTo_u128_pair64 (addr : BitVec 64) (lo hi : BitVec 64) :
    ptsToU128 addr .full (hi ++ lo) = (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  have hbytes : leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append]
    repeat' apply congrArg₂ List.cons
    all_goals try rfl
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
      simp [show b < 64 by omega, show 8 + b < 64 by omega, show 16 + b < 64 by omega,
        show 24 + b < 64 by omega, show 32 + b < 64 by omega, show 40 + b < 64 by omega,
        show 48 + b < 64 by omega, show 56 + b < 64 by omega,
        show ¬ (64 + b < 64) by omega, show ¬ (64 + (8 + b) < 64) by omega,
        show ¬ (64 + (16 + b) < 64) by omega, show ¬ (64 + (24 + b) < 64) by omega,
        show ¬ (64 + (32 + b) < 64) by omega, show ¬ (64 + (40 + b) < 64) by omega,
        show ¬ (64 + (48 + b) < 64) by omega, show ¬ (64 + (56 + b) < 64) by omega]
  unfold ptsToU128 ptsToU64; rw [hbytes, ptsTo_append (by simp), length_leBytes64]

private theorem leBytes128_inj {a b : BitVec 128} (h : leBytes128 a = leBytes128 b) : a = b := by
  simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hb8 : k % 8 < 8 := by omega
  have h16 : k / 8 < 16 := by omega
  have ex := fun {x y : BitVec 128} {s1 s2 : Nat} (he : BitVec.extractLsb' s1 8 (BitVec.extractLsb' s2 64 x) = BitVec.extractLsb' s1 8 (BitVec.extractLsb' s2 64 y))
      (hs : s1 + k % 8 < 64) (heq : s2 + (s1 + k % 8) = k) => by
    have := congrArg (fun v : BitVec 8 => v.getLsbD (k % 8)) he
    simp only [BitVec.getLsbD_extractLsb', hb8, hs, decide_true, Bool.true_and, heq] at this
    exact this
  rcases hq : k / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ex h0 (by omega) (by omega)
  · exact ex h1 (by omega) (by omega)
  · exact ex h2 (by omega) (by omega)
  · exact ex h3 (by omega) (by omega)
  · exact ex h4 (by omega) (by omega)
  · exact ex h5 (by omega) (by omega)
  · exact ex h6 (by omega) (by omega)
  · exact ex h7 (by omega) (by omega)
  · exact ex h8 (by omega) (by omega)
  · exact ex h9 (by omega) (by omega)
  · exact ex h10 (by omega) (by omega)
  · exact ex h11 (by omega) (by omega)
  · exact ex h12 (by omega) (by omega)
  · exact ex h13 (by omega) (by omega)
  · exact ex h14 (by omega) (by omega)
  · exact ex h15 (by omega) (by omega)
  · omega

private theorem wpOps_load32_u64_at {callees : VDec.IR.CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {P R : SepProp}
    (addr : BitVec 64) (dq : Dfrac) (val : BitVec 32)
    {k : List VDec.IR.Val → SepProp → Prop}
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsToU32 addr dq val ∗ R)
    (hnext : VDec.IR.wpOps callees allocaBase rest
      (.i64 (val.zeroExtend 64) :: env) (ptsToU32 addr dq val ∗ R) k) :
    VDec.IR.wpOps callees allocaBase (.load .W32 false true addrIdx :: rest) env P k := by
  have hdec : VDec.IR.decodeLoadVal .W32 false true (leBytes32 val) = .i64 (val.zeroExtend 64) := by
    simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word32OfBytesLE_leBytes32]
  refine VDec.IR.wpOps_step ⟨dq, leBytes32 val, R, length_leBytes32 val, ?_, ?_⟩
  · simpa [haddr, ptsToU32] using hent
  · rw [hdec]; simpa [haddr, ptsToU32] using hnext

private theorem word128OfBytesLE_pair0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 0) (by simp)
  simp only [List.drop_zero, List.take_left' (length_leBytes128 a)] at h
  exact leBytes128_inj h

private theorem word128OfBytesLE_pair16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 16) (by simp)
  simp only [List.drop_left' (length_leBytes128 a), List.take_of_length_le (by rw [length_leBytes128]; omega)] at h
  exact leBytes128_inj h

private theorem evalSimdThreeSame_orr_self (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 2#2 3#5 v v vd = v := by
  unfold evalSimdThreeSameVal
  simp only [show ((3#5 : BitVec 5) == 3#5) = true by decide, ↓reduceIte, BitVec.or_self]

private theorem mask16_getLsbD (m : Nat) :
    (0xffff#128 : BitVec 128).getLsbD m = decide (m < 16) := by
  by_cases h128 : m < 128
  · have : ∀ k : Fin 128, (0xffff#128 : BitVec 128).getLsbD k.val = decide (k.val < 16) := by decide
    exact this ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge 0xffff#128 m (by omega)]
    simp [show ¬ (m < 16) by omega]

private theorem mask16_getElem (m : Nat) (hm : m < 128) :
    (0xffff#128 : BitVec 128)[m] = decide (m < 16) := by
  rw [← BitVec.getLsbD_eq_getElem hm]; exact mask16_getLsbD m

private theorem lane16_ins16_vec (imm5 : BitVec 5) (imm4 : BitVec 4) (dst src : Nat)
    (he : VDec.IR.simdInsDupEsize imm5 = 16) (hd : VDec.IR.simdInsDupDstIdx imm5 = dst)
    (hs : imm4.toNat >>> 1 = src) (vn old : BitVec 128) (i : Nat) (hi : i < 8) :
    lane16 (evalSimdInsDupVecVal true true imm5 imm4 vn old) i =
      if i = dst then lane16 vn src else lane16 old i := by
  unfold evalSimdInsDupVecVal
  simp only [he, hd, hs, Bool.not_true, Bool.false_and, Bool.and_true, ↓reduceIte,
    show ((16 : Nat) == 8) = false by decide, show ((16 : Nat) == 16) = true by decide]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, getSimdLane, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hk, decide_true, Bool.true_and]
  by_cases hid : i = dst
  · subst hid
    simp [show i * 16 + k < 128 by omega, show ¬ (i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, mask16_getElem, hk]
  · simp only [hid, ↓reduceIte]
    by_cases hlt : i * 16 + k < dst * 16
    · simp [show i * 16 + k < 128 by omega, hlt, hk]
    · simp [show i * 16 + k < 128 by omega, hlt, mask16_getElem,
        show ¬ (i * 16 + k - dst * 16 < 16) by omega, hk]

private theorem lane16_ins16_gpr (imm5 : BitVec 5) (dst : Nat)
    (he : VDec.IR.simdInsDupEsize imm5 = 16) (hd : VDec.IR.simdInsDupDstIdx imm5 = dst)
    (w : BitVec 64) (x : BitVec 16) (hw : ∀ k < 16, w.getLsbD k = x.getLsbD k)
    (old : BitVec 128) (i : Nat) (hi : i < 8) :
    lane16 (evalSimdInsDupVecVal true false imm5 3#4 (w.zeroExtend 128) old) i =
      if i = dst then x else lane16 old i := by
  unfold evalSimdInsDupVecVal
  simp only [he, hd, Bool.not_false, Bool.true_and,
    show ((3#4 : BitVec 4) == 1#4) = false by decide,
    show ((3#4 : BitVec 4) == 0#4) = false by decide,
    show ((3#4 : BitVec 4) == 3#4) = true by decide, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hk, decide_true, Bool.true_and]
  by_cases hid : i = dst
  · subst hid
    simp [show i * 16 + k < 128 by omega, show ¬ (i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, mask16_getElem, hk, hw k hk]
  · simp only [hid, ↓reduceIte]
    by_cases hlt : i * 16 + k < dst * 16
    · simp [show i * 16 + k < 128 by omega, hlt, hk]
    · simp [show i * 16 + k < 128 by omega, hlt, mask16_getElem,
        show ¬ (i * 16 + k - dst * 16 < 16) by omega, hk]

private theorem mask32_getLsbD (m : Nat) :
    (0xffffffff#128 : BitVec 128).getLsbD m = decide (m < 32) := by
  by_cases h128 : m < 128
  · have : ∀ k : Fin 128, (0xffffffff#128 : BitVec 128).getLsbD k.val = decide (k.val < 32) := by decide
    exact this ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge 0xffffffff#128 m (by omega)]
    simp [show ¬ (m < 32) by omega]

private theorem mask32_getElem (m : Nat) (hm : m < 128) :
    (0xffffffff#128 : BitVec 128)[m] = decide (m < 32) := by
  rw [← BitVec.getLsbD_eq_getElem hm]; exact mask32_getLsbD m

private theorem lane16_setSimdLane32_2 (old : BitVec 128) (x y : BitVec 16) (i : Nat) (hi : i < 8) :
    lane16 (setSimdLane old 32 2 ((y ++ x).zeroExtend 64 |>.zeroExtend 128)) i =
      if i = 4 then x else if i = 5 then y else lane16 old i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, setSimdLane, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hk, decide_true, Bool.true_and]
  by_cases hi4 : i = 4
  · subst hi4
    have hstep : ((old.getLsbD (4 * 16 + k) &&
        !(0xffffffff#128 : BitVec 128).getLsbD k ||
        (decide (k < 64) && (y ++ x).getLsbD k) && (0xffffffff#128 : BitVec 128).getLsbD k)) = x.getLsbD k := by
      simp only [mask32_getLsbD, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.not_true,
        Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
      rw [BitVec.getLsbD_append]; simp [hk]
    simpa [show 4 * 16 + k < 128 by omega, show ¬ (4 * 16 + k < 2 * 32) by omega,
      show 4 * 16 + k - 2 * 32 = k by omega, show k < 128 by omega,
      show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, hk] using hstep
  · by_cases hi5 : i = 5
    · subst hi5
      have hstep : ((old.getLsbD (5 * 16 + k) &&
          !(0xffffffff#128 : BitVec 128).getLsbD (16 + k) ||
          (decide (16 + k < 64) && (y ++ x).getLsbD (16 + k)) && (0xffffffff#128 : BitVec 128).getLsbD (16 + k))) = y.getLsbD k := by
        simp only [mask32_getLsbD, show 16 + k < 32 by omega, show 16 + k < 64 by omega, decide_true, Bool.not_true,
          Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
        rw [BitVec.getLsbD_append]; simp [show ¬ (16 + k < 16) by omega, show 16 + k - 16 = k by omega]
      simpa [hi4, show 5 * 16 + k < 128 by omega, show ¬ (5 * 16 + k < 2 * 32) by omega,
        show 5 * 16 + k - 2 * 32 = 16 + k by omega, show 16 + k < 128 by omega,
        show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, hk] using hstep
    · simp only [hi4, hi5, ↓reduceIte]
      by_cases hlt : i * 16 + k < 2 * 32
      · simp [show i * 16 + k < 128 by omega, hlt, hk]
      · simp [show i * 16 + k < 128 by omega, hlt, mask32_getLsbD,
          show ¬ (i * 16 + k - 2 * 32 < 32) by omega, hk]

private theorem lane16_zext64_pack4h (a0 a1 a2 a3 : BitVec 16) (i : Nat) (hi : i < 4) :
    lane16 ((pack4h a0 a1 a2 a3).truncate 64 |>.zeroExtend 128) i =
      match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3 := by
  have h1 : lane16 ((pack4h a0 a1 a2 a3).truncate 64 |>.zeroExtend 128) i = lane16 (pack4h a0 a1 a2 a3) i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk,
      show i * 16 + k < 64 by omega, show i * 16 + k < 128 by omega]
  rw [h1]
  have hp := pack4h_lane16 a0 a1 a2 a3
  rcases i with _ | _ | _ | _ | i <;> (try omega) <;> simp [hp]

private theorem gather4h_vdec_eq (x0 y0 x1 y1 x2 y2 x3 : BitVec 16) (vd : BitVec 128) :
    let v0 := setSimdLane ((pack4h x0 y0 x1 y1).truncate 64 |>.zeroExtend 128)
      32 2 ((y2 ++ x2).zeroExtend 64 |>.zeroExtend 128)
    let v1 := evalSimdThreeSameVal true false 2#2 3#5 v0 v0 vd
    let v2 := evalSimdInsDupVecVal true true 6#5 4#4 v0 v1
    let v3 := evalSimdInsDupVecVal true true 10#5 8#4 v0 v2
    let w := (BitVec.signExtend 32 x3).zeroExtend 64
    let v4 := evalSimdInsDupVecVal true false 14#5 3#4 (w.zeroExtend 128) v3
    v4.truncate 64 = (pack4h x0 x1 x2 x3).truncate 64 := by
  intro v0 v1 v2 v3 w v4
  have hw : ∀ k < 16, w.getLsbD k = x3.getLsbD k := by
    intro k hk
    have h1 : w.getLsbD k = (BitVec.signExtend 32 x3).getLsbD k := by
      simp [w, show k < 64 by omega]
    rw [h1, BitVec.getLsbD_signExtend]; simp [hk, show k < 32 by omega]
  have hlane : ∀ i < 4, lane16 v4 i = match i with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
    intro i hi
    have hi8 : i < 8 := by omega
    rw [show v4 = evalSimdInsDupVecVal true false 14#5 3#4 (w.zeroExtend 128) v3 from rfl,
        lane16_ins16_gpr 14#5 3 (by decide) (by decide) w x3 hw v3 i hi8]
    by_cases h3 : i = 3
    · subst h3; simp
    · simp only [h3, ↓reduceIte]
      rw [show v3 = evalSimdInsDupVecVal true true 10#5 8#4 v0 v2 from rfl,
          lane16_ins16_vec 10#5 8#4 2 4 (by decide) (by decide) (by decide) v0 v2 i hi8]
      by_cases h2 : i = 2
      · subst h2; dsimp only [v0]; rw [lane16_setSimdLane32_2 _ _ _ 4 (by omega)]; rfl
      · simp only [h2, ↓reduceIte]
        rw [show v2 = evalSimdInsDupVecVal true true 6#5 4#4 v0 v1 from rfl,
            lane16_ins16_vec 6#5 4#4 1 2 (by decide) (by decide) (by decide) v0 v1 i hi8]
        by_cases h1 : i = 1
        · subst h1; simp only [↓reduceIte]; dsimp only [v0]
          rw [lane16_setSimdLane32_2 _ _ _ 2 (by omega)]
          simp only [show (2 : Nat) ≠ 4 by omega, show (2 : Nat) ≠ 5 by omega, ↓reduceIte,
            lane16_zext64_pack4h _ _ _ _ 2 (by omega)]
        · have h0 : i = 0 := by omega
          subst h0; simp only [h1, ↓reduceIte]; dsimp only [v1]; rw [evalSimdThreeSame_orr_self]; dsimp only [v0]
          rw [lane16_setSimdLane32_2 _ _ _ 0 (by omega)]
          simp only [show (0 : Nat) ≠ 4 by omega, show (0 : Nat) ≠ 5 by omega, ↓reduceIte,
            lane16_zext64_pack4h _ _ _ _ 0 (by omega)]
  exact trunc64_eq_pack4h_of_lane16 (hlane 0 (by omega)) (hlane 1 (by omega)) (hlane 2 (by omega)) (hlane 3 (by omega))

private theorem gather8h_vdec_eq (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 : BitVec 16) (vd : BitVec 128) :
    let q0 := pack8h x0 y0 x1 y1 x2 y2 x3 y3
    let q1 := evalSimdThreeSameVal true false 2#2 3#5 q0 q0 vd
    let vm := setSimdLane ((pack4h x4 y4 x5 y5).truncate 64 |>.zeroExtend 128)
      32 2 ((y6 ++ x6).zeroExtend 64 |>.zeroExtend 128)
    let s1 := evalSimdInsDupVecVal true true 6#5 4#4 q1 q1
    let s2 := evalSimdInsDupVecVal true true 10#5 8#4 q0 s1
    let s3 := evalSimdInsDupVecVal true true 14#5 12#4 q0 s2
    let s4 := evalSimdInsDupVecVal true true 18#5 0#4 vm s3
    let s5 := evalSimdInsDupVecVal true true 22#5 4#4 vm s4
    let s6 := evalSimdInsDupVecVal true true 26#5 8#4 vm s5
    let w := (BitVec.signExtend 32 x7).zeroExtend 64
    let s7 := evalSimdInsDupVecVal true false 30#5 3#4 (w.zeroExtend 128) s6
    s7 = pack8h x0 x1 x2 x3 x4 x5 x6 x7 := by
  intro q0 q1 vm s1 s2 s3 s4 s5 s6 w s7
  have hw : ∀ k < 16, w.getLsbD k = x7.getLsbD k := by
    intro k hk
    have h1 : w.getLsbD k = (BitVec.signExtend 32 x7).getLsbD k := by
      simp [w, show k < 64 by omega]
    rw [h1, BitVec.getLsbD_signExtend]; simp [hk, show k < 32 by omega]
  have hq1 : q1 = q0 := evalSimdThreeSame_orr_self q0 vd
  have hlane : ∀ i < 8, lane16 s7 i =
      match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7 := by
    intro i hi
    rw [show s7 = evalSimdInsDupVecVal true false 30#5 3#4 (w.zeroExtend 128) s6 from rfl,
        lane16_ins16_gpr 30#5 7 (by decide) (by decide) w x7 hw s6 i hi]
    by_cases h7 : i = 7; · subst h7; simp
    simp only [h7, ↓reduceIte]
    rw [show s6 = evalSimdInsDupVecVal true true 26#5 8#4 vm s5 from rfl,
        lane16_ins16_vec 26#5 8#4 6 4 (by decide) (by decide) (by decide) vm s5 i hi]
    by_cases h6 : i = 6; · subst h6; dsimp only [vm]; rw [lane16_setSimdLane32_2 _ _ _ 4 (by omega)]; rfl
    simp only [h6, ↓reduceIte]
    rw [show s5 = evalSimdInsDupVecVal true true 22#5 4#4 vm s4 from rfl,
        lane16_ins16_vec 22#5 4#4 5 2 (by decide) (by decide) (by decide) vm s4 i hi]
    by_cases h5 : i = 5
    · subst h5; simp only [↓reduceIte]; dsimp only [vm]
      rw [lane16_setSimdLane32_2 _ _ _ 2 (by omega)]
      simp only [show (2 : Nat) ≠ 4 by omega, show (2 : Nat) ≠ 5 by omega, ↓reduceIte,
        lane16_zext64_pack4h _ _ _ _ 2 (by omega)]
    simp only [h5, ↓reduceIte]
    rw [show s4 = evalSimdInsDupVecVal true true 18#5 0#4 vm s3 from rfl,
        lane16_ins16_vec 18#5 0#4 4 0 (by decide) (by decide) (by decide) vm s3 i hi]
    by_cases h4 : i = 4
    · subst h4; simp only [↓reduceIte]; dsimp only [vm]
      rw [lane16_setSimdLane32_2 _ _ _ 0 (by omega)]
      simp only [show (0 : Nat) ≠ 4 by omega, show (0 : Nat) ≠ 5 by omega, ↓reduceIte,
        lane16_zext64_pack4h _ _ _ _ 0 (by omega)]
    simp only [h4, ↓reduceIte]
    rw [show s3 = evalSimdInsDupVecVal true true 14#5 12#4 q0 s2 from rfl,
        lane16_ins16_vec 14#5 12#4 3 6 (by decide) (by decide) (by decide) q0 s2 i hi]
    by_cases h3 : i = 3; · subst h3; simp [q0, pack8h_lane16]
    simp only [h3, ↓reduceIte]
    rw [show s2 = evalSimdInsDupVecVal true true 10#5 8#4 q0 s1 from rfl,
        lane16_ins16_vec 10#5 8#4 2 4 (by decide) (by decide) (by decide) q0 s1 i hi]
    by_cases h2 : i = 2; · subst h2; simp [q0, pack8h_lane16]
    simp only [h2, ↓reduceIte]
    rw [show s1 = evalSimdInsDupVecVal true true 6#5 4#4 q1 q1 from rfl,
        lane16_ins16_vec 6#5 4#4 1 2 (by decide) (by decide) (by decide) q1 q1 i hi]
    by_cases h1 : i = 1; · subst h1; simp [hq1, q0, pack8h_lane16]
    have h0 : i = 0 := by omega
    subst h0; simp [hq1, q0, pack8h_lane16]
  exact eq_pack8h_of_lane16 (hlane 0 (by omega)) (hlane 1 (by omega)) (hlane 2 (by omega)) (hlane 3 (by omega))
    (hlane 4 (by omega)) (hlane 5 (by omega)) (hlane 6 (by omega)) (hlane 7 (by omega))

private theorem leBytes32_pair16 (lo hi : BitVec 16) :
    leBytes32 (hi ++ lo) = leBytes16 lo ++ leBytes16 hi := by
  simp only [leBytes32, leBytes16, List.cons_append, List.nil_append]
  repeat' apply congrArg₂ List.cons
  all_goals try rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
    simp [show b < 16 by omega, show 8 + b < 16 by omega,
      show ¬ (16 + b < 16) by omega, show ¬ (24 + b < 16) by omega,
      show 24 + b - 16 = 8 + b by omega]

private theorem pt4_ptsTo_split (addr : BitVec 64) (x0 y0 x1 y1 x2 y2 x3 y3 : BitVec 16) :
    ptsTo addr .full
      (ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                       { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ]) =
      (ptsToU64 addr .full ((pack4h x0 y0 x1 y1).truncate 64) ∗
       ptsToU32 (addr + 8#64) .full (y2 ++ x2) ∗
       ptsToU16 (addr + 12#64) .full x3 ∗
       ptsToU16 (addr + 14#64) .full y3) := by
  have hb : ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
      { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] =
      leBytes64 ((pack4h x0 y0 x1 y1).truncate 64) ++ (leBytes32 (y2 ++ x2) ++ (leBytes16 x3 ++ leBytes16 y3)) := by
    simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil,
      PolyNextChunkVDecEnum.leBytes64_pack4h, leBytes32_pair16, List.append_assoc, List.append_nil]
  rw [hb, ptsTo_append (by simp), length_leBytes64, ptsTo_append (by simp), length_leBytes32,
      ptsTo_append (by simp), length_leBytes16]
  simp only [BitVec.add_assoc]; rfl

private theorem pt8_ptsTo_split (addr : BitVec 64)
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 : BitVec 16) :
    ptsTo addr .full
      (ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                       { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
                       { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
                       { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ]) =
      (ptsToU128 addr .full (pack8h x0 y0 x1 y1 x2 y2 x3 y3) ∗
       ptsToU64 (addr + 16#64) .full ((pack4h x4 y4 x5 y5).truncate 64) ∗
       ptsToU32 (addr + 24#64) .full (y6 ++ x6) ∗
       ptsToU16 (addr + 28#64) .full x7 ∗
       ptsToU16 (addr + 30#64) .full y7) := by
  have hb : ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
      { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
      { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
      { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ] =
      leBytes128 (pack8h x0 y0 x1 y1 x2 y2 x3 y3) ++
        (leBytes64 ((pack4h x4 y4 x5 y5).truncate 64) ++ (leBytes32 (y6 ++ x6) ++ (leBytes16 x7 ++ leBytes16 y7))) := by
    simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, PolyNextChunkVDecEnum.leBytes128_pack8h,
      PolyNextChunkVDecEnum.leBytes64_pack4h, leBytes32_pair16, List.append_assoc, List.append_nil]
  rw [hb, ptsTo_append (by simp), length_leBytes128, ptsTo_append (by simp), length_leBytes64,
      ptsTo_append (by simp), length_leBytes32, ptsTo_append (by simp), length_leBytes16]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_gf16_head_tail (addr : BitVec 64) (hd : GF16) (tl : List GF16)
    (hbnd : addr.toNat + 2 * (tl.length + 1) ≤ 2 ^ 64) :
    ptsTo addr .full (gf16ListLeBytes (hd :: tl)) =
      (ptsToU16 addr .full hd.value ∗ ptsTo (addr + 2#64) .full (gf16ListLeBytes tl)) := by
  simp only [gf16ListLeBytes, List.flatMap_cons]
  rw [ptsTo_append (by simp; omega), length_leBytes16]; rfl

private theorem polySliceOwn_take_succ {block : BitVec 64 → Nat → SepProp} {base : BitVec 64}
    {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    (PolySliceOwn block base .full (ps.take i) ∗
     PolyOwn block (base + BitVec.ofNat 64 (24 * i)) .full (ps[i]'hi)) ⊢
      PolySliceOwn block base .full (ps.take (i + 1)) := by
  rw [List.take_succ_eq_append_getElem hi, polySliceOwn_append, List.length_take_of_le (by omega),
      show 24 * i = i * 24 by omega]
  simp only [PolySliceOwn]; sep_perm

/-! ## 2. General-`N` Lagrange Basis Loop (`B169..B182 → B104`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : Nat → BitVec 64) (post : SepProp)

private theorem ir_basis_gen_loop_169 (j : Nat) (ys : List GF16) (ptPtr onesPtr basisPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (_hones_al : onesPtr.toNat % 2 = 0)
    (_hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hb_ne : basisPtr ≠ 0#64) (hb_al : basisPtr.toNat % 8 = 0)
    (hb_bnd : basisPtr.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    let ones := completeOnes 0 n
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 169
      [.i64 onesPtr, .i64 (BitVec.ofNat 64 n), .i64 0#64, .i64 0x7ffffffffffffffe#64,
       .i64 basisPtr, .i64 (BitVec.ofNat 64 (4 * n)), .i64 ptPtr, .i64 24#64,
       .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo onesPtr .full (ptListLeBytes ones) ∗ m.Block onesPtr (4 * n) ∗
       ptsToUninit basisPtr (24 * n) ∗ m.Block basisPtr (24 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n) - mallocPhysCost (24 * n))
              (sa - mallocSlotsCost (4 * n) - mallocSlotsCost (24 * n)) ∗ R)
      (pnTailPost post) := by
  intro n ones
  let genPolys := (List.range n).map (fun k => polyLagrangePtVal ones k)
  have hcb : genPolys = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
    unfold completeBasisPolys
    simp only [enumeratePts_length, enumeratePts_map_ones,
      show (ys.length == 0) = false by simp only [beq_eq_false_iff_ne]; omega,
      show (ys.length == 1) = false by simp only [beq_eq_false_iff_ne]; omega,
      show (ys.length == 3) = false by simp [hne3],
      show (ys.length == 5) = false by simp [hne5],
      show (ys.length == 30) = false by simp [hne30],
      show (ys.length == 34) = false by simp [hne34],
      show (ys.length == 36) = false by simp [hne36],
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hones_len : ones.length = n := completeOnes_length 0 n
  have hgen_len : genPolys.length = n := by simp [genPolys]
  suffices hloop : ∀ (rem i pCur sCur : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ rem → i + rem = n →
      mallocPhysCost (2 * n) + rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) ≤ pCur →
      mallocSlotsCost (2 * n) + rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) ≤ sCur →
      pa - basisMaxPhysCost n ≤
        pCur - mallocPhysCost (2 * n) - rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) →
      sa - basisMaxSlotsCost n ≤
        sCur - mallocSlotsCost (2 * n) - rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) →
      SimdRegsOk v8c v9c v10c →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 169
        [.i64 onesPtr, .i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 i), .i64 0x7ffffffffffffffe#64,
         .i64 (basisPtr + BitVec.ofNat 64 (24 * i)), .i64 (BitVec.ofNat 64 (4 * n)), .i64 ptPtr, .i64 24#64,
         .v128 v8c, .v128 v9c, .v128 v10c]
        (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
         ptsToUninit (ab 0 + 420#64) 8 ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 24 ∗
         ptsTo onesPtr .full (ptListLeBytes ones) ∗ m.Block onesPtr (4 * n) ∗
         PolySliceOwn m.Block basisPtr .full (genPolys.take i) ∗
         ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
         m.Block basisPtr (24 * n) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pCur sCur ∗ R)
        (pnTailPost post) by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        show basisPtr = basisPtr + BitVec.ofNat 64 (24 * 0) by simp]
    refine VDec.IR.IRReaches.conseq ?_ (hloop n 0
      (pa - mallocPhysCost (4 * n) - mallocPhysCost (24 * n))
      (sa - mallocSlotsCost (4 * n) - mallocSlotsCost (24 * n))
      v8 v9 v10 (by omega) (by omega)
      (by dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega)
      (by dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega)
      (by dsimp [n] at *; unfold basisMaxPhysCost; omega)
      (by dsimp [n] at *; unfold basisMaxSlotsCost; omega) hsimd)
    simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn]; sep_perm
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i pCur sCur v8c v9c v10c _ hsum hp_r hs_r hp_f hs_f hsimd_c
    simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
    have hi_lt : i < n := by omega
    have hi_gen : i < genPolys.length := by omega
    ir_enter; ir_steps
    -- Call sym[10]: lagrange_interpolate_prepare(ab 0 + 868, onesPtr, n)
    ir_call (pnCallees_lagrangePrep m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (ab 0 + 868#64) onesPtr .full ones pCur sCur) with _prepRet
    · -- Unpack PolyLagrangePrepRawPost
      ir_sep_rw [show PolyLagrangePrepRawPost m (ab 0 + 868#64) ones =
          (∃ₛ tmplPtr : BitVec 64,
            ⌜(ab 0 + 868#64).toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
             tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (ones.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 (ones.length + 1)) ∗
            ptsToU64 ((ab 0 + 868#64) + 8#64) .full tmplPtr ∗
            ptsToU64 ((ab 0 + 868#64) + 16#64) .full (BitVec.ofNat 64 (ones.length + 1)) ∗
            ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal ones).coefficients) ∗
            m.Block tmplPtr (2 * (ones.length + 1))) from rfl]
      ir_exists tmplPtr
      ir_pure_left ⟨hsret_b, htmpl_ne, htmpl_al, htmpl_bnd⟩
      simp only [hones_len]
      ir_steps
      -- Call sym[11]: lagrange_interpolate_complete(tmplPtr, n + 1, onesPtr, n, i)
      ir_call (pnCallees_lagrangeComp m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        tmplPtr onesPtr .full (polyLagrangePrepVal ones) ones i)
      · ir_sep_rw [spqrOnceStorageInv_of_ready pl]
        ir_steps
        ir_branch_bv hbr169
        · exfalso; simp only [beq_iff_eq] at hbr169
          have := congrArg BitVec.toNat hbr169; simp at this; omega
        ir_enter
        have hsub1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        ir_branch_bv hbr170
        · exfalso
          simp only [BitVec.msb_eq_decide, decide_eq_true_eq, hsub1, BitVec.toNat_ofNat] at hbr170
          omega
        ir_enter
        have h2n_bv : (BitVec.ofNat 64 (n + 1) - 1#64) <<< 1 = BitVec.ofNat 64 (2 * n) := by
          rw [hsub1]; apply BitVec.eq_of_toNat_eq; simp; omega
        ir_branch_bv hbr171
        · exfalso; rw [h2n_bv] at hbr171
          simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr171; omega
        ir_enter
        ir_branch_bv hbr172
        · exfalso; rw [h2n_bv] at hbr172; simp only [beq_iff_eq] at hbr172
          have := congrArg BitVec.toNat hbr172; simp at this; omega
        ir_enter
        ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        ir_steps
        rw [h2n_bv, hsub1]
        ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          (pCur - mallocPhysCost (2 * (n + 1))) (sCur - mallocSlotsCost (2 * (n + 1)))) with rowPtr
        · ir_pure_left ⟨hr_ne, hr_al, hr_bnd⟩
          have hr_len : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by simp; omega
          rw [hr_len] at hr_bnd ⊢
          ir_steps
          ir_branch_bv hbr173
          · exfalso; simp only [beq_iff_eq] at hbr173; exact hr_ne hbr173
          ir_enter; ir_steps; ir_enter
          ir_branch_bv hbr176
          · exfalso; simp only [beq_iff_eq] at hbr176
            have := congrArg BitVec.toNat hbr176; simp at this; omega
          ir_enter
          -- Split comp coeffs = hd :: tl so memcpy reads from tmplPtr + 2
          have hcomp_len : (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients.length = n + 1 := by
            rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length, hones_len]
          rcases hcomp : (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients with _ | ⟨hd, tl⟩
          · rw [hcomp] at hcomp_len; simp at hcomp_len
          have htl_len : tl.length = n := by rw [hcomp] at hcomp_len; simp at hcomp_len; omega
          have hpt_val : (polyLagrangePtVal ones i).coefficients = tl := by
            simp [polyLagrangePtVal, hcomp]
          have hsplit_comp : ptsTo tmplPtr .full (gf16ListLeBytes (hd :: tl)) =
              (ptsToU16 tmplPtr .full hd.value ∗ ptsTo (tmplPtr + 2#64) .full (gf16ListLeBytes tl)) :=
            ptsTo_gf16_head_tail tmplPtr hd tl (by rw [hones_len] at htmpl_bnd; omega)
          have h2n_un : ptsToUninit rowPtr (2 * n) = ptsToUninit rowPtr (BitVec.ofNat 64 (2 * n)).toNat := by
            congr 1; simp; omega
          ir_sep_rw [hsplit_comp, h2n_un]
          ir_call (pnCallees_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
            .full (gf16ListLeBytes tl)) with _mcRet
          · ir_steps; ir_enter; ir_steps
            ir_branch_bv hbr178
            · exfalso; simp only [beq_iff_eq] at hbr178
              have := congrArg BitVec.toNat hbr178; simp at this; omega
            ir_enter
            -- Rejoin tmplPtr for dealloc
            ir_sep_rw [← hsplit_comp]
            have htmpl_un : ptsTo tmplPtr .full (gf16ListLeBytes (hd :: tl)) ⊢
                |==> ptsToUninit tmplPtr (2 * (n + 1)) := by
              have hl : (gf16ListLeBytes (hd :: tl)).length = 2 * (n + 1) := by
                rw [gf16ListLeBytes_length]; simp [htl_len]; omega
              exact hl ▸ ptsTo_uninit_of_full tmplPtr _
            have h2np1 : (BitVec.ofNat 64 (n + 1) <<< 1).toNat = 2 * (n + 1) := by simp; omega
            ir_sep_rw [htmpl_un]
            ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
              tmplPtr (2 * (n + 1))
              (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
              (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n)))
            · ir_sep_rw [m.Heap_mono
                (phys' := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
                (phys := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) +
                  VerifiedLibraries.Mallocng.Pure.freePhysRefund (2 * (n + 1)))
                (slots' := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
                (slots := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
                (Nat.le_add_right _ _) (Nat.le_refl _)]
              ir_steps
              have h1252_un : ptsToUninit (ab 0 + 1252#64) 24 =
                  (ptsToUninit (ab 0 + 1252#64) 16 ∗ ptsToUninit (ab 0 + 1268#64) 8) := by
                rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
              have hsl_un : ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
                  (ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
                   ptsToUninit ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) 8 ∗
                   ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
                have h24 : ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) + 8#64 =
                    basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
                  rw [BitVec.add_assoc, show (16#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                      BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
                rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
                    ptsToUninit_add (by omega), ptsToUninit_add (by omega), h24]
              ir_enter
              ir_sep_rw [h1252_un, hsl_un]
              ir_steps
              ir_branch_bv hbr180
              · exfalso; simp only [beq_iff_eq] at hbr180
                rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at hbr180
                have := congrArg BitVec.toNat hbr180; simp at this; omega
              ir_enter; ir_steps
              -- Build PolyOwn for genPolys[i] and weaken scratch slots back to uninit
              have hslot_bnd : (basisPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              have hgi : genPolys[i]'hi_gen = polyLagrangePtVal ones i := by simp [genPolys]
              have hstep_own :
                  (PolySliceOwn m.Block basisPtr .full (genPolys.take i) ∗
                   ptsToU128 (basisPtr + BitVec.ofNat 64 (24 * i)) .full (rowPtr ++ BitVec.ofNat 64 n) ∗
                   ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 n) ∗
                   ptsTo rowPtr .full (gf16ListLeBytes tl) ∗
                   m.Block rowPtr (2 * n)) ⊢
                  PolySliceOwn m.Block basisPtr .full (genPolys.take (i + 1)) := by
                refine Entails.trans ?_ (polySliceOwn_take_succ hi_gen)
                rw [hgi, ptsTo_u128_pair64]
                refine Entails.trans ?_ (sepConj_mono_right _ (polyOwn_of_exact m.Block
                  (basisPtr + BitVec.ofNat 64 (24 * i)) rowPtr (polyLagrangePtVal ones i) n
                  (by rw [hpt_val]; exact htl_len) (by omega) (by omega) hslot_bnd hr_ne (by omega) hr_bnd.2))
                rw [hpt_val]; sep_perm
              have h868_un := ptsToU64_3_weaken_uninit (ab 0 + 868#64) (BitVec.ofNat 64 n) rowPtr (BitVec.ofNat 64 (n + 1))
              have h1252_back : (ptsTo (ab 0 + 1252#64) .full (leBytes128 (rowPtr ++ BitVec.ofNat 64 n)) ∗
                  ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 n)) ⊢
                  |==> ptsToUninit (ab 0 + 1252#64) 24 := by
                have h16 : ptsTo (ab 0 + 1252#64) .full (leBytes128 (rowPtr ++ BitVec.ofNat 64 n)) ⊢
                    |==> ptsToUninit (ab 0 + 1252#64) 16 :=
                  (length_leBytes128 _).symm ▸ ptsTo_uninit_of_full (ab 0 + 1252#64) _
                have h8 := ptsToU64_weaken_uninit (ab 0 + 1268#64) (BitVec.ofNat 64 n)
                rw [h1252_un]; exact Entails.trans (sepConj_mono h16 h8) (bupd_sepConj _ _)
              have h420_back := ptsToU64_weaken_uninit (ab 0 + 420#64) (BitVec.ofNat 64 n)
              cases rem' with
              | zero =>
                simp only [Nat.zero_mul, Nat.zero_add] at hp_r hs_r hp_f hs_f
                ir_branch_bv hbr181
                · exfalso; simp only [bne_iff_ne] at hbr181
                  exact hbr181 (by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, show i + 1 = n by omega])
                -- B182: dealloc onesPtr, alloc sumPtr, jump B104
                ir_enter; ir_steps
                have hones_un : ptsTo onesPtr .full (ptListLeBytes ones) ⊢ |==> ptsToUninit onesPtr (4 * n) := by
                  have hl : (ptListLeBytes ones).length = 4 * n := by rw [ptListLeBytes_length, hones_len]; omega
                  exact hl ▸ ptsTo_uninit_of_full onesPtr _
                ir_sep_rw [hones_un]
                ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
                  onesPtr (4 * n)
                  (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
                  (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n)))
                · ir_sep_rw [m.Heap_mono
                    (phys' := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
                    (phys := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) +
                      VerifiedLibraries.Mallocng.Pure.freePhysRefund (4 * n))
                    (slots' := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
                    (slots := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
                    (Nat.le_add_right _ _) (Nat.le_refl _)]
                  ir_steps
                  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
                  ir_steps
                  have h2n_shl : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by simp; omega
                  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
                    (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
                    (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))) with sumPtr
                  · ir_pure_left ⟨hs_ne, hs_al, hs_bnd⟩
                    rw [h2n_shl] at hs_bnd ⊢
                    ir_steps
                    ir_branch_bv hbr182; swap
                    · exfalso; simp only [bne_eq_false_iff_eq] at hbr182; exact hs_ne hbr182
                    have htake_all : genPolys.take (i + 1) = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
                      rw [← hcb, show i + 1 = n by omega, List.take_of_length_le (by omega)]
                    refine VDec.IR.IRReaches.bupd ?_ (hk104 basisPtr sumPtr _ _ _
                      (simdRegsOk_fmov hsimd_c _ _ _) hb_ne hb_al hb_bnd hs_ne (by omega) hs_bnd.2)
                    have h28_un := ptsToU64_weaken_uninit (ab 0 + 28#64) (BitVec.ofNat 64 n)
                    have h268_un := ptsToU64_weaken_uninit (ab 0 + 268#64) basisPtr
                    have hm := m.Heap_mono
                      (show pa - basisMaxPhysCost n ≤ pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) - mallocPhysCost (2 * n) by omega)
                      (show sa - basisMaxSlotsCost n ≤ sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n) - mallocSlotsCost (2 * n) by omega)
                    rw [show 24 * 0 = 0 by rfl, ptsToUninit_zero, ← htake_all]
                    have bjoin : ∀ {A B A' B' : SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B ⊢ |==> (A' ∗ B')) :=
                      fun hA hB => Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
                    have hall := bjoin h868_un (bjoin h1252_back (bjoin h420_back (bjoin h28_un (bjoin h268_un
                      (Entails.trans (sepConj_mono hstep_own hm) (bupd_intro _))))))
                    exact Entails.trans (by sep_perm)
                      (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
                  · exact ⟨by rw [h2n_shl]; omega, by rw [h2n_shl]; simp [MAX_MALLOC_REQ]; omega,
                      by simp, by rw [h2n_shl]; simp; omega, by rw [h2n_shl]; omega, by rw [h2n_shl]; omega⟩
              | succ rem'' =>
                simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
                ir_branch_bv hbr181; swap
                · exfalso; simp only [bne_eq_false_iff_eq] at hbr181
                  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at hbr181
                  have := congrArg BitVec.toNat hbr181; simp at this; omega
                rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
                      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
                    show (basisPtr + BitVec.ofNat 64 (24 * i)) + 24#64 = basisPtr + BitVec.ofNat 64 (24 * (i + 1)) by
                      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                          ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]]
                refine VDec.IR.IRReaches.bupd ?_ (ih (i + 1)
                  (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
                  (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
                  _ _ _ (by omega) (by omega)
                  (by simp only [Nat.add_mul, Nat.one_mul]; omega)
                  (by simp only [Nat.add_mul, Nat.one_mul]; omega)
                  (by simp only [Nat.add_mul, Nat.one_mul]; omega)
                  (by simp only [Nat.add_mul, Nat.one_mul]; omega)
                  (simdRegsOk_fmov hsimd_c _ _ _))
                have bjoin : ∀ {A B A' B' : SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B ⊢ |==> (A' ∗ B')) :=
                  fun hA hB => Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
                have hall := bjoin h868_un (bjoin h1252_back (bjoin h420_back (Entails.trans hstep_own (bupd_intro _))))
                exact Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
          · exact ⟨by rw [gf16ListLeBytes_length, htl_len]; simp; omega,
              by simp; omega,
              by rw [hones_len] at htmpl_bnd
                 rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega⟩
        · exact ⟨by simp; omega, by simp [MAX_MALLOC_REQ]; omega, by simp, by simp; omega,
            by simp [show (BitVec.ofNat 64 (2 * n)).toNat = 2 * n by simp; omega]; omega,
            by simp [show (BitVec.ofNat 64 (2 * n)).toNat = 2 * n by simp; omega]; omega⟩
      · exact ⟨rfl, by rw [polyLagrangePrepVal_length, hones_len], rfl, by rw [hones_len], rfl, by rw [hones_len]; exact hi_lt⟩
    · exact ⟨rfl, rfl, by rw [hones_len], by rw [hones_len]; simp [MAX_MALLOC_REQ]; omega,
        by rw [hones_len]; omega, by rw [hones_len]; omega⟩

/-! ## 3. `ones` Construction Loops (`B163..B168`, `B161..B162`, `B159..B160`, `B156..B158`) & Master `B80` -/

private theorem ir_basis_alloc_163 (j : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 163
      [.v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
       .v128 q2, .v128 (pack4h 1#16 1#16 1#16 1#16),
       .i64 onesPtr, .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)),
       .i64 ptPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) ∗ m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
      (pnTailPost post) := by
  intro n
  ir_enter; ir_steps
  ir_branch_bv hbr163
  · exfalso
    have hconst : (6148914691236517205#64 &&& 281474976710655#64 ||| 384213343210045440#64 : BitVec 64).toNat =
        384307168202282325 := by decide
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, hconst] at hbr163; omega
  ir_enter; ir_steps
  have h24n : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  ir_branch_bv hbr164
  · exfalso; rw [h24n] at hbr164; simp only [beq_iff_eq] at hbr164
    have := congrArg BitVec.toNat hbr164; simp at this; omega
  ir_enter; ir_steps
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  rw [h24n]
  have h24n_nat : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by simp; omega
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n))) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩
    rw [h24n_nat] at hb_bnd ⊢
    ir_steps
    ir_branch_bv hbr165; swap
    · exfalso; simp only [bne_eq_false_iff_eq] at hbr165; exact hb_ne hbr165
    ir_enter; ir_steps
    have hpack_ones :
        (ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
         ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16))) ⊢
        OnesSimdSlots (ab 0) := by
      simp only [ptsTo_u128_pair, BitVec.add_assoc,
        show (196#64 + 16#64 : BitVec 64) = 212#64 from rfl,
        show (228#64 + 16#64 : BitVec 64) = 244#64 from rfl]
      unfold OnesSimdSlots
      refine Entails.trans (by sep_perm) (sepConj_mono (sepExists_intro _ q0)
        (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ q2) Entails.rfl)))
    refine VDec.IR.IRReaches.conseq ?_ (ir_basis_gen_loop_169 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab post j ys ptPtr onesPtr basisPtr _ _ _ pa sa (OnesSimdSlots (ab 0) ∗ R)
      hn2 hn65536 hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd
      hb_ne (by omega) hb_bnd.2 (simdRegsOk_fmov hsimd _ _ _)
      (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
        VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3)))
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack_ones) |>.trans (by sep_perm)
  · exact ⟨by rw [h24n_nat]; omega, by rw [h24n_nat]; simp [MAX_MALLOC_REQ]; omega,
      by simp, by rw [h24n_nat]; simp; omega,
      by rw [h24n_nat]; dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega,
      by rw [h24n_nat]; dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega⟩

private theorem ir_ones_scalar_161 (j idx : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536) (hidx : idx < ys.length)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 161
      [.i64 (BitVec.ofNat 64 idx), .i64 onesPtr, .i64 ptPtr, .i64 1#64,
       .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
       .v128 q2, .v128 (pack4h 1#16 1#16 1#16 1#16),
       .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)), .i64 24#64,
       .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 idx)) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * idx)) (4 * (n - idx)) ∗
       m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
      (pnTailPost post) := by
  intro n
  ir_enter; ir_steps
  suffices hloop : ∀ (rem k : Nat),
      1 ≤ rem → k + rem = n →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 162
        [.i64 (ptPtr + BitVec.ofNat 64 (4 * k)), .i64 (BitVec.ofNat 64 rem),
         .i64 (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64), .i64 1#64,
         .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
         .v128 q2, .v128 (pack4h 1#16 1#16 1#16 1#16),
         .i64 onesPtr, .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)),
         .i64 ptPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
        (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToUninit (ab 0 + 28#64) 8 ∗
         ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
         ptsToUninit (ab 0 + 268#64) 8 ∗
         ptsToUninit (ab 0 + 420#64) 8 ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 24 ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * rem) ∗
         m.Block onesPtr (4 * n) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
        (pnTailPost post) by
    have h4i : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hsub : BitVec.ofNat 64 n - BitVec.ofNat 64 idx = BitVec.ofNat 64 (n - idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    rw [h4i, hsub]
    exact hloop (n - idx) idx (by omega) (by omega)
  intro rem
  induction rem with
  | zero => intro _ h1; omega
  | succ rem' ih =>
    intro k _ hsum
    have hk_lt : k < ys.length := by omega
    have hys_sp : ys = ys.take k ++ ys[k]'hk_lt :: ys.drop (k + 1) := by
      have h1 := (List.take_append_drop k ys).symm
      rw [List.drop_eq_getElem_cons hk_lt] at h1; exact h1
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 2#64) .full (ys[k]'hk_lt).value ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 1))) .full (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1))))) := by
      conv_lhs => rw [hys_sp, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      simp only [PolyEncoder.enumeratePts, ptListLeBytes, List.flatMap_cons, List.append_assoc]
      rw [ptsTo_append (by simp [enumeratePts_length]; omega), length_leBytes16,
          ptsTo_append (by simp [enumeratePts_length]; omega), length_leBytes16,
          BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * k)), show (2#64 + 2#64 : BitVec 64) = 4#64 from rfl,
          show (ptPtr + BitVec.ofNat 64 (4 * k)) + 4#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 1)) by
            rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
                show 4 * k + 4 = 4 * (k + 1) by omega]]
      rfl
    have hun_sp : ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (rem' + 1)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) 2 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64) 2 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 1))) (4 * rem')) := by
      have h4 : (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64) + 2#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [BitVec.add_assoc, show (2#64 + 2#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
      rw [show 4 * (rem' + 1) = 2 + (2 + 4 * rem') by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega), h4]
    ir_enter
    ir_sep_rw [hpt_sp, hun_sp]
    ir_steps
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsToU16 (onesPtr + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
         ptsToU16 (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64) .full 1#16) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 1))) := by
      rw [completeOnes_append 0 k 1, Nat.zero_add, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
          ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega]
      congr 1
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE, List.append_nil]
      rw [ptsTo_append (by simp), length_leBytes16]; rfl
    cases rem' with
    | zero =>
      ir_branch_bv hbr162
      · exfalso; simp only [bne_iff_ne] at hbr162
        exact hbr162 (by simp)
      refine VDec.IR.IRReaches.conseq ?_ (ir_basis_alloc_163 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post j ys ptPtr onesPtr q0 q2 v8 v9 v10 pa sa
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ R)
        hn2 hn65536 hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd
        (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
          VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3)))
      rw [show k + 1 = n by omega] at hjoin_ones
      rw [show 4 * 0 = 0 by rfl, ptsToUninit_zero,
          show BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 k)) = BitVec.ofNat 16 k by simp,
          show BitVec.truncate 16 1#64 = 1#16 from rfl]
      rw [hpt_sp, ← hjoin_ones]; sep_perm
    | succ rem'' =>
      ir_branch_bv hbr162; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr162
        have := congrArg BitVec.toNat hbr162; simp at this; omega
      have hsub : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * k)) + 4#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
      have ho_next : (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64) + 4#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 1)) + 2#64 := by
        rw [BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)), show (2#64 + 4#64 : BitVec 64) = 4#64 + 2#64 from rfl,
            ← BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)),
            BitVec.add_assoc onesPtr, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
      rw [hsub, hpt_next, ho_next]
      refine VDec.IR.IRReaches.conseq ?_ (ih (k + 1) (by omega) (by omega))
      rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 k)) = BitVec.ofNat 16 k by simp,
          show BitVec.truncate 16 1#64 = 1#16 from rfl]
      rw [hpt_sp, ← hjoin_ones]; sep_perm

private theorem ir_ones_loop4_159 (j idx : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 _q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn5 : 5 ≤ ys.length) (hn65536 : ys.length ≤ 65536) (hidx_mod : idx % 4 = 0) (hrem_gt4 : 4 < ys.length - idx)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 159
      [.i64 (BitVec.ofNat 64 idx), .i64 onesPtr, .i64 ptPtr,
       .v128 (pack4h 1#16 1#16 1#16 1#16), .i64 1#64,
       .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
       .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)), .i64 24#64,
       .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 idx)) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * idx)) (4 * (n - idx)) ∗
       m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
      (pnTailPost post) := by
  intro n
  ir_enter; ir_steps
  let tail4 : Nat := if n % 4 = 0 then 4 else n % 4
  let end4 : Nat := n - tail4
  have htail_bnd : 1 ≤ tail4 ∧ tail4 ≤ 4 := by dsimp [tail4]; split <;> omega
  have hend4_ge : idx + 4 ≤ end4 := by dsimp [end4, tail4]; split <;> omega
  have hchunks_eq : (end4 - idx) % 4 = 0 := by dsimp [end4, tail4]; split <;> omega
  have hcsel : (if ConditionHolds CondCode.EQ (AtomSep.logicalPState (BitVec.ofNat 64 n &&& 3#64)) = true
      then BitVec.zeroExtend 64 4#32
      else BitVec.ofNat 64 n &&& 3#64) = BitVec.ofNat 64 tail4 := by
    simp only [ConditionHolds, AtomSep.logicalPState]
    have hand : (BitVec.ofNat 64 n &&& 3#64) = BitVec.ofNat 64 (n % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n % 4 < 2 ^ 64 by omega)]
      simpa using Nat.and_two_pow_sub_one_eq_mod n 2
    rw [hand]; dsimp [tail4]
    by_cases h0 : n % 4 = 0
    · simp [h0]
    · have hne : (BitVec.ofNat 64 (n % 4) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      simp [h0, hne]
  have h4i : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hend4_bv : BitVec.ofNat 64 n - BitVec.ofNat 64 tail4 = BitVec.ofNat 64 end4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [end4]; omega
  have hneg : BitVec.ofNat 64 tail4 + BitVec.ofNat 64 idx - BitVec.ofNat 64 n =
      -(BitVec.ofNat 64 (end4 - idx)) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : BitVec.ofNat 64 tail4 + BitVec.ofNat 64 idx = BitVec.ofNat 64 (tail4 + idx) := by rw [← BitVec.ofNat_add]
    rw [h1, BitVec.toNat_sub, BitVec.toNat_neg]; simp [end4]; omega
  rw [hcsel, h4i, hend4_bv, hneg]
  suffices hloop : ∀ (iters k : Nat),
      1 ≤ iters → k + 4 * iters = end4 →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 160
        [.i64 (ptPtr + BitVec.ofNat 64 (4 * k)), .i64 (-(BitVec.ofNat 64 (4 * iters))),
         .i64 (onesPtr + BitVec.ofNat 64 (4 * k)), .v128 (pack4h 1#16 1#16 1#16 1#16),
         .i64 (BitVec.ofNat 64 end4), .i64 onesPtr, .i64 ptPtr, .i64 1#64,
         .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
         .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)), .i64 24#64,
         .v128 v8, .v128 v9, .v128 v10]
        (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToUninit (ab 0 + 28#64) 8 ∗
         ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
         ptsToUninit (ab 0 + 268#64) 8 ∗
         ptsToUninit (ab 0 + 420#64) 8 ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 24 ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) ∗
         m.Block onesPtr (4 * n) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
        (pnTailPost post) by
    rw [show end4 - idx = 4 * ((end4 - idx) / 4) by omega]
    exact hloop ((end4 - idx) / 4) idx (by omega) (by omega)
  intro iters
  induction iters with
  | zero => intro _ h1; omega
  | succ it' ih =>
    intro k _ hsum
    have hk4 : k + 4 ≤ ys.length := by omega
    have hys_sp : ys = ys.take k ++ [ys[k], ys[k + 1], ys[k + 2], ys[k + 3]] ++ ys.drop (k + 4) := by
      have h0 := (List.take_append_drop k ys).symm
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at h0
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h0 ⊢; exact h0
    let y0 := (ys[k]'(by omega)).value
    let y1 := (ys[k + 1]'(by omega)).value
    let y2 := (ys[k + 2]'(by omega)).value
    let y3 := (ys[k + 3]'(by omega)).value
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU64 (ptPtr + BitVec.ofNat 64 (4 * k)) .full
           ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64) ∗
         ptsToU32 (ptPtr + BitVec.ofNat 64 (4 * k) + 8#64) .full (y2 ++ BitVec.ofNat 16 (k + 2)) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 12#64) .full (BitVec.ofNat 16 (k + 3)) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 14#64) .full y3 ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 4))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (k + 4) (ys.drop (k + 4))))) := by
      conv_lhs => rw [hys_sp, List.append_assoc, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega),
          ptListLeBytes_length, enumeratePts_length,
          show ([ys[k], ys[k + 1], ys[k + 2], ys[k + 3]] : List GF16).length * 4 = 16 by rfl,
          show (ptPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 4)) by
            rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 4 * k + 16 = 4 * (k + 4) by omega]]
      simp only [PolyEncoder.enumeratePts, GF16.new]
      rw [pt4_ptsTo_split]
      simp only [Nat.add_assoc, Nat.reduceAdd, sepConj_assoc]; rfl
    have hun_sp : ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) 16 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 4))) (4 * (n - (k + 4)))) := by
      have h16 : (onesPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 4 * k + 16 = 4 * (k + 4) by omega]
      rw [show 4 * (n - k) = 16 + 4 * (n - (k + 4)) by omega, ptsToUninit_add (by omega), h16]
    ir_enter
    ir_sep_rw [hpt_sp, hun_sp]
    ir_steps
    refine wpOps_load32_u64_at (ptPtr + BitVec.ofNat 64 (4 * k) + 8#64) .full (y2 ++ BitVec.ofNat 16 (k + 2)) rfl (by sep_perm) ?_
    ir_steps
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.or_true,
      show ((3#4 : BitVec 4) == 7#4) = false by decide, show ((3#4 : BitVec 4) == 5#4) = false by decide,
      show ((3#4 : BitVec 4) == 3#4) = true by decide,
      show ((8#4 : BitVec 4) == 7#4) = false by decide, show ((8#4 : BitVec 4) == 5#4) = false by decide,
      show ((4#4 : BitVec 4) == 7#4) = false by decide, show ((4#4 : BitVec 4) == 5#4) = false by decide,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none]
    -- Simplify the 16-byte ST2.4h store via gather4h_vdec_eq + leBytes64_interleave_4h
    have hgath := gather4h_vdec_eq (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1
      (BitVec.ofNat 16 (k + 2)) y2 (BitVec.ofNat 16 (k + 3)) 0#128
    have hstore16 :
        leBytes64 (BitVec.truncate 64 (VDec.IR.evalSimdInterleaveVal false 1#2 2 0
             (evalSimdInsDupVecVal true false 14#5 3#4
               ((BitVec.zeroExtend 64 (BitVec.signExtend 32 (BitVec.ofNat 16 (k + 3)))).zeroExtend 128)
               (evalSimdInsDupVecVal true true 10#5 8#4
                 (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                   32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                 (evalSimdInsDupVecVal true true 6#5 4#4
                   (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                     32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                   (evalSimdThreeSameVal true false 2#2 3#5
                     (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                       32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                     (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                       32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128)) 0#128))))
             (pack4h 1#16 1#16 1#16 1#16) 0#128 0#128)) ++
        leBytes64 (BitVec.truncate 64 (VDec.IR.evalSimdInterleaveVal false 1#2 2 1
             (evalSimdInsDupVecVal true false 14#5 3#4
               ((BitVec.zeroExtend 64 (BitVec.signExtend 32 (BitVec.ofNat 16 (k + 3)))).zeroExtend 128)
               (evalSimdInsDupVecVal true true 10#5 8#4
                 (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                   32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                 (evalSimdInsDupVecVal true true 6#5 4#4
                   (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                     32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                   (evalSimdThreeSameVal true false 2#2 3#5
                     (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                       32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128))
                     (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                       32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 64 |>.zeroExtend 128)) 0#128))))
             (pack4h 1#16 1#16 1#16 1#16) 0#128 0#128)) =
        ptListLeBytes (completeOnes k 4) := by
      rw [leBytes64_interleave_4h _ _ _ _ _ _ _ _ hgath rfl]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * k)) .full (ptListLeBytes (completeOnes k 4))) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 4))) := by
      rw [completeOnes_append 0 k 4, Nat.zero_add, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
          ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega]
    cases it' with
    | zero =>
      ir_branch_bv hbr160
      · exfalso; simp only [bne_iff_ne] at hbr160
        exact hbr160 (by simp)
      refine VDec.IR.IRReaches.conseq ?_ (ir_ones_scalar_161 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post j end4 ys ptPtr onesPtr q0 _ v8 v9 v10 pa sa R
        (by omega) hn65536 (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
      rw [show k + 4 = end4 by omega] at hpt_sp hjoin_ones ⊢
      dsimp +zetaDelta only at hpt_sp hjoin_ones ⊢
      rw [show (4 * 8 : Nat) = 32 from rfl, hstore16, hpt_sp, ← hjoin_ones]; sep_perm
    | succ it'' =>
      have hnext_neg : -(BitVec.ofNat 64 (4 * (it'' + 1 + 1))) + 4#64 = -(BitVec.ofNat 64 (4 * (it'' + 1))) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_neg]; simp; omega
      ir_branch_bv hbr160; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr160
        rw [hnext_neg] at hbr160
        have := congrArg BitVec.toNat hbr160; rw [BitVec.toNat_neg] at this; simp at this; omega
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 4 * k + 16 = 4 * (k + 4) by omega]
      have ho_next : (onesPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 4 * k + 16 = 4 * (k + 4) by omega]
      rw [hnext_neg, hpt_next, ho_next]
      refine VDec.IR.IRReaches.conseq ?_ (ih (k + 4) (by omega) (by omega))
      dsimp +zetaDelta only at hpt_sp hjoin_ones ⊢
      rw [show (4 * 8 : Nat) = 32 from rfl, hstore16, hpt_sp, ← hjoin_ones]; sep_perm

private theorem ir_ones_loop16_156 (j : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn17 : 17 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne30 : ys.length ≠ 30) (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 156
      [.i64 (BitVec.ofNat 64 n), .i64 ptPtr, .i64 onesPtr,
       .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16), .i64 1#64,
       .v128 (pack4h 1#16 1#16 1#16 1#16), .v128 q2,
       .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)), .i64 24#64,
       .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToUninit onesPtr (4 * n) ∗ m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
      (pnTailPost post) := by
  intro n
  ir_enter
  let tail16 : Nat := if n % 16 = 0 then 16 else n % 16
  let n16 : Nat := n - tail16
  have htail_bnd : 1 ≤ tail16 ∧ tail16 ≤ 16 := by dsimp [tail16]; split <;> omega
  have hn16_ge : 16 ≤ n16 ∧ n16 % 16 = 0 := by dsimp [n16, tail16]; split <;> omega
  have hcsel : (if ConditionHolds CondCode.EQ (AtomSep.logicalPState (BitVec.ofNat 64 n &&& 15#64)) = true
      then BitVec.zeroExtend 64 16#32
      else BitVec.ofNat 64 n &&& 15#64) = BitVec.ofNat 64 tail16 := by
    simp only [ConditionHolds, AtomSep.logicalPState]
    have hand : (BitVec.ofNat 64 n &&& 15#64) = BitVec.ofNat 64 (n % 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n % 16 < 2 ^ 64 by omega)]
      simpa using Nat.and_two_pow_sub_one_eq_mod n 4
    rw [hand]; dsimp [tail16]
    by_cases h0 : n % 16 = 0
    · simp [h0]
    · have hne : (BitVec.ofNat 64 (n % 16) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      simp [h0, hne]
  have hn16_bv : BitVec.ofNat 64 n - BitVec.ofNat 64 tail16 = BitVec.ofNat 64 n16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [n16]; omega
  rw [hcsel, hn16_bv]
  suffices hloop : ∀ (iters k : Nat),
      1 ≤ iters → k + 16 * iters = n16 →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 157
        [.i64 (ptPtr + BitVec.ofNat 64 (4 * k) + 32#64),
         .i64 (onesPtr + BitVec.ofNat 64 (4 * k) + 32#64),
         .i64 (BitVec.ofNat 64 (16 * iters)),
         .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16),
         .i64 (BitVec.ofNat 64 tail16), .i64 (BitVec.ofNat 64 n16),
         .i64 onesPtr, .i64 ptPtr, .i64 1#64,
         .v128 (pack4h 1#16 1#16 1#16 1#16), .v128 q2,
         .i64 0x7ffffffffffffffe#64, .i64 (BitVec.ofNat 64 (4 * n)), .i64 24#64,
         .v128 v8, .v128 v9, .v128 v10]
        (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToUninit (ab 0 + 28#64) 8 ∗
         ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32 ∗
         ptsToUninit (ab 0 + 268#64) 8 ∗
         ptsToUninit (ab 0 + 420#64) 8 ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 24 ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) ∗
         m.Block onesPtr (4 * n) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R)
        (pnTailPost post) by
    have h := hloop (n16 / 16) 0 (by omega) (by omega)
    rw [show 16 * (n16 / 16) = n16 by omega] at h
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil] at h
    exact VDec.IR.IRReaches.conseq (by sep_perm) h
  intro iters
  induction iters with
  | zero => intro _ h1; omega
  | succ it' ih =>
    intro k _ hsum
    have hk16 : k + 16 ≤ ys.length := by omega
    let ysLo := [ys[k]'(by omega), ys[k+1]'(by omega), ys[k+2]'(by omega), ys[k+3]'(by omega),
                 ys[k+4]'(by omega), ys[k+5]'(by omega), ys[k+6]'(by omega), ys[k+7]'(by omega)]
    let ysHi := [ys[k+8]'(by omega), ys[k+9]'(by omega), ys[k+10]'(by omega), ys[k+11]'(by omega),
                 ys[k+12]'(by omega), ys[k+13]'(by omega), ys[k+14]'(by omega), ys[k+15]'(by omega)]
    have hys_sp : ys = ys.take k ++ ysLo ++ ysHi ++ ys.drop (k + 16) := by
      simp [ysLo, ysHi, List.append_assoc]
    let baseP := ptPtr + BitVec.ofNat 64 (4 * k)
    let baseO := onesPtr + BitVec.ofNat 64 (4 * k)
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU128 baseP .full (pack8h (BitVec.ofNat 16 k) (ys[k]'(by omega)).value (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value
           (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value) ∗
         ptsToU64 (baseP + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value).truncate 64) ∗
         ptsToU32 (baseP + 24#64) .full ((ys[k+6]'(by omega)).value ++ BitVec.ofNat 16 (k+6)) ∗
         ptsToU16 (baseP + 28#64) .full (BitVec.ofNat 16 (k+7)) ∗
         ptsToU16 (baseP + 30#64) .full (ys[k+7]'(by omega)).value ∗
         ptsToU128 (baseP + 32#64) .full (pack8h (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value
           (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value) ∗
         ptsToU64 (baseP + 32#64 + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value).truncate 64) ∗
         ptsToU32 (baseP + 32#64 + 24#64) .full ((ys[k+14]'(by omega)).value ++ BitVec.ofNat 16 (k+14)) ∗
         ptsToU16 (baseP + 32#64 + 28#64) .full (BitVec.ofNat 16 (k+15)) ∗
         ptsToU16 (baseP + 32#64 + 30#64) .full (ys[k+15]'(by omega)).value ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 16))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (k + 16) (ys.drop (k + 16))))) := by
      conv_lhs => rw [hys_sp, List.append_assoc, List.append_assoc, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysLo, ysHi]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysLo, ysHi]; omega),
          ptListLeBytes_length, enumeratePts_length, show ysLo.length = 8 by rfl,
          show (8 * 4 : Nat) = 32 by rfl]
      rw [show ptsTo baseP .full (ptListLeBytes (PolyEncoder.enumeratePts k ysLo)) =
          (ptsToU128 baseP .full (pack8h (BitVec.ofNat 16 k) (ys[k]'(by omega)).value
             (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value
             (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value) ∗
           ptsToU64 (baseP + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value
             (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value).truncate 64) ∗
           ptsToU32 (baseP + 24#64) .full ((ys[k+6]'(by omega)).value ++ BitVec.ofNat 16 (k+6)) ∗
           ptsToU16 (baseP + 28#64) .full (BitVec.ofNat 16 (k+7)) ∗
           ptsToU16 (baseP + 30#64) .full (ys[k+7]'(by omega)).value) by
        simp only [ysLo, PolyEncoder.enumeratePts, GF16.new]; rw [pt8_ptsTo_split baseP]]
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysHi]; omega),
          ptListLeBytes_length, enumeratePts_length, show ysHi.length = 8 by rfl,
          show (8 * 4 : Nat) = 32 by rfl,
          show (baseP + 32#64) + 32#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 16)) by
            dsimp [baseP]; rw [BitVec.add_assoc, show (32#64 + 32#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]]
      rw [show ptsTo (baseP + 32#64) .full (ptListLeBytes (PolyEncoder.enumeratePts (k + 8) ysHi)) =
          (ptsToU128 (baseP + 32#64) .full (pack8h (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value
             (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value
             (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value) ∗
           ptsToU64 (baseP + 32#64 + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value
             (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value).truncate 64) ∗
           ptsToU32 (baseP + 32#64 + 24#64) .full ((ys[k+14]'(by omega)).value ++ BitVec.ofNat 16 (k+14)) ∗
           ptsToU16 (baseP + 32#64 + 28#64) .full (BitVec.ofNat 16 (k+15)) ∗
           ptsToU16 (baseP + 32#64 + 30#64) .full (ys[k+15]'(by omega)).value) by
        simp only [ysHi, PolyEncoder.enumeratePts, GF16.new]; rw [pt8_ptsTo_split (baseP + 32#64)]]
      simp only [sepConj_assoc]
    have hun_sp : ptsToUninit baseO (4 * (n - k)) =
        (ptsToUninit baseO 32 ∗ ptsToUninit (baseO + 32#64) 32 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 16))) (4 * (n - (k + 16)))) := by
      have h64 : (baseO + 32#64) + 32#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 16)) := by
        dsimp [baseO]; rw [BitVec.add_assoc, show (32#64 + 32#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      rw [show 4 * (n - k) = 32 + (32 + 4 * (n - (k + 16))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega), h64]
    have ha_m8 : (ptPtr + BitVec.ofNat 64 (4 * k) + 32#64) - 8#64 = baseP + 24#64 := by
      dsimp [baseP]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (32#64 + -8#64 : BitVec 64) = 24#64 from rfl]
    have ho_m32 : (onesPtr + BitVec.ofNat 64 (4 * k) + 32#64) - 32#64 = baseO := by
      dsimp [baseO]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (32#64 + -32#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    ir_enter
    ir_sep_rw [hpt_sp, hun_sp]
    ir_steps
    rw [ha_m8, ho_m32]
    refine wpOps_load32_u64_at (baseP + 24#64) .full ((ys[k+6]'(by omega)).value ++ BitVec.ofNat 16 (k+6)) rfl (by sep_perm) ?_
    ir_steps
    refine wpOps_load32_u64_at (baseP + 32#64 + 24#64) .full ((ys[k+14]'(by omega)).value ++ BitVec.ofNat 16 (k+14)) rfl (by sep_perm) ?_
    ir_steps
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.or_true,
      show ((3#4 : BitVec 4) == 7#4) = false by decide, show ((3#4 : BitVec 4) == 5#4) = false by decide,
      show ((3#4 : BitVec 4) == 3#4) = true by decide,
      show ((8#4 : BitVec 4) == 7#4) = false by decide, show ((8#4 : BitVec 4) == 5#4) = false by decide,
      show ((4#4 : BitVec 4) == 7#4) = false by decide, show ((4#4 : BitVec 4) == 5#4) = false by decide,
      show ((12#4 : BitVec 4) == 7#4) = false by decide, show ((12#4 : BitVec 4) == 5#4) = false by decide,
      show ((0#4 : BitVec 4) == 7#4) = false by decide, show ((0#4 : BitVec 4) == 5#4) = false by decide,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none]
    have hgLo := gather8h_vdec_eq (BitVec.ofNat 16 k) (ys[k]'(by omega)).value
      (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value
      (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value
      (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value (BitVec.ofNat 16 (k+6)) (ys[k+6]'(by omega)).value
      (BitVec.ofNat 16 (k+7)) 0#128
    have hgHi := gather8h_vdec_eq (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value
      (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value
      (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value
      (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value (BitVec.ofNat 16 (k+14)) (ys[k+14]'(by omega)).value
      (BitVec.ofNat 16 (k+15)) 0#128
    have hor1 := evalSimdThreeSame_orr_self (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128
    have hiLo := leBytes128_interleave_8h
      (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
      (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7))
      1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16
    have hiHi := leBytes128_interleave_8h
      (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
      (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15))
      1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsTo baseO .full (ptListLeBytes (completeOnes k 8)) ∗
         ptsTo (baseO + 32#64) .full (ptListLeBytes (completeOnes (k + 8) 8))) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 16))) := by
      rw [completeOnes_append 0 k 16, Nat.zero_add, show (16 : Nat) = 8 + 8 from rfl, completeOnes_append k 8 8,
          ptListLeBytes_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
          ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]),
          ptListLeBytes_length, completeOnes_length]
    have hptLo :
        leBytes128 (VDec.IR.evalSimdInterleaveVal true 1#2 2 0
           (pack8h (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
             (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128) ++
        leBytes128 (VDec.IR.evalSimdInterleaveVal true 1#2 2 1
           (pack8h (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
             (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128) = ptListLeBytes (completeOnes k 8) := by
      rw [hiLo]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    have hptHi :
        leBytes128 (VDec.IR.evalSimdInterleaveVal true 1#2 2 0
           (pack8h (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
             (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128) ++
        leBytes128 (VDec.IR.evalSimdInterleaveVal true 1#2 2 1
           (pack8h (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
             (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128) = ptListLeBytes (completeOnes (k + 8) 8) := by
      rw [hiHi]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    cases it' with
    | zero =>
      ir_branch_bv hbr157
      · exfalso; simp only [bne_iff_ne] at hbr157; exact hbr157 (by simp)
      ir_enter
      by_cases hle4 : tail16 ≤ 4
      · ir_branch_bv hbr158; swap
        · exfalso; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr158; omega
        refine VDec.IR.IRReaches.conseq ?_ (ir_ones_scalar_161 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j n16 ys ptPtr onesPtr _ q2 v8 v9 v10 pa sa R
          (by omega) hn65536 (by omega) (by omega) (by omega) hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
        rw [show k + 16 = n16 by omega] at hpt_sp hjoin_ones ⊢
        dsimp +zetaDelta only at hpt_sp hjoin_ones ⊢
        rw [show (4 * 8 : Nat) = 32 from rfl, hgLo, hgHi, hor1, hptLo, hptHi, hpt_sp, ← hjoin_ones]; sep_perm
      · ir_branch_bv hbr158
        · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr158; omega
        refine VDec.IR.IRReaches.conseq ?_ (ir_ones_loop4_159 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j n16 ys ptPtr onesPtr _ q2 v8 v9 v10 pa sa R
          (by omega) hn65536 (by omega) (by omega) (by omega) (by omega) hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
        rw [show k + 16 = n16 by omega] at hpt_sp hjoin_ones ⊢
        dsimp +zetaDelta only at hpt_sp hjoin_ones ⊢
        rw [show (4 * 8 : Nat) = 32 from rfl, hgLo, hgHi, hor1, hptLo, hptHi, hpt_sp, ← hjoin_ones]; sep_perm
    | succ it'' =>
      have hsub : BitVec.ofNat 64 (16 * (it'' + 1 + 1)) - 16#64 = BitVec.ofNat 64 (16 * (it'' + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
      ir_branch_bv hbr157; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr157
        have := congrArg BitVec.toNat hbr157; simp at this; omega
      have hpt_next : (baseP + 32#64) + 64#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 16)) + 32#64 := by
        dsimp [baseP]; rw [BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * k)), show (32#64 + 64#64 : BitVec 64) = 64#64 + 32#64 from rfl,
          ← BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * k)), BitVec.add_assoc ptPtr,
          show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      have ho_next : (baseO + 32#64) + 64#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 16)) + 32#64 := by
        dsimp [baseO]; rw [BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)), show (32#64 + 64#64 : BitVec 64) = 64#64 + 32#64 from rfl,
          ← BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)), BitVec.add_assoc onesPtr,
          show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      rw [hsub, hpt_next, ho_next]
      refine VDec.IR.IRReaches.conseq ?_ (ih (k + 16) (by omega) (by omega))
      dsimp +zetaDelta only at hpt_sp hjoin_ones ⊢
      rw [show (4 * 8 : Nat) = 32 from rfl, hgLo, hgHi, hor1, hptLo, hptHi, hpt_sp, ← hjoin_ones]; sep_perm

theorem ir_basis_gen_80 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 80
      [.i64 (BitVec.ofNat 64 (4 * n)), .i64 ptPtr, .i64 0x7ffffffffffffffe#64, .i64 24#64,
       .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  intro n
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  have h4n_nat : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by simp; omega
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with onesPtr
  · ir_pure_left ⟨hones_ne, hones_al, hones_bnd⟩
    rw [h4n_nat] at hones_bnd ⊢
    ir_steps
    ir_branch_bv hbr80
    · exfalso; simp only [beq_iff_eq] at hbr80; exact hones_ne hbr80
    ir_enter
    ir_sep_rw [show OnesSimdSlots (ab 0) =
        ((∃ₛ q0 : BitVec 128, ptsToU128 (ab 0 + 196#64) .full q0) ∗
         ptsToU128 (ab 0 + 212#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
         (∃ₛ q2 : BitVec 128, ptsToU128 (ab 0 + 228#64) .full q2) ∗
         ptsToU128 (ab 0 + 244#64) .full (pack4h 1#16 1#16 1#16 1#16)) from rfl]
    ir_exists q0; ir_exists q2
    have hp196 : (ptsToU128 (ab 0 + 196#64) .full q0 ∗
        ptsToU128 (ab 0 + 212#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) =
        ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) := by
      rw [ptsTo_u128_pair, BitVec.add_assoc]; rfl
    have hp228 : (ptsToU128 (ab 0 + 228#64) .full q2 ∗
        ptsToU128 (ab 0 + 244#64) .full (pack4h 1#16 1#16 1#16 1#16)) =
        ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) := by
      rw [ptsTo_u128_pair, BitVec.add_assoc]; rfl
    ir_sep_rw [hp196, hp228]
    ir_steps
    rw [word128OfBytesLE_pair0, word128OfBytesLE_pair16,
        word128OfBytesLE_pair0, word128OfBytesLE_pair16]
    have h196_un : ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ⊢
        |==> ptsToUninit (ab 0 + 196#64) 32 :=
      (show (leBytes128 q0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)).length = 32 by
        simp) ▸ ptsTo_uninit_of_full (ab 0 + 196#64) _
    have h228_un : ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) ⊢
        |==> ptsToUninit (ab 0 + 228#64) 32 :=
      (show (leBytes128 q2 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)).length = 32 by
        simp) ▸ ptsTo_uninit_of_full (ab 0 + 228#64) _
    by_cases hlt5 : n < 5
    · ir_branch_bv hbr81
      · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr81; omega
      ir_enter
      ir_sep_rw [h196_un, h228_un]
      refine VDec.IR.IRReaches.conseq ?_ (ir_ones_scalar_161 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post j 0 ys ptPtr onesPtr q0 q2 _ _ _ pa sa R
        hn2 hn65536 (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne (by omega) hones_bnd.2
        (simdRegsOk_fmov hsimd _ _ _) hk104)
      simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil]; sep_perm
    · ir_branch_bv hbr81; swap
      · exfalso; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr81; omega
      ir_enter
      by_cases hge17 : 17 ≤ n
      · ir_branch_bv hbr154; swap
        · exfalso; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr154; omega
        ir_sep_rw [h196_un, h228_un]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (ir_ones_loop16_156 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j ys ptPtr onesPtr q2 _ _ _ pa sa R
          hge17 hn65536 hne30 hne34 hne36 hpa hsa hones_ne (by omega) hones_bnd.2
          (simdRegsOk_fmov hsimd _ _ _) hk104)
      · ir_branch_bv hbr154
        · exfalso; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr154; omega
        ir_enter
        ir_sep_rw [h196_un, h228_un]
        refine VDec.IR.IRReaches.conseq ?_ (ir_ones_loop4_159 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j 0 ys ptPtr onesPtr q0 q2 _ _ _ pa sa R
          (by omega) hn65536 (by omega) (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa
          hones_ne (by omega) hones_bnd.2 (simdRegsOk_fmov hsimd _ _ _) hk104)
        simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil]; sep_perm
  · exact ⟨by rw [h4n_nat]; omega, by rw [h4n_nat]; simp [MAX_MALLOC_REQ]; omega,
      by simp, by rw [h4n_nat]; simp; omega,
      by rw [h4n_nat]; dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega,
      by rw [h4n_nat]; dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega⟩

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen
