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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Shared `into_pb` Helpers (`LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase`)

Shared `Mallocng` budget folds, `REV32`/`REV16` byte-serialization lemmas, stack-scratch reclamation
helpers, and inner `Pt` serialization loop for `PolyDecoder::into_pb` and `PolyEncoder::into_pb` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono_right
  ptsTo_append ptsToUninit_add false_elim
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderIntoPbAtom ptListLeBytes_cons ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement hdr24_to_uninit cap_ofNat64_eq_zero_iff
)

/-! ## 1. Heap Budget & Pure Byte-Serialization Helpers -/

/-- Generic total cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbCostGen (cost : Nat → Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else cost r) + intoPbCostGen cost rs

/-- Total `Mallocng` physical-byte cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbPhysCost : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else mallocPhysCost r) + intoPbPhysCost rs

/-- Total `Mallocng` VA-slot cost across a sequence of `Vec<u8>` allocations (`0` for empty). -/
@[expose] def intoPbSlotsCost : List Nat → Nat
  | [] => 0
  | r :: rs => (if r = 0 then 0 else mallocSlotsCost r) + intoPbSlotsCost rs

theorem intoPbPhysCost_eq_gen : ∀ rs : List Nat, intoPbPhysCost rs = intoPbCostGen mallocPhysCost rs
  | [] => rfl
  | r :: rs => by simp [intoPbPhysCost, intoPbCostGen, intoPbPhysCost_eq_gen rs]

theorem intoPbSlotsCost_eq_gen : ∀ rs : List Nat, intoPbSlotsCost rs = intoPbCostGen mallocSlotsCost rs
  | [] => rfl
  | r :: rs => by simp [intoPbSlotsCost, intoPbCostGen, intoPbSlotsCost_eq_gen rs]

/-- Byte lengths `4 * s.vec.length` allocated by `PolyDecoder::into_pb` for each `SortedSet<Pt>`. -/
@[expose] def decIntoPbReqs (pts : List SortedSetPt) : List Nat :=
  pts.map (fun s => s.vec.length * 4)

/-- Placement obligations for `PolyDecoder::into_pb` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure DecIntoPbPlacement (pl : LinkPlacement) : Prop extends SpqrDropPlacement pl where
  ven_dec_into_pb : ∀ off ∈ ([0x30, 0x3c, 0xa4, 0xb0, 0x15c] : List Nat),
    pl.veneerAt polyDecoderIntoPbAtom.id off = none := by decide

theorem mono_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post)
    (hmono : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hmono)) hreach

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

/-- `orr w8, w_y, w_x, lsl #16` followed by `rev w8, w8` and `str w8` serializes `Pt` in big-endian
`[x_hi, x_lo, y_hi, y_lo]` (`Pt.serialize`), matching `Stepper`'s exact 32-bit zero-extended term. -/
theorem leBytes32_rev32_orr_eq_pt_serialize (p : Pt) :
    leBytes32
      ((Arm64.rev32_64
          (((p.y.value.zeroExtend 64 |||
              (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32) =
      Pt.serialize p := by
  have hinner :
      (p.y.value.zeroExtend 64 ||| (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32 =
        (p.y.value.zeroExtend 32 ||| (p.x.value.zeroExtend 32 <<< 16)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp [BitVec.truncate_eq_setWidth, hi32]
  rw [hinner]
  unfold leBytes32 Arm64.rev32_64 Pt.serialize u16ToBeBytes
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, show i < 32 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [hi8, ↓reduceIte, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show 24 + i < 64 by omega, show 24 + i < 32 by omega, show ¬ (24 + i < 16) by omega,
      decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge p.y.value (24 + i) (by omega), Bool.false_or,
      show 24 + i - 16 = 8 + i by omega, show 8 + i < 32 by omega, decide_true]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      hi8, show 8 + i < 32 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (8 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [hi8, show 8 + i - 8 = i by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show 16 + i < 64 by omega, show 16 + i < 32 by omega,
      show ¬ (16 + i < 16) by omega, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge p.y.value (16 + i) (by omega), Bool.false_or,
      show 16 + i - 16 = i by omega, show i < 32 by omega, decide_true]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, show 16 + i < 32 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (16 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (16 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [hi8, show 16 + i - 8 - 8 = i by omega, ↓reduceIte, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show 8 + i < 64 by omega, show 8 + i < 32 by omega,
      show 8 + i < 16 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      hi8, show 24 + i < 32 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (24 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (24 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (24 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    simp only [hi8, show 24 + i - 8 - 8 - 8 = i by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', Nat.zero_add,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 64 by omega, show i < 32 by omega, show i < 16 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and]

theorem ptSerialize_length (p : Pt) : (Pt.serialize p).length = 4 := rfl

theorem flatMap_ptSerialize_length :
    ∀ xs : List Pt, (xs.flatMap Pt.serialize).length = xs.length * 4
  | [] => rfl
  | _ :: rest => by
    simp only [List.flatMap_cons, List.length_append, ptSerialize_length, List.length_cons]
    have ih := flatMap_ptSerialize_length rest
    omega

theorem flatMap_u16ToBeBytes_length :
    ∀ xs : List GF16, (xs.flatMap (fun g => u16ToBeBytes g.value)).length = xs.length * 2
  | [] => rfl
  | _ :: rest => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hl : ∀ v : BitVec 16, (u16ToBeBytes v).length = 2 := fun _ => rfl
    rw [hl, flatMap_u16ToBeBytes_length rest]
    omega

theorem leBytes128_pair64 (lo hi : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  unfold leBytes128
  rw [hlo, hhi]

theorem leBytes64_pair32 (lo hi : BitVec 32) :
    leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
  have hbyte_lo (k : Nat) (hk : k < 4) :
      (hi ++ lo).extractLsb' (k * 8) 8 = lo.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show k * 8 + i < 32 by omega]
  have hbyte_hi (k : Nat) (hk : k < 4) :
      (hi ++ lo).extractLsb' (32 + k * 8) 8 = hi.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show ¬ (32 + k * 8 + i < 32) by omega, show 32 + k * 8 + i - 32 = k * 8 + i by omega]
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hbyte_lo 0 (by decide), hbyte_lo 1 (by decide),
    hbyte_lo 2 (by decide), hbyte_lo 3 (by decide),
    hbyte_hi 0 (by decide), hbyte_hi 1 (by decide),
    hbyte_hi 2 (by decide), hbyte_hi 3 (by decide)⟩

theorem leBytes64_u8_pad7 (b0 : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    ∃ w : BitVec 64, b0 :: pad = leBytes64 w := by
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩
  any_goals simp at hpad
  refine ⟨p6 ++ p5 ++ p4 ++ p3 ++ p2 ++ p1 ++ p0 ++ b0, ?_⟩
  have hb (w_hi : BitVec 56) (x : BitVec 8) : (w_hi ++ x).extractLsb' 0 8 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp [hi8]
  unfold leBytes64
  simp only [List.cons.injEq, and_true]
  refine ⟨(hb _ b0).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb']
    repeat rw [BitVec.getLsbD_append]
    simp [hi8, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
      show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
      show ¬ (24 + i < 8) by omega, show 24 + i - 8 = 16 + i by omega,
      show ¬ (32 + i < 8) by omega, show 32 + i - 8 = 24 + i by omega,
      show ¬ (40 + i < 8) by omega, show 40 + i - 8 = 32 + i by omega,
      show ¬ (48 + i < 8) by omega, show 48 + i - 8 = 40 + i by omega,
      show ¬ (56 + i < 8) by omega, show 56 + i - 8 = 48 + i by omega]

theorem leBytes64_u32_pad4 (w32 : BitVec 32) (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    ∃ w : BitVec 64, leBytes32 w32 ++ pad = leBytes64 w := by
  rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩
  any_goals simp at hpad
  let hi32 : BitVec 32 := p3 ++ p2 ++ p1 ++ p0
  have hhi : leBytes32 hi32 = [p0, p1, p2, p3] := by
    have hb (w_hi : BitVec 24) (x : BitVec 8) : (w_hi ++ x).extractLsb' 0 8 = x := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi8
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
      simp [hi8]
    unfold leBytes32
    dsimp only [hi32]
    simp only [List.cons.injEq, and_true]
    refine ⟨hb _ p0, ?_, ?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro i hi8
      rw [BitVec.getLsbD_extractLsb']
      repeat rw [BitVec.getLsbD_append]
      simp [hi8, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega,
        show ¬ (24 + i < 8) by omega, show 24 + i - 8 = 16 + i by omega]
  exact ⟨hi32 ++ w32, by rw [leBytes64_pair32 w32 hi32, hhi]⟩

/-! ## 2. Shared Outer-Loop Arithmetic & Stack Scratch Reclamation -/

theorem bv_mul24_eq (k : Nat) :
    BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (k * 24) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

theorem bv_lsl2_eq {n : Nat} (_hlt : n * 4 < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (2 : Nat) = BitVec.ofNat 64 (n * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod]

theorem bv_lsl2_toNat {n : Nat} (hlt : n * 4 < 2 ^ 63) :
    (BitVec.ofNat 64 (n * 4)).toNat = n * 4 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 4 < 2 ^ 64)]

theorem bv_lsl1_eq {n : Nat} (_hlt : n * 2 < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : Nat) = BitVec.ofNat 64 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod]

theorem bv_lsl1_toNat {n : Nat} (hlt : n * 2 < 2 ^ 63) :
    (BitVec.ofNat 64 (n * 2)).toNat = n * 2 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64)]

theorem slot_off24_next (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k * 24) + 24#64 = base + BitVec.ofNat 64 ((k + 1) * 24) := by
  rw [BitVec.add_assoc, show (k + 1) * 24 = k * 24 + 24 by omega, BitVec.ofNat_add]

theorem outer_split24 {outerBuf : BitVec 64} {k rem : Nat}
    (_hbnd : outerBuf.toNat + 384 ≤ 2 ^ 64) (hk16 : k + rem + 1 = 16) :
    ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((rem + 1) * 24) =
      (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) (rem * 24)) := by
  have hsum : (rem + 1) * 24 = 24 + rem * 24 := by omega
  have h64 : 24 + rem * 24 ≤ 2 ^ 64 := by omega
  rw [hsum, ptsToUninit_add h64, show BitVec.ofNat 64 24 = 24#64 from rfl,
    slot_off24_next outerBuf k]

theorem outer_slot_bnd24 {outerBuf : BitVec 64} {k : Nat}
    (hbnd : outerBuf.toNat + 384 ≤ 2 ^ 64) (hk : k < 16) :
    (outerBuf + BitVec.ofNat 64 (k * 24)).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : outerBuf.toNat + k * 24 < 2 ^ 64)]
  omega

theorem k_ne_16_of_lt {k : Nat} (hk : k < 16) :
    (BitVec.ofNat 64 k == 16#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht
  change k = 16 at ht
  omega

theorem k_succ_eq (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]

theorem reclaim_hdr24_at (hdrPtr w0 w1 w2 : BitVec 64)
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsToU64 (hdrPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit hdrPtr 24 := by
  have hpair :
      ptsTo hdrPtr .full (leBytes64 w0 ++ leBytes64 w1) =
        (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1) := by
    unfold ptsToU64
    have hl0 : (leBytes64 w0).length = 8 := rfl
    have hl1 : (leBytes64 w1).length = 8 := rfl
    rw [ptsTo_append (by rw [hl0, hl1]; decide), hl0]
  rw [hpair]
  exact Entails.trans (by sep_perm) (hdr24_to_uninit hdrPtr w0 w1 w2 hbnd)

/-! ## 3. Inner `Pt` Serialization Loop for `PolyDecoder::into_pb` (`0xcc .. 0x104 -> 0x12c`) -/

private theorem pt_rem_not_le_three {j rem : Nat} (hlt : (j + rem + 1) * 4 < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 ((j + rem + 1) * 4) - BitVec.ofNat 64 (j * 4) ≤ 3#64) := by
  have heq : BitVec.ofNat 64 ((j + rem + 1) * 4) - BitVec.ofNat 64 (j * 4) =
      BitVec.ofNat 64 ((rem + 1) * 4) := by
    rw [show (j + rem + 1) * 4 = j * 4 + (rem + 1) * 4 by omega,
      BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 4)), BitVec.add_sub_cancel]
  rw [heq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (rem + 1) * 4 < 2 ^ 64)]
  change ¬ ((rem + 1) * 4 ≤ 3)
  omega

private theorem pt_cnt_sub1 (r : Nat) :
    BitVec.ofNat 64 (r + 2) - 1#64 = BitVec.ofNat 64 (r + 1) := by
  change BitVec.ofNat 64 ((r + 1) + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (r + 1)
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem pt_off_add4 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 4) + 4#64 = base + BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [BitVec.add_assoc, show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

private theorem pt_x21_next (srcBuf : BitVec 64) (j : Nat) :
    srcBuf + BitVec.ofNat 64 (j * 4) + 6#64 = srcBuf + BitVec.ofNat 64 ((j + 1) * 4) + 2#64 := by
  rw [← pt_off_add4 srcBuf j, BitVec.add_assoc (srcBuf + BitVec.ofNat 64 (j * 4))]
  rfl

private theorem pt_x1_next (j : Nat) :
    BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

private theorem pt_total_idx (j r : Nat) : (j + 1) + r + 1 = j + (r + 1) + 1 := by omega

set_option maxHeartbeats 300000 in
/-- Inner `Pt` big-endian serialization loop (`0xcc .. 0x104 -> 0x12c`) of `PolyDecoder::into_pb`. -/
theorem dec_inner_pt_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List Pt) (p : Pt) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 4) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf →
      rb_cur.x1 = BitVec.ofNat 64 (j * 4) →
      rb_cur.x19 = selfPtr →
      rb_cur.x20 = outPtr →
      rb_cur.x21 = srcBuf + BitVec.ofNat 64 (j * 4) + 2#64 →
      rb_cur.x22 = BitVec.ofNat 64 k →
      rb_cur.x23 = 24#64 →
      rb_cur.x24 = 1#64 →
      rb_cur.x25 = BitVec.ofNat 64 (rest.length + 1) →
      rb_cur.x29 = spFrame + 0x40#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
            x22 := BitVec.ofNat 64 k, x23 := 24#64, x24 := 1#64,
            x25 := rb_done.x25, x26 := rb_done.x26, x27 := rb_done.x27,
            x29 := spFrame + 0x40#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x12c)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x28#64) .full
              (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: rest).flatMap Pt.serialize) ∗
            frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0xcc)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 (j * 4)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest.length + 1) * 4) ∗
          frameR)
        postGoal := by
  intro rest
  induction rest with
  | nil =>
    intro p j frameR rb_cur hlt63 hsrc_bnd hdst_bnd
      hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero] at *
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 4),
        x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 4) + 2#64,
        x22 := BitVec.ofNat 64 k, x23 := 24#64, x24 := 1#64, x25 := 1#64,
        x29 := spFrame + 0x40#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes [p]) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
            ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value) := by
      rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]
      unfold ptsToU16
      rw [ptsTo_append (by change 2 + 2 ≤ 2 ^ 64; decide)]
      rfl
    have hnot_ls := pt_rem_not_le_three (j := j) (rem := 0) hlt63
    have hx1_next := pt_x1_next j
    rw [hsrc_split, show (0 + 1) * 4 = 4 from rfl]
    generalize hps : srcBuf + BitVec.ofNat 64 (j * 4) = ptSlot
    generalize hds : innerBuf + BitVec.ofNat 64 (j * 4) = dstSlot
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps to 0x12c
      subst hps hds
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [leBytes32_rev32_orr_eq_pt_serialize p, hx1_next, hsrc_split]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      sep_perm
  | cons p' rest' ih =>
    intro p j frameR rb_cur hlt63 hsrc_bnd hdst_bnd
      hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at *
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 4),
        x19 := selfPtr, x20 := outPtr,
        x21 := srcBuf + BitVec.ofNat 64 (j * 4) + 2#64,
        x22 := BitVec.ofNat 64 k, x23 := 24#64, x24 := 1#64,
        x25 := BitVec.ofNat 64 (rest'.length + 2),
        x29 := spFrame + 0x40#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp_eq
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: p' :: rest')) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
            ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
            ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full (ptListLeBytes (p' :: rest'))) := by
      rw [ptListLeBytes_cons]
      have hlen_xy : (leBytes16 p.x.value ++ leBytes16 p.y.value).length = 4 := rfl
      have hlen_rest := ptListLeBytes_length (p' :: rest')
      simp only [List.length_cons] at hlen_rest
      rw [ptsTo_append (by rw [hlen_xy, hlen_rest]; clear hdone ih; omega),
        hlen_xy, show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 srcBuf j]
      unfold ptsToU16
      rw [ptsTo_append (by change 2 + 2 ≤ 2 ^ 64; decide), sepConj_assoc]
      rfl
    have hdst_split :
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest'.length + 1 + 1) * 4) =
          (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) 4 ∗
            ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) ((rest'.length + 1) * 4)) := by
      rw [show (rest'.length + 1 + 1) * 4 = 4 + (rest'.length + 1) * 4 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega : 4 + (rest'.length + 1) * 4 ≤ 2 ^ 64),
        show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 innerBuf j]
    have hnot_ls := pt_rem_not_le_three (j := j) (rem := rest'.length + 1) hlt63
    have hsub1 := pt_cnt_sub1 rest'.length
    have hx21_next := pt_x21_next srcBuf j
    have hx1_next := pt_x1_next j
    have hidx := pt_total_idx j rest'.length
    rw [hsrc_split, hdst_split]
    generalize hps : srcBuf + BitVec.ofNat 64 (j * 4) = ptSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps
      sym_branch hbne
      · subst hcnt hps
        have hlt_ih : ((j + 1) + rest'.length + 1) * 4 < 2 ^ 63 := by rwa [hidx]
        have hsrc_ih : srcBuf.toNat + ((j + 1) + rest'.length + 1) * 4 ≤ 2 ^ 64 := by rwa [hidx]
        have hdst_ih : innerBuf.toNat + ((j + 1) + rest'.length + 1) * 4 ≤ 2 ^ 64 := by rwa [hidx]
        refine mono_rest
          (ih p' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
              ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗
              frameR)
            _ hlt_ih hsrc_ih hdst_ih
            rfl hx1_next rfl rfl hx21_next rfl rfl rfl hsub1 rfl rfl ?_)
          (by rw [hidx, hx1_next, leBytes32_rev32_orr_eq_pt_serialize p]; sep_perm)
        intro rb_done hcs_done
        refine mono_rest
          (hdone rb_done (by
            cases hcs_done
            constructor <;> first | rfl | simp only [*])) ?_
        have hdst_merge :
            (ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗
              ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full
                ((p' :: rest').flatMap Pt.serialize)) =
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full
                ((p :: p' :: rest').flatMap Pt.serialize) := by
          rw [List.flatMap_cons (x := p)]
          have hl1 : (Pt.serialize p).length = 4 := rfl
          have hl2 := flatMap_ptSerialize_length (p' :: rest')
          simp only [List.length_cons] at hl2
          rw [ptsTo_append (by rw [hl1, hl2]; clear hdone ih; omega),
            hl1, show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 innerBuf j]
        rw [hidx, hsrc_split]
        sep_rw [Entails.of_eq hdst_merge]
        sep_perm
      · exfalso
        subst hcnt
        have hne0 : BitVec.ofNat 64 (rest'.length + 1) ≠ 0#64 := by
          intro h0
          have := (cap_ofNat64_eq_zero_iff (by clear hdone ih; omega : rest'.length + 1 < 2 ^ 63)).mp
            (beq_iff_eq.mpr h0)
          clear hdone ih; omega
        have hne_sub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 ≠ 0#64 := by
          rwa [hsub1]
        have hne1 : BitVec.ofNat 64 (rest'.length + 2) ≠ 1#64 := by
          intro heq; apply hne_sub; rw [heq]; rfl
        simp only [bne_eq_false_iff_eq] at hbne
        exact absurd hbne hne1

end LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase
