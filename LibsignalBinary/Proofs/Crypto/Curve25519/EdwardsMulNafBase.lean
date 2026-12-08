/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesDataCore

/-!
# Shared Pure NAF, Straus Group-Law, & Layout Helpers (`EdwardsMulNafBase`)

Pure bit-window extraction, width-5 / width-8 signed NAF digit invariants, Straus double-scalar
group-law lemmas, `BitVec 8` dispatch lemmas, and `ptsTo` layout helpers for the VDec proof of
`EdwardsPoint::vartime_double_scalar_mul_basepoint` (`EdwardsMulVartime`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase

open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToUninit ptsToU64 ptsToU128
  ptsToUninit_add sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (
  EdPoint edZero edBasepoint edOnCurve edAdd edSub edNeg edSmul leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Zero fe51One fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
  fe51Bytes word64OfBytesLE_testBit_of_lt64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Proj51Point Proj51Valid proj51Bytes ProjNiels51 AffineNiels51
  length_projNiels51Bytes length_affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ProjNielsNafTable8 AffineNielsNafTable64 projNielsTableBytes affineNielsTableBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul nafEval edOnCurve_edZSmul edZSmul_double edZSmul_add edZSmul_neg edZSmul_eq_edSmul
  list_len32_expand length_flatMap_const lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edZero edOnCurve_edBasepoint edOnCurve_edAdd edAdd_comm edAdd_assoc
)
open LibsignalBinary.Generated.Crypto (
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)

/-! ## 1. Pure NAF Digit Predicates, `nafEval` Lemmas, & Finite Exhaustion -/

/-- Valid signed NAF digit of width `w`: either `0` or an odd integer with `1 ≤ |d| < halfBound`. -/
@[expose] def ValidNafDigit (halfBound : Nat) (d : BitVec 8) : Prop :=
  d = 0#8 ∨ (d.toInt.natAbs % 2 = 1 ∧ 1 ≤ d.toInt.natAbs ∧ d.toInt.natAbs < halfBound)

instance instDecidableValidNafDigit (hb : Nat) (d : BitVec 8) : Decidable (ValidNafDigit hb d) := by
  unfold ValidNafDigit; infer_instance

theorem nat_forall_bound (B : Nat) (P : Nat → Prop) [∀ n, Decidable (P n)]
    (h : B ≤ 272 ∧ ∀ (hi : Fin 17) (lo : Fin 16), hi.val * 16 + lo.val < B → P (hi.val * 16 + lo.val))
    {n : Nat} (hn : n < B) : P n := by
  have h1 := h.2 ⟨n / 16, by omega⟩ ⟨n % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  rwa [show n / 16 * 16 + n % 16 = n by omega] at h1

theorem bv8_forall_256 (P : BitVec 8 → Prop) [∀ x, Decidable (P x)]
    (h : ∀ (hi lo : Fin 16), P (BitVec.ofNat 8 (hi.val * 16 + lo.val)))
    (x : BitVec 8) : P x := by
  have hlt := x.isLt
  have h1 := h ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have heq : BitVec.ofNat 8 (x.toNat / 16 * 16 + x.toNat % 16) = x := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  simpa [heq] using h1

theorem getD_replicate_zero (n k : Nat) : (List.replicate n 0#8).getD k 0#8 = 0#8 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem nafEval_replicate_zero (n : Nat) : nafEval (List.replicate n 0#8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, nafEval, ih]

theorem nafEval_set_of_getD_zero (ds : List (BitVec 8)) (pos : Nat) (d : BitVec 8)
    (hpos : pos < ds.length) (hz : ds.getD pos 0#8 = 0#8) :
    nafEval (ds.set pos d) = nafEval ds + d.toInt * (2 ^ pos : Int) := by
  induction ds generalizing pos with
  | nil => simp at hpos
  | cons a tl ih =>
    cases pos with
    | zero =>
      have ha : a = 0#8 := by simpa [List.getD] using hz
      subst ha; simp [nafEval, Int.add_comm]
    | succ p =>
      have htl : p < tl.length := by simpa using hpos
      have hzt : tl.getD p 0#8 = 0#8 := by simpa [List.getD] using hz
      simp only [List.set_cons_succ, nafEval, ih p htl hzt]
      rw [Int.pow_succ]; grind

theorem nafEval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    nafEval (ds.drop idx) = (ds.getD idx 0#8).toInt + 2 * nafEval (ds.drop (idx + 1)) := by
  have hcons : ds.drop idx = ds[idx] :: ds.drop (idx + 1) := List.drop_eq_getElem_cons h
  have hgd : ds.getD idx 0#8 = ds[idx] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [hcons, hgd]; rfl

theorem nafEval_drop_zero_of_all_zero (ds : List (BitVec 8)) (start : Nat)
    (hz : ∀ j, start ≤ j → j < ds.length → ds.getD j 0#8 = 0#8) :
    nafEval (ds.drop start) = 0 := by
  have hgo : ∀ k, start + k ≤ ds.length →
      nafEval (ds.drop (ds.length - k)) = 0 := by
    intro k
    induction k with
    | zero => intro _; simp [nafEval]
    | succ k ih =>
      intro hle
      have hlt : ds.length - (k + 1) < ds.length := by omega
      rw [nafEval_drop_step ds (ds.length - (k + 1)) hlt,
          hz (ds.length - (k + 1)) (by omega) hlt,
          show ds.length - (k + 1) + 1 = ds.length - k by omega,
          ih (by omega)]
      rfl
  by_cases hle : start ≤ ds.length
  · simpa [show ds.length - (ds.length - start) = start by omega] using hgo (ds.length - start) (by omega)
  · rw [List.drop_of_length_le (by omega)]; rfl

/-! ## 2. 32-Byte Scalar Word Unpacking & Bit-Window Extraction -/

private theorem leBytes64_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold Arm64.leBytes64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  dsimp only [Nat.zero_add, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro j hj8
    change (BitVec.extractLsb' _ 8 _).getLsbD j = _
    rw [BitVec.getLsbD_extractLsb']
    repeat rw [BitVec.getLsbD_append]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} (off : Nat)
    (hoff : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by simp; omega
  rcases h : (bs.drop off).take 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (rw [h] at hlen; simp at hlen)
  have hg : ∀ k (hk : k < 8), bs.getD (off + k) 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7].getD k 0#8 := by
    intro k hk
    have hlt : off + k < bs.length := by omega
    have htk : ((bs.drop off).take 8)[k]'(by rw [h]; exact hk) = bs[off + k]'hlt := by
      rw [List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, ← htk]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h, List.getD]
  have hw : Arm64.word64OfBytesLE bs off =
      Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 := by
    unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
    have h0 := hg 0 (by decide); rw [Nat.add_zero] at h0
    have h1 := hg 1 (by decide); have h2 := hg 2 (by decide); have h3 := hg 3 (by decide)
    have h4 := hg 4 (by decide); have h5 := hg 5 (by decide); have h6 := hg 6 (by decide)
    have h7 := hg 7 (by decide)
    simp only [Nat.zero_add, show off + 4 + 1 = off + 5 by omega,
      show off + 4 + 2 = off + 6 by omega, show off + 4 + 3 = off + 7 by omega]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hw, leBytes64_pack8]

private theorem bv128_lo64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]

private theorem bv128_hi64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi64, show ¬(64 + i < 64) by omega]

theorem ptsTo_scalar32_u128_pair (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word64OfBytesLE bs 8 ++ Arm64.word64OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word64OfBytesLE bs 24 ++ Arm64.word64OfBytesLE bs 16)) := by
  have hw0 := leBytes64_word64OfBytesLE (bs := bs) 0 (by omega)
  have hw1 := leBytes64_word64OfBytesLE (bs := bs) 8 (by omega)
  have hw2 := leBytes64_word64OfBytesLE (bs := bs) 16 (by omega)
  have hw3 := leBytes64_word64OfBytesLE (bs := bs) 24 (by omega)
  have hbs : bs = (bs.drop 0).take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ (bs.drop 24).take 8)) := by
    rcases list_len32_expand hlen with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
    rfl
  rw [AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      bv128_lo64, bv128_hi64, bv128_lo64, bv128_hi64]
  conv => lhs; rw [hbs, ← hw0, ← hw1, ← hw2, ← hw3]
  have hl8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
  dsimp only [ptsToU64]
  rw [AtomSep.ptsTo_append (by simp [hl8]), hl8,
      AtomSep.ptsTo_append (by simp [hl8]), hl8,
      AtomSep.ptsTo_append (by simp [hl8]), hl8]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

theorem ptsToU128_u64pair_eq (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  dsimp only [ptsToU128, ptsToU64]
  have hle : Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
    simp [Arm64.leBytes128, bv128_lo64, bv128_hi64]
  rw [hle, AtomSep.ptsTo_append (by simp [Arm64.leBytes64])]
  simp [Arm64.leBytes64]

private theorem word5_getLsbD {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (q k : Nat) (hq : q ≤ 4) (hk : k < 64) :
    ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
      Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD q 0#64).getLsbD k =
      (leBytesToNat bs).testBit (64 * q + k) := by
  have hbit : ∀ w : BitVec 64, w.getLsbD k = w.toNat.testBit k := fun w => by simp [BitVec.getLsbD]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · simp only [List.getD, hbit]; simpa using word64OfBytesLE_testBit_of_lt64 0 k (by omega) hk
  · simp only [List.getD, hbit]
    simpa [show 8 * 8 + k = 64 * 1 + k by omega] using word64OfBytesLE_testBit_of_lt64 8 k (by omega) hk
  · simp only [List.getD, hbit]
    simpa [show 8 * 16 + k = 64 * 2 + k by omega] using word64OfBytesLE_testBit_of_lt64 16 k (by omega) hk
  · simp only [List.getD, hbit]
    simpa [show 8 * 24 + k = 64 * 3 + k by omega] using word64OfBytesLE_testBit_of_lt64 24 k (by omega) hk
  · dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [BitVec.getLsbD_zero]
    have hpow : 2 ^ 255 ≤ 2 ^ (64 * 4 + k) := Nat.pow_le_pow_right (by decide) (by omega)
    symm; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)

private theorem bv64_eq_ofNat_mod_pow {v : BitVec 64} {N pos w : Nat} (_hw : w ≤ 8)
    (hbits : ∀ b < w, v.getLsbD b = (N.testBit (pos + b)))
    (hhi : ∀ b, w ≤ b → b < 64 → v.getLsbD b = false) :
    v = BitVec.ofNat 64 ((N / 2 ^ pos) % 2 ^ w) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb64
  rw [BitVec.getLsbD_ofNat]
  simp only [hb64, decide_true, Bool.true_and]
  rw [Nat.testBit_mod_two_pow]
  by_cases hbw : b < w
  · simp only [hbw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm b pos]
    exact hbits b hbw
  · simp only [hbw, decide_false, Bool.false_and]
    exact hhi b (by omega) hb64

theorem shift_mod64_of_pos {pos : Nat} (hpos : pos < 256) :
    (BitVec.ofNat 64 pos).toNat % 64 = pos % 64 :=
  nat_forall_bound 256 (fun n => (BitVec.ofNat 64 n).toNat % 64 = n % 64) (by decide) hpos

theorem neg_shift_mod64_of_pos {pos : Nat} (hpos : pos < 256) (hr : 0 < pos % 64) :
    (0#64 - BitVec.ofNat 64 pos).toNat % 64 = 64 - (pos % 64) :=
  nat_forall_bound 256
    (fun n => 0 < n % 64 → (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - (n % 64))
    (by decide) hpos hr

theorem addr_off_word_pos {pos : Nat} (hpos : pos < 256) :
    (BitVec.ofNat 64 pos >>> 6) <<< 3 = BitVec.ofNat 64 ((pos / 64) * 8) :=
  nat_forall_bound 256
    (fun n => (BitVec.ofNat 64 n >>> 6) <<< 3 = BitVec.ofNat 64 ((n / 64) * 8))
    (by decide) hpos

private theorem mask5_lsb_true {b : Nat} (hb : b < 5) : (0x1f#64 : BitVec 64).getLsbD b = true :=
  nat_forall_bound 5 (fun n => (0x1f#64 : BitVec 64).getLsbD n = true) (by decide) hb

private theorem mask5_lsb_false {b : Nat} (hge : 5 ≤ b) (hb : b < 64) : (0x1f#64 : BitVec 64).getLsbD b = false :=
  nat_forall_bound 64 (fun n => 5 ≤ n → (0x1f#64 : BitVec 64).getLsbD n = false) (by decide) hb hge

theorem extract_single_word_bits {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (pos w : Nat) (hpos : pos < 256)
    (hfit : pos % 64 + w ≤ 64) (b : Nat) (hb : b < w) :
    (([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
       Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64) >>>
      ((BitVec.ofNat 64 pos).toNat % 64)).getLsbD b =
      (leBytesToNat bs).testBit (pos + b) := by
  rw [shift_mod64_of_pos hpos, BitVec.getLsbD_ushiftRight]
  have hlt64 : pos % 64 + b < 64 := by omega
  have hw := word5_getLsbD hlen hlt (pos / 64) (pos % 64 + b) (by omega) hlt64
  rw [show pos + b = 64 * (pos / 64) + (pos % 64 + b) by omega, ← hw]

theorem extract_seam_word_bits {bs : List (BitVec 8)} (hlen : bs.length = 32)
    (hlt : leBytesToNat bs < 2 ^ 255) (pos : Nat) (hpos : pos < 256)
    (hr : 56 ≤ pos % 64) (b : Nat) (hb : b < 8) :
    ((([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
        Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64 + 1) 0#64) <<<
       ((0#64 - BitVec.ofNat 64 pos).toNat % 64)) |||
     (([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
        Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64) >>>
       ((BitVec.ofNat 64 pos).toNat % 64))).getLsbD b =
      (leBytesToNat bs).testBit (pos + b) := by
  have hmod64 : pos % 64 < 64 := Nat.mod_lt pos (by decide)
  rw [shift_mod64_of_pos hpos, neg_shift_mod64_of_pos hpos (by omega),
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hb64 : b < 64 := by omega
  by_cases hlow : b < 64 - pos % 64
  · have hsum64 : pos % 64 + b < 64 := by omega
    simp only [hb64, hlow, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
    rw [word5_getLsbD hlen hlt (pos / 64) (pos % 64 + b) (by omega) hsum64]
    congr 1; omega
  · have hnsub : ¬ (b < 64 - pos % 64) := hlow
    have hhi_false :
        ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
          Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD (pos / 64) 0#64).getLsbD
          (pos % 64 + b) = false := by
      simp only [BitVec.getLsbD]; apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 64 ≤ 2 ^ (pos % 64 + b) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) hpow
    simp only [hb64, hnsub, decide_true, decide_false, Bool.not_false, Bool.true_and,
      hhi_false, Bool.or_false]
    rw [word5_getLsbD hlen hlt (pos / 64 + 1) (b - (64 - pos % 64)) (by omega) (by omega)]
    congr 1; omega

theorem mask5_eq_window {v : BitVec 64} {N pos : Nat}
    (hb : ∀ b < 5, v.getLsbD b = (N.testBit (pos + b))) :
    v &&& 0x1f#64 = BitVec.ofNat 64 ((N / 2 ^ pos) % 32) := by
  refine bv64_eq_ofNat_mod_pow (w := 5) (by decide) ?_ ?_
  · intro b hlt5
    rw [BitVec.getLsbD_and, mask5_lsb_true hlt5, Bool.and_true]; exact hb b hlt5
  · intro b hge5 hlt64
    rw [BitVec.getLsbD_and, mask5_lsb_false hge5 hlt64, Bool.and_false]

theorem uxtb8_eq_window {v : BitVec 64} {N pos : Nat}
    (hb : ∀ b < 8, v.getLsbD b = (N.testBit (pos + b))) :
    BitVec.zeroExtend 64 (v.truncate 8) = BitVec.ofNat 64 ((N / 2 ^ pos) % 256) := by
  refine bv64_eq_ofNat_mod_pow (w := 8) (by decide) ?_ ?_
  · intro b hlt8
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [show b < 64 by omega, hlt8]; exact hb b hlt8
  · intro b hge8 hlt64
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [hlt64, show ¬ (b < 8) by omega]

/-! ## 3. Width-5 & Width-8 NAF Arithmetic & Branch Lemmas -/

theorem even_naf_div_step (N pos carry : Nat) (hc : carry ≤ 1)
    (heven : ((N / 2 ^ pos) + carry) % 2 = 0) :
    ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) =
      ((N / 2 ^ (pos + 1) + carry : Nat) : Int) * (2 ^ (pos + 1) : Int) := by
  have hdiv : N / 2 ^ (pos + 1) = (N / 2 ^ pos) / 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv, Int.pow_succ,
      show ((N / 2 ^ pos + carry : Nat) : Int) = 2 * (((N / 2 ^ pos) / 2 + carry : Nat) : Int) by omega]
  grind

theorem odd_naf_div_step (N pos w carry carry' : Nat) (d : BitVec 8)
    (hd : d.toInt + (2 ^ w : Int) * (carry' : Int) = (((N / 2 ^ pos) % 2 ^ w + carry : Nat) : Int)) :
    ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) =
      d.toInt * (2 ^ pos : Int) +
      ((N / 2 ^ (pos + w) + carry' : Nat) : Int) * (2 ^ (pos + w) : Int) := by
  have hdiv : N / 2 ^ (pos + w) = (N / 2 ^ pos) / 2 ^ w := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hmod : N / 2 ^ pos = 2 ^ w * ((N / 2 ^ pos) / 2 ^ w) + (N / 2 ^ pos) % 2 ^ w :=
    (Nat.div_add_mod (N / 2 ^ pos) (2 ^ w)).symm
  have hlin : ((N / 2 ^ pos + carry : Nat) : Int) =
      d.toInt + (2 ^ w : Int) * ((N / 2 ^ (pos + w) + carry' : Nat) : Int) := by
    rw [hdiv]
    have hnat : (N / 2 ^ pos + carry : Nat) =
        2 ^ w * ((N / 2 ^ pos) / 2 ^ w) + ((N / 2 ^ pos) % 2 ^ w + carry) := by omega
    rw [hnat, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, ← hd]
    grind
  rw [hlin, Int.pow_add]; grind

@[expose] def naf5Digit (buf : Nat) : BitVec 8 :=
  ((if 15 < buf then 0xffffffe0#32 else 0#32) + (BitVec.ofNat 64 buf).truncate 32).truncate 8

@[expose] def naf5Carry (buf : Nat) : Nat := if 15 < buf then 1 else 0

@[expose] def naf8Digit (buf : Nat) : BitVec 8 := (BitVec.ofNat 64 buf).truncate 8

@[expose] def naf8Carry (buf : Nat) : Nat := if 127 < buf then 1 else 0

theorem naf5_odd_props {buf : Nat} (hbuf : buf < 33) (hodd : buf % 2 = 1) :
    naf5Carry buf ≤ 1 ∧ ValidNafDigit 16 (naf5Digit buf) ∧
    (naf5Digit buf).toInt + 32 * (naf5Carry buf : Int) = (buf : Int) ∧
    (buf ≤ 16 → naf5Carry buf = 0) :=
  nat_forall_bound 33
    (fun n => n % 2 = 1 →
      naf5Carry n ≤ 1 ∧ ValidNafDigit 16 (naf5Digit n) ∧
      (naf5Digit n).toInt + 32 * (naf5Carry n : Int) = (n : Int) ∧
      (n ≤ 16 → naf5Carry n = 0))
    (by decide) hbuf hodd

theorem naf8_odd_props {buf : Nat} (hbuf : buf < 257) (hodd : buf % 2 = 1) :
    naf8Carry buf ≤ 1 ∧ ValidNafDigit 128 (naf8Digit buf) ∧
    (naf8Digit buf).toInt + 256 * (naf8Carry buf : Int) = (buf : Int) ∧
    (buf ≤ 128 → naf8Carry buf = 0) :=
  nat_forall_bound 257
    (fun n => n % 2 = 1 →
      naf8Carry n ≤ 1 ∧ ValidNafDigit 128 (naf8Digit n) ∧
      (naf8Digit n).toInt + 256 * (naf8Carry n : Int) = (n : Int) ∧
      (n ≤ 128 → naf8Carry n = 0))
    (by decide) hbuf hodd

theorem naf5_ir_step {buf : Nat} (hbuf : buf < 33) :
    (Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) = decide (15 < buf)) ∧
    ((if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
      BitVec.ofNat 64 (naf5Carry buf)) ∧
    (((if Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) then
        (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)).truncate 32 else 0#32) +
      (BitVec.ofNat 64 buf).truncate 32).truncate 8 = naf5Digit buf) :=
  nat_forall_bound 33
    (fun n =>
      (Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 n) 0xf#64) = decide (15 < n)) ∧
      ((if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 n) 0xf#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
        BitVec.ofNat 64 (naf5Carry n)) ∧
      (((if Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 n) 0xf#64) then
          (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)).truncate 32 else 0#32) +
        (BitVec.ofNat 64 n).truncate 32).truncate 8 = naf5Digit n))
    (by decide) hbuf

theorem naf8_ir_carry {buf : Nat} (hbuf : buf < 257) :
    (if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 buf) 0x7f#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
      BitVec.ofNat 64 (naf8Carry buf) :=
  nat_forall_bound 257
    (fun n =>
      (if Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 n) 0x7f#64) then 0#32 else 0#32 + 1#32).zeroExtend 64 =
        BitVec.ofNat 64 (naf8Carry n))
    (by decide) hbuf

theorem naf_bit0_iff {buf : Nat} (hbuf : buf < 257) :
    ((BitVec.ofNat 64 buf).getLsbD 0 = true ↔ buf % 2 = 1) ∧
    ((BitVec.ofNat 64 buf).getLsbD 0 = false ↔ buf % 2 = 0) :=
  nat_forall_bound 257
    (fun n => ((BitVec.ofNat 64 n).getLsbD 0 = true ↔ n % 2 = 1) ∧
              ((BitVec.ofNat 64 n).getLsbD 0 = false ↔ n % 2 = 0))
    (by decide) hbuf

theorem pos_cc_lt59_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x3b#64) = true ↔ pos % 64 < 59) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x3b#64) = false ↔ 59 ≤ pos % 64) :=
  nat_forall_bound 256
    (fun n =>
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n &&& 0x3f#64) 0x3b#64) = true ↔ n % 64 < 59) ∧
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n &&& 0x3f#64) 0x3b#64) = false ↔ 59 ≤ n % 64))
    (by decide) hpos

theorem pos_cc_lt56_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x38#64) = true ↔ pos % 64 < 56) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos &&& 0x3f#64) 0x38#64) = false ↔ 56 ≤ pos % 64) :=
  nat_forall_bound 256
    (fun n =>
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n &&& 0x3f#64) 0x38#64) = true ↔ n % 64 < 56) ∧
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n &&& 0x3f#64) 0x38#64) = false ↔ 56 ≤ n % 64))
    (by decide) hpos

theorem pos_ne_256_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 pos + 1#64) 0x100#64) = true ↔ pos + 1 < 256) ∧
    (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 pos + 1#64) 0x100#64) = false ↔ pos = 255) :=
  nat_forall_bound 256
    (fun n =>
      (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 n + 1#64) 0x100#64) = true ↔ n + 1 < 256) ∧
      (Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 n + 1#64) 0x100#64) = false ↔ n = 255))
    (by decide) hpos

theorem pos_cc_lt251_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xfb#64) = true ↔ pos < 251) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xfb#64) = false ↔ 251 ≤ pos) :=
  nat_forall_bound 256
    (fun n =>
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0xfb#64) = true ↔ n < 251) ∧
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0xfb#64) = false ↔ 251 ≤ n))
    (by decide) hpos

theorem pos_cc_lt248_iff {pos : Nat} (hpos : pos < 256) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xf8#64) = true ↔ pos < 248) ∧
    (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 pos) 0xf8#64) = false ↔ 248 ≤ pos) :=
  nat_forall_bound 256
    (fun n =>
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0xf8#64) = true ↔ n < 248) ∧
      (Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0xf8#64) = false ↔ 248 ≤ n))
    (by decide) hpos

/-! ## 4. Straus Group-Law & `BitVec 8` Digit-Dispatch Lemmas -/

@[expose] def fe51ProjZero : Proj51Point := ⟨fe51Zero, fe51One, fe51One⟩

theorem fe51ProjZero_valid : Proj51Valid fe51ProjZero edZero := by
  refine ⟨⟨fe51Zero_tight, fe51One_tight, fe51One_tight⟩, edOnCurve_edZero, ?_, ?_, ?_⟩
  · dsimp only [fe51ProjZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51ProjZero]; rw [fe51ToFp_one, fe51ToFp_zero]; decide
  · dsimp only [fe51ProjZero]; rw [fe51ToFp_one]; decide

theorem length_projNielsNaf8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsNafTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [length_flatMap_const _ _ 160 (fun _ _ => length_projNiels51Bytes _), h.1]

theorem length_affineNielsNaf64 {ns : List AffineNiels51} {P : EdPoint}
    (h : AffineNielsNafTable64 ns P) : (affineNielsTableBytes ns).length = 7680 := by
  unfold affineNielsTableBytes
  rw [length_flatMap_const _ _ 120 (fun _ _ => length_affineNiels51Bytes _), h.1]

theorem straus_double_eq (zA zB : Int) {P : EdPoint} (honP : edOnCurve P = true) :
    edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint))
          (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) =
    edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  rw [edAdd_assoc hA hB (edOnCurve_edAdd hA hB),
      ← edAdd_assoc hB hA hB, edAdd_comm (edZSmul zB edBasepoint) (edZSmul zA P),
      edAdd_assoc hA hB hB, ← edAdd_assoc hA hA (edOnCurve_edAdd hB hB),
      edZSmul_double zA honP, edZSmul_double zB edOnCurve_edBasepoint]

theorem straus_a_pos (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : ((2 * j + 1 : Nat) : Int) = d.toInt) :
    edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) P) =
    edAdd (edZSmul (d.toInt + zA) P) (edZSmul zB edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  rw [← edZSmul_eq_edSmul hj honP, hd,
      edAdd_comm (edZSmul zA P) (edZSmul zB edBasepoint),
      edAdd_assoc hB hA (edOnCurve_edZSmul d.toInt honP),
      ← edZSmul_add zA d.toInt honP, Int.add_comm zA d.toInt,
      edAdd_comm (edZSmul zB edBasepoint)]

theorem straus_a_neg (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : -((2 * j + 1 : Nat) : Int) = d.toInt) :
    edSub (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) P) =
    edAdd (edZSmul (d.toInt + zA) P) (edZSmul zB edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  change edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edNeg (edSmul (2 * j + 1) P)) = _
  rw [← edZSmul_eq_edSmul hj honP, ← edZSmul_neg _ honP, hd,
      edAdd_comm (edZSmul zA P) (edZSmul zB edBasepoint),
      edAdd_assoc hB hA (edOnCurve_edZSmul d.toInt honP),
      ← edZSmul_add zA d.toInt honP, Int.add_comm zA d.toInt,
      edAdd_comm (edZSmul zB edBasepoint)]

theorem straus_b_pos (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : ((2 * j + 1 : Nat) : Int) = d.toInt) :
    edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) edBasepoint) =
    edAdd (edZSmul zA P) (edZSmul (d.toInt + zB) edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  rw [← edZSmul_eq_edSmul hj edOnCurve_edBasepoint, hd,
      edAdd_assoc hA hB (edOnCurve_edZSmul d.toInt edOnCurve_edBasepoint),
      ← edZSmul_add zB d.toInt edOnCurve_edBasepoint, Int.add_comm zB d.toInt]

theorem straus_b_neg (zA zB : Int) (j : Nat) (d : BitVec 8) {P : EdPoint}
    (honP : edOnCurve P = true) (hj : 2 * j + 1 < 2 ^ 256)
    (hd : -((2 * j + 1 : Nat) : Int) = d.toInt) :
    edSub (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edSmul (2 * j + 1) edBasepoint) =
    edAdd (edZSmul zA P) (edZSmul (d.toInt + zB) edBasepoint) := by
  have hA := edOnCurve_edZSmul zA honP
  have hB := edOnCurve_edZSmul zB edOnCurve_edBasepoint
  change edAdd (edAdd (edZSmul zA P) (edZSmul zB edBasepoint)) (edNeg (edSmul (2 * j + 1) edBasepoint)) = _
  rw [← edZSmul_eq_edSmul hj edOnCurve_edBasepoint, ← edZSmul_neg _ edOnCurve_edBasepoint, hd,
      edAdd_assoc hA hB (edOnCurve_edZSmul d.toInt edOnCurve_edBasepoint),
      ← edZSmul_add zB d.toInt edOnCurve_edBasepoint, Int.add_comm zB d.toInt]

/-- Encodes the compiler's `cmp w, #0; cinc w1, wzr, gt; cinv w2, w1, mi` 3-way sign tag (`0`, `1`, `0xff`). -/
@[expose] def signTag32 (d : BitVec 8) : BitVec 32 :=
  let s := (d.signExtend 64).truncate 32
  let f := AtomSep.subPState s 0#32
  let c1 := if Arm64.ConditionHolds .LE f then 0#32 else 0#32 + 1#32
  if Arm64.ConditionHolds .PL f then c1 else ~~~0#32

theorem signTag32_dispatch (d : BitVec 8) :
    (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 d &&& 0xff#32)) = true ↔ d = 0#8) ∧
    (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 d &&& 0xff#32)) = true ↔ d ≠ 0#8) ∧
    (d ≠ 0#8 →
      (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 d &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = false ↔ 0 < d.toInt) ∧
      (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 d &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = true ↔ d.toInt < 0)) :=
  bv8_forall_256
    (fun x =>
      (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 x &&& 0xff#32)) = true ↔ x = 0#8) ∧
      (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 x &&& 0xff#32)) = true ↔ x ≠ 0#8) ∧
      (x ≠ 0#8 →
        (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 x &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = false ↔ 0 < x.toInt) ∧
        (Arm64.ConditionHolds .NE (AtomSep.subPState ((signTag32 x &&& 0xff#32).zeroExtend 64 |>.truncate 32) 1#32) = true ↔ x.toInt < 0)))
    (by decide) d

theorem naf5_pos_vdec (d : BitVec 8) (hval : ValidNafDigit 16 d) (hpos : 0 < d.toInt) :
    (d.toInt.natAbs - 1) / 2 < 8 ∧
    ((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    Arm64.ConditionHolds .CS (AtomSep.subPState ((d.signExtend 64).truncate 32) 0x10#32) = false ∧
    (d.signExtend 64 >>> 1) * 160#64 = BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 160) :=
  bv8_forall_256
    (fun x => ValidNafDigit 16 x → 0 < x.toInt →
      (x.toInt.natAbs - 1) / 2 < 8 ∧
      ((2 * ((x.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = x.toInt ∧
      Arm64.ConditionHolds .CS (AtomSep.subPState ((x.signExtend 64).truncate 32) 0x10#32) = false ∧
      (x.signExtend 64 >>> 1) * 160#64 = BitVec.ofNat 64 (((x.toInt.natAbs - 1) / 2) * 160))
    (by decide) d hval hpos

theorem naf5_neg_vdec (d : BitVec 8) (hval : ValidNafDigit 16 d) (hneg : d.toInt < 0) :
    (d.toInt.natAbs - 1) / 2 < 8 ∧
    -((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    Arm64.ConditionHolds .CS (AtomSep.subPState ((0#32 - (d.signExtend 64).truncate 32) &&& 0xff#32) 0x10#32) = false ∧
    (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)) 0 7 >>> 1) * 160#64 =
      BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 160) :=
  bv8_forall_256
    (fun x => ValidNafDigit 16 x → x.toInt < 0 →
      (x.toInt.natAbs - 1) / 2 < 8 ∧
      -((2 * ((x.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = x.toInt ∧
      Arm64.ConditionHolds .CS (AtomSep.subPState ((0#32 - (x.signExtend 64).truncate 32) &&& 0xff#32) 0x10#32) = false ∧
      (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (x.signExtend 64).truncate 32)) 0 7 >>> 1) * 160#64 =
        BitVec.ofNat 64 (((x.toInt.natAbs - 1) / 2) * 160))
    (by decide) d hval hneg

theorem naf8_pos_vdec (d : BitVec 8) (hval : ValidNafDigit 128 d) (hpos : 0 < d.toInt) :
    (d.toInt.natAbs - 1) / 2 < 64 ∧
    ((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    (d.signExtend 64).getLsbD 31 = false ∧
    (d.signExtend 64 >>> 1) * 120#64 = BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 120) :=
  bv8_forall_256
    (fun x => ValidNafDigit 128 x → 0 < x.toInt →
      (x.toInt.natAbs - 1) / 2 < 64 ∧
      ((2 * ((x.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = x.toInt ∧
      (x.signExtend 64).getLsbD 31 = false ∧
      (x.signExtend 64 >>> 1) * 120#64 = BitVec.ofNat 64 (((x.toInt.natAbs - 1) / 2) * 120))
    (by decide) d hval hpos

theorem naf8_neg_vdec (d : BitVec 8) (hval : ValidNafDigit 128 d) (hneg : d.toInt < 0) :
    (d.toInt.natAbs - 1) / 2 < 64 ∧
    -((2 * ((d.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = d.toInt ∧
    (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)).getLsbD 7 = false ∧
    (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (d.signExtend 64).truncate 32)) 0 7 >>> 1) * 120#64 =
      BitVec.ofNat 64 (((d.toInt.natAbs - 1) / 2) * 120) :=
  bv8_forall_256
    (fun x => ValidNafDigit 128 x → x.toInt < 0 →
      (x.toInt.natAbs - 1) / 2 < 64 ∧
      -((2 * ((x.toInt.natAbs - 1) / 2) + 1 : Nat) : Int) = x.toInt ∧
      (BitVec.zeroExtend 64 (0#32 - (x.signExtend 64).truncate 32)).getLsbD 7 = false ∧
      (Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.zeroExtend 64 (0#32 - (x.signExtend 64).truncate 32)) 0 7 >>> 1) * 120#64 =
        BitVec.ofNat 64 (((x.toInt.natAbs - 1) / 2) * 120))
    (by decide) d hval hneg

/-! ## 5. Layout, ROData, & `irFnOk_abiSret3` Helpers -/

theorem ptsToUninit_256_8x32 (p : BitVec 64) :
    ptsToUninit p 256 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
       ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 32 ∗ ptsToUninit (p + 160#64) 32 ∗
       ptsToUninit (p + 192#64) 32 ∗ ptsToUninit (p + 224#64) 32) := by
  rw [show (256 : Nat) = 32 + (32 + (32 + (32 + (32 + (32 + (32 + 32)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_zero256_16u128 (p : BitVec 64) :
    (ptsToU128 p .full 0#128 ∗ ptsToU128 (p + 16#64) .full 0#128 ∗
     ptsToU128 (p + 32#64) .full 0#128 ∗ ptsToU128 (p + 48#64) .full 0#128 ∗
     ptsToU128 (p + 64#64) .full 0#128 ∗ ptsToU128 (p + 80#64) .full 0#128 ∗
     ptsToU128 (p + 96#64) .full 0#128 ∗ ptsToU128 (p + 112#64) .full 0#128 ∗
     ptsToU128 (p + 128#64) .full 0#128 ∗ ptsToU128 (p + 144#64) .full 0#128 ∗
     ptsToU128 (p + 160#64) .full 0#128 ∗ ptsToU128 (p + 176#64) .full 0#128 ∗
     ptsToU128 (p + 192#64) .full 0#128 ∗ ptsToU128 (p + 208#64) .full 0#128 ∗
     ptsToU128 (p + 224#64) .full 0#128 ∗ ptsToU128 (p + 240#64) .full 0#128) =
    ptsTo p .full (List.replicate 256 0#8) := by
  have hz16 : Arm64.leBytes128 0#128 = List.replicate 16 0#8 := by decide
  have hrep : ∀ m n : Nat, List.replicate m 0#8 ++ List.replicate n 0#8 = List.replicate (m + n) 0#8 := by
    intro m n; induction m with | zero => simp | succ m ih => simp [List.replicate_succ, Nat.succ_add, ih]
  have hstep : ∀ (q : BitVec 64) (m n : Nat), m = 16 + n → n ≤ 240 →
      ptsTo q .full (List.replicate m 0#8) =
        (ptsToU128 q .full 0#128 ∗ ptsTo (q + 16#64) .full (List.replicate n 0#8)) := by
    intro q m n hm hn; subst hm
    dsimp only [ptsToU128]
    rw [hz16, ← hrep 16 n, AtomSep.ptsTo_append (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate]
  symm
  rw [hstep _ 256 240 rfl (by omega), hstep _ 240 224 rfl (by omega),
      hstep _ 224 208 rfl (by omega), hstep _ 208 192 rfl (by omega),
      hstep _ 192 176 rfl (by omega), hstep _ 176 160 rfl (by omega),
      hstep _ 160 144 rfl (by omega), hstep _ 144 128 rfl (by omega),
      hstep _ 128 112 rfl (by omega), hstep _ 112 96 rfl (by omega),
      hstep _ 96 80 rfl (by omega), hstep _ 80 64 rfl (by omega),
      hstep _ 64 48 rfl (by omega), hstep _ 48 32 rfl (by omega),
      hstep _ 32 16 rfl (by omega)]
  dsimp only [ptsToU128]; rw [hz16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_proj51_7u128_u64 (p : BitVec 64) (dq : Dfrac) (r : Proj51Point) :
    ptsTo p dq (proj51Bytes r) =
      (ptsToU128 p dq (r.X.l1 ++ r.X.l0) ∗ ptsToU128 (p + 16#64) dq (r.X.l3 ++ r.X.l2) ∗
       ptsToU128 (p + 32#64) dq (r.Y.l0 ++ r.X.l4) ∗ ptsToU128 (p + 48#64) dq (r.Y.l2 ++ r.Y.l1) ∗
       ptsToU128 (p + 64#64) dq (r.Y.l4 ++ r.Y.l3) ∗ ptsToU128 (p + 80#64) dq (r.Z.l1 ++ r.Z.l0) ∗
       ptsToU128 (p + 96#64) dq (r.Z.l3 ++ r.Z.l2) ∗ ptsToU64 (p + 112#64) dq r.Z.l4) := by
  have hfe : ∀ q (f : Fe51), ptsTo q dq (fe51Bytes f) =
      (ptsToU64 q dq f.l0 ∗ ptsToU64 (q + 8#64) dq f.l1 ∗ ptsToU64 (q + 16#64) dq f.l2 ∗
       ptsToU64 (q + 24#64) dq f.l3 ∗ ptsToU64 (q + 32#64) dq f.l4) := fun q f => by
    have hl8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
    unfold fe51Bytes; dsimp only [ptsToU64]
    rw [AtomSep.ptsTo_append (by simp [hl8]), AtomSep.ptsTo_append (by simp [hl8]),
        AtomSep.ptsTo_append (by simp [hl8]), AtomSep.ptsTo_append (by simp [hl8])]
    simp only [List.length_append, hl8, sepConj_assoc]
  unfold proj51Bytes
  rw [AtomSep.ptsTo_append (by simp [Field51Base.length_fe51Bytes]),
      AtomSep.ptsTo_append (by simp [Field51Base.length_fe51Bytes]),
      List.length_append, Field51Base.length_fe51Bytes, Field51Base.length_fe51Bytes,
      hfe p r.X, hfe (p + 40#64) r.Y, hfe (p + 80#64) r.Z]
  simp only [ptsToU128_u64pair_eq, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem ptsToUninit_120_7x16_8 (p : BitVec 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8) := by
  rw [show (120 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 8)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem roData_fe51One_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded (fe51Bytes fe51One) := by
  have hb := EdwardsTablesDataCore.roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide)
  rw [lanon_0Atom_bytes_eq] at hb
  refine Entails.trans hb (AtomSep.pure_sepConj_elim_left fun ⟨_, h48⟩ => ?_)
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.size = 40 := rfl
  have h64 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
  exact AtomSep.pure_sepConj_intro_left (by omega) Entails.rfl

theorem roData_oddTab_ent (pl : LinkPlacement) {oddNs : List AffineNiels51}
    (hbytes : affineNielsTableBytes oddNs = lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes)
    (hvalid : AffineNielsNafTable64 oddNs edBasepoint) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id) .discarded (affineNielsTableBytes oddNs) := by
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.size = 7680 := rfl
  have hlen : lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes.length = 7680 := by
    rw [← hbytes]; exact length_affineNielsNaf64 hvalid
  have hb := EdwardsTablesDataCore.roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom) (pl := pl) rfl (by omega)
  rw [← hbytes] at hb
  refine Entails.trans hb (AtomSep.pure_sepConj_elim_left fun ⟨_, h48⟩ => ?_)
  have h64 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
  exact AtomSep.pure_sepConj_intro_left (by omega) Entails.rfl

theorem irFnOk_abiSret3 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AtomSep.AbiSpec} {retCount : Nat}
    (h : ∀ ab sret a0 a1 a2,
      VDec.IR.IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗
          VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2]
        (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗
              VDec.IR.allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    VDec.IR.IRFnOk fn callees (VDec.Lift.abiCallSpecSret 3 retCount s) := by
  intro ab args
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  · exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 <;> exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 <;> cases v1 <;> exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 <;> cases v1 <;> cases v2 <;> exact VDec.IR.IRReaches.pure_left False.elim
  · rcases v0 with _ | sret | _ | _
    · exact VDec.IR.IRReaches.pure_left False.elim
    · rcases v1 with _ | a0 | _ | _
      · exact VDec.IR.IRReaches.pure_left False.elim
      · rcases v2 with _ | a1 | _ | _
        · exact VDec.IR.IRReaches.pure_left False.elim
        · rcases v3 with _ | a2 | _ | _
          · exact VDec.IR.IRReaches.pure_left False.elim
          · exact h ab sret a0 a1 a2
          · exact VDec.IR.IRReaches.pure_left False.elim
          · exact VDec.IR.IRReaches.pure_left False.elim
        · exact VDec.IR.IRReaches.pure_left False.elim
        · exact VDec.IR.IRReaches.pure_left False.elim
      · exact VDec.IR.IRReaches.pure_left False.elim
      · exact VDec.IR.IRReaches.pure_left False.elim
    · exact VDec.IR.IRReaches.pure_left False.elim
    · exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> exact VDec.IR.IRReaches.pure_left False.elim

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase
